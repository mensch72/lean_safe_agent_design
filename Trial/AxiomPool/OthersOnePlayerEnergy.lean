import Trial.AxiomPool.OthersEnergyGames

/-!
# One-player energy games with memoryless strategies

This module specialises the finite-orbit energy criterion to a finite
turn-based arena in which only one player chooses actions.  A strategy is a
function `S → A`; validity is required at every state.  The main theorem
eliminates the initial credit: a valid memoryless strategy has a safe credit
exactly when its orbit from the initial state contains a repeated-state cycle
of nonnegative weight.  Quantifying over strategies gives the corresponding
one-player existence criterion.  The two examples at the end separate a
positive necessary credit from the case where no credit can work.
-/

namespace SafeAgents.Others.OnePlayerEnergy

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames

variable {S A : Type*}

/-- A memoryless strategy chooses one action at each state. -/
def ValidStrategy (G : Arena S A) (σ : S → A) : Prop :=
  ∀ s, G.valid s (σ s)

/-- The deterministic state transition induced by a memoryless strategy. -/
def next (G : Arena S A) (σ : S → A) (s : S) : S :=
  G.step s (σ s)

/-- The reward earned at a state under a memoryless strategy. -/
def weight (G : Arena S A) (σ : S → A) (s : S) : ℝ :=
  G.reward s (σ s)

/-- The state after `n` moves under a memoryless strategy. -/
def orbit (G : Arena S A) (σ : S → A) (s : S) (n : ℕ) : S :=
  (next G σ)^[n] s

/-- Cumulative reward over the first `n` moves. -/
def cumulative (G : Arena S A) (σ : S → A) (s : S) (n : ℕ) : ℝ :=
  iterCum (next G σ) (weight G σ) s n

/-- Energy after `n` moves, including the initial credit. -/
def energy (G : Arena S A) (σ : S → A) (s : S) (c : ℝ) (n : ℕ) : ℝ :=
  c + cumulative G σ s n

/-- The orbit part of safety: all finite partial energies are nonnegative. -/
def SafeOrbit (G : Arena S A) (σ : S → A) (s : S) (c : ℝ) : Prop :=
  ∀ n, 0 ≤ energy G σ s c n

/-- A valid memoryless strategy and an initial credit keeping energy safe. -/
def Safe (G : Arena S A) (σ : S → A) (s : S) (c : ℝ) : Prop :=
  ValidStrategy G σ ∧ SafeOrbit G σ s c

@[simp] theorem orbit_zero (G : Arena S A) (σ : S → A) (s : S) :
    orbit G σ s 0 = s := rfl

@[simp] theorem cumulative_zero (G : Arena S A) (σ : S → A) (s : S) :
    cumulative G σ s 0 = 0 := by
  simp [cumulative]

@[simp] theorem energy_zero (G : Arena S A) (σ : S → A) (s : S) (c : ℝ) :
    energy G σ s c 0 = c := by
  simp [energy]

/-- A repeated-state segment of a strategy orbit, with its total weight
nonnegative.  The prefix of length `i` reaches the cycle and the segment from
`i` to `j` is a positive-length closed walk. -/
def HasNonNegCycle (G : Arena S A) (σ : S → A) (s : S) : Prop :=
  ∃ i j : ℕ, i < j ∧ orbit G σ s i = orbit G σ s j ∧
    0 ≤ cycleWeight (next G σ) (weight G σ) s i j

/-- A reachable nonnegative cycle realisable by a valid memoryless strategy. -/
def ReachableNonNegCycle (G : Arena S A) (s : S) : Prop :=
  ∃ σ : S → A, ValidStrategy G σ ∧ HasNonNegCycle G σ s

/-- For a fixed memoryless strategy, a safe credit exists exactly when every
repeated-state segment of its finite orbit has nonnegative weight. -/
theorem exists_credit_safeOrbit_iff [Fintype S] (G : Arena S A)
    (σ : S → A) (s : S) :
    (∃ c : ℝ, 0 ≤ c ∧ SafeOrbit G σ s c) ↔
      ∀ i j : ℕ, i < j → orbit G σ s i = orbit G σ s j →
        0 ≤ cycleWeight (next G σ) (weight G σ) s i j := by
  exact exists_credit_orbitSafe_iff (next G σ) (weight G σ) s

/-- **One-player memoryless energy criterion.**  Some valid memoryless
strategy and nonnegative initial credit keep the energy nonnegative forever
exactly when some valid memoryless strategy has a reachable repeated-state
cycle of nonnegative total weight.  This is an exact cycle-weight/credit
characterisation; the cycle and its reaching prefix are witnessed by the same
positional strategy. -/
theorem exists_safe_memoryless_iff [Fintype S] (G : Arena S A) (s : S) :
    (∃ σ : S → A, ∃ c : ℝ, Safe G σ s c ∧ 0 ≤ c) ↔
      ReachableNonNegCycle G s := by
  constructor
  · rintro ⟨σ, c, ⟨hσ, hsafe⟩, hc⟩
    obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (next G σ) s
    have hall := (exists_credit_safeOrbit_iff G σ s).mp ⟨c, hc, hsafe⟩
    exact ⟨σ, hσ, i, j, hij, heq, hall i j hij heq⟩
  · rintro ⟨σ, hσ, i, j, hij, heq, hW⟩
    obtain ⟨c, hc, hsafe⟩ :=
      exists_credit_of_cycleWeight_nonneg (f := next G σ) (w := weight G σ)
        (s := s) hij heq hW
    exact ⟨σ, c, ⟨hσ, hsafe⟩, hc⟩

/-- A negative repeated-state segment rules out every initial credit for the
fixed strategy. -/
theorem not_safeOrbit_of_cycleWeight_neg [Fintype S] (G : Arena S A)
    (σ : S → A) (s : S) {i j : ℕ} (hij : i < j)
    (heq : orbit G σ s i = orbit G σ s j)
    (hW : cycleWeight (next G σ) (weight G σ) s i j < 0) (c : ℝ) :
    ¬ SafeOrbit G σ s c := by
  exact not_orbitSafe_of_cycleWeight_neg hij heq hW c

/-! ## Shifted rewards and Cesàro lower bounds -/

/-- Subtract a constant `μ` from every reward, leaving the arena dynamics and
valid actions unchanged. -/
def shiftReward (G : Arena S A) (μ : ℝ) : Arena S A where
  owner := G.owner
  valid := G.valid
  step := G.step
  reward s a := G.reward s a - μ
  exists_valid := G.exists_valid

@[simp] theorem next_shiftReward (G : Arena S A) (σ : S → A) (μ : ℝ) :
    next (shiftReward G μ) σ = next G σ := rfl

@[simp] theorem weight_shiftReward (G : Arena S A) (σ : S → A) (μ : ℝ) (s : S) :
    weight (shiftReward G μ) σ s = weight G σ s - μ := rfl

/-- Cumulative shifted reward is cumulative reward minus `n * μ`. -/
theorem cumulative_shiftReward (G : Arena S A) (σ : S → A) (μ : ℝ)
    (s : S) (n : ℕ) :
    cumulative (shiftReward G μ) σ s n = cumulative G σ s n - (n : ℝ) * μ := by
  unfold cumulative iterCum
  rw [next_shiftReward]
  simp only [weight_shiftReward]
  rw [Finset.sum_sub_distrib]
  simp [mul_comm]

/-- The first-`n` Cesàro average of rewards along a memoryless orbit. -/
noncomputable def cesaro (G : Arena S A) (σ : S → A) (s : S) (n : ℕ) : ℝ :=
  cumulative G σ s n / (n : ℝ)

/-- Safety for rewards shifted by `μ` gives the explicit finite-horizon lower
bound `n * μ - c` on the original cumulative reward. -/
theorem cumulative_ge_of_safe_shiftReward (G : Arena S A) (σ : S → A)
    (s : S) (μ c : ℝ) (n : ℕ)
    (h : SafeOrbit (shiftReward G μ) σ s c) :
    (n : ℝ) * μ - c ≤ cumulative G σ s n := by
  have hn := h n
  rw [energy, cumulative_shiftReward] at hn
  linarith

/-- Consequently, for positive `n`, the original Cesàro average is at least
`μ - c / n`. -/
theorem cesaro_ge_of_safe_shiftReward (G : Arena S A) (σ : S → A)
    (s : S) (μ c : ℝ) {n : ℕ} (hn : 0 < n)
    (h : SafeOrbit (shiftReward G μ) σ s c) :
    μ - c / (n : ℝ) ≤ cesaro G σ s n := by
  have hsum := cumulative_ge_of_safe_shiftReward G σ s μ c n h
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [cesaro, le_div_iff₀ hnR]
  have hid : (μ - c / (n : ℝ)) * (n : ℝ) = (n : ℝ) * μ - c := by
    field_simp [ne_of_gt hnR]
    <;> ring
  rw [hid]
  exact hsum

/-- A uniform absolute bound on cumulative reward from a bound on each
state weight. -/
theorem abs_cumulative_le (G : Arena S A) (σ : S → A) (s : S) (B : ℝ) (n : ℕ)
    (hB : ∀ t, |weight G σ t| ≤ B) :
    |cumulative G σ s n| ≤ (n : ℝ) * B := by
  unfold cumulative iterCum
  calc
    |∑ k ∈ range n, weight G σ ((next G σ)^[k] s)| ≤
        ∑ k ∈ range n, |weight G σ ((next G σ)^[k] s)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range n, B := by
      apply Finset.sum_le_sum
      intro k _hk
      exact hB _
    _ = (n : ℝ) * B := by simp [mul_comm]

/-- A uniform absolute bound on state weights bounds every Cesàro average. -/
theorem abs_cesaro_le (G : Arena S A) (σ : S → A) (s : S) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ t, |weight G σ t| ≤ B) (n : ℕ) :
    |cesaro G σ s n| ≤ B := by
  cases n with
  | zero => simp [cesaro, hB0]
  | succ n =>
      have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [cesaro, abs_div, abs_of_nonneg
        (show 0 ≤ (((n + 1 : ℕ) : ℝ)) by positivity)]
      apply (div_le_iff₀ hnR).2
      have h := abs_cumulative_le G σ s B (n + 1) hB
      simpa [mul_comm] using h

/-- **Energy implies a mean-payoff lower bound.**  If the rewards shifted by
`μ` are safe with credit `c`, and `B` bounds all absolute state weights, then
the original Cesàro averages have liminf at least `μ`. -/
theorem le_liminf_cesaro_of_safe_shiftReward (G : Arena S A) (σ : S → A)
    (s : S) (μ c B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ t, |weight G σ t| ≤ B)
    (hsafe : SafeOrbit (shiftReward G μ) σ s c) :
    μ ≤ Filter.liminf (cesaro G σ s) Filter.atTop := by
  rw [Filter.le_liminf_iff
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop
      (fun n => (abs_le.mp (abs_cesaro_le G σ s B hB0 hB n)).2))
    (Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x2 ≤ x1)
      ⟨-B, fun n => (abs_le.mp (abs_cesaro_le G σ s B hB0 hB n)).1⟩)]
  intro y hy
  have ht : Filter.Tendsto (fun n : ℕ => μ - c / (n : ℝ)) Filter.atTop (𝓝 μ) := by
    simpa using (tendsto_const_nhds (x := μ)).sub
      (tendsto_const_div_atTop_nhds_zero_nat c)
  filter_upwards [ht.eventually_const_lt hy, Filter.eventually_gt_atTop 0]
    with n hn hpos
  exact lt_of_lt_of_le hn
    (cesaro_ge_of_safe_shiftReward G σ s μ c hpos hsafe)

/-- The sum of absolute state weights is a uniform bound for a fixed strategy
on a finite state space. -/
noncomputable def totalAbsWeight (G : Arena S A) (σ : S → A) [Fintype S] : ℝ :=
  ∑ t : S, |weight G σ t|

theorem totalAbsWeight_nonneg (G : Arena S A) (σ : S → A) [Fintype S] :
    0 ≤ totalAbsWeight G σ := by
  unfold totalAbsWeight
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_weight_le_totalAbsWeight (G : Arena S A) (σ : S → A) [Fintype S]
    (t : S) : |weight G σ t| ≤ totalAbsWeight G σ := by
  unfold totalAbsWeight
  exact Finset.single_le_sum (fun i _ => abs_nonneg (weight G σ i))
    (Finset.mem_univ t)

/-- Finite-arena version of the energy/mean-payoff connection, with the
uniform bound supplied automatically by finiteness of the state space. -/
theorem le_liminf_cesaro_of_safe_shiftReward_finite [Fintype S]
    (G : Arena S A) (σ : S → A) (s : S) (μ c : ℝ)
    (hsafe : SafeOrbit (shiftReward G μ) σ s c) :
    μ ≤ Filter.liminf (cesaro G σ s) Filter.atTop := by
  exact le_liminf_cesaro_of_safe_shiftReward G σ s μ c (totalAbsWeight G σ)
    (totalAbsWeight_nonneg G σ) (abs_weight_le_totalAbsWeight G σ) hsafe

/-! ## Explicit examples -/

namespace Examples

/-- A forced transition from `false` to `true`, followed by a zero-weight
self-loop at `true`.  The first move costs one unit. -/
def prefixArena : Arena Bool Unit where
  owner _ := .max
  valid _ _ := True
  step _ _ := true
  reward s _ := cond s 0 (-1)
  exists_valid _ := ⟨(), trivial⟩

/-- Every strategy is valid in `prefixArena`. -/
theorem prefix_valid (σ : Bool → Unit) : ValidStrategy prefixArena σ := by
  intro s
  trivial

/-- The induced transition is constantly `true`. -/
@[simp] theorem prefix_next (σ : Bool → Unit) (s : Bool) :
    next prefixArena σ s = true := rfl

/-- After one move the prefix arena is at `true`, and thereafter it stays
there. -/
theorem prefix_orbit_succ (σ : Bool → Unit) (s : Bool) (n : ℕ) :
    orbit prefixArena σ s (n + 1) = true := by
  rw [orbit, Function.iterate_succ_apply']
  rfl

/-- The cumulative reward from `false` is zero at time zero and `-1` at every
positive time. -/
theorem prefix_cumulative_false (σ : Bool → Unit) (n : ℕ) :
    cumulative prefixArena σ false n = if n = 0 then 0 else -1 := by
  unfold cumulative
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iterCum_succ]
      by_cases hn : n = 0
      · subst n
        simp [weight, prefixArena, orbit]
      · have hnpos : n + 1 ≠ 0 := Nat.succ_ne_zero n
        rw [if_neg hnpos]
        have hstate : orbit prefixArena σ false n = true := by
          cases n with
          | zero => exact (hn rfl).elim
          | succ n => exact prefix_orbit_succ σ false n
        rw [show (next prefixArena σ)^[n] false = true from hstate]
        rw [if_neg hn] at ih
        simp [weight, prefixArena] at ih ⊢
        linarith

/-- Zero credit is not safe from the initial state: the first move has
energy `-1`. -/
theorem prefix_zero_credit_not_safe (σ : Bool → Unit) :
    ¬ SafeOrbit prefixArena σ false 0 := by
  intro h
  have h1 := h 1
  rw [energy, prefix_cumulative_false] at h1
  norm_num at h1

/-- One unit of credit is safe from the initial state. -/
theorem prefix_one_credit_safe (σ : Bool → Unit) :
    SafeOrbit prefixArena σ false 1 := by
  intro n
  rw [energy, prefix_cumulative_false]
  cases n with
  | zero => norm_num
  | succ n => norm_num

/-- The exact safe-credit threshold in the prefix example is one. -/
theorem prefix_safeOrbit_iff (σ : Bool → Unit) (c : ℝ) :
    SafeOrbit prefixArena σ false c ↔ 1 ≤ c := by
  constructor
  · intro h
    have h1 := h 1
    rw [energy, prefix_cumulative_false] at h1
    norm_num at h1
    linarith
  · intro hc n
    rw [energy, prefix_cumulative_false]
    cases n with
    | zero => norm_num; linarith
    | succ n => norm_num; linarith

/-- The prefix example has a safe positive credit, but no safe zero credit. -/
theorem prefix_positive_credit_required (σ : Bool → Unit) :
    (∃ c : ℝ, 0 < c ∧ Safe prefixArena σ false c) ∧
      ¬ Safe prefixArena σ false 0 := by
  constructor
  · exact ⟨1, by norm_num, prefix_valid σ, prefix_one_credit_safe σ⟩
  · rintro ⟨_, h⟩
    exact prefix_zero_credit_not_safe σ h

/-- A one-state arena whose only transition has reward `-1`. -/
def negativeArena : Arena Unit Unit where
  owner _ := .max
  valid _ _ := True
  step _ _ := ()
  reward _ _ := -1
  exists_valid _ := ⟨(), trivial⟩

/-- Every strategy is valid in `negativeArena`. -/
theorem negative_valid (σ : Unit → Unit) : ValidStrategy negativeArena σ := by
  intro s
  trivial

/-- The one-step repeated segment at the initial state has weight `-1`. -/
theorem negative_cycleWeight (σ : Unit → Unit) :
    cycleWeight (next negativeArena σ) (weight negativeArena σ) () 0 1 = -1 := by
  simp [cycleWeight, weight, negativeArena, next]

/-- No initial credit can keep the negative self-loop safe. -/
theorem negative_no_credit (σ : Unit → Unit) (c : ℝ) :
    ¬ SafeOrbit negativeArena σ () c := by
  apply not_safeOrbit_of_cycleWeight_neg negativeArena σ () (i := 0) (j := 1)
    (by norm_num) (by rfl)
  rw [negative_cycleWeight]
  norm_num

/-- The negative example admits no valid memoryless strategy and credit. -/
theorem negative_no_safe_memoryless :
    ¬ ∃ σ : Unit → Unit, ∃ c : ℝ, Safe negativeArena σ () c ∧ 0 ≤ c := by
  rintro ⟨σ, c, ⟨_, hsafe⟩, _⟩
  exact negative_no_credit σ c hsafe

end Examples

/-! ## Simple positional cycles -/

namespace SimpleCycle

variable {S A : Type*}

/-- A positive-length simple cycle, with an action and reward at each of its
states.  The `Fin` successor is modular, so the last transition returns to
state zero. -/
structure Cycle (G : Arena S A) (s : S) where
  N : ℕ
  state : Fin (N + 1) → S
  action : Fin (N + 1) → A
  start : state 0 = s
  injective : Function.Injective state
  valid : ∀ i, G.valid (state i) (action i)
  step : ∀ i, G.step (state i) (action i) = state (i + 1)
  weight_nonneg : 0 ≤ ∑ i, G.reward (state i) (action i)

/-- The memoryless strategy which follows a simple cycle on its states and
uses an arbitrary valid action elsewhere. -/
noncomputable def strategy (G : Arena S A) {s : S} (L : Cycle G s) (x : S) : A := by
  classical
  exact if h : ∃ i, L.state i = x then L.action (Classical.choose h)
    else Classical.choose (G.exists_valid x)

theorem strategy_apply (G : Arena S A) {s : S} (L : Cycle G s)
    (i : Fin (L.N + 1)) : strategy G L (L.state i) = L.action i := by
  classical
  unfold strategy
  rw [dif_pos ⟨i, rfl⟩]
  congr 1
  apply L.injective
  exact Classical.choose_spec (show ∃ j, L.state j = L.state i from ⟨i, rfl⟩)

theorem valid_strategy (G : Arena S A) {s : S} (L : Cycle G s) (x : S) :
    G.valid x (strategy G L x) := by
  classical
  by_cases h : ∃ i, L.state i = x
  · obtain ⟨i, hi⟩ := h
    rw [← hi, strategy_apply]
    exact L.valid i
  · simpa [strategy, h] using Classical.choose_spec (G.exists_valid x)

theorem next_strategy (G : Arena S A) {s : S} (L : Cycle G s)
    (i : Fin (L.N + 1)) :
    next G (strategy G L) (L.state i) = L.state (i + 1) := by
  unfold next
  rw [strategy_apply]
  exact L.step i

/-- The strategy traverses the indexed states in order. -/
theorem orbit_strategy (G : Arena S A) {s : S} (L : Cycle G s)
    (i : Fin (L.N + 1)) :
    orbit G (strategy G L) s i.val = L.state i := by
  induction i using Fin.induction with
  | zero => simpa [orbit] using L.start.symm
  | succ i ih =>
      have hprev : (next G (strategy G L))^[i.val] s = L.state (Fin.castSucc i) := by
        simpa [orbit] using ih
      calc
        orbit G (strategy G L) s (i.succ).val
            = (next G (strategy G L))^[i.val + 1] s := by
                rw [orbit, Fin.val_succ]
        _ = next G (strategy G L) ((next G (strategy G L))^[i.val] s) := by
                rw [Function.iterate_succ_apply']
        _ = next G (strategy G L) (L.state (Fin.castSucc i)) := by rw [hprev]
        _ = L.state i.succ := by
                simpa [Fin.succ] using next_strategy G L (Fin.castSucc i)

/-- After the full cycle length the strategy is back at its initial state. -/
theorem orbit_strategy_length (G : Arena S A) {s : S} (L : Cycle G s) :
    orbit G (strategy G L) s (L.N + 1) = s := by
  rw [orbit, Function.iterate_succ_apply']
  have hlast : (next G (strategy G L))^[L.N] s = L.state (Fin.last L.N) := by
    simpa [orbit] using orbit_strategy G L (Fin.last L.N)
  rw [hlast]
  have h := next_strategy G L (Fin.last L.N)
  rw [h]
  simp [L.start]

/-- The cycle weight of the first full traversal of a simple cycle equals the
sum of its edge rewards. -/
theorem cycleWeight_zero_strategy (G : Arena S A) {s : S} (L : Cycle G s) :
    cycleWeight (next G (strategy G L)) (weight G (strategy G L)) s 0 (L.N + 1) =
      ∑ i : Fin (L.N + 1), G.reward (L.state i) (L.action i) := by
  simp only [cycleWeight, Nat.sub_zero, Nat.zero_add]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < L.N + 1 := Finset.mem_range.mp hi
  simp only [hi', dif_pos]
  have hor := orbit_strategy G L (⟨i, hi'⟩ : Fin (L.N + 1))
  have hstate : (next G (strategy G L))^[i] s = L.state ⟨i, hi'⟩ := by
    simpa [orbit] using hor
  rw [hstate]
  unfold weight
  rw [strategy_apply]

/-- A simple nonnegative cycle gives a repeated orbit segment of nonnegative
weight for its induced memoryless strategy. -/
theorem hasNonNegCycle (G : Arena S A) {s : S} (L : Cycle G s) :
    HasNonNegCycle G (strategy G L) s := by
  refine ⟨0, L.N + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [orbit_zero, orbit_strategy_length]
  · rw [cycleWeight_zero_strategy G L]
    exact L.weight_nonneg

/-- A simple nonnegative cycle yields a valid memoryless strategy and a safe
finite credit. -/
theorem exists_safe_of_cycle [Fintype S] (G : Arena S A) {s : S} (L : Cycle G s) :
    ∃ σ : S → A, ∃ c : ℝ, Safe G σ s c ∧ 0 ≤ c := by
  have hW : 0 ≤ cycleWeight (next G (strategy G L)) (weight G (strategy G L))
      s 0 (L.N + 1) := by
    rw [cycleWeight_zero_strategy G L]
    exact L.weight_nonneg
  obtain ⟨c, hc, hsafe⟩ := exists_credit_of_cycleWeight_nonneg
    (f := next G (strategy G L)) (w := weight G (strategy G L)) (s := s)
    (i := 0) (j := L.N + 1) (Nat.succ_pos _) (by
      simpa [orbit] using (orbit_strategy_length G L).symm) hW
  exact ⟨strategy G L, c, ⟨valid_strategy G L, hsafe⟩, hc⟩

end SimpleCycle

end SafeAgents.Others.OnePlayerEnergy
