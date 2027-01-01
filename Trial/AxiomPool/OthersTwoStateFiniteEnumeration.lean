import Trial.AxiomPool.OthersOnePlayerMeanPayoff
import Trial.AxiomPool.OthersTwoStateMeanPayoff

/-!
# Finite enumeration of memoryless profiles on the two-state arena

Only Max's action at `false` and Min's action at `true` affect a memoryless
profile.  We enumerate the four resulting deterministic graphs, compute their
cycle means, and deduce the finite memoryless minimax theorem without using a
potential certificate.
-/

namespace SafeAgents.Others.TwoStateFiniteEnumeration

open Filter Finset
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames
open SafeAgents.Others.TwoStateMeanPayoff

/-- The reward on the edge selected by a memoryless profile at `s`. -/
def orbitReward (σ τ : Bool → Bool) (s : Bool) : ℝ :=
  arena.reward s (action σ τ s)

/-- The recursive two-state play is the orbit of its one-step map. -/
theorem play_eq_iterate (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    play σ τ n s = (next σ τ)^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [play, Function.iterate_succ_apply', ih]

/-- The two-state Cesàro average is the Cesàro average along the explicit
one-step orbit. -/
theorem cesaro_eq_iterAverage (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    cesaro σ τ s n =
      (∑ k ∈ range n, orbitReward σ τ ((next σ τ)^[k] s)) / (n : ℝ) := by
  simp only [cesaro, rewardSum, rewardAt, orbitReward, play_eq_iterate]

/-- The mean of the directed cycle selected by the two relevant actions.
The last case is start-dependent because both states are absorbing. -/
noncomputable def cycleMean (a b s : Bool) : ℝ :=
  match a, b with
  | false, false => 0
  | true, true => 1
  | true, false => 1 / 2
  | false, true => cond s 1 0

/-- The exact long-run value of a memoryless profile, computed from its
reachable cycle. -/
noncomputable def profileValue (σ τ : Bool → Bool) (s : Bool) : ℝ :=
  cycleMean (σ false) (τ true) s

/-- Expand a one-term real sum without invoking the general sum simprocs. -/
lemma sum_range_one_orbit (w : ℕ → ℝ) :
    ∑ k ∈ range 1, w k = w 0 := by
  rw [show 1 = 0 + 1 by omega, Finset.sum_range_succ]
  simp

/-- Expand a two-term real sum without invoking the general sum simprocs. -/
lemma sum_range_two_orbit (w : ℕ → ℝ) :
    ∑ k ∈ range 2, w k = w 0 + w 1 := by
  rw [show 2 = 1 + 1 by omega, Finset.sum_range_succ, sum_range_one_orbit]

@[simp] lemma iterate_zero_bool (f : Bool → Bool) (s : Bool) :
    f^[0] s = s := rfl

@[simp] lemma iterate_one_bool (f : Bool → Bool) (s : Bool) :
    f^[1] s = f s := rfl

@[simp] lemma iterate_two_bool (f : Bool → Bool) (s : Bool) :
    f^[2] s = f (f s) := rfl

/-- Every memoryless profile has an explicit repeated-state cycle whose mean
is `profileValue`.  The witnesses are uniform in the irrelevant action
coordinates and, except for the cycle length, in the initial state. -/
theorem exists_profile_repeat (σ τ : Bool → Bool) (s : Bool) :
    ∃ i j : ℕ, i < j ∧ (next σ τ)^[i] s = (next σ τ)^[j] s ∧
      profileValue σ τ s =
        cycleWeight (next σ τ) (orbitReward σ τ) s i j / ((j - i : ℕ) : ℝ) := by
  cases hσ : σ false <;> cases hτ : τ true
  · refine ⟨1, 2, by omega, ?_, ?_⟩
    · cases s <;> norm_num [next, action, arena, iterate_zero_bool,
        iterate_one_bool, iterate_two_bool, hσ, hτ]
    · cases s <;>
      simp only [cycleWeight, Nat.reduceSub, sum_range_one_orbit, Nat.add_zero] <;>
      norm_num [profileValue, cycleMean, orbitReward, next, action, arena,
        iterate_zero_bool, iterate_one_bool, iterate_two_bool, hσ, hτ]
  · refine ⟨0, 1, by omega, ?_, ?_⟩
    · cases s <;> norm_num [next, action, arena, iterate_zero_bool,
        iterate_one_bool, iterate_two_bool, hσ, hτ]
    · cases s <;>
      simp only [cycleWeight, Nat.reduceSub, sum_range_one_orbit, Nat.zero_add] <;>
      norm_num [profileValue, cycleMean, orbitReward, next, action, arena,
        iterate_zero_bool, iterate_one_bool, iterate_two_bool, hσ, hτ]
  · refine ⟨0, 2, by omega, ?_, ?_⟩
    · cases s <;> norm_num [next, action, arena, iterate_zero_bool,
        iterate_one_bool, iterate_two_bool, hσ, hτ]
    · cases s <;>
      simp only [cycleWeight, Nat.reduceSub, sum_range_two_orbit, Nat.zero_add] <;>
      norm_num [profileValue, cycleMean, orbitReward, next, action, arena,
        iterate_zero_bool, iterate_one_bool, iterate_two_bool, hσ, hτ]
  · refine ⟨1, 2, by omega, ?_, ?_⟩
    · cases s <;> norm_num [next, action, arena, iterate_zero_bool,
        iterate_one_bool, iterate_two_bool, hσ, hτ]
    · cases s <;>
      simp only [cycleWeight, Nat.reduceSub, sum_range_one_orbit, Nat.add_zero] <;>
      norm_num [profileValue, cycleMean, orbitReward, next, action, arena,
        iterate_zero_bool, iterate_one_bool, iterate_two_bool, hσ, hτ]

/-- **Exact value by finite cycle enumeration.**  Every joint memoryless
profile has a Cesàro limit, equal to the mean computed from its reachable
cycle. -/
theorem tendsto_cesaro_eq_profileValue (σ τ : Bool → Bool) (s : Bool) :
    Tendsto (fun n => cesaro σ τ s n) atTop (𝓝 (profileValue σ τ s)) := by
  obtain ⟨i, j, hij, heq, hmean⟩ := exists_profile_repeat σ τ s
  rw [hmean]
  have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
    (f := next σ τ) (w := orbitReward σ τ) (s := s) hij heq
  apply h.congr'
  filter_upwards [] with n
  exact (cesaro_eq_iterAverage σ τ s n).symm

@[simp] theorem liminf_cesaro_eq_profileValue (σ τ : Bool → Bool) (s : Bool) :
    liminf (fun n => cesaro σ τ s n) atTop = profileValue σ τ s :=
  (tendsto_cesaro_eq_profileValue σ τ s).liminf_eq

@[simp] theorem limsup_cesaro_eq_profileValue (σ τ : Bool → Bool) (s : Bool) :
    limsup (fun n => cesaro σ τ s n) atTop = profileValue σ τ s :=
  (tendsto_cesaro_eq_profileValue σ τ s).limsup_eq

/-- A memoryless action function is valid when all its selected edges are valid. -/
def IsMemoryless (σ : Bool → Bool) : Prop :=
  ∀ s, arena.valid s (σ s)

/-- The finite set of memoryless Max strategies. -/
noncomputable def maxStrategies : Finset (Bool → Bool) := by
  classical
  exact Finset.univ.filter IsMemoryless

/-- The finite set of memoryless Min strategies. -/
noncomputable def minStrategies : Finset (Bool → Bool) := by
  classical
  exact Finset.univ.filter IsMemoryless

@[simp] theorem mem_maxStrategies {σ : Bool → Bool} :
    σ ∈ maxStrategies ↔ IsMemoryless σ := by
  classical
  simp [maxStrategies]

@[simp] theorem mem_minStrategies {σ : Bool → Bool} :
    σ ∈ minStrategies ↔ IsMemoryless σ := by
  classical
  simp [minStrategies]

theorem maxStrategies_nonempty : maxStrategies.Nonempty := by
  refine ⟨fun _ => false, mem_maxStrategies.mpr ?_⟩
  intro s
  exact trivial

theorem minStrategies_nonempty : minStrategies.Nonempty := by
  refine ⟨fun _ => false, mem_minStrategies.mpr ?_⟩
  intro s
  exact trivial

theorem maxCycle_mem_maxStrategies : maxCycle ∈ maxStrategies := by
  rw [mem_maxStrategies]
  intro s
  exact trivial

theorem minCycle_mem_minStrategies : minCycle ∈ minStrategies := by
  rw [mem_minStrategies]
  intro s
  exact trivial

/-- Max's best guaranteed value over the finite memoryless strategy sets. -/
noncomputable def maxMinValue (s : Bool) : ℝ :=
  maxStrategies.sup' maxStrategies_nonempty (fun σ =>
    minStrategies.inf' minStrategies_nonempty (fun τ => profileValue σ τ s))

/-- Min's best guaranteed value over the finite memoryless strategy sets. -/
noncomputable def minMaxValue (s : Bool) : ℝ :=
  minStrategies.inf' minStrategies_nonempty (fun τ =>
    maxStrategies.sup' maxStrategies_nonempty (fun σ => profileValue σ τ s))

/-- Enumerating Min's relevant action shows that `maxCycle` guarantees at
least one half against every memoryless Min strategy. -/
theorem one_half_le_profileValue_maxCycle (τ : Bool → Bool) (s : Bool) :
    (1 : ℝ) / 2 ≤ profileValue maxCycle τ s := by
  cases hτ : τ true <;> cases s <;>
    norm_num [profileValue, cycleMean, maxCycle, hτ]

/-- Enumerating Max's relevant action shows that `minCycle` holds every
memoryless Max strategy to at most one half. -/
theorem profileValue_minCycle_le_one_half (σ : Bool → Bool) (s : Bool) :
    profileValue σ minCycle s ≤ (1 : ℝ) / 2 := by
  cases hσ : σ false <;> cases s <;>
    norm_num [profileValue, cycleMean, minCycle, hσ]

/-- The finite memoryless max–min value is exactly one half from either state. -/
theorem maxMinValue_eq_one_half (s : Bool) : maxMinValue s = (1 : ℝ) / 2 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ _hσ
    calc
      minStrategies.inf' minStrategies_nonempty (fun τ => profileValue σ τ s)
          ≤ profileValue σ minCycle s :=
        Finset.inf'_le _ minCycle_mem_minStrategies
      _ ≤ (1 : ℝ) / 2 := profileValue_minCycle_le_one_half σ s
  · have hinf : (1 : ℝ) / 2 ≤
        minStrategies.inf' minStrategies_nonempty
          (fun τ => profileValue maxCycle τ s) := by
      apply Finset.le_inf'
      intro τ _hτ
      exact one_half_le_profileValue_maxCycle τ s
    exact hinf.trans (Finset.le_sup'
      (f := fun σ => minStrategies.inf' minStrategies_nonempty
        (fun τ => profileValue σ τ s)) maxCycle_mem_maxStrategies)

/-- The finite memoryless min–max value is exactly one half from either state. -/
theorem minMaxValue_eq_one_half (s : Bool) : minMaxValue s = (1 : ℝ) / 2 := by
  apply le_antisymm
  · calc
      minMaxValue s ≤ maxStrategies.sup' maxStrategies_nonempty
          (fun σ => profileValue σ minCycle s) :=
        Finset.inf'_le _ minCycle_mem_minStrategies
      _ ≤ (1 : ℝ) / 2 := by
        apply Finset.sup'_le
        intro σ _hσ
        exact profileValue_minCycle_le_one_half σ s
  · apply Finset.le_inf'
    intro τ _hτ
    calc
      (1 : ℝ) / 2 ≤ profileValue maxCycle τ s :=
        one_half_le_profileValue_maxCycle τ s
      _ ≤ maxStrategies.sup' maxStrategies_nonempty
          (fun σ => profileValue σ τ s) :=
        Finset.le_sup' (f := fun σ => profileValue σ τ s) maxCycle_mem_maxStrategies

/-- **Attained memoryless optima.**  The saddle strategies belong to the
finite strategy sets and guarantee the exact value against every opposing
memoryless strategy. -/
theorem exists_memoryless_optimal_strategies (s : Bool) :
    (∃ σ ∈ maxStrategies, ∀ τ ∈ minStrategies,
      (1 : ℝ) / 2 ≤ profileValue σ τ s) ∧
    (∃ τ ∈ minStrategies, ∀ σ ∈ maxStrategies,
      profileValue σ τ s ≤ (1 : ℝ) / 2) := by
  constructor
  · exact ⟨maxCycle, maxCycle_mem_maxStrategies,
      fun τ _hτ => one_half_le_profileValue_maxCycle τ s⟩
  · exact ⟨minCycle, minCycle_mem_minStrategies,
      fun σ _hσ => profileValue_minCycle_le_one_half σ s⟩

/-- **Finite memoryless determinacy by enumeration.**  On the two-state arena,
max–min equals min–max, both are `1 / 2` from either initial state, and the
bounds are attained by the explicit memoryless strategies `maxCycle` and
`minCycle`. -/
theorem finite_memoryless_minimax (s : Bool) :
    maxMinValue s = minMaxValue s ∧ maxMinValue s = (1 : ℝ) / 2 := by
  simp [maxMinValue_eq_one_half, minMaxValue_eq_one_half]

end SafeAgents.Others.TwoStateFiniteEnumeration
