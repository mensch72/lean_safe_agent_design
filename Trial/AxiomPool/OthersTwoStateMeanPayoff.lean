import Trial.AxiomPool.OthersMeanPayoff

/-!
# A two-state mean-payoff game solved by vanishing discount

The max player owns `false`, the min player owns `true`, and an action `a`
moves to state `a`.  The reward is one for action `true` and zero for action
`false`.  Thus the action `true` at `false` followed by `false` at `true`
gives the two-cycle with rewards `1, 0` and mean `1/2`.

We compute the discounted Bellman value explicitly.  Multiplication by
`1 - δ` normalizes the divergent discounted values and gives the mean payoff
in the limit `δ → 1` from below.
-/

namespace SafeAgents.Others.TwoStateMeanPayoff

open Filter Finset
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff

/-- The two-state turn-based arena.  Both actions are always valid. -/
def arena : Arena Bool Bool where
  owner s := cond s .min .max
  valid _ _ := True
  step _ a := a
  reward _ a := cond a 1 0
  exists_valid _ := ⟨false, trivial⟩

@[simp] theorem owner_false : arena.owner false = .max := rfl
@[simp] theorem owner_true : arena.owner true = .min := rfl
@[simp] theorem step_any (s a : Bool) : arena.step s a = a := rfl
@[simp] theorem reward_false (s : Bool) : arena.reward s false = 0 := rfl
@[simp] theorem reward_true (s : Bool) : arena.reward s true = 1 := rfl

theorem mem_actions (s a : Bool) : a ∈ arena.actions s :=
  Arena.mem_actions.mpr trivial

@[simp] theorem table_ff (δ : ℝ) (V : Bool → ℝ) :
    arena.table δ V false false = δ * V false := by
  simp [Arena.table]

@[simp] theorem table_ft (δ : ℝ) (V : Bool → ℝ) :
    arena.table δ V false true = 1 + δ * V true := by
  simp [Arena.table]

@[simp] theorem table_tf (δ : ℝ) (V : Bool → ℝ) :
    arena.table δ V true false = δ * V false := by
  simp [Arena.table]

@[simp] theorem table_tt (δ : ℝ) (V : Bool → ℝ) :
    arena.table δ V true true = 1 + δ * V true := by
  simp [Arena.table]

/-- The explicit solution of the discounted Bellman equations. -/
noncomputable def discValue (δ : ℝ) (s : Bool) : ℝ :=
  cond s (δ / (1 - δ ^ 2)) (1 / (1 - δ ^ 2))

@[simp] theorem discValue_false (δ : ℝ) :
    discValue δ false = 1 / (1 - δ ^ 2) := rfl

@[simp] theorem discValue_true (δ : ℝ) :
    discValue δ true = δ / (1 - δ ^ 2) := rfl

theorem denom_pos {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) : 0 < 1 - δ ^ 2 := by
  have h := mul_pos (sub_pos.mpr hδ1) (show 0 < 1 + δ by linarith)
  nlinarith

theorem discValue_true_le_false {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    discValue δ true ≤ discValue δ false := by
  rw [discValue_true, discValue_false]
  exact (div_le_div_iff_of_pos_right (denom_pos hδ hδ1)).2 hδ1.le

theorem table_ff_discValue (δ : ℝ) :
    arena.table δ (discValue δ) false false = discValue δ true := by
  rw [table_ff, discValue_false, discValue_true]
  ring

theorem table_ft_discValue {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    arena.table δ (discValue δ) false true = discValue δ false := by
  rw [table_ft, discValue_true, discValue_false]
  field_simp [ne_of_gt (denom_pos hδ hδ1)] <;> ring

theorem table_tf_discValue (δ : ℝ) :
    arena.table δ (discValue δ) true false = discValue δ true := by
  rw [table_tf, discValue_false, discValue_true]
  ring

theorem table_tt_discValue {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    arena.table δ (discValue δ) true true = discValue δ false := by
  rw [table_tt, discValue_true, discValue_false]
  field_simp [ne_of_gt (denom_pos hδ hδ1)] <;> ring

/-- The explicit functions solve the actual finite-action Bellman operator. -/
theorem bellman_discValue {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    arena.bellman δ (discValue δ) = discValue δ := by
  funext s
  cases s with
  | false =>
      rw [Arena.bellman_max arena δ (discValue δ) owner_false]
      apply le_antisymm
      · apply Finset.sup'_le
        intro a _
        cases a with
        | false =>
            rw [table_ff_discValue]
            exact discValue_true_le_false hδ hδ1
        | true => exact (table_ft_discValue hδ hδ1).le
      · rw [← table_ft_discValue hδ hδ1]
        exact Finset.le_sup' _ (mem_actions false true)
  | true =>
      rw [Arena.bellman_min arena δ (discValue δ) owner_true]
      apply le_antisymm
      · rw [← table_tf_discValue δ]
        exact Finset.inf'_le _ (mem_actions true false)
      · apply Finset.le_inf'
        intro a _
        cases a with
        | false => rw [table_tf_discValue]
        | true =>
            rw [table_tt_discValue hδ hδ1]
            exact discValue_true_le_false hδ hδ1

/-- Uniqueness of the discounted fixed point identifies the explicit formula
with the value supplied by `OthersMeanPayoff`. -/
theorem discValue_eq_value {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    discValue δ = arena.value hδ hδ1 :=
  arena.value_unique hδ hδ1 (bellman_discValue hδ hδ1)

/-- The continuous extension of the normalized discounted value
`(1 - δ) * discValue δ`. -/
noncomputable def normalizedDiscValue (δ : ℝ) (s : Bool) : ℝ :=
  cond s (δ / (1 + δ)) (1 / (1 + δ))

theorem normalizedDiscValue_eq {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (s : Bool) :
    normalizedDiscValue δ s = (1 - δ) * discValue δ s := by
  have hden := ne_of_gt (denom_pos hδ hδ1)
  have hadd : 1 + δ ≠ 0 := by linarith
  cases s <;> simp only [normalizedDiscValue, discValue_false, discValue_true,
    Bool.cond_false, Bool.cond_true] <;> field_simp [hden, hadd] <;> ring

theorem normalizedDiscValue_eq_value {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (s : Bool) :
    normalizedDiscValue δ s = (1 - δ) * arena.value hδ hδ1 s := by
  rw [normalizedDiscValue_eq hδ hδ1, discValue_eq_value hδ hδ1]

private theorem tendsto_id_left_one :
    Tendsto (fun δ : ℝ => δ) (𝓝[<] 1) (𝓝 1) :=
  continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

/-- The normalized discounted value at the max state tends to `1 / 2`. -/
theorem tendsto_normalizedDiscValue_false :
    Tendsto (fun δ => normalizedDiscValue δ false) (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
  have hden : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[<] 1) (𝓝 (1 + 1)) :=
    tendsto_const_nhds.add tendsto_id_left_one
  have hnum : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] 1) (𝓝 1) :=
    tendsto_const_nhds
  have h := hnum.div hden (by norm_num : (1 + 1 : ℝ) ≠ 0)
  norm_num at h
  exact h

/-- The normalized discounted value at the min state tends to `1 / 2`. -/
theorem tendsto_normalizedDiscValue_true :
    Tendsto (fun δ => normalizedDiscValue δ true) (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
  have hden : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[<] 1) (𝓝 (1 + 1)) :=
    tendsto_const_nhds.add tendsto_id_left_one
  have h := tendsto_id_left_one.div hden (by norm_num : (1 + 1 : ℝ) ≠ 0)
  norm_num at h
  exact h

/-! ## Memoryless plays and Cesàro averages -/

/-- The action selected at a state: `σ` is used at the max state and `τ` at
the min state.  The other component of each function is irrelevant. -/
def action (σ τ : Bool → Bool) (s : Bool) : Bool :=
  cond s (τ s) (σ s)

/-- One step of a memoryless strategy profile. -/
def next (σ τ : Bool → Bool) (s : Bool) : Bool :=
  arena.step s (action σ τ s)

/-- The state after `n` steps. -/
def play (σ τ : Bool → Bool) : ℕ → Bool → Bool
  | 0, s => s
  | n + 1, s => next σ τ (play σ τ n s)

/-- The reward earned on the move from the state after `n` steps. -/
noncomputable def rewardAt (σ τ : Bool → Bool) (s : Bool) (n : ℕ) : ℝ :=
  arena.reward (play σ τ n s) (action σ τ (play σ τ n s))

/-- Total reward over the first `n` moves. -/
noncomputable def rewardSum (σ τ : Bool → Bool) (s : Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, rewardAt σ τ s i

/-- The first-`n` Cesàro average.  Its value at zero is immaterial to limits. -/
noncomputable def cesaro (σ τ : Bool → Bool) (s : Bool) (n : ℕ) : ℝ :=
  rewardSum σ τ s n / n

/-- At the max state the cycle strategy moves to `true`; elsewhere its value
is irrelevant. -/
def maxCycle (_ : Bool) : Bool := true

/-- At the min state the cycle strategy moves to `false`; elsewhere its value
is irrelevant. -/
def minCycle (_ : Bool) : Bool := false

@[simp] theorem action_cycle (s : Bool) :
    action maxCycle minCycle s = !s := by
  cases s <;> rfl

@[simp] theorem next_cycle (s : Bool) :
    next maxCycle minCycle s = !s := by
  simp [next]

theorem rewardAt_nonneg (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    0 ≤ rewardAt σ τ s n := by
  unfold rewardAt
  cases h : action σ τ (play σ τ n s) <;> simp [h]

theorem rewardAt_le_one (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    rewardAt σ τ s n ≤ 1 := by
  unfold rewardAt
  cases h : action σ τ (play σ τ n s) <;> simp [h]

theorem rewardSum_add_pair (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    rewardSum σ τ s (n + 2) = rewardSum σ τ s n +
      (rewardAt σ τ s n + rewardAt σ τ s (n + 1)) := by
  unfold rewardSum
  rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ, sum_range_succ]
  ring

/-- Under `maxCycle`, every two consecutive rewards sum to at least one. -/
theorem maxCycle_reward_pair (τ : Bool → Bool) (s : Bool) (n : ℕ) :
    1 ≤ rewardAt maxCycle τ s n + rewardAt maxCycle τ s (n + 1) := by
  generalize h : play maxCycle τ n s = t
  cases t <;> cases ht : τ true <;>
    simp [rewardAt, play, next, action, maxCycle, h, ht] at *

/-- Under `minCycle`, every two consecutive rewards sum to at most one. -/
theorem minCycle_reward_pair (σ : Bool → Bool) (s : Bool) (n : ℕ) :
    rewardAt σ minCycle s n + rewardAt σ minCycle s (n + 1) ≤ 1 := by
  generalize h : play σ minCycle n s = t
  cases t <;> cases hs : σ false <;>
    simp [rewardAt, play, next, action, minCycle, h, hs] at *

/-! ## Accumulated rewards and the Cesàro mean payoff -/

/-- The sum over the first `n + 1` moves extends the sum over `n` by one term. -/
lemma rewardSum_succ (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    rewardSum σ τ s (n + 1) = rewardSum σ τ s n + rewardAt σ τ s n := by
  unfold rewardSum
  rw [Finset.sum_range_succ]

theorem rewardSum_nonneg (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    0 ≤ rewardSum σ τ s n := by
  unfold rewardSum
  exact Finset.sum_nonneg fun i _ => rewardAt_nonneg σ τ s i

theorem rewardSum_le_n (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    rewardSum σ τ s n ≤ (n : ℝ) := by
  induction n with
  | zero => simp [rewardSum]
  | succ n ih =>
      rw [rewardSum_succ]
      have h := rewardAt_le_one σ τ s n
      push_cast
      linarith

/-- Under `maxCycle`, the sum over an even number `2 m` of moves is at least `m`. -/
theorem rewardSum_maxCycle_even (τ : Bool → Bool) (s : Bool) (m : ℕ) :
    (m : ℝ) ≤ rewardSum maxCycle τ s (2 * m) := by
  induction m with
  | zero => simp [rewardSum]
  | succ m ih =>
      have h := rewardSum_add_pair maxCycle τ s (2 * m)
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, h]
      have hp := maxCycle_reward_pair τ s (2 * m)
      push_cast at ih ⊢
      linarith

/-- `maxCycle` keeps the running sum at least `n / 2 - 1 / 2` for every `n`. -/
theorem rewardSum_maxCycle_ge (τ : Bool → Bool) (s : Bool) (n : ℕ) :
    (n : ℝ) / 2 - 1 / 2 ≤ rewardSum maxCycle τ s n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    have h := rewardSum_maxCycle_even τ s m
    have hl : ((2 * m : ℕ) : ℝ) / 2 - 1 / 2 = (m : ℝ) - 1 / 2 := by
      push_cast; ring
    rw [hl]
    linarith
  · have hn : n = 2 * m + 1 := by omega
    subst hn
    have h := rewardSum_maxCycle_even τ s m
    have hsucc : rewardSum maxCycle τ s (2 * m + 1) =
        rewardSum maxCycle τ s (2 * m) + rewardAt maxCycle τ s (2 * m) :=
      rewardSum_succ maxCycle τ s (2 * m)
    have hnn := rewardAt_nonneg maxCycle τ s (2 * m)
    have hl : ((2 * m + 1 : ℕ) : ℝ) / 2 - 1 / 2 = (m : ℝ) := by
      push_cast; ring
    rw [hsucc, hl]
    linarith

/-- Under `minCycle`, the sum over an even number `2 m` of moves is at most `m`. -/
theorem rewardSum_minCycle_even_le (σ : Bool → Bool) (s : Bool) (m : ℕ) :
    rewardSum σ minCycle s (2 * m) ≤ (m : ℝ) := by
  induction m with
  | zero => simp [rewardSum]
  | succ m ih =>
      have h := rewardSum_add_pair σ minCycle s (2 * m)
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, h]
      have hp := minCycle_reward_pair σ s (2 * m)
      push_cast at ih ⊢
      linarith

/-- `minCycle` keeps the running sum at most `n / 2 + 1 / 2` for every `n`. -/
theorem rewardSum_minCycle_le (σ : Bool → Bool) (s : Bool) (n : ℕ) :
    rewardSum σ minCycle s n ≤ (n : ℝ) / 2 + 1 / 2 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    have h := rewardSum_minCycle_even_le σ s m
    have hl : ((2 * m : ℕ) : ℝ) / 2 + 1 / 2 = (m : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [hl]
    linarith
  · have hn : n = 2 * m + 1 := by omega
    subst hn
    have h := rewardSum_minCycle_even_le σ s m
    have hsucc : rewardSum σ minCycle s (2 * m + 1) =
        rewardSum σ minCycle s (2 * m) + rewardAt σ minCycle s (2 * m) :=
      rewardSum_succ σ minCycle s (2 * m)
    have hle := rewardAt_le_one σ minCycle s (2 * m)
    have hl : ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 / 2 = (m : ℝ) + 1 := by
      push_cast; ring
    rw [hsucc, hl]
    linarith

theorem cesaro_nonneg (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    0 ≤ cesaro σ τ s n := by
  cases n with
  | zero => simp [cesaro]
  | succ n =>
      unfold cesaro
      exact div_nonneg (rewardSum_nonneg σ τ s (n + 1)) (by positivity)

theorem cesaro_le_one (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    cesaro σ τ s n ≤ 1 := by
  cases n with
  | zero => simp [cesaro]
  | succ n =>
      unfold cesaro
      have h := rewardSum_le_n σ τ s (n + 1)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_one hpos]
      simpa using h

/-- `maxCycle` keeps every first-`n` average above `1 / 2 - 1 / (2 n)`. -/
theorem cesaro_maxCycle_lower (τ : Bool → Bool) (s : Bool) {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 2 - 1 / (2 * (n : ℝ)) ≤ cesaro maxCycle τ s n := by
  unfold cesaro
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hnpos]
  have h := rewardSum_maxCycle_ge τ s n
  have heq : ((1 : ℝ) / 2 - 1 / (2 * (n : ℝ))) * (n : ℝ) =
      (n : ℝ) / 2 - 1 / 2 := by
    field_simp [ne_of_gt hnpos]
  rw [heq]
  exact h

/-- `minCycle` keeps every first-`n` average below `1 / 2 + 1 / (2 n)`. -/
theorem cesaro_minCycle_upper (σ : Bool → Bool) (s : Bool) {n : ℕ} (hn : 0 < n) :
    cesaro σ minCycle s n ≤ (1 : ℝ) / 2 + 1 / (2 * (n : ℝ)) := by
  unfold cesaro
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hnpos]
  have h := rewardSum_minCycle_le σ s n
  have heq : ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) * (n : ℝ) =
      (n : ℝ) / 2 + 1 / 2 := by
    field_simp [ne_of_gt hnpos]
  rw [heq]
  exact h

private lemma eventually_pos_and_one_div_two_mul_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < n ∧ (1 : ℝ) / (2 * (n : ℝ)) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * δ))
  have h1 : 0 < (1 : ℝ) / (2 * δ) := by positivity
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := lt_trans h1 hN
    exact_mod_cast h2
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn0 : 0 < n := lt_of_lt_of_le hNpos hn
  refine ⟨hn0, ?_⟩
  have h2δ : 0 < 2 * δ := by positivity
  have hN' : 1 / (2 * δ) < (n : ℝ) := by
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprod : 1 < (n : ℝ) * (2 * δ) := (div_lt_iff₀ h2δ).mp hN'
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  nlinarith

/-- **`maxCycle` guarantees mean payoff at least one half**: its Cesàro averages have
liminf at least `1 / 2` against every opposing strategy. -/
theorem maxCycle_liminf_ge (τ : Bool → Bool) (s : Bool) :
    (1 : ℝ) / 2 ≤ Filter.liminf (fun n => cesaro maxCycle τ s n) Filter.atTop := by
  rw [Filter.le_liminf_iff
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop
      (fun n => cesaro_le_one maxCycle τ s n))
    (Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x2 ≤ x1)
      ⟨0, fun n => cesaro_nonneg maxCycle τ s n⟩)]
  intro y hy
  have hδ : 0 < (1 : ℝ) / 2 - y := by linarith
  filter_upwards [eventually_pos_and_one_div_two_mul_lt hδ] with n hn
  have hlow := cesaro_maxCycle_lower τ s hn.1
  linarith

/-- **`minCycle` holds the mean payoff at most one half**: its Cesàro averages have
limsup at most `1 / 2` against every opposing strategy. -/
theorem minCycle_limsup_le (σ : Bool → Bool) (s : Bool) :
    Filter.limsup (fun n => cesaro σ minCycle s n) Filter.atTop ≤ (1 : ℝ) / 2 := by
  rw [Filter.limsup_le_iff
    (Filter.isCoboundedUnder_le_of_le Filter.atTop
      (fun n => cesaro_nonneg σ minCycle s n))
    (Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x1 ≤ x2)
      ⟨1, fun n => cesaro_le_one σ minCycle s n⟩)]
  intro y hy
  have hδ : 0 < y - (1 : ℝ) / 2 := by linarith
  filter_upwards [eventually_pos_and_one_div_two_mul_lt hδ] with n hn
  have hup := cesaro_minCycle_upper σ s hn.1
  linarith

/-- **Two-state mean-payoff determinacy.**  `maxCycle` forces liminf at least `1 / 2` and
`minCycle` forces limsup at most `1 / 2` from either initial state. -/
theorem meanPayoff_main (s : Bool) :
    (∀ τ : Bool → Bool,
        (1 : ℝ) / 2 ≤ Filter.liminf (fun n => cesaro maxCycle τ s n) Filter.atTop) ∧
      (∀ σ : Bool → Bool,
        Filter.limsup (fun n => cesaro σ minCycle s n) Filter.atTop ≤ (1 : ℝ) / 2) :=
  ⟨fun τ => maxCycle_liminf_ge τ s, fun σ => minCycle_limsup_le σ s⟩

end SafeAgents.Others.TwoStateMeanPayoff
