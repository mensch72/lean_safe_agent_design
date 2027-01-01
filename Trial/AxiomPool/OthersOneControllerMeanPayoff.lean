import Trial.AxiomPool.OthersMemorylessMeanPayoff

/-!
# Memoryless determinacy on one-controller finite arenas

If every state belongs to Max, Min's memoryless strategy does not affect a
profile.  The inner infimum in `maxMinValue` and the outer infimum in
`minMaxValue` therefore collapse, giving determinacy without any new cycle
argument.  The all-Min case is dual.
-/

namespace SafeAgents.Others.OneControllerMeanPayoff

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid action step weight rewardSum)
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.OnePlayerMeanPayoff

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Every state is controlled by Max. -/
def AllMax (G : Arena S A) : Prop := ∀ s, G.owner s = .max

/-- Every state is controlled by Min. -/
def AllMin (G : Arena S A) : Prop := ∀ s, G.owner s = .min

lemma inf'_eq_of_forall_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {a : ℝ} (h : ∀ i ∈ s, f i = a) : s.inf' hs f = a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hs
    rw [← h i hi]
    exact Finset.inf'_le f hi
  · apply Finset.le_inf'
    intro i hi
    rw [h i hi]

lemma sup'_eq_of_forall_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {a : ℝ} (h : ∀ i ∈ s, f i = a) : s.sup' hs f = a := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    rw [h i hi]
  · obtain ⟨i, hi⟩ := hs
    rw [← h i hi]
    exact Finset.le_sup' (f := f) hi

lemma sup'_congr {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) :
    s.sup' hs f = s.sup' hs g := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    rw [h i hi]
    exact Finset.le_sup' (f := g) hi
  · apply Finset.sup'_le
    intro i hi
    rw [← h i hi]
    exact Finset.le_sup' (f := f) hi

lemma inf'_congr {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) :
    s.inf' hs f = s.inf' hs g := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i hi
    calc
      s.inf' hs f ≤ f i := Finset.inf'_le f hi
      _ = g i := h i hi
  · apply Finset.le_inf'
    intro i hi
    calc
      s.inf' hs g ≤ g i := Finset.inf'_le g hi
      _ = f i := (h i hi).symm

/-- On an all-Max arena, the induced transition map does not depend on Min's
strategy. -/
theorem step_eq_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ τ' : S → A) : step G σ τ = step G σ τ' := by
  funext s
  unfold step
  rw [show action G σ τ s = σ s by simp [action, hG s],
    show action G σ τ' s = σ s by simp [action, hG s]]

/-- On an all-Max arena, the induced reward map does not depend on Min's
strategy. -/
theorem weight_eq_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ τ' : S → A) : weight G σ τ = weight G σ τ' := by
  funext s
  unfold weight
  rw [show action G σ τ s = σ s by simp [action, hG s],
    show action G σ τ' s = σ s by simp [action, hG s]]

/-- On an all-Max arena, a profile's Cesàro averages do not depend on Min's
strategy. -/
theorem profileCesaro_eq_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ τ' : S → A) (s : S) (n : ℕ) :
    profileCesaro G σ τ s n = profileCesaro G σ τ' s n := by
  simp only [profileCesaro, rewardSum]
  rw [step_eq_of_allMax G hG σ τ τ', weight_eq_of_allMax G hG σ τ τ']

/-- On an all-Max arena, a profile's value does not depend on Min's strategy. -/
theorem profileValue_eq_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ τ' : S → A) (s : S) :
    profileValue G σ τ s = profileValue G σ τ' s := by
  unfold profileValue
  congr 1
  funext n
  exact profileCesaro_eq_of_allMax G hG σ τ τ' s n

/-- On an all-Min arena, the induced transition map does not depend on Max's
strategy. -/
theorem step_eq_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ σ' τ : S → A) : step G σ τ = step G σ' τ := by
  funext s
  unfold step
  rw [show action G σ τ s = τ s by simp [action, hG s],
    show action G σ' τ s = τ s by simp [action, hG s]]

/-- On an all-Min arena, the induced reward map does not depend on Max's
strategy. -/
theorem weight_eq_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ σ' τ : S → A) : weight G σ τ = weight G σ' τ := by
  funext s
  unfold weight
  rw [show action G σ τ s = τ s by simp [action, hG s],
    show action G σ' τ s = τ s by simp [action, hG s]]

/-- On an all-Min arena, a profile's Cesàro averages do not depend on Max's
strategy. -/
theorem profileCesaro_eq_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ σ' τ : S → A) (s : S) (n : ℕ) :
    profileCesaro G σ τ s n = profileCesaro G σ' τ s n := by
  simp only [profileCesaro, rewardSum]
  rw [step_eq_of_allMin G hG σ σ' τ, weight_eq_of_allMin G hG σ σ' τ]

/-- On an all-Min arena, a profile's value does not depend on Max's strategy. -/
theorem profileValue_eq_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ σ' τ : S → A) (s : S) :
    profileValue G σ τ s = profileValue G σ' τ s := by
  unfold profileValue
  congr 1
  funext n
  exact profileCesaro_eq_of_allMin G hG σ σ' τ s n

/-- On an all-Max arena, `maxMinValue` is just the finite supremum over Max
strategies; the displayed Min strategy is irrelevant. -/
theorem maxMinValue_eq_sup_of_allMax (G : Arena S A) (hG : AllMax G)
    (s : S) (τ : S → A) :
    maxMinValue G s = (maxStrategies G).sup' (maxStrategies_nonempty G s)
      (fun σ => profileValue G σ τ s) := by
  unfold maxMinValue
  apply sup'_congr
  intro σ _hσ
  apply inf'_eq_of_forall_eq
  intro τ' _hτ'
  exact profileValue_eq_of_allMax G hG σ τ' τ s

/-- On an all-Max arena, `minMaxValue` has the same finite-supremum formula. -/
theorem minMaxValue_eq_sup_of_allMax (G : Arena S A) (hG : AllMax G)
    (s : S) (τ : S → A) :
    minMaxValue G s = (maxStrategies G).sup' (maxStrategies_nonempty G s)
      (fun σ => profileValue G σ τ s) := by
  unfold minMaxValue
  apply inf'_eq_of_forall_eq
  intro τ' _hτ'
  apply sup'_congr
  intro σ _hσ
  exact profileValue_eq_of_allMax G hG σ τ' τ s

/-- **Finite memoryless determinacy on an all-Max finite arena.** -/
theorem maxMinValue_eq_minMaxValue_of_allMax (G : Arena S A) (hG : AllMax G)
    (s : S) : maxMinValue G s = minMaxValue G s := by
  let τ : S → A := fun _ => Classical.choose (G.exists_valid s)
  rw [maxMinValue_eq_sup_of_allMax G hG s τ,
    minMaxValue_eq_sup_of_allMax G hG s τ]

/-- Optimal memoryless strategies on both sides exist on an all-Max arena. -/
theorem memorylessDetermined_of_allMax (G : Arena S A) (hG : AllMax G) (s : S) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s
    (maxMinValue_eq_minMaxValue_of_allMax G hG s)

/-- On an all-Min arena, `maxMinValue` is just the finite infimum over Min
strategies; the displayed Max strategy is irrelevant. -/
theorem maxMinValue_eq_inf_of_allMin (G : Arena S A) (hG : AllMin G)
    (s : S) (σ : S → A) :
    maxMinValue G s = (minStrategies G).inf' (minStrategies_nonempty G s)
      (fun τ => profileValue G σ τ s) := by
  unfold maxMinValue
  apply sup'_eq_of_forall_eq
  intro σ' _hσ'
  apply inf'_congr
  intro τ _hτ
  exact profileValue_eq_of_allMin G hG σ' σ τ s

/-- On an all-Min arena, `minMaxValue` has the same finite-infimum formula. -/
theorem minMaxValue_eq_inf_of_allMin (G : Arena S A) (hG : AllMin G)
    (s : S) (σ : S → A) :
    minMaxValue G s = (minStrategies G).inf' (minStrategies_nonempty G s)
      (fun τ => profileValue G σ τ s) := by
  unfold minMaxValue
  apply inf'_congr
  intro τ _hτ
  apply sup'_eq_of_forall_eq
  intro σ' _hσ'
  exact profileValue_eq_of_allMin G hG σ' σ τ s

/-- **Finite memoryless determinacy on an all-Min finite arena.** -/
theorem maxMinValue_eq_minMaxValue_of_allMin (G : Arena S A) (hG : AllMin G)
    (s : S) : maxMinValue G s = minMaxValue G s := by
  let σ : S → A := fun _ => Classical.choose (G.exists_valid s)
  rw [maxMinValue_eq_inf_of_allMin G hG s σ,
    minMaxValue_eq_inf_of_allMin G hG s σ]

/-- Optimal memoryless strategies on both sides exist on an all-Min arena. -/
theorem memorylessDetermined_of_allMin (G : Arena S A) (hG : AllMin G) (s : S) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s
    (maxMinValue_eq_minMaxValue_of_allMin G hG s)

/-! ## Exact one-player cycle-mean formulas -/

/-- The profile transition map is the one-player policy map on an all-Max arena. -/
theorem step_eq_policyNext_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ : S → A) : step G σ τ = policyNext G σ := by
  funext s
  unfold step policyNext
  rw [show action G σ τ s = σ s by simp [action, hG s]]

/-- The profile reward map is the one-player policy reward on an all-Max arena. -/
theorem weight_eq_policyReward_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ : S → A) : weight G σ τ = policyReward G σ := by
  funext s
  unfold weight policyReward
  rw [show action G σ τ s = σ s by simp [action, hG s]]

/-- The two Cesàro averages agree on an all-Max arena. -/
theorem profileCesaro_eq_cesaro_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ : S → A) (s : S) (n : ℕ) :
    profileCesaro G σ τ s n = cesaro G σ s n := by
  unfold profileCesaro cesaro
  rw [rewardSum, cumulative_eq_iterCum]
  rw [step_eq_policyNext_of_allMax G hG σ τ,
    weight_eq_policyReward_of_allMax G hG σ τ]

/-- A profile value on an all-Max arena is the one-player policy's limsup. -/
theorem profileValue_eq_limsupCesaro_of_allMax (G : Arena S A) (hG : AllMax G)
    (σ τ : S → A) (s : S) :
    profileValue G σ τ s = limsupCesaro G σ s := by
  calc
    profileValue G σ τ s = profileLimsup G σ τ s :=
      profileValue_eq_profileLimsup G σ τ s
    _ = limsupCesaro G σ s := by
      unfold profileLimsup limsupCesaro
      congr 1
      funext n
      exact profileCesaro_eq_cesaro_of_allMax G hG σ τ s n

/-- On an all-Max arena, Max-valid memoryless strategies are exactly policies. -/
theorem maxStrategies_eq_policies_of_allMax (G : Arena S A) (hG : AllMax G) :
    maxStrategies G = policies G := by
  classical
  ext σ
  rw [mem_maxStrategies, mem_policies]
  constructor
  · intro hσ s
    exact hσ s (hG s)
  · intro hσ s _hs
    exact hσ s

/-- **Explicit all-Max value formula:** the finite memoryless value is exactly
the maximum reachable policy-cycle mean from the initial state. -/
theorem maxMinValue_eq_maxReachableCycleMean_of_allMax (G : Arena S A)
    (hG : AllMax G) (s : S) (τ : S → A) :
    maxMinValue G s = maxReachableCycleMean G s := by
  rw [maxMinValue_eq_sup_of_allMax G hG s τ]
  unfold maxReachableCycleMean
  simp only [maxStrategies_eq_policies_of_allMax G hG]
  apply sup'_congr
  intro σ _hσ
  exact profileValue_eq_limsupCesaro_of_allMax G hG σ τ s

/-- The min-max value has the same maximum-cycle-mean formula on an all-Max arena. -/
theorem minMaxValue_eq_maxReachableCycleMean_of_allMax (G : Arena S A)
    (hG : AllMax G) (s : S) (τ : S → A) :
    minMaxValue G s = maxReachableCycleMean G s := by
  rw [← maxMinValue_eq_minMaxValue_of_allMax G hG s]
  exact maxMinValue_eq_maxReachableCycleMean_of_allMax G hG s τ

/-- The all-Min value formula uses the dual finite minimum of policy limsups. -/
noncomputable def minReachableCycleMean (G : Arena S A) (s : S) : ℝ :=
  (policies G).inf' (policies_nonempty G) (fun σ => limsupCesaro G σ s)

/-- The profile transition map is the one-player policy map on an all-Min arena. -/
theorem step_eq_policyNext_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ τ : S → A) : step G σ τ = policyNext G τ := by
  funext s
  unfold step policyNext
  rw [show action G σ τ s = τ s by simp [action, hG s]]

/-- The profile reward map is the one-player policy reward on an all-Min arena. -/
theorem weight_eq_policyReward_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ τ : S → A) : weight G σ τ = policyReward G τ := by
  funext s
  unfold weight policyReward
  rw [show action G σ τ s = τ s by simp [action, hG s]]

/-- The two Cesàro averages agree on an all-Min arena. -/
theorem profileCesaro_eq_cesaro_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ τ : S → A) (s : S) (n : ℕ) :
    profileCesaro G σ τ s n = cesaro G τ s n := by
  unfold profileCesaro cesaro
  rw [rewardSum, cumulative_eq_iterCum]
  rw [step_eq_policyNext_of_allMin G hG σ τ,
    weight_eq_policyReward_of_allMin G hG σ τ]

/-- A profile value on an all-Min arena is the one-player policy's limsup. -/
theorem profileValue_eq_limsupCesaro_of_allMin (G : Arena S A) (hG : AllMin G)
    (σ τ : S → A) (s : S) :
    profileValue G σ τ s = limsupCesaro G τ s := by
  calc
    profileValue G σ τ s = profileLimsup G σ τ s :=
      profileValue_eq_profileLimsup G σ τ s
    _ = limsupCesaro G τ s := by
      unfold profileLimsup limsupCesaro
      congr 1
      funext n
      exact profileCesaro_eq_cesaro_of_allMin G hG σ τ s n

/-- On an all-Min arena, Min-valid memoryless strategies are exactly policies. -/
theorem minStrategies_eq_policies_of_allMin (G : Arena S A) (hG : AllMin G) :
    minStrategies G = policies G := by
  classical
  ext τ
  rw [mem_minStrategies, mem_policies]
  constructor
  · intro hτ s
    exact hτ s (hG s)
  · intro hτ s _hs
    exact hτ s

/-- **Explicit all-Min value formula:** the finite memoryless value is exactly
the minimum reachable policy-cycle mean from the initial state. -/
theorem minMaxValue_eq_minReachableCycleMean_of_allMin (G : Arena S A)
    (hG : AllMin G) (s : S) (σ : S → A) :
    minMaxValue G s = minReachableCycleMean G s := by
  rw [minMaxValue_eq_inf_of_allMin G hG s σ]
  unfold minReachableCycleMean
  simp only [minStrategies_eq_policies_of_allMin G hG]
  apply inf'_congr
  intro τ _hτ
  exact profileValue_eq_limsupCesaro_of_allMin G hG σ τ s

/-- The max-min value has the same minimum-cycle-mean formula on an all-Min arena. -/
theorem maxMinValue_eq_minReachableCycleMean_of_allMin (G : Arena S A)
    (hG : AllMin G) (s : S) (σ : S → A) :
    maxMinValue G s = minReachableCycleMean G s := by
  rw [maxMinValue_eq_minMaxValue_of_allMin G hG s]
  exact minMaxValue_eq_minReachableCycleMean_of_allMin G hG s σ

/-- Every policy limsup is bounded below by the minimum reachable cycle mean. -/
theorem minReachableCycleMean_le_limsupCesaro (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s : S) :
    minReachableCycleMean G s ≤ limsupCesaro G σ s := by
  classical
  unfold minReachableCycleMean
  exact Finset.inf'_le (fun τ => limsupCesaro G τ s) (mem_policies.mpr hσ)

/-- The minimum reachable cycle mean is attained by a memoryless policy. -/
theorem exists_policy_limsup_eq_minReachableCycleMean (G : Arena S A) (s : S) :
    ∃ σ : S → A, IsPolicy G σ ∧
      limsupCesaro G σ s = minReachableCycleMean G s := by
  classical
  obtain ⟨σ, hσmem, hσeq⟩ :=
    Finset.exists_mem_eq_inf' (s := policies G) (H := policies_nonempty G)
      (f := fun τ => limsupCesaro G τ s)
  exact ⟨σ, mem_policies.mp hσmem, hσeq.symm⟩

/-- Every repeated policy-cycle mean is bounded below by the minimum. -/
theorem minReachableCycleMean_le_cycleMean (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s : S) {i j : ℕ} (hij : i < j)
    (heq : (policyNext G σ)^[i] s = (policyNext G σ)^[j] s) :
    minReachableCycleMean G s ≤
      cycleWeight (policyNext G σ) (policyReward G σ) s i j /
        ((j - i : ℕ) : ℝ) := by
  have ht := tendsto_cesaro_policy_of_repeat G σ s hij heq
  have hlimsup : limsupCesaro G σ s =
      cycleWeight (policyNext G σ) (policyReward G σ) s i j /
        ((j - i : ℕ) : ℝ) := by
    simpa [limsupCesaro] using ht.limsup_eq
  rw [← hlimsup]
  exact minReachableCycleMean_le_limsupCesaro G σ hσ s

/-- **Attainment of the minimum reachable cycle mean** by an actual Cesàro limit. -/
theorem exists_policy_tendsto_cesaro_eq_minReachableCycleMean
    (G : Arena S A) (s : S) :
    ∃ σ : S → A, IsPolicy G σ ∧
      Tendsto (fun n => cesaro G σ s n) Filter.atTop
        (𝓝 (minReachableCycleMean G s)) := by
  obtain ⟨σ, hσ, hsup⟩ := exists_policy_limsup_eq_minReachableCycleMean G s
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s
  have ht := tendsto_cesaro_policy_of_repeat G σ s hij heq
  have hlimsup : limsupCesaro G σ s =
      cycleWeight (policyNext G σ) (policyReward G σ) s i j /
        ((j - i : ℕ) : ℝ) := by
    simpa [limsupCesaro] using ht.limsup_eq
  have hcm : cycleWeight (policyNext G σ) (policyReward G σ) s i j /
      ((j - i : ℕ) : ℝ) = minReachableCycleMean G s := by
    rw [← hlimsup, hsup]
  exact ⟨σ, hσ, by simpa [hcm] using ht⟩

/-- **Cycle certificate for the all-Min value:** some valid policy and repeated
state pair realize the minimum reachable cycle mean exactly. -/
theorem minReachableCycleMean_eq_cycleWeight_over (G : Arena S A) (s : S) :
    ∃ σ : S → A, IsPolicy G σ ∧ ∃ i j : ℕ, i < j ∧
      (policyNext G σ)^[i] s = (policyNext G σ)^[j] s ∧
      minReachableCycleMean G s =
        cycleWeight (policyNext G σ) (policyReward G σ) s i j /
          ((j - i : ℕ) : ℝ) := by
  obtain ⟨σ, hσ, hsup⟩ := exists_policy_limsup_eq_minReachableCycleMean G s
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s
  have hlimsup : limsupCesaro G σ s =
      cycleWeight (policyNext G σ) (policyReward G σ) s i j /
        ((j - i : ℕ) : ℝ) := by
    have ht := tendsto_cesaro_policy_of_repeat G σ s hij heq
    simpa [limsupCesaro] using ht.limsup_eq
  refine ⟨σ, hσ, i, j, hij, heq, ?_⟩
  rw [← hlimsup, hsup]

/-- Optimal memoryless strategies exist with the explicit all-Max cycle value. -/
theorem memorylessDetermined_maxReachable_of_allMax (G : Arena S A)
    (hG : AllMax G) (s : S) :
    MemorylessDeterminedAt G s (maxReachableCycleMean G s) := by
  let τ : S → A := fun _ => Classical.choose (G.exists_valid s)
  rw [← maxMinValue_eq_maxReachableCycleMean_of_allMax G hG s τ]
  exact memorylessDetermined_of_allMax G hG s

/-- Optimal memoryless strategies exist with the explicit all-Min cycle value. -/
theorem memorylessDetermined_minReachable_of_allMin (G : Arena S A)
    (hG : AllMin G) (s : S) :
    MemorylessDeterminedAt G s (minReachableCycleMean G s) := by
  let σ : S → A := fun _ => Classical.choose (G.exists_valid s)
  rw [← maxMinValue_eq_minReachableCycleMean_of_allMin G hG s σ]
  exact memorylessDetermined_of_allMin G hG s

/-! ## A two-state all-Max example with value `7 / 2` -/

/-- Transitions for the concrete two-state examples. -/
def exampleStep : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => false
  | true, true => true

/-- Rewards for the concrete all-Max example. -/
def exampleReward : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 2
  | true, false => 5
  | true, true => -2

/-- Both actions are available at `false`; only the returning action is
available at `true`. -/
def exampleValid (s a : Bool) : Prop :=
  match s with
  | false => True
  | true => a = false

/-- An all-Max two-state arena.  The alternating cycle has rewards `2, 5`;
the other reachable cycle is the reward-`1` self-loop at `false`. -/
def maxExample : Arena Bool Bool where
  owner _ := .max
  valid := exampleValid
  step := exampleStep
  reward := exampleReward
  exists_valid s := by
    cases s <;> exact ⟨false, by simp [exampleValid]⟩

theorem allMax_maxExample : AllMax maxExample := fun _ => rfl

/-- The alternating memoryless policy. -/
def cyclePolicy : Bool → Bool := fun s => !s

theorem cyclePolicy_valid : IsPolicy maxExample cyclePolicy := by
  intro s
  cases s <;> simp [maxExample, exampleValid, cyclePolicy]

theorem cyclePolicy_mem_policies : cyclePolicy ∈ policies maxExample :=
  mem_policies.mpr cyclePolicy_valid

theorem cyclePolicy_repeat (s : Bool) :
    (policyNext maxExample cyclePolicy)^[0] s =
      (policyNext maxExample cyclePolicy)^[2] s := by
  cases s <;> norm_num [policyNext, maxExample, exampleStep, cyclePolicy,
    Function.iterate_succ_apply]

theorem cyclePolicy_cycleWeight (s : Bool) :
    cycleWeight (policyNext maxExample cyclePolicy)
      (policyReward maxExample cyclePolicy) s 0 2 = 7 := by
  cases s <;> norm_num [cycleWeight, policyNext, policyReward, maxExample,
    exampleStep, exampleReward, cyclePolicy, Finset.sum_range_succ,
    Function.iterate_succ_apply]

theorem limsupCesaro_cyclePolicy (s : Bool) :
    limsupCesaro maxExample cyclePolicy s = (7 : ℝ) / 2 := by
  have h := limsup_cesaro_policy_of_repeat maxExample cyclePolicy s
    (i := 0) (j := 2) (by omega) (cyclePolicy_repeat s)
  rw [cyclePolicy_cycleWeight] at h
  norm_num at h
  exact h

/-- Every valid policy has limsup at most `7 / 2`, by checking the two
possible actions at `false` and the two initial states. -/
theorem limsupCesaro_le_sevenHalves (σ : Bool → Bool)
    (hσ : IsPolicy maxExample σ) (s : Bool) :
    limsupCesaro maxExample σ s ≤ (7 : ℝ) / 2 := by
  have h1 : σ true = false := hσ true
  cases h0 : σ false <;> cases s
  · have h := limsup_cesaro_policy_of_repeat maxExample σ false
      (i := 0) (j := 1) (by omega) (by
        norm_num [policyNext, maxExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, maxExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact h.le.trans (by norm_num)
  · have h := limsup_cesaro_policy_of_repeat maxExample σ true
      (i := 1) (j := 2) (by omega) (by
        norm_num [policyNext, maxExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, maxExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact h.le.trans (by norm_num)
  · have h := limsup_cesaro_policy_of_repeat maxExample σ false
      (i := 0) (j := 2) (by omega) (by
        norm_num [policyNext, maxExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, maxExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact h.le
  · have h := limsup_cesaro_policy_of_repeat maxExample σ true
      (i := 0) (j := 2) (by omega) (by
        norm_num [policyNext, maxExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, maxExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact h.le

/-- The maximum reachable cycle mean is exactly `7 / 2` from either state. -/
theorem maxReachableCycleMean_maxExample (s : Bool) :
    maxReachableCycleMean maxExample s = (7 : ℝ) / 2 := by
  apply le_antisymm
  · unfold maxReachableCycleMean
    apply Finset.sup'_le
    intro σ hσ
    exact limsupCesaro_le_sevenHalves σ (mem_policies.mp hσ) s
  · rw [← limsupCesaro_cyclePolicy s]
    exact limsup_cesaro_le_maxReachableCycleMean maxExample cyclePolicy
      cyclePolicy_valid s

/-- The general all-Max formula computes this example's max-min value. -/
theorem maxMinValue_maxExample (s : Bool) :
    maxMinValue maxExample s = (7 : ℝ) / 2 := by
  rw [maxMinValue_eq_maxReachableCycleMean_of_allMax maxExample allMax_maxExample s
    (fun _ => false), maxReachableCycleMean_maxExample]

/-- The general all-Max theorem gives min-max equality on this example. -/
theorem maxMinValue_eq_minMaxValue_maxExample (s : Bool) :
    maxMinValue maxExample s = minMaxValue maxExample s :=
  maxMinValue_eq_minMaxValue_of_allMax maxExample allMax_maxExample s

/-- Explicit optimal memoryless strategies: Max alternates, and any valid Min
strategy (for example the default one) attains the dual bound. -/
theorem memorylessDetermined_maxExample (s : Bool) :
    MemorylessDeterminedAt maxExample s ((7 : ℝ) / 2) := by
  let τ0 : Bool → Bool := defaultMinStrategy maxExample s
  have hτ0 : τ0 ∈ minStrategies maxExample :=
    mem_minStrategies.mpr (defaultMinStrategy_valid maxExample s)
  have hcycle : cyclePolicy ∈ maxStrategies maxExample := by
    rw [maxStrategies_eq_policies_of_allMax maxExample allMax_maxExample]
    exact cyclePolicy_mem_policies
  constructor
  · refine ⟨cyclePolicy, hcycle, ?_⟩
    intro τ _hτ
    rw [profileValue_eq_limsupCesaro_of_allMax maxExample allMax_maxExample
      cyclePolicy τ s, limsupCesaro_cyclePolicy]
  · refine ⟨τ0, hτ0, ?_⟩
    intro σ hσ
    rw [profileValue_eq_limsupCesaro_of_allMax maxExample allMax_maxExample σ τ0 s]
    apply limsupCesaro_le_sevenHalves σ _ s
    intro x
    exact (mem_maxStrategies.mp hσ) x (allMax_maxExample x)

/-! ## The dual all-Min example with value `-7 / 2` -/

/-- The same graph with negated rewards, but with every state owned by Min. -/
def minExample : Arena Bool Bool where
  owner _ := .min
  valid := exampleValid
  step := exampleStep
  reward s a := -exampleReward s a
  exists_valid s := by
    cases s <;> exact ⟨false, by simp [exampleValid]⟩

theorem allMin_minExample : AllMin minExample := fun _ => rfl

theorem cyclePolicy_valid_minExample : IsPolicy minExample cyclePolicy := by
  intro s
  cases s <;> simp [minExample, exampleValid, cyclePolicy]

theorem cyclePolicy_repeat_minExample (s : Bool) :
    (policyNext minExample cyclePolicy)^[0] s =
      (policyNext minExample cyclePolicy)^[2] s := by
  cases s <;> norm_num [policyNext, minExample, exampleStep, cyclePolicy,
    Function.iterate_succ_apply]

theorem cyclePolicy_cycleWeight_minExample (s : Bool) :
    cycleWeight (policyNext minExample cyclePolicy)
      (policyReward minExample cyclePolicy) s 0 2 = -7 := by
  cases s <;> norm_num [cycleWeight, policyNext, policyReward, minExample,
    exampleStep, exampleReward, cyclePolicy, Finset.sum_range_succ,
    Function.iterate_succ_apply]

theorem limsupCesaro_cyclePolicy_minExample (s : Bool) :
    limsupCesaro minExample cyclePolicy s = -((7 : ℝ) / 2) := by
  have h := limsup_cesaro_policy_of_repeat minExample cyclePolicy s
    (i := 0) (j := 2) (by omega) (cyclePolicy_repeat_minExample s)
  rw [cyclePolicy_cycleWeight_minExample] at h
  norm_num at h
  exact h

/-- Every valid policy has limsup at least `-7 / 2`, again by the four
action/initial-state cases. -/
theorem negSevenHalves_le_limsupCesaro_minExample (σ : Bool → Bool)
    (hσ : IsPolicy minExample σ) (s : Bool) :
    -((7 : ℝ) / 2) ≤ limsupCesaro minExample σ s := by
  have h1 : σ true = false := hσ true
  cases h0 : σ false <;> cases s
  · have h := limsup_cesaro_policy_of_repeat minExample σ false
      (i := 0) (j := 1) (by omega) (by
        norm_num [policyNext, minExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, minExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact (show -((7 : ℝ) / 2) ≤ -1 by norm_num).trans h.ge
  · have h := limsup_cesaro_policy_of_repeat minExample σ true
      (i := 1) (j := 2) (by omega) (by
        norm_num [policyNext, minExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, minExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact (show -((7 : ℝ) / 2) ≤ -1 by norm_num).trans h.ge
  · have h := limsup_cesaro_policy_of_repeat minExample σ false
      (i := 0) (j := 2) (by omega) (by
        norm_num [policyNext, minExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, minExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact h.ge
  · have h := limsup_cesaro_policy_of_repeat minExample σ true
      (i := 0) (j := 2) (by omega) (by
        norm_num [policyNext, minExample, exampleStep, h0, h1,
          Function.iterate_succ_apply])
    norm_num [cycleWeight, policyNext, policyReward, minExample, exampleStep,
      exampleReward, h0, h1, Finset.sum_range_succ,
      Function.iterate_succ_apply] at h
    exact h.ge

/-- The minimum reachable cycle mean is exactly `-7 / 2` from either state. -/
theorem minReachableCycleMean_minExample (s : Bool) :
    minReachableCycleMean minExample s = -((7 : ℝ) / 2) := by
  apply le_antisymm
  · rw [← limsupCesaro_cyclePolicy_minExample s]
    exact minReachableCycleMean_le_limsupCesaro minExample cyclePolicy
      cyclePolicy_valid_minExample s
  · unfold minReachableCycleMean
    apply Finset.le_inf'
    intro σ hσ
    exact negSevenHalves_le_limsupCesaro_minExample σ (mem_policies.mp hσ) s

/-- The general all-Min formula computes this example's max-min value. -/
theorem maxMinValue_minExample (s : Bool) :
    maxMinValue minExample s = -((7 : ℝ) / 2) := by
  rw [maxMinValue_eq_minReachableCycleMean_of_allMin minExample allMin_minExample s
    (fun _ => false), minReachableCycleMean_minExample]

/-- Finite memoryless minimax and both exact values on the all-Min example. -/
theorem finite_memoryless_minimax_minExample (s : Bool) :
    maxMinValue minExample s = minMaxValue minExample s ∧
      maxMinValue minExample s = -((7 : ℝ) / 2) ∧
      minMaxValue minExample s = -((7 : ℝ) / 2) := by
  refine ⟨maxMinValue_eq_minMaxValue_of_allMin minExample allMin_minExample s,
    maxMinValue_minExample s, ?_⟩
  rw [← maxMinValue_eq_minMaxValue_of_allMin minExample allMin_minExample s,
    maxMinValue_minExample]

/-- Optimal memoryless strategies exist at the explicit all-Min example value. -/
theorem memorylessDetermined_minExample (s : Bool) :
    MemorylessDeterminedAt minExample s (-((7 : ℝ) / 2)) := by
  rw [← minReachableCycleMean_minExample s]
  exact memorylessDetermined_minReachable_of_allMin minExample allMin_minExample s

end SafeAgents.Others.OneControllerMeanPayoff
