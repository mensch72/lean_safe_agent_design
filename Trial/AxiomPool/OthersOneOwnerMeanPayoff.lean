import Trial.AxiomPool.OthersMemorylessMeanPayoff

/-!
# One-owner finite mean-payoff arenas

This file proves finite memoryless determinacy for arbitrary finite arenas in
which a single player owns every state (either all states are Max-owned or all
states are Min-owned), with arbitrary finite state and action types.

The proof reduces to the one-player cycle-mean theory of
`OthersOnePlayerMeanPayoff`: there the maximum reachable cycle mean is already
developed, and here we add its minimum counterpart and bridge both to the
general memoryless max-min/min-max values of `OthersMemorylessMeanPayoff`.
-/

namespace SafeAgents.Others.OneOwnerMeanPayoff

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames
open SafeAgents.Others.MemorylessProfileEnergy
  (MaxValid MinValid action step weight rewardSum)
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.OnePlayerMeanPayoff

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ## Finite supremum/infimum of a constant function -/

private lemma sup'_eq_of_forall {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x = c) : s.sup' hs f = c := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rw [h x hx]
  · obtain ⟨x, hx⟩ := hs
    rw [← h x hx]
    exact Finset.le_sup' f hx

private lemma inf'_eq_of_forall {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x = c) : s.inf' hs f = c := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := hs
    rw [← h x hx]
    exact Finset.inf'_le f hx
  · apply Finset.le_inf'
    intro x hx
    rw [h x hx]

/-! ## Minimum reachable cycle mean in a one-player arena -/

/-- The minimum long-run Cesàro average reachable from `s0` by a memoryless
policy.  This is the order-dual counterpart of `maxReachableCycleMean`. -/
noncomputable def minReachableCycleMean (G : Arena S A) (s0 : S) : ℝ :=
  (policies G).inf' (policies_nonempty G) (fun σ => liminfCesaro G σ s0)

theorem minReachableCycleMean_le_liminfCesaro (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s0 : S) :
    minReachableCycleMean G s0 ≤ liminfCesaro G σ s0 := by
  exact Finset.inf'_le (s := policies G)
    (f := fun σ => liminfCesaro G σ s0) (mem_policies.mpr hσ)

theorem exists_policy_liminf_eq_minReachableCycleMean (G : Arena S A) (s0 : S) :
    ∃ σ : S → A, IsPolicy G σ ∧
      liminfCesaro G σ s0 = minReachableCycleMean G s0 := by
  obtain ⟨σ, hσmem, hσeq⟩ :=
    Finset.exists_mem_eq_inf' (s := policies G) (H := policies_nonempty G)
      (f := fun σ => liminfCesaro G σ s0)
  exact ⟨σ, mem_policies.mp hσmem, hσeq.symm⟩

theorem minReachableCycleMean_le_limsupCesaro (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s0 : S) :
    minReachableCycleMean G s0 ≤ limsupCesaro G σ s0 := by
  rw [← liminf_eq_limsup_cesaro G σ hσ s0]
  exact minReachableCycleMean_le_liminfCesaro G σ hσ s0

theorem minReachableCycleMean_le_cycleMean (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s0 : S) {i j : ℕ} (hij : i < j)
    (heq : (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0) :
    minReachableCycleMean G s0 ≤
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
  rw [← liminf_cesaro_policy_of_repeat G σ s0 hij heq]
  exact minReachableCycleMean_le_liminfCesaro G σ hσ s0

/-- The minimum reachable cycle mean is attained as an actual limit by a
memoryless policy. -/
theorem exists_policy_tendsto_cesaro_eq_minReachableCycleMean
    (G : Arena S A) (s0 : S) :
    ∃ σ : S → A, IsPolicy G σ ∧
      Tendsto (fun n => cesaro G σ s0 n) Filter.atTop
        (𝓝 (minReachableCycleMean G s0)) := by
  obtain ⟨σ, hσ, hinf⟩ := exists_policy_liminf_eq_minReachableCycleMean G s0
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s0
  have ht := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
  have hliminf : liminfCesaro G σ s0 =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
    simpa [liminfCesaro] using ht.liminf_eq
  have hcm : cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
      ((j - i : ℕ) : ℝ) = minReachableCycleMean G s0 := by
    rw [← hliminf, hinf]
  exact ⟨σ, hσ, by simpa [hcm] using ht⟩

/-- The minimum reachable cycle mean is exactly the mean of a repeated-state
cycle of some memoryless policy from `s0`. -/
theorem minReachableCycleMean_eq_cycleWeight_over (G : Arena S A) (s0 : S) :
    ∃ σ : S → A, IsPolicy G σ ∧ ∃ i j : ℕ, i < j ∧
      (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0 ∧
      minReachableCycleMean G s0 =
        cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
          ((j - i : ℕ) : ℝ) := by
  obtain ⟨σ, hσ, hinf⟩ := exists_policy_liminf_eq_minReachableCycleMean G s0
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s0
  have hliminf : liminfCesaro G σ s0 =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
    have ht := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
    simpa [liminfCesaro] using ht.liminf_eq
  exact ⟨σ, hσ, i, j, hij, heq, by rw [← hinf, hliminf]⟩

/-! ## Bridging profile values to one-player values -/

/-- When all states are Max-owned, a joint memoryless profile has the same
Cesàro averages as the one-player policy chosen by Max. -/
theorem profileCesaro_eq_cesaro_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (σ τ : S → A) (s0 : S) (n : ℕ) :
    profileCesaro G σ τ s0 n = cesaro G σ s0 n := by
  have hact : ∀ t, action G σ τ t = σ t := by
    intro t
    simp [action, howner t]
  have hstep : step G σ τ = policyNext G σ := by
    funext t
    simp [step, hact, policyNext]
  have hweight : weight G σ τ = policyReward G σ := by
    funext t
    simp [weight, hact, policyReward]
  simp only [profileCesaro_eq_sum, cesaro, cumulative, rewardAt, play,
    policyNext, policyReward, hstep, hweight]

/-- When all states are Min-owned, a joint memoryless profile has the same
Cesàro averages as the one-player policy chosen by Min. -/
theorem profileCesaro_eq_cesaro_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (σ τ : S → A) (s0 : S) (n : ℕ) :
    profileCesaro G σ τ s0 n = cesaro G τ s0 n := by
  have hact : ∀ t, action G σ τ t = τ t := by
    intro t
    simp [action, howner t]
  have hstep : step G σ τ = policyNext G τ := by
    funext t
    simp [step, hact, policyNext]
  have hweight : weight G σ τ = policyReward G τ := by
    funext t
    simp [weight, hact, policyReward]
  simp only [profileCesaro_eq_sum, cesaro, cumulative, rewardAt, play,
    policyNext, policyReward, hstep, hweight]

/-- Under Max ownership the profile value is the one-player liminf Cesàro
average of Max's policy. -/
theorem profileValue_eq_liminfCesaro_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (σ τ : S → A) (s0 : S) :
    profileValue G σ τ s0 = liminfCesaro G σ s0 := by
  have hfun : profileCesaro G σ τ s0 = cesaro G σ s0 := by
    funext n
    exact profileCesaro_eq_cesaro_of_owner_max G howner σ τ s0 n
  unfold profileValue liminfCesaro
  rw [hfun]

/-- Under Min ownership the profile value is the one-player liminf Cesàro
average of Min's policy. -/
theorem profileValue_eq_liminfCesaro_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (σ τ : S → A) (s0 : S) :
    profileValue G σ τ s0 = liminfCesaro G τ s0 := by
  have hfun : profileCesaro G σ τ s0 = cesaro G τ s0 := by
    funext n
    exact profileCesaro_eq_cesaro_of_owner_min G howner σ τ s0 n
  unfold profileValue liminfCesaro
  rw [hfun]

/-! ## Validity and strategy-set translations -/

theorem maxValid_iff_isPolicy_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (σ : S → A) :
    MaxValid G σ ↔ IsPolicy G σ := by
  constructor
  · intro h t
    exact h t (howner t)
  · intro h t _ht
    exact h t

theorem minValid_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (τ : S → A) :
    MinValid G τ := by
  intro t ht
  rw [howner t] at ht
  cases ht

theorem mem_maxStrategies_iff_mem_policies_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (σ : S → A) :
    σ ∈ maxStrategies G ↔ σ ∈ policies G := by
  rw [mem_maxStrategies, mem_policies]
  exact maxValid_iff_isPolicy_of_owner_max G howner σ

theorem mem_minStrategies_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (τ : S → A) :
    τ ∈ minStrategies G :=
  mem_minStrategies.mpr (minValid_of_owner_max G howner τ)

theorem minValid_iff_isPolicy_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (τ : S → A) :
    MinValid G τ ↔ IsPolicy G τ := by
  constructor
  · intro h t
    exact h t (howner t)
  · intro h t _ht
    exact h t

theorem maxValid_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (σ : S → A) :
    MaxValid G σ := by
  intro t ht
  rw [howner t] at ht
  cases ht

theorem mem_minStrategies_iff_mem_policies_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (τ : S → A) :
    τ ∈ minStrategies G ↔ τ ∈ policies G := by
  rw [mem_minStrategies, mem_policies]
  exact minValid_iff_isPolicy_of_owner_min G howner τ

theorem mem_maxStrategies_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (σ : S → A) :
    σ ∈ maxStrategies G :=
  mem_maxStrategies.mpr (maxValid_of_owner_min G howner σ)

/-! ## Auxiliary finite-supremum equalities -/

/-- The inner Max supremum against a fixed Min strategy is the maximum
reachable cycle mean when Max owns every state. -/
theorem sup_maxStrategies_profileValue_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (τ : S → A) (s0 : S) :
    (maxStrategies G).sup' (maxStrategies_nonempty G s0)
        (fun σ => profileValue G σ τ s0) = maxReachableCycleMean G s0 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ hσ
    have hσp : IsPolicy G σ :=
      mem_policies.mp ((mem_maxStrategies_iff_mem_policies_of_owner_max G howner σ).mp hσ)
    rw [profileValue_eq_liminfCesaro_of_owner_max G howner σ τ s0]
    have h := liminf_cesaro_le_maxReachableCycleMean G σ hσp s0
    exact h
  · unfold maxReachableCycleMean
    apply Finset.sup'_le
    intro σ hσ
    have hσm : σ ∈ maxStrategies G :=
      (mem_maxStrategies_iff_mem_policies_of_owner_max G howner σ).mpr hσ
    have hle : profileValue G σ τ s0 ≤
        (maxStrategies G).sup' (maxStrategies_nonempty G s0)
          (fun σ' => profileValue G σ' τ s0) :=
      Finset.le_sup' (s := maxStrategies G)
        (f := fun σ' => profileValue G σ' τ s0) hσm
    have hlim : limsupCesaro G σ s0 = liminfCesaro G σ s0 :=
      (liminf_eq_limsup_cesaro G σ (mem_policies.mp hσ) s0).symm
    rw [hlim, ← profileValue_eq_liminfCesaro_of_owner_max G howner σ τ s0]
    exact hle

/-! ## Values in one-owner arenas -/

/-- With Max owning every state, the inner Min infimum of a profile value is
just Max's one-player liminf Cesàro average (Min's actions are irrelevant). -/
theorem inf_minStrategies_profileValue_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (σ : S → A) (s0 : S) :
    (minStrategies G).inf' (minStrategies_nonempty G s0)
        (fun τ => profileValue G σ τ s0) = liminfCesaro G σ s0 := by
  apply inf'_eq_of_forall (minStrategies_nonempty G s0)
  intro τ _hτ
  exact profileValue_eq_liminfCesaro_of_owner_max G howner σ τ s0

/-- In an all-Max arena the finite memoryless max-min value equals the maximum
reachable cycle mean. -/
theorem maxMinValue_eq_maxReachableCycleMean_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (s0 : S) :
    maxMinValue G s0 = maxReachableCycleMean G s0 := by
  unfold maxMinValue
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ hσ
    rw [inf_minStrategies_profileValue_of_owner_max G howner σ s0]
    have hσp : IsPolicy G σ :=
      mem_policies.mp
        ((mem_maxStrategies_iff_mem_policies_of_owner_max G howner σ).mp hσ)
    exact liminf_cesaro_le_maxReachableCycleMean G σ hσp s0
  · unfold maxReachableCycleMean
    apply Finset.sup'_le
    intro σ hσp
    have hσm : σ ∈ maxStrategies G :=
      (mem_maxStrategies_iff_mem_policies_of_owner_max G howner σ).mpr hσp
    have hle : (minStrategies G).inf' (minStrategies_nonempty G s0)
          (fun τ => profileValue G σ τ s0) ≤ maxMinValue G s0 :=
      Finset.le_sup' (s := maxStrategies G)
        (f := fun σ' => (minStrategies G).inf' (minStrategies_nonempty G s0)
          (fun τ => profileValue G σ' τ s0)) hσm
    rw [inf_minStrategies_profileValue_of_owner_max G howner σ s0] at hle
    have hlim : limsupCesaro G σ s0 = liminfCesaro G σ s0 :=
      (liminf_eq_limsup_cesaro G σ (mem_policies.mp hσp) s0).symm
    rwa [hlim]

/-- In an all-Max arena the finite memoryless min-max value also equals the
maximum reachable cycle mean. -/
theorem minMaxValue_eq_maxReachableCycleMean_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (s0 : S) :
    minMaxValue G s0 = maxReachableCycleMean G s0 := by
  unfold minMaxValue
  apply inf'_eq_of_forall (minStrategies_nonempty G s0)
  intro τ _hτ
  exact sup_maxStrategies_profileValue_of_owner_max G howner τ s0

/-- **Finite memoryless determinacy for all-Max arenas.** -/
theorem finite_memoryless_minimax_of_owner_max (G : Arena S A)
    (howner : ∀ s, G.owner s = .max) (s0 : S) :
    maxMinValue G s0 = minMaxValue G s0 ∧
    maxMinValue G s0 = maxReachableCycleMean G s0 ∧
    MemorylessDeterminedAt G s0 (maxReachableCycleMean G s0) := by
  have hmax : maxMinValue G s0 = maxReachableCycleMean G s0 :=
    maxMinValue_eq_maxReachableCycleMean_of_owner_max G howner s0
  have hmin : minMaxValue G s0 = maxReachableCycleMean G s0 :=
    minMaxValue_eq_maxReachableCycleMean_of_owner_max G howner s0
  have heq : maxMinValue G s0 = minMaxValue G s0 := hmax.trans hmin.symm
  have hdet : MemorylessDeterminedAt G s0 (maxMinValue G s0) :=
    determined_of_maxMinValue_eq_minMaxValue G s0 heq
  refine ⟨heq, hmax, ?_⟩
  rwa [hmax] at hdet

/-- With Min owning every state, the inner Min infimum against a fixed Max
strategy is the minimum reachable cycle mean. -/
theorem inf_minStrategies_profileValue_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (σ : S → A) (s0 : S) :
    (minStrategies G).inf' (minStrategies_nonempty G s0)
        (fun τ => profileValue G σ τ s0) = minReachableCycleMean G s0 := by
  apply le_antisymm
  · obtain ⟨τ0, hτ0p, hτ0lim⟩ :=
      exists_policy_liminf_eq_minReachableCycleMean G s0
    have hτ0m : τ0 ∈ minStrategies G :=
      (mem_minStrategies_iff_mem_policies_of_owner_min G howner τ0).mpr
        (mem_policies.mpr hτ0p)
    calc
      (minStrategies G).inf' (minStrategies_nonempty G s0)
          (fun τ => profileValue G σ τ s0)
          ≤ profileValue G σ τ0 s0 :=
        Finset.inf'_le (s := minStrategies G)
          (f := fun τ => profileValue G σ τ s0) hτ0m
      _ = liminfCesaro G τ0 s0 :=
        profileValue_eq_liminfCesaro_of_owner_min G howner σ τ0 s0
      _ = minReachableCycleMean G s0 := hτ0lim
  · apply Finset.le_inf'
    intro τ hτ
    rw [profileValue_eq_liminfCesaro_of_owner_min G howner σ τ s0]
    have hτp : IsPolicy G τ :=
      (minValid_iff_isPolicy_of_owner_min G howner τ).mp
        (mem_minStrategies.mp hτ)
    exact minReachableCycleMean_le_liminfCesaro G τ hτp s0

/-- Under Min ownership, the inner Max supremum against a fixed Min strategy
is that Min policy's one-player liminf Cesàro average. -/
theorem sup_maxStrategies_profileValue_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (τ : S → A) (s0 : S) :
    (maxStrategies G).sup' (maxStrategies_nonempty G s0)
        (fun σ => profileValue G σ τ s0) = liminfCesaro G τ s0 := by
  apply sup'_eq_of_forall (maxStrategies_nonempty G s0)
  intro σ _hσ
  exact profileValue_eq_liminfCesaro_of_owner_min G howner σ τ s0

/-- In an all-Min arena the finite memoryless max-min value equals the minimum
reachable cycle mean. -/
theorem maxMinValue_eq_minReachableCycleMean_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (s0 : S) :
    maxMinValue G s0 = minReachableCycleMean G s0 := by
  unfold maxMinValue
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ _hσ
    exact le_of_eq (inf_minStrategies_profileValue_of_owner_min G howner σ s0)
  · obtain ⟨σ0, hσ0⟩ := maxStrategies_nonempty G s0
    have hle : (minStrategies G).inf' (minStrategies_nonempty G s0)
          (fun τ => profileValue G σ0 τ s0) ≤ maxMinValue G s0 :=
      Finset.le_sup' (s := maxStrategies G)
        (f := fun σ => (minStrategies G).inf' (minStrategies_nonempty G s0)
          (fun τ => profileValue G σ τ s0)) hσ0
    rwa [inf_minStrategies_profileValue_of_owner_min G howner σ0 s0] at hle

/-- In an all-Min arena the finite memoryless min-max value also equals the
minimum reachable cycle mean. -/
theorem minMaxValue_eq_minReachableCycleMean_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (s0 : S) :
    minMaxValue G s0 = minReachableCycleMean G s0 := by
  unfold minMaxValue
  apply le_antisymm
  · obtain ⟨τ0, hτ0p, hτ0lim⟩ :=
      exists_policy_liminf_eq_minReachableCycleMean G s0
    have hτ0m : τ0 ∈ minStrategies G :=
      (mem_minStrategies_iff_mem_policies_of_owner_min G howner τ0).mpr
        (mem_policies.mpr hτ0p)
    calc
      (minStrategies G).inf' (minStrategies_nonempty G s0)
          (fun τ => (maxStrategies G).sup' (maxStrategies_nonempty G s0)
            (fun σ => profileValue G σ τ s0))
          ≤ (maxStrategies G).sup' (maxStrategies_nonempty G s0)
              (fun σ => profileValue G σ τ0 s0) :=
        Finset.inf'_le (s := minStrategies G)
          (f := fun τ => (maxStrategies G).sup' (maxStrategies_nonempty G s0)
            (fun σ => profileValue G σ τ s0)) hτ0m
      _ = liminfCesaro G τ0 s0 :=
        sup_maxStrategies_profileValue_of_owner_min G howner τ0 s0
      _ = minReachableCycleMean G s0 := hτ0lim
  · apply Finset.le_inf'
    intro τ hτ
    rw [sup_maxStrategies_profileValue_of_owner_min G howner τ s0]
    have hτp : IsPolicy G τ :=
      (minValid_iff_isPolicy_of_owner_min G howner τ).mp
        (mem_minStrategies.mp hτ)
    exact minReachableCycleMean_le_liminfCesaro G τ hτp s0

/-- **Finite memoryless determinacy for all-Min arenas.** -/
theorem finite_memoryless_minimax_of_owner_min (G : Arena S A)
    (howner : ∀ s, G.owner s = .min) (s0 : S) :
    maxMinValue G s0 = minMaxValue G s0 ∧
    maxMinValue G s0 = minReachableCycleMean G s0 ∧
    MemorylessDeterminedAt G s0 (minReachableCycleMean G s0) := by
  have hmax : maxMinValue G s0 = minReachableCycleMean G s0 :=
    maxMinValue_eq_minReachableCycleMean_of_owner_min G howner s0
  have hmin : minMaxValue G s0 = minReachableCycleMean G s0 :=
    minMaxValue_eq_minReachableCycleMean_of_owner_min G howner s0
  have heq : maxMinValue G s0 = minMaxValue G s0 := hmax.trans hmin.symm
  have hdet : MemorylessDeterminedAt G s0 (maxMinValue G s0) :=
    determined_of_maxMinValue_eq_minMaxValue G s0 heq
  refine ⟨heq, hmax, ?_⟩
  rwa [hmax] at hdet

/-! ## Combined one-owner theorem -/

/-- **Finite memoryless determinacy for arbitrary finite single-owner arenas.**
If every state is owned by Max or every state is owned by Min, then the finite
max-min and min-max values coincide from every initial state, and both players
have optimal memoryless strategies (in the sense of `MemorylessDeterminedAt`).
The state space is arbitrary finite, not restricted to two states. -/
theorem finite_memoryless_minimax_of_single_owner (G : Arena S A) (s0 : S)
    (howner : (∀ s, G.owner s = .max) ∨ (∀ s, G.owner s = .min)) :
    maxMinValue G s0 = minMaxValue G s0 ∧
    MemorylessDeterminedAt G s0 (maxMinValue G s0) := by
  rcases howner with hmax | hmin
  · have h := finite_memoryless_minimax_of_owner_max G hmax s0
    exact ⟨h.1, determined_of_maxMinValue_eq_minMaxValue G s0 h.1⟩
  · have h := finite_memoryless_minimax_of_owner_min G hmin s0
    exact ⟨h.1, determined_of_maxMinValue_eq_minMaxValue G s0 h.1⟩

/-- Explicit value formula for single-owner arenas: maximum reachable cycle
mean for Max, minimum reachable cycle mean for Min. -/
theorem maxMinValue_eq_of_single_owner (G : Arena S A) (s0 : S) :
    ((∀ s, G.owner s = .max) → maxMinValue G s0 = maxReachableCycleMean G s0) ∧
    ((∀ s, G.owner s = .min) → maxMinValue G s0 = minReachableCycleMean G s0) :=
  ⟨fun h => maxMinValue_eq_maxReachableCycleMean_of_owner_max G h s0,
    fun h => maxMinValue_eq_minReachableCycleMean_of_owner_min G h s0⟩

end SafeAgents.Others.OneOwnerMeanPayoff

