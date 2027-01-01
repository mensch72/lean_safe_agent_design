import Trial.AxiomPool.OthersDiscountedSaddle
import Trial.AxiomPool.OthersMemorylessMeanPayoff

/-!
# Finite memoryless determinacy for general mean-payoff arenas

Every finite turn-based mean-payoff arena is memorylessly determined, with no
potentials assumed.  The proof freezes a sequence of discounted greedy
strategies along discounts tending to one (`OthersDiscountedSaddle`); the
normalized discounted guarantees pass to the cycle-mean profile values in the
limit.
-/

namespace SafeAgents.Others.MeanPayoffDeterminacy

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)
open SafeAgents.Others.DiscountedSaddle
open SafeAgents.Others.DiscountedLimit
  (discountSeq discountSeq_nonneg discountSeq_lt_one tendsto_discountSeq)

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Along a frozen subsequence, the frozen value is at most every profile value
against a valid memoryless Min strategy. -/
private lemma frozen_value_le_profileValue (G : Arena S A) (s : S) {C : ℝ}
    (hC : ∀ s a, |G.reward s a| ≤ C) {v : ℝ} {σ : S → A} {χ : ℕ → ℕ}
    (hχ : StrictMono χ)
    (hv : Tendsto (fun n => normalizedSeqValue G s (χ n)) atTop (𝓝 v))
    (hσ : ∀ n, seqMax G (χ n) = σ)
    (hδ : Tendsto (fun n => discountSeq (χ n)) atTop (𝓝 1))
    (τ' : S → A) (hτ' : MinValid G τ') :
    v ≤ profileValue G σ τ' s := by
  have hpos : ∀ᶠ n in atTop, 0 < discountSeq (χ n) :=
    hδ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt : ∀ᶠ n in atTop, discountSeq (χ n) < 1 :=
    Eventually.of_forall fun n => discountSeq_lt_one (χ n)
  have hR : Tendsto (fun n => (1 - discountSeq (χ n)) *
      profileDiscounted G σ τ' s (discountSeq (χ n))) atTop
        (𝓝 (profileValue G σ τ' s)) :=
    tendsto_normalized_profileDiscounted G σ τ' s
      (C := C) (fun n => profileReward_abs_le_of_arena_bound G σ τ' s hC n)
      hδ hpos hlt
  apply le_of_tendsto_of_tendsto hv hR
  filter_upwards with n
  have hδn0 : 0 ≤ discountSeq (χ n) := discountSeq_nonneg _
  have hδn1 : discountSeq (χ n) < 1 := discountSeq_lt_one _
  have hle := value_le_profileDiscounted_greedyMax G hδn0 hδn1 τ' hτ' s
  have hσn : greedyMaxAction G (discountSeq (χ n))
      (G.value (discountSeq_nonneg (χ n)) (discountSeq_lt_one (χ n))) = σ := by
    simpa [seqMax, seqValue] using hσ n
  rw [hσn] at hle
  have hm := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hδn1.le)
  simpa [normalizedSeqValue, seqValue] using hm

/-- Along a frozen subsequence, every profile value against a valid memoryless
Max strategy is at most the frozen value. -/
private lemma profileValue_le_frozen_value (G : Arena S A) (s : S) {C : ℝ}
    (hC : ∀ s a, |G.reward s a| ≤ C) {v : ℝ} {τ : S → A} {χ : ℕ → ℕ}
    (hχ : StrictMono χ)
    (hv : Tendsto (fun n => normalizedSeqValue G s (χ n)) atTop (𝓝 v))
    (hτ : ∀ n, seqMin G (χ n) = τ)
    (hδ : Tendsto (fun n => discountSeq (χ n)) atTop (𝓝 1))
    (σ' : S → A) (hσ' : MaxValid G σ') :
    profileValue G σ' τ s ≤ v := by
  have hpos : ∀ᶠ n in atTop, 0 < discountSeq (χ n) :=
    hδ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt : ∀ᶠ n in atTop, discountSeq (χ n) < 1 :=
    Eventually.of_forall fun n => discountSeq_lt_one (χ n)
  have hL : Tendsto (fun n => (1 - discountSeq (χ n)) *
      profileDiscounted G σ' τ s (discountSeq (χ n))) atTop
        (𝓝 (profileValue G σ' τ s)) :=
    tendsto_normalized_profileDiscounted G σ' τ s
      (C := C) (fun n => profileReward_abs_le_of_arena_bound G σ' τ s hC n)
      hδ hpos hlt
  apply le_of_tendsto_of_tendsto hL hv
  filter_upwards with n
  have hδn0 : 0 ≤ discountSeq (χ n) := discountSeq_nonneg _
  have hδn1 : discountSeq (χ n) < 1 := discountSeq_lt_one _
  have hle := profileDiscounted_greedyMin_le_value G hδn0 hδn1 σ' hσ' s
  have hτn : greedyMinAction G (discountSeq (χ n))
      (G.value (discountSeq_nonneg (χ n)) (discountSeq_lt_one (χ n))) = τ := by
    simpa [seqMin, seqValue] using hτ n
  rw [hτn] at hle
  have hm := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hδn1.le)
  simpa [normalizedSeqValue, seqValue] using hm

/-- **Finite memoryless determinacy for an arbitrary finite arena.** -/
theorem maxMinValue_eq_minMaxValue (G : Arena S A) (s : S) :
    maxMinValue G s = minMaxValue G s := by
  obtain ⟨C, hC⟩ := exists_arena_reward_bound G
  obtain ⟨v, σ, τ, χ, hχ, hv, hσ, hτ, hδ⟩ := exists_frozen_subsequence G s hC
  have hmemσ : σ ∈ maxStrategies G := by
    rw [mem_maxStrategies]
    rw [← hσ 0]
    exact maxValid_seqMax G (χ 0)
  have hmemτ : τ ∈ minStrategies G := by
    rw [mem_minStrategies]
    rw [← hτ 0]
    exact minValid_seqMin G (χ 0)
  have hA : v ≤ maxMinValue G s := by
    unfold maxMinValue
    have hinf : v ≤ (minStrategies G).inf' (minStrategies_nonempty G s)
        (fun τ' => profileValue G σ τ' s) := by
      apply Finset.le_inf'
      intro τ' hτ'
      exact frozen_value_le_profileValue G s hC hχ hv hσ hδ τ'
        (mem_minStrategies.mp hτ')
    exact hinf.trans (Finset.le_sup' (s := maxStrategies G)
      (f := fun σ' => (minStrategies G).inf' (minStrategies_nonempty G s)
        (fun τ' => profileValue G σ' τ' s)) hmemσ)
  have hB : minMaxValue G s ≤ v := by
    unfold minMaxValue
    calc
      (minStrategies G).inf' (minStrategies_nonempty G s)
          (fun τ' => (maxStrategies G).sup' (maxStrategies_nonempty G s)
            (fun σ' => profileValue G σ' τ' s))
          ≤ (maxStrategies G).sup' (maxStrategies_nonempty G s)
              (fun σ' => profileValue G σ' τ s) :=
            Finset.inf'_le (s := minStrategies G)
              (f := fun τ' => (maxStrategies G).sup' (maxStrategies_nonempty G s)
                (fun σ' => profileValue G σ' τ' s)) hmemτ
      _ ≤ v := by
            apply Finset.sup'_le
            intro σ' hσ'
            exact profileValue_le_frozen_value G s hC hχ hv hτ hδ σ'
              (mem_maxStrategies.mp hσ')
  exact le_antisymm (maxMinValue_le_minMaxValue G s) (le_trans hB hA)

/-- Both players have memoryless optimal strategies at the common value. -/
theorem memorylessDetermined (G : Arena S A) (s : S) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s (maxMinValue_eq_minMaxValue G s)

/-- The finite minimax theorem and its optimal-strategy package. -/
theorem finite_memoryless_minimax (G : Arena S A) (s : S) :
    maxMinValue G s = minMaxValue G s ∧
      MemorylessDeterminedAt G s (maxMinValue G s) :=
  ⟨maxMinValue_eq_minMaxValue G s, memorylessDetermined G s⟩

end SafeAgents.Others.MeanPayoffDeterminacy
