import Trial.Power.Axioms.PlanCumulativeUse

/-!
# Stock statics of cumulative canonical-plan use

Prefix use inherits the stock scaling of dated use.  Moreover, increasing the
stock strictly increases a finite prefix exactly when that prefix contains an
active date; before the canonical ban every prefix use, and every finite-minus-
infinite prefix truncation error, vanishes.
-/

namespace SafeAgents.TwoRates

open Finset

/-- Finite-horizon canonical prefix use is linear in the stock bound. -/
theorem roundPrefixUse_roundOptimalPlan_scale
    (K n : ℕ) (a g θ R c : ℝ) :
    roundPrefixUse a (roundOptimalPlan K a g θ (c * R)) n =
      c * roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
  simp only [roundPrefixUse, roundUse_roundOptimalPlan_scale, Finset.mul_sum]

/-- Infinite-horizon canonical prefix use is linear in the stock bound. -/
theorem roundPrefixUse_roundOptimalPlanInf_scale
    (n : ℕ) (a g θ R c : ℝ) :
    roundPrefixUse a (roundOptimalPlanInf a g θ (c * R)) n =
      c * roundPrefixUse a (roundOptimalPlanInf a g θ R) n := by
  simp only [roundPrefixUse, roundUse_roundOptimalPlanInf_scale, Finset.mul_sum]

/-- Prefix-use truncation error is linear in the stock bound. -/
theorem roundPrefixUseTruncationError_scale
    (K n : ℕ) (a g θ R c : ℝ) :
    roundPrefixUseTruncationError K n a g θ (c * R) =
      c * roundPrefixUseTruncationError K n a g θ R := by
  unfold roundPrefixUseTruncationError
  rw [roundPrefixUse_roundOptimalPlan_scale,
    roundPrefixUse_roundOptimalPlanInf_scale]
  ring

/-- A prefix contained in the canonical ban has zero finite-horizon use. -/
theorem roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K)
    (hban : n ≤ roundOptimalBan K a g θ) :
    roundPrefixUse a (roundOptimalPlan K a g θ R) n = 0 := by
  unfold roundPrefixUse
  apply Finset.sum_eq_zero
  intro t ht
  have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
  apply roundUse_roundOptimalPlan_eq_zero_of_lt
    ha0 ha1 hg0 hg1 hθ hR hK htK
  have ht' := Finset.mem_range.mp ht
  omega

/-- A prefix containing the canonical ban date has positive finite-horizon use. -/
theorem roundPrefixUse_roundOptimalPlan_pos_of_optimalBan_lt
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K)
    (hban : roundOptimalBan K a g θ < n) :
    0 < roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
  unfold roundPrefixUse
  apply Finset.sum_pos'
  · intro t ht
    have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
    exact roundUse_roundOptimalPlan_nonneg
      ha0 ha1 hg0 hg1 hθ hR hK htK
  · refine ⟨roundOptimalBan K a g θ, Finset.mem_range.mpr hban, ?_⟩
    have htK : roundOptimalBan K a g θ < K := hban.trans_le hn
    exact roundUse_roundOptimalPlan_pos_of_le
      ha0 ha1 hg0 hg1 hθ hR hK htK le_rfl

/-- **Exact strict stock statics of prefix use.**  A larger stock strictly
increases a common finite prefix exactly when the prefix contains an active date. -/
theorem roundPrefixUse_lt_of_stock_lt_iff
    {K n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hRS : R < S) (hK : 1 ≤ K) (hn : n ≤ K) :
    roundPrefixUse a (roundOptimalPlan K a g θ R) n <
        roundPrefixUse a (roundOptimalPlan K a g θ S) n ↔
      roundOptimalBan K a g θ < n := by
  let c := S / R
  have hc : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ hR]
    linarith
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  have hscale : roundPrefixUse a (roundOptimalPlan K a g θ S) n =
      c * roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
    rw [← hSR]
    exact roundPrefixUse_roundOptimalPlan_scale K n a g θ R c
  rw [hscale]
  constructor
  · intro hlt
    by_contra hban
    have hnban : n ≤ roundOptimalBan K a g θ := by omega
    have hzero := roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
      ha0 ha1 hg0 hg1 hθ hR hK hn hnban
    simp [hzero] at hlt
  · intro hban
    have hpos := roundPrefixUse_roundOptimalPlan_pos_of_optimalBan_lt
      ha0 ha1 hg0 hg1 hθ hR hK hn hban
    nlinarith [mul_pos (sub_pos.mpr hc) hpos]

/-- **Exact positivity of prefix truncation error.**  It is positive exactly
when the common prefix contains an active date of the finite canonical plan. -/
theorem roundPrefixUseTruncationError_pos_iff
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K) :
    0 < roundPrefixUseTruncationError K n a g θ R ↔
      roundOptimalBan K a g θ < n := by
  constructor
  · intro hpos
    by_contra hban
    have hnban : n ≤ roundOptimalBan K a g θ := by omega
    have hfin := roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
      ha0 ha1 hg0 hg1 hθ hR hK hn hnban
    have hinf : roundPrefixUse a (roundOptimalPlanInf a g θ R) n = 0 := by
      unfold roundPrefixUse
      apply Finset.sum_eq_zero
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have htban : t < roundOptimalBan K a g θ := by omega
      have hle : roundOptimalBan K a g θ ≤ roundFirstBanCrossing a g θ := by
        unfold roundOptimalBan
        exact min_le_left _ _
      have hts0 : t < roundFirstBanCrossing a g θ := htban.trans_le hle
      unfold roundOptimalPlanInf
      exact roundUse_roundBanCandVInf_of_ban hts0
    unfold roundPrefixUseTruncationError at hpos
    rw [hfin, hinf] at hpos
    simp at hpos
  · intro hban
    unfold roundPrefixUseTruncationError roundPrefixUse
    have hlt :
        (∑ t ∈ Finset.range n, roundUse a (roundOptimalPlanInf a g θ R) t) <
          ∑ t ∈ Finset.range n, roundUse a (roundOptimalPlan K a g θ R) t := by
      apply Finset.sum_lt_sum
      · intro t ht
        have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
        exact roundUse_roundOptimalPlanInf_le_of_lt
          ha0 ha1 hg0 hg1 hθ hR hK htK
      · refine ⟨roundOptimalBan K a g θ, Finset.mem_range.mpr hban, ?_⟩
        have htK : roundOptimalBan K a g θ < K := hban.trans_le hn
        exact roundUse_roundOptimalPlanInf_lt_of_active
          ha0 ha1 hg0 hg1 hθ hR hK htK le_rfl
    linarith

/-- **Exact strict stock statics of prefix truncation error.**  Increasing the
stock strictly increases the error exactly on prefixes meeting the active support. -/
theorem roundPrefixUseTruncationError_lt_of_stock_lt_iff
    {K n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hRS : R < S) (hK : 1 ≤ K) (hn : n ≤ K) :
    roundPrefixUseTruncationError K n a g θ R <
        roundPrefixUseTruncationError K n a g θ S ↔
      roundOptimalBan K a g θ < n := by
  let c := S / R
  have hc : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ hR]
    linarith
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  have hscale : roundPrefixUseTruncationError K n a g θ S =
      c * roundPrefixUseTruncationError K n a g θ R := by
    rw [← hSR]
    exact roundPrefixUseTruncationError_scale K n a g θ R c
  rw [hscale]
  constructor
  · intro hlt
    by_contra hban
    have hnot : ¬ 0 < roundPrefixUseTruncationError K n a g θ R := by
      intro hpos
      exact hban ((roundPrefixUseTruncationError_pos_iff
        ha0 ha1 hg0 hg1 hθ hR hK hn).mp hpos)
    have hnonneg := roundPrefixUseTruncationError_nonneg
      ha0 ha1 hg0 hg1 hθ hR hK hn
    have hzero : roundPrefixUseTruncationError K n a g θ R = 0 :=
      le_antisymm (le_of_not_gt hnot) hnonneg
    simp [hzero] at hlt
  · intro hban
    have hpos := (roundPrefixUseTruncationError_pos_iff
      ha0 ha1 hg0 hg1 hθ hR hK hn).mpr hban
    nlinarith [mul_pos (sub_pos.mpr hc) hpos]

end SafeAgents.TwoRates
