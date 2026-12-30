import Trial.Power.OwnReference.FoldNormalForm

/-!
# Equality and sign refinements for the own-reference fold normal form

In the nondegenerate regime, the threshold factorisation gives a complete sign
characterisation of the fold discriminant.  Above the upper threshold, the
explicit root offset also shows that the two derivative roots coincide exactly
at the threshold itself.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm

variable {γh ζ γr η β : ℝ}

/-- In the nondegenerate regime, the discriminant vanishes exactly at its two
strength thresholds. -/
lemma stockOwnFoldDiscriminant_eq_zero_iff
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (β : ℝ) :
    stockOwnFoldDiscriminant γh ζ γr η β = 0 ↔
      β = stockOwnFoldStrengthThreshold γh ζ γr η ∨
        β = stockOwnFoldLowerStrengthThreshold γh ζ γr η := by
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)
  rw [stockOwnFoldDiscriminant_eq_threshold_factors hγh hθ hγr]
  constructor
  · intro h
    have hfac :
        (β - stockOwnFoldStrengthThreshold γh ζ γr η) *
          (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) = 0 :=
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hD.ne')
    rcases mul_eq_zero.mp hfac with hupper | hlower
    · exact Or.inl (sub_eq_zero.mp hupper)
    · exact Or.inr (sub_eq_zero.mp hlower)
  · rintro (rfl | rfl) <;> simp

/-- The discriminant is positive exactly outside the closed interval between
its lower and upper strength thresholds. -/
lemma stockOwnFoldDiscriminant_pos_iff
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (β : ℝ) :
    0 < stockOwnFoldDiscriminant γh ζ γr η β ↔
      β < stockOwnFoldLowerStrengthThreshold γh ζ γr η ∨
        stockOwnFoldStrengthThreshold γh ζ γr η < β := by
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)
  have hcoef : 0 < (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 :=
    pow_pos hD 2
  have hlower : stockOwnFoldLowerStrengthThreshold γh ζ γr η <
      stockOwnFoldStrengthThreshold γh ζ γr η :=
    stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr
  rw [stockOwnFoldDiscriminant_eq_threshold_factors hγh hθ hγr]
  constructor
  · intro h
    have hfac : 0 <
        (β - stockOwnFoldStrengthThreshold γh ζ γr η) *
          (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos hcoef.le hn
      linarith
    rcases mul_pos_iff.mp hfac with ⟨hupper, hlow⟩ | ⟨hupper, hlow⟩
    · exact Or.inr (sub_pos.mp hupper)
    · exact Or.inl (sub_neg.mp hlow)
  · intro h
    apply mul_pos hcoef
    rcases h with hβ | hβ
    · apply mul_pos_of_neg_of_neg
      · exact sub_neg.mpr (hβ.trans hlower)
      · exact sub_neg.mpr hβ
    · apply mul_pos
      · exact sub_pos.mpr hβ
      · exact sub_pos.mpr (hlower.trans hβ)

/-- The discriminant is negative exactly strictly between its two strength
thresholds. -/
lemma stockOwnFoldDiscriminant_neg_iff
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (β : ℝ) :
    stockOwnFoldDiscriminant γh ζ γr η β < 0 ↔
      stockOwnFoldLowerStrengthThreshold γh ζ γr η < β ∧
        β < stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)
  have hcoef : 0 < (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 :=
    pow_pos hD 2
  have hlower : stockOwnFoldLowerStrengthThreshold γh ζ γr η <
      stockOwnFoldStrengthThreshold γh ζ γr η :=
    stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr
  rw [stockOwnFoldDiscriminant_eq_threshold_factors hγh hθ hγr]
  constructor
  · intro h
    have hfac :
        (β - stockOwnFoldStrengthThreshold γh ζ γr η) *
          (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) < 0 := by
      by_contra! hn
      have := mul_nonneg hcoef.le hn
      linarith
    rcases mul_neg_iff.mp hfac with ⟨hupper, hlow⟩ | ⟨hupper, hlow⟩
    · exact ((not_lt_of_ge hlower.le)
        ((sub_pos.mp hupper).trans (sub_neg.mp hlow))).elim
    · exact ⟨sub_pos.mp hlow, sub_neg.mp hupper⟩
  · rintro ⟨hlow, hupper⟩
    apply mul_neg_of_pos_of_neg hcoef
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hupper) (sub_pos.mpr hlow)

/-- At or above the upper threshold, the root offset vanishes exactly at that
threshold; the other square-root factor is strictly positive throughout this
region. -/
lemma stockOwnFoldRootOffset_eq_zero_iff
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldRootOffset γh ζ γr η β = 0 ↔
      β = stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hupper : 0 < stockOwnFoldStrengthThreshold γh ζ γr η :=
    stockOwnFoldStrengthThreshold_pos hγh hθ hγr
  have hβ0 : 0 < β := hupper.trans_le hβ
  have hlower : stockOwnFoldLowerStrengthThreshold γh ζ γr η < β :=
    (stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr).trans_le hβ
  have hsqrtLower : 0 < Real.sqrt (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hlower)
  have hden : 2 * β ≠ 0 := by positivity
  unfold stockOwnFoldRootOffset
  constructor
  · intro h
    have hnum : Real.sqrt (β - stockOwnFoldStrengthThreshold γh ζ γr η) *
        Real.sqrt (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) = 0 := by
      rcases div_eq_zero_iff.mp h with hnum | hzero
      · exact hnum
      · exact (hden hzero).elim
    rcases mul_eq_zero.mp hnum with hsqrt | hsqrt
    · exact sub_eq_zero.mp ((Real.sqrt_eq_zero (sub_nonneg.mpr hβ)).mp hsqrt)
    · exact (hsqrtLower.ne' hsqrt).elim
  · rintro rfl
    simp

/-- At or above the upper threshold, the explicit derivative roots coincide
exactly at the upper threshold. -/
lemma stockOwnFoldLowerRoot_eq_upperRoot_iff
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldLowerRoot γh ζ γr η β = stockOwnFoldUpperRoot γh ζ γr η β ↔
      β = stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hβ0 : 0 < β :=
    (stockOwnFoldStrengthThreshold_pos hγh hθ hγr).trans_le hβ
  rw [stockOwnFoldLowerRoot_eq_vertex_sub_offset hγh hθ hγr hβ0 hβ,
    stockOwnFoldUpperRoot_eq_vertex_add_offset hγh hθ hγr hβ0 hβ]
  constructor
  · intro h
    apply (stockOwnFoldRootOffset_eq_zero_iff hγh hθ hγr hβ).mp
    linarith
  · rintro rfl
    rw [stockOwnFoldRootOffset_eq_zero_at_upper]
    ring

/-- At or above the upper threshold, the explicit derivative roots are strictly
ordered exactly strictly above that threshold. -/
lemma stockOwnFoldLowerRoot_lt_upperRoot_iff
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldLowerRoot γh ζ γr η β < stockOwnFoldUpperRoot γh ζ γr η β ↔
      stockOwnFoldStrengthThreshold γh ζ γr η < β := by
  have hβ0 : 0 < β :=
    (stockOwnFoldStrengthThreshold_pos hγh hθ hγr).trans_le hβ
  constructor
  · intro h
    apply lt_of_le_of_ne hβ
    intro heq
    have hroots : stockOwnFoldLowerRoot γh ζ γr η β =
        stockOwnFoldUpperRoot γh ζ γr η β :=
      (stockOwnFoldLowerRoot_eq_upperRoot_iff hγh hθ hγr hβ).mpr heq.symm
    exact h.ne hroots
  · intro h
    exact stockOwnFoldLowerRoot_lt_upperRoot hγh hθ hγr h

end SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
