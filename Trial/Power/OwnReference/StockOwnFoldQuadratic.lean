import Trial.Power.OwnReference.StockOwnFoldCharacterisation

/-!
# Algebraic consequences of the own-reference fold quadratic

This file records the discriminant and completion-of-the-square identities for
`stockOwnFoldQuad`.  They yield an unconditional lower bound on the strength at
a middle fold, a necessary threshold inequality, and uniqueness when the
discriminant vanishes.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.TotalBoundary
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-- The discriminant of `stockOwnFoldQuad`, written with its leading and
constant coefficients. -/
noncomputable def stockOwnFoldDiscriminant (γh ζ γr η β : ℝ) : ℝ :=
  ((β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) ^ 2 -
    4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
      (Real.log 2 * stockUseLoss γh ζ γr η)

/-- The discriminant factors using `U = H + (U - H)`. -/
lemma stockOwnFoldDiscriminant_eq_factor :
    stockOwnFoldDiscriminant γh ζ γr η β =
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) *
        ((β - Real.log 2) ^ 2 *
          (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) -
            4 * β * Real.log 2 * stockHoldLoss γh ζ γr η) := by
  unfold stockOwnFoldDiscriminant
  ring

/-- Completion of the square for the fold quadratic. -/
lemma stockOwnFoldQuad_completing_square (x : ℝ) :
    4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
        stockOwnFoldQuad γh ζ γr η β x =
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * x -
        (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) ^ 2 -
        stockOwnFoldDiscriminant γh ζ γr η β := by
  unfold stockOwnFoldQuad stockOwnFoldDiscriminant
  ring

/-- A root of the fold quadratic forces its discriminant to be nonnegative. -/
lemma stockOwnFoldDiscriminant_nonneg_of_eq_zero
    (hq : stockOwnFoldQuad γh ζ γr η β x = 0) :
    0 ≤ stockOwnFoldDiscriminant γh ζ γr η β := by
  have h := stockOwnFoldQuad_completing_square
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) x
  rw [hq, mul_zero] at h
  have heq : stockOwnFoldDiscriminant γh ζ γr η β =
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * x -
        (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) ^ 2 := by
    linarith
  rw [heq]
  exact sq_nonneg _

/-- A root of the fold quadratic satisfies the explicit threshold inequality. -/
lemma stockOwnFold_threshold_of_eq_zero
    (hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)
    (hq : stockOwnFoldQuad γh ζ γr η β x = 0) :
    4 * β * Real.log 2 * stockHoldLoss γh ζ γr η ≤
      (β - Real.log 2) ^ 2 *
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) := by
  have hdisc := stockOwnFoldDiscriminant_nonneg_of_eq_zero hq
  rw [stockOwnFoldDiscriminant_eq_factor] at hdisc
  by_contra! h
  have hneg :
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) *
        ((β - Real.log 2) ^ 2 *
          (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) -
            4 * β * Real.log 2 * stockHoldLoss γh ζ γr η) < 0 := by
    apply mul_neg_of_pos_of_neg hD
    linarith
  linarith

/-- Below or at strength `log 2`, the fold quadratic is strictly positive
throughout the open unit interval. -/
lemma stockOwnFoldQuad_pos_of_le_log_two
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β ≤ Real.log 2) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < stockOwnFoldQuad γh ζ γr η β x := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβx : β * x ≤ Real.log 2 * x :=
    mul_le_mul_of_nonneg_right hβ hx0.le
  have hlogx : Real.log 2 * x < Real.log 2 := by
    nlinarith [mul_pos hlog (sub_pos.mpr hx1)]
  have hfactor : 0 < Real.log 2 - β * x := by linarith
  have hdecomp : stockOwnFoldQuad γh ζ γr η β x =
      Real.log 2 * stockHoldLoss γh ζ γr η +
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) *
          (1 - x) * (Real.log 2 - β * x) := by
    unfold stockOwnFoldQuad
    ring
  rw [hdecomp]
  exact add_pos (mul_pos hlog hH)
    (mul_pos (mul_pos hD (sub_pos.mpr hx1)) hfactor)

/-- Every middle fold has strength strictly greater than `log 2`. -/
lemma log_two_lt_beta_of_stockOwnMiddleFold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hf : stockOwnMiddleFold γh ζ γr η β x) : Real.log 2 < β := by
  by_contra! hβ
  have hb := stockOwnFixedPoint_bounds hf.1.1
  have hq := ((stockOwnMiddleFold_iff_quad hγh.le hγr.le hf.1.1).1 hf).2
  have hpos := stockOwnFoldQuad_pos_of_le_log_two hγh hθ hγr hβ hb.1 hb.2
  rw [hq] at hpos
  exact (lt_irrefl 0 hpos)

/-- Every middle fold satisfies the explicit discriminant threshold. -/
lemma stockOwnFold_threshold_of_stockOwnMiddleFold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hf : stockOwnMiddleFold γh ζ γr η β x) :
    4 * β * Real.log 2 * stockHoldLoss γh ζ γr η ≤
      (β - Real.log 2) ^ 2 *
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) := by
  apply stockOwnFold_threshold_of_eq_zero
    (sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr))
  exact ((stockOwnMiddleFold_iff_quad hγh.le hγr.le hf.1.1).1 hf).2

/-- At zero discriminant, two roots of the fold quadratic coincide. -/
lemma eq_of_stockOwnFoldQuad_eq_zero_of_discriminant_eq_zero
    (hA : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≠ 0)
    (hdisc : stockOwnFoldDiscriminant γh ζ γr η β = 0)
    (hx : stockOwnFoldQuad γh ζ γr η β x = 0)
    (hy : stockOwnFoldQuad γh ζ γr η β y = 0) : x = y := by
  have hx' := stockOwnFoldQuad_completing_square
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) x
  have hy' := stockOwnFoldQuad_completing_square
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) y
  rw [hx, mul_zero, hdisc, sub_zero] at hx'
  rw [hy, mul_zero, hdisc, sub_zero] at hy'
  have hx0 : 2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * x -
      (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) = 0 := by
    apply sq_eq_zero_iff.mp
    linarith
  have hy0 : 2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * y -
      (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) = 0 := by
    apply sq_eq_zero_iff.mp
    linarith
  have hprod : 2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
      (x - y) = 0 := by
    linear_combination hx0 - hy0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (by norm_num) hA))

/-- A zero-discriminant family has at most one middle fold point. -/
lemma stockOwnMiddleFold_eq_of_discriminant_eq_zero
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hdisc : stockOwnFoldDiscriminant γh ζ γr η β = 0)
    (hx : stockOwnMiddleFold γh ζ γr η β x)
    (hy : stockOwnMiddleFold γh ζ γr η β y) : x = y := by
  apply eq_of_stockOwnFoldQuad_eq_zero_of_discriminant_eq_zero
    (mul_ne_zero hβ.ne'
      (sub_ne_zero.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr).ne')) hdisc
  · exact ((stockOwnMiddleFold_iff_quad hγh.le hγr.le hx.1.1).1 hx).2
  · exact ((stockOwnMiddleFold_iff_quad hγh.le hγr.le hy.1.1).1 hy).2

/-- The square-root strength threshold associated with the fold discriminant. -/
noncomputable def stockOwnFoldStrengthThreshold (γh ζ γr η : ℝ) : ℝ :=
  Real.log 2 * (Real.sqrt (stockUseLoss γh ζ γr η) +
    Real.sqrt (stockHoldLoss γh ζ γr η)) /
      (Real.sqrt (stockUseLoss γh ζ γr η) - Real.sqrt (stockHoldLoss γh ζ γr η))

/-- The threshold expression is the larger root of the discriminant quadratic
in `β`; the other root is its reciprocal multiple of `L²`. -/
lemma stockOwnFold_threshold_factorization
    {H U L β s t : ℝ} (hs : s ^ 2 = H) (ht : t ^ 2 = U)
    (hsum : t + s ≠ 0) (hdiff : t - s ≠ 0) :
    (β - L) ^ 2 * (U - H) - 4 * β * L * H =
      (U - H) * ((β - L * (t + s) / (t - s)) *
        (β - L * (t - s) / (t + s))) := by
  rw [← hs, ← ht]
  field_simp [hsum, hdiff] ; ring

/-- Every middle fold lies at or above the explicit square-root strength
threshold. -/
lemma stockOwnFoldStrengthThreshold_le_of_stockOwnMiddleFold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hf : stockOwnMiddleFold γh ζ γr η β x) :
    stockOwnFoldStrengthThreshold γh ζ γr η ≤ β := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : Real.log 2 < β := log_two_lt_beta_of_stockOwnMiddleFold hγh hθ hγr hf
  have hE := stockOwnFold_threshold_of_stockOwnMiddleFold hγh hθ hγr hf
  let s := Real.sqrt (stockHoldLoss γh ζ γr η)
  let t := Real.sqrt (stockUseLoss γh ζ γr η)
  have hs : 0 < s := Real.sqrt_pos.mpr hH
  have ht : 0 < t := Real.sqrt_pos.mpr hU
  have hst : s < t := Real.sqrt_lt_sqrt hH.le hHU
  have hs_sq : s ^ 2 = stockHoldLoss γh ζ γr η := Real.sq_sqrt hH.le
  have ht_sq : t ^ 2 = stockUseLoss γh ζ γr η := Real.sq_sqrt hU.le
  have hsum : 0 < t + s := add_pos ht hs
  have hdiff : 0 < t - s := sub_pos.mpr hst
  have hfac := stockOwnFold_threshold_factorization
    (L := Real.log 2) (β := β) hs_sq ht_sq hsum.ne' hdiff.ne'
  have hsmall : Real.log 2 * (t - s) / (t + s) < Real.log 2 := by
    have hratio : (t - s) / (t + s) < 1 := (div_lt_one hsum).2 (by linarith)
    have hmul := mul_lt_mul_of_pos_left hratio hlog
    calc
      Real.log 2 * (t - s) / (t + s) = Real.log 2 * ((t - s) / (t + s)) := by ring
      _ < Real.log 2 := by simpa using hmul
  have hβsmall : Real.log 2 * (t - s) / (t + s) < β := hsmall.trans hβ
  change Real.log 2 * (t + s) / (t - s) ≤ β
  by_contra! hlt
  have hprod : (β - Real.log 2 * (t + s) / (t - s)) *
      (β - Real.log 2 * (t - s) / (t + s)) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hβsmall)
  have hEnonneg : 0 ≤ (β - Real.log 2) ^ 2 *
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) -
        4 * β * Real.log 2 * stockHoldLoss γh ζ γr η := sub_nonneg.mpr hE
  rw [hfac] at hEnonneg
  exact (not_lt_of_ge hEnonneg) (mul_neg_of_pos_of_neg hD hprod)

/-- The explicit square-root threshold is positive in the nondegenerate regime. -/
lemma stockOwnFoldStrengthThreshold_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    0 < stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  unfold stockOwnFoldStrengthThreshold
  apply div_pos
  · exact mul_pos (Real.log_pos (by norm_num))
      (add_pos (Real.sqrt_pos.mpr hU) (Real.sqrt_pos.mpr hH))
  · exact sub_pos.mpr (Real.sqrt_lt_sqrt hH.le hHU)

/-- At the explicit square-root threshold, the fold discriminant vanishes. -/
lemma stockOwnFoldDiscriminant_eq_zero_of_eq_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β = stockOwnFoldStrengthThreshold γh ζ γr η) :
    stockOwnFoldDiscriminant γh ζ γr η β = 0 := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  let s := Real.sqrt (stockHoldLoss γh ζ γr η)
  let t := Real.sqrt (stockUseLoss γh ζ γr η)
  have hs : 0 < s := Real.sqrt_pos.mpr hH
  have ht : 0 < t := Real.sqrt_pos.mpr hU
  have hst : s < t := Real.sqrt_lt_sqrt hH.le hHU
  have hs_sq : s ^ 2 = stockHoldLoss γh ζ γr η := Real.sq_sqrt hH.le
  have ht_sq : t ^ 2 = stockUseLoss γh ζ γr η := Real.sq_sqrt hU.le
  have hsum : 0 < t + s := add_pos ht hs
  have hdiff : 0 < t - s := sub_pos.mpr hst
  have hfac := stockOwnFold_threshold_factorization
    (L := Real.log 2) (β := β) hs_sq ht_sq hsum.ne' hdiff.ne'
  change β = Real.log 2 * (t + s) / (t - s) at hβ
  have hE : (β - Real.log 2) ^ 2 *
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) -
        4 * β * Real.log 2 * stockHoldLoss γh ζ γr η = 0 := by
    rw [hfac, hβ]
    ring
  rw [stockOwnFoldDiscriminant_eq_factor, hE, mul_zero]

/-- At zero discriminant, the vertex is a root of the fold quadratic. -/
lemma stockOwnFoldQuad_vertex_eq_zero_of_discriminant_eq_zero
    (hβ : β ≠ 0)
    (hD : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≠ 0)
    (hdisc : stockOwnFoldDiscriminant γh ζ γr η β = 0) :
    stockOwnFoldQuad γh ζ γr η β ((β + Real.log 2) / (2 * β)) = 0 := by
  have hlin : 2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
      ((β + Real.log 2) / (2 * β)) -
        (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) = 0 := by
    field_simp [hβ]
    ring
  have hzero : 4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
      stockOwnFoldQuad γh ζ γr η β ((β + Real.log 2) / (2 * β)) = 0 := by
    calc
      4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
          stockOwnFoldQuad γh ζ γr η β ((β + Real.log 2) / (2 * β)) =
        (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
          ((β + Real.log 2) / (2 * β)) -
            (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) ^ 2 -
          stockOwnFoldDiscriminant γh ζ γr η β :=
        stockOwnFoldQuad_completing_square _
      _ = 0 := by rw [hlin, hdisc]; norm_num
  exact (mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (by norm_num) (mul_ne_zero hβ hD))

/-- At zero discriminant, the vertex is the only root of the fold quadratic. -/
lemma stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_discriminant_eq_zero
    (hβ : β ≠ 0)
    (hD : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≠ 0)
    (hdisc : stockOwnFoldDiscriminant γh ζ γr η β = 0) (x : ℝ) :
    stockOwnFoldQuad γh ζ γr η β x = 0 ↔ x = (β + Real.log 2) / (2 * β) := by
  have hA : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≠ 0 :=
    mul_ne_zero hβ hD
  have hv := stockOwnFoldQuad_vertex_eq_zero_of_discriminant_eq_zero hβ hD hdisc
  constructor
  · intro hx
    exact eq_of_stockOwnFoldQuad_eq_zero_of_discriminant_eq_zero hA hdisc hx hv
  · rintro rfl
    exact hv

/-- At the explicit threshold, the fold quadratic has exactly one root, namely
its vertex (a double root). -/
lemma stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_eq_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β = stockOwnFoldStrengthThreshold γh ζ γr η) (x : ℝ) :
    stockOwnFoldQuad γh ζ γr η β x = 0 ↔ x = (β + Real.log 2) / (2 * β) := by
  have hβ0 : β ≠ 0 := (hβ ▸ stockOwnFoldStrengthThreshold_pos hγh hθ hγr).ne'
  have hD : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≠ 0 :=
    (sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)).ne'
  exact stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_discriminant_eq_zero hβ0 hD
    (stockOwnFoldDiscriminant_eq_zero_of_eq_strengthThreshold hγh hθ hγr hβ) x

/-- At the explicit threshold there is at most one middle fold point. -/
lemma stockOwnMiddleFold_eq_of_eq_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β = stockOwnFoldStrengthThreshold γh ζ γr η)
    (hx : stockOwnMiddleFold γh ζ γr η β x)
    (hy : stockOwnMiddleFold γh ζ γr η β y) : x = y := by
  have hβpos : 0 < β := hβ ▸ stockOwnFoldStrengthThreshold_pos hγh hθ hγr
  exact stockOwnMiddleFold_eq_of_discriminant_eq_zero hγh hθ hγr hβpos
    (stockOwnFoldDiscriminant_eq_zero_of_eq_strengthThreshold hγh hθ hγr hβ) hx hy

end SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
