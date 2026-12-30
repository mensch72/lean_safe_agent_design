import Trial.Power.OwnReference.StockOwnFoldQuadratic
import Trial.Power.OwnReference.StockOwnTotalCardinality
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Explicit roots and existence criteria for own-reference middle folds

The discriminant detects zeros of the middle-regime derivative, but a fold also
requires the fixed-point equation and the strict middle-reference inequalities.
This file gives the two derivative roots explicitly and combines them with the
fixed-point predicate.  In particular, at the zero-discriminant strength
threshold a middle fold exists exactly when the vertex is a middle fixed point.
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
open SafeAgents.StockChain.OwnFixedPoint.TotalCardinality
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-- The smaller root of the middle-fold quadratic, when its discriminant is
nonnegative. -/
noncomputable def stockOwnFoldLowerRoot (γh ζ γr η β : ℝ) : ℝ :=
  ((β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) -
    Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β)) /
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)))

/-- The larger root of the middle-fold quadratic, when its discriminant is
nonnegative. -/
noncomputable def stockOwnFoldUpperRoot (γh ζ γr η β : ℝ) : ℝ :=
  ((β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) +
    Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β)) /
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)))

/-- Explicit quadratic formula for the middle-fold derivative zeros. -/
lemma stockOwnFoldQuad_eq_zero_iff_eq_roots
    (hA : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≠ 0)
    (hdisc : 0 ≤ stockOwnFoldDiscriminant γh ζ γr η β) (x : ℝ) :
    stockOwnFoldQuad γh ζ γr η β x = 0 ↔
      x = stockOwnFoldUpperRoot γh ζ γr η β ∨
        x = stockOwnFoldLowerRoot γh ζ γr η β := by
  have hsqrt : discrim
      (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
      (-(β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
      (Real.log 2 * stockUseLoss γh ζ γr η) =
      Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β) *
        Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β) := by
    rw [Real.mul_self_sqrt hdisc]
    unfold discrim stockOwnFoldDiscriminant
    ring
  have h := quadratic_eq_zero_iff (K := ℝ) hA hsqrt x
  unfold stockOwnFoldUpperRoot stockOwnFoldLowerRoot
  convert h using 1 <;> (try unfold stockOwnFoldQuad) <;> ring

/-- A middle fold exists precisely when one of the two explicit derivative
roots is itself a middle fixed point.  Nonnegativity of the discriminant alone
is not sufficient: the fixed-point and strict middle-reference conditions are
part of this criterion. -/
lemma exists_stockOwnMiddleFold_iff_middleFixedPoint_roots
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hA : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≠ 0)
    (hdisc : 0 ≤ stockOwnFoldDiscriminant γh ζ γr η β) :
    (∃ x, stockOwnMiddleFold γh ζ γr η β x) ↔
      stockOwnMiddleFixedPoint γh ζ γr η β (stockOwnFoldUpperRoot γh ζ γr η β) ∨
        stockOwnMiddleFixedPoint γh ζ γr η β (stockOwnFoldLowerRoot γh ζ γr η β) := by
  constructor
  · rintro ⟨x, hx⟩
    have hq := ((stockOwnMiddleFold_iff_quad hγh hγr hx.1.1).1 hx).2
    rcases (stockOwnFoldQuad_eq_zero_iff_eq_roots hA hdisc x).1 hq with rfl | rfl
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  · rintro (h | h)
    · refine ⟨stockOwnFoldUpperRoot γh ζ γr η β,
        (stockOwnMiddleFold_iff_quad hγh hγr h.1).2 ⟨h, ?_⟩⟩
      exact (stockOwnFoldQuad_eq_zero_iff_eq_roots hA hdisc _).2 (Or.inl rfl)
    · refine ⟨stockOwnFoldLowerRoot γh ζ γr η β,
        (stockOwnMiddleFold_iff_quad hγh hγr h.1).2 ⟨h, ?_⟩⟩
      exact (stockOwnFoldQuad_eq_zero_iff_eq_roots hA hdisc _).2 (Or.inr rfl)

/-- At the zero-discriminant strength threshold, a middle fold exists exactly
when the quadratic vertex is a middle fixed point. -/
lemma exists_stockOwnMiddleFold_iff_middleFixedPoint_vertex_of_eq_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β = stockOwnFoldStrengthThreshold γh ζ γr η) :
    (∃ x, stockOwnMiddleFold γh ζ γr η β x) ↔
      stockOwnMiddleFixedPoint γh ζ γr η β ((β + Real.log 2) / (2 * β)) := by
  constructor
  · rintro ⟨x, hx⟩
    have hq := ((stockOwnMiddleFold_iff_quad hγh.le hγr.le hx.1.1).1 hx).2
    have hxv := (stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_eq_strengthThreshold
      hγh hθ hγr hβ x).1 hq
    rw [← hxv]
    exact hx.1
  · intro h
    refine ⟨(β + Real.log 2) / (2 * β),
      (stockOwnMiddleFold_iff_quad hγh.le hγr.le h.1).2 ⟨h, ?_⟩⟩
    exact (stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_eq_strengthThreshold
      hγh hθ hγr hβ _).2 rfl

/-- Below the explicit strength threshold there is no middle fold. -/
lemma not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    ¬ ∃ x, stockOwnMiddleFold γh ζ γr η β x := by
  rintro ⟨x, hx⟩
  exact (not_lt_of_ge
    (stockOwnFoldStrengthThreshold_le_of_stockOwnMiddleFold hγh hθ hγr hx)) hβ

/-- Between `log 2` and the explicit upper strength threshold, the fold
 discriminant is strictly negative. -/
lemma stockOwnFoldDiscriminant_neg_of_log_two_lt_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβlog : Real.log 2 < β)
    (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    stockOwnFoldDiscriminant γh ζ γr η β < 0 := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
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
  change β < Real.log 2 * (t + s) / (t - s) at hβ
  have hfactor : stockOwnFoldDiscriminant γh ζ γr η β =
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 *
        ((β - Real.log 2 * (t + s) / (t - s)) *
          (β - Real.log 2 * (t - s) / (t + s))) := by
    rw [stockOwnFoldDiscriminant_eq_factor, hfac]
    ring
  rw [hfactor]
  apply mul_neg_of_pos_of_neg
  · exact sq_pos_of_ne_zero (sub_ne_zero.mpr hHU.ne')
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hβ)
      (sub_pos.mpr (hsmall.trans hβlog))

/-- Below the explicit strength threshold, the fold quadratic is strictly
positive throughout the open unit interval. -/
lemma stockOwnFoldQuad_pos_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < stockOwnFoldQuad γh ζ γr η β x := by
  by_cases hβlog : β ≤ Real.log 2
  · exact stockOwnFoldQuad_pos_of_le_log_two hγh hθ hγr hβlog hx0 hx1
  have hβlog' : Real.log 2 < β := lt_of_not_ge hβlog
  have hdisc := stockOwnFoldDiscriminant_neg_of_log_two_lt_of_lt_strengthThreshold
    hγh hθ hγr hβlog' hβ
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)
  have hβpos : 0 < β := (Real.log_pos (by norm_num)).trans hβlog'
  have hA : 0 < β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) :=
    mul_pos hβpos hD
  have hcomp := stockOwnFoldQuad_completing_square
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) x
  have hright : 0 <
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * x -
        (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) ^ 2 -
        stockOwnFoldDiscriminant γh ζ γr η β := by
    nlinarith [sq_nonneg
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * x -
        (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))]
  have hleft : 0 < 4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
      stockOwnFoldQuad γh ζ γr η β x := by
    rw [hcomp]
    exact hright
  exact pos_of_mul_pos_right hleft (by positivity :
    0 ≤ 4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)))

/-- Positivity of the fold quadratic makes `stockOwnPhi` strictly monotone on
any interval contained in the strict middle-reference regime. -/
lemma strictMonoOn_stockOwnPhi_of_stockOwnFoldQuad_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b)
    (hm : ∀ t ∈ Ioo a b, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
      stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η)
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < stockOwnFoldQuad γh ζ γr η β t) :
    StrictMonoOn (fun t => stockOwnPhi γh ζ γr η β t) (Icc a b) := by
  apply strictMonoOn_Icc_of_hasDerivAt_pos hab
    (stockOwnPhi_continuousOn hγh.le hγr.le ha hb)
  · intro t ht
    exact hasDerivAt_stockOwnPhi_x_of_between' hγh.le hγr.le
      (ha.trans ht.1) (ht.2.trans hb) (hm t ht).1 (hm t ht).2
  · intro t ht
    apply stockOwnMiddlePhiDeriv_pos_of_quadratic_pos hγh hθ hγr
      (ha.trans ht.1) (ht.2.trans hb)
    simpa only [stockOwnFoldQuad] using
      hQ t ⟨ha.trans ht.1, ht.2.trans hb⟩

/-- Two strictly ordered fixed points are impossible when the fold quadratic is
positive throughout `(0,1)`.  The proof splits at the reference kinks, so it
does not require `stockOwnPhi` to be differentiable there. -/
lemma false_of_two_ordered_stockOwnFixedPoint_of_stockOwnFoldQuad_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β x y : ℝ}
    (hβ : 0 ≤ β)
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < stockOwnFoldQuad γh ζ γr η β t)
    (hxy : x < y) (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y) : False := by
  have hxb := stockOwnFixedPoint_bounds hx
  have hyb := stockOwnFixedPoint_bounds hy
  have hylow : stockUseAfter γr < stockOwnRef γh ζ γr η y :=
    use_lt_ref_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ hxy hx hy
  have hxhigh : stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η :=
    ref_lt_hold_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ hxy hx hy
  have href_strictMono : StrictMonoOn (fun t => stockOwnRef γh ζ γr η t) (Icc 0 1) :=
    stockOwnRef_strictMonoOn hγh hθ hγr
  by_cases hxlow : stockOwnRef γh ζ γr η x ≤ stockUseAfter γr
  · by_cases hyhigh : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η y
    · obtain ⟨a, hxa, hay, haref, haφ⟩ :=
        exists_useThreshold_of_fixedPoint_of_fixedPoint
          hγh hθ hγr hxy hx hy hxlow hylow
      obtain ⟨b, hxb', hby, hbref, hbφ⟩ :=
        exists_holdThreshold_of_fixedPoint_of_fixedPoint
          hγh hθ hγr hxy hx hy hxhigh hyhigh
      have ha0 : 0 < a := hxb.1.trans_le hxa
      have hb1 : b < 1 := hby.trans_lt hyb.2
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, (hay.trans hyb.2).le⟩
      have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
        ⟨(hxb.1.trans hxb').le, (hby.trans_lt hyb.2).le⟩
      have hrefab : stockOwnRef γh ζ γr η a < stockOwnRef γh ζ γr η b := by
        rw [haref, hbref]
        exact stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
      have hab : a < b := (href_strictMono.lt_iff_lt ha_mem hb_mem).1 hrefab
      have hm : ∀ t ∈ Ioo a b, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
          stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
        intro t ht
        have ht0 : 0 < t := ha0.trans ht.1
        have ht1 : t < 1 := ht.2.trans hb1
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        constructor
        · have h := href_strictMono ha_mem ht_mem ht.1
          change stockOwnRef γh ζ γr η a < stockOwnRef γh ζ γr η t at h
          rwa [haref] at h
        · have h := href_strictMono ht_mem hb_mem ht.2
          change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η b at h
          rwa [hbref] at h
      have hmono := strictMonoOn_stockOwnPhi_of_stockOwnFoldQuad_pos
        hγh hθ hγr ha0 hb1 hab hm hQ
      have hlt := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
      change stockOwnPhi γh ζ γr η β a < stockOwnPhi γh ζ γr η β b at hlt
      linarith
    · have hyhigh' : stockOwnRef γh ζ γr η y < stockHoldAfter γh ζ γr η :=
        lt_of_not_ge hyhigh
      obtain ⟨a, hxa, hay, haref, haφ⟩ :=
        exists_useThreshold_of_fixedPoint_of_fixedPoint
          hγh hθ hγr hxy hx hy hxlow hylow
      have ha0 : 0 < a := hxb.1.trans_le hxa
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, (hay.trans hyb.2).le⟩
      have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hyb.1.le, hyb.2.le⟩
      have hm : ∀ t ∈ Ioo a y, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
          stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
        intro t ht
        have ht0 : 0 < t := ha0.trans ht.1
        have ht1 : t < 1 := ht.2.trans hyb.2
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        constructor
        · have h := href_strictMono ha_mem ht_mem ht.1
          change stockOwnRef γh ζ γr η a < stockOwnRef γh ζ γr η t at h
          rwa [haref] at h
        · have h := href_strictMono ht_mem hy_mem ht.2
          change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η y at h
          exact h.trans hyhigh'
      have hmono := strictMonoOn_stockOwnPhi_of_stockOwnFoldQuad_pos
        hγh hθ hγr ha0 hyb.2 hay hm hQ
      have hlt := hmono (left_mem_Icc.mpr hay.le) (right_mem_Icc.mpr hay.le) hay
      have hyφ : stockOwnPhi γh ζ γr η β y = 0 :=
        (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy
      change stockOwnPhi γh ζ γr η β a < stockOwnPhi γh ζ γr η β y at hlt
      rw [hyφ] at hlt
      linarith
  · have hxlow' : stockUseAfter γr < stockOwnRef γh ζ γr η x := lt_of_not_ge hxlow
    by_cases hyhigh : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η y
    · obtain ⟨b, hxb', hby, hbref, hbφ⟩ :=
        exists_holdThreshold_of_fixedPoint_of_fixedPoint
          hγh hθ hγr hxy hx hy hxhigh hyhigh
      have hb0 : 0 < b := hxb.1.trans hxb'
      have hb1 : b < 1 := hby.trans_lt hyb.2
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hxb.1.le, hxb.2.le⟩
      have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb0.le, hb1.le⟩
      have hm : ∀ t ∈ Ioo x b, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
          stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
        intro t ht
        have ht0 : 0 < t := hxb.1.trans ht.1
        have ht1 : t < 1 := ht.2.trans hb1
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        constructor
        · have h := href_strictMono hx_mem ht_mem ht.1
          change stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t at h
          exact hxlow'.trans h
        · have h := href_strictMono ht_mem hb_mem ht.2
          change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η b at h
          rwa [hbref] at h
      have hmono := strictMonoOn_stockOwnPhi_of_stockOwnFoldQuad_pos
        hγh hθ hγr hxb.1 hb1 hxb' hm hQ
      have hlt := hmono (left_mem_Icc.mpr hxb'.le) (right_mem_Icc.mpr hxb'.le) hxb'
      have hxφ : stockOwnPhi γh ζ γr η β x = 0 :=
        (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx
      change stockOwnPhi γh ζ γr η β x < stockOwnPhi γh ζ γr η β b at hlt
      rw [hxφ] at hlt
      linarith
    · have hyhigh' : stockOwnRef γh ζ γr η y < stockHoldAfter γh ζ γr η :=
        lt_of_not_ge hyhigh
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hxb.1.le, hxb.2.le⟩
      have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hyb.1.le, hyb.2.le⟩
      have hm : ∀ t ∈ Ioo x y, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
          stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
        intro t ht
        have ht0 : 0 < t := hxb.1.trans ht.1
        have ht1 : t < 1 := ht.2.trans hyb.2
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        constructor
        · have h := href_strictMono hx_mem ht_mem ht.1
          change stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t at h
          exact hxlow'.trans h
        · have h := href_strictMono ht_mem hy_mem ht.2
          change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η y at h
          exact h.trans hyhigh'
      have hmono := strictMonoOn_stockOwnPhi_of_stockOwnFoldQuad_pos
        hγh hθ hγr hxb.1 hyb.2 hxy hm hQ
      have hlt := hmono (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
      have hxφ : stockOwnPhi γh ζ γr η β x = 0 :=
        (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx
      have hyφ : stockOwnPhi γh ζ γr η β y = 0 :=
        (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy
      change stockOwnPhi γh ζ γr η β x < stockOwnPhi γh ζ γr η β y at hlt
      rw [hxφ, hyφ] at hlt
      exact (lt_irrefl 0 hlt)

/-- **Uniqueness below the fold-strength threshold.**  Any two own-reference
fixed points coincide when `0 ≤ β` is below the explicit square-root threshold. -/
lemma stockOwnFixedPoint_eq_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β x y : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y) : x = y := by
  have hQ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < stockOwnFoldQuad γh ζ γr η β t := by
    intro t ht
    exact stockOwnFoldQuad_pos_of_lt_strengthThreshold hγh hθ hγr hβ ht.1 ht.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact false_of_two_ordered_stockOwnFixedPoint_of_stockOwnFoldQuad_pos
      hγh hθ hγr hβ0 hQ hxy hx hy
  · exact false_of_two_ordered_stockOwnFixedPoint_of_stockOwnFoldQuad_pos
      hγh hθ hγr hβ0 hQ hyx hy hx

/-- There is exactly one own-reference fixed point below the fold-strength
threshold. -/
lemma existsUnique_stockOwnFixedPoint_of_lt_strengthThreshold
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    ∃! x, stockOwnFixedPoint γh ζ γr η β x := by
  obtain ⟨x, hx, _, _⟩ := exists_stockOwnFixedPoint hγh hζ hθ hγr.le hβ0
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact stockOwnFixedPoint_eq_of_lt_strengthThreshold
    hγh hθ hγr hβ0 hβ hy hx

/-- Any two distinct ordered fixed points force the strength to be at least the
explicit fold threshold. -/
lemma stockOwnFoldStrengthThreshold_le_of_two_ordered_stockOwnFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β x y : ℝ}
    (hβ0 : 0 ≤ β) (hxy : x < y)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y) :
    stockOwnFoldStrengthThreshold γh ζ γr η ≤ β := by
  by_contra! hβ
  have hQ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < stockOwnFoldQuad γh ζ γr η β t := by
    intro t ht
    exact stockOwnFoldQuad_pos_of_lt_strengthThreshold hγh hθ hγr hβ ht.1 ht.2
  exact false_of_two_ordered_stockOwnFixedPoint_of_stockOwnFoldQuad_pos
    hγh hθ hγr hβ0 hQ hxy hx hy

end SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
