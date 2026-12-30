import Trial.Power.OwnReference.StockOwnFoldCalculus
import Trial.Power.OwnReference.StockOwnBetaStatics
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# General-strength multiplicity in the middle regime

The middle-regime derivative of `stockOwnPhi` vanishes only on a quadratic.
Rolle's theorem therefore excludes four strictly ordered middle-regime fixed
points for every positive strength.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- Four ordered zeros of a differentiable function produce three ordered zeros
of its derivative.  They cannot all satisfy one nondegenerate quadratic. -/
theorem false_of_four_ordered_roots_of_deriv_quadratic
    {f d : ℝ → ℝ} {a b c x y z w : ℝ}
    (ha : a ≠ 0) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hcont : ContinuousOn f (Icc x w))
    (hderiv : ∀ t ∈ Ioo x w, HasDerivAt f (d t) t)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) (hw : f w = 0)
    (hd : ∀ t ∈ Ioo x w, d t = 0 → a * t ^ 2 + b * t + c = 0) : False := by
  have hsubxy : Icc x y ⊆ Icc x w := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsubyz : Icc y z ⊆ Icc x w := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsubzw : Icc z w ⊆ Icc x w := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_zero hxy (hcont.mono hsubxy)
    (hx.trans hy.symm) (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨v, hv, hdv⟩ := exists_hasDerivAt_eq_zero hyz (hcont.mono hsubyz)
    (hy.trans hz.symm) (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨s, hs, hds⟩ := exists_hasDerivAt_eq_zero hzw (hcont.mono hsubzw)
    (hz.trans hw.symm) (fun t ht => hderiv t ⟨by linarith [ht.1], ht.2⟩)
  have huv : u < v := hu.2.trans hv.1
  have hvs : v < s := hv.2.trans hs.1
  have huQ := hd u ⟨hu.1, by linarith [hu.2]⟩ hdu
  have hvQ := hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩ hdv
  have hsQ := hd s ⟨by linarith [hs.1], hs.2⟩ hds
  have hsumuv : a * (u + v) + b = 0 := by
    have hfactor : (u - v) * (a * (u + v) + b) = 0 := by
      calc
        (u - v) * (a * (u + v) + b) =
            (a * u ^ 2 + b * u + c) - (a * v ^ 2 + b * v + c) := by ring
        _ = 0 := by rw [huQ, hvQ]; ring
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr huv.ne)
  have hsumvs : a * (v + s) + b = 0 := by
    have hfactor : (v - s) * (a * (v + s) + b) = 0 := by
      calc
        (v - s) * (a * (v + s) + b) =
            (a * v ^ 2 + b * v + c) - (a * s ^ 2 + b * s + c) := by ring
        _ = 0 := by rw [hvQ, hsQ]; ring
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hvs.ne)
  have hus : u = s := by
    have hprod : a * (u - s) = 0 := by
      linear_combination hsumuv - hsumvs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ha)
  exact (huv.trans hvs).ne hus

/-- Strict monotonicity on a closed interval from a positive derivative on its interior. -/
lemma strictMonoOn_Icc_of_hasDerivAt_pos
    {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (hdpos : ∀ t ∈ Ioo a b, 0 < d t) : StrictMonoOn f (Icc a b) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact hdpos t ht

/-- A nondegenerate quadratic with two distinct roots factors over those roots. -/
lemma quadratic_eq_mul_of_two_roots {A B C u v : ℝ}
    (hA : A ≠ 0) (huv : u ≠ v)
    (hu : A * u ^ 2 + B * u + C = 0)
    (hv : A * v ^ 2 + B * v + C = 0) (t : ℝ) :
    A * t ^ 2 + B * t + C = A * (t - u) * (t - v) := by
  have hsum : A * (u + v) + B = 0 := by
    have hfactor : (u - v) * (A * (u + v) + B) = 0 := by
      calc
        (u - v) * (A * (u + v) + B) =
            (A * u ^ 2 + B * u + C) - (A * v ^ 2 + B * v + C) := by ring
        _ = 0 := by rw [hu, hv]; ring
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr huv)
  have hB : B = -A * (u + v) := by
    linear_combination hsum
  have hC : C = A * u * v := by
    linear_combination hu - u * hsum
  rw [hB, hC]
  ring

/-- Three ordered roots are impossible when the left endpoint is nonnegative and
the derivative has the sign of an upward quadratic. -/
theorem false_of_three_ordered_roots_of_nonneg_left_of_deriv_quadratic
    {f d : ℝ → ℝ} {A B C a y z w : ℝ}
    (hA : 0 < A) (hay : a < y) (hyz : y < z) (hzw : z < w)
    (hcont : ContinuousOn f (Icc a w))
    (hderiv : ∀ t ∈ Ioo a w, HasDerivAt f (d t) t)
    (ha : 0 ≤ f a) (hy : f y = 0) (hz : f z = 0) (hw : f w = 0)
    (hdzero : ∀ t ∈ Ioo a w, d t = 0 → A * t ^ 2 + B * t + C = 0)
    (hdpos : ∀ t ∈ Ioo a w, 0 < A * t ^ 2 + B * t + C → 0 < d t) : False := by
  have hsubyz : Icc y z ⊆ Icc a w := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsubzw : Icc z w ⊆ Icc a w := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_zero hyz (hcont.mono hsubyz)
    (hy.trans hz.symm) (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨v, hv, hdv⟩ := exists_hasDerivAt_eq_zero hzw (hcont.mono hsubzw)
    (hz.trans hw.symm) (fun t ht => hderiv t ⟨by linarith [ht.1], ht.2⟩)
  have hu_mem : u ∈ Ioo a w := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hv_mem : v ∈ Ioo a w := ⟨by linarith [hv.1], hv.2⟩
  have huQ := hdzero u hu_mem hdu
  have hvQ := hdzero v hv_mem hdv
  have huv : u < v := hu.2.trans hv.1
  have hfactor := quadratic_eq_mul_of_two_roots hA.ne' huv.ne huQ hvQ
  have hsubay : Icc a y ⊆ Icc a w := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmono : StrictMonoOn f (Icc a y) := by
    apply strictMonoOn_Icc_of_hasDerivAt_pos hay (hcont.mono hsubay)
    · intro t ht
      exact hderiv t ⟨ht.1, by linarith [ht.2]⟩
    · intro t ht
      apply hdpos t ⟨ht.1, by linarith [ht.2]⟩
      rw [hfactor]
      have htu : t - u < 0 := by linarith [ht.2, hu.1]
      have htv : t - v < 0 := by linarith [ht.2, hu.1, hv.1]
      have hpos : 0 < A * ((t - u) * (t - v)) :=
        mul_pos hA (mul_pos_of_neg_of_neg htu htv)
      nlinarith [hpos]
  have hlt := hmono (left_mem_Icc.mpr hay.le) (right_mem_Icc.mpr hay.le) hay
  rw [hy] at hlt
  linarith

/-- Three ordered roots are impossible when the right endpoint is negative and
the derivative has the sign of an upward quadratic. -/
theorem false_of_three_ordered_roots_of_neg_right_of_deriv_quadratic
    {f d : ℝ → ℝ} {A B C y z w b : ℝ}
    (hA : 0 < A) (hyz : y < z) (hzw : z < w) (hwb : w < b)
    (hcont : ContinuousOn f (Icc y b))
    (hderiv : ∀ t ∈ Ioo y b, HasDerivAt f (d t) t)
    (hb : f b < 0) (hy : f y = 0) (hz : f z = 0) (hw : f w = 0)
    (hdzero : ∀ t ∈ Ioo y b, d t = 0 → A * t ^ 2 + B * t + C = 0)
    (hdpos : ∀ t ∈ Ioo y b, 0 < A * t ^ 2 + B * t + C → 0 < d t) : False := by
  have hsubyz : Icc y z ⊆ Icc y b := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsubzw : Icc z w ⊆ Icc y b := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_zero hyz (hcont.mono hsubyz)
    (hy.trans hz.symm) (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨v, hv, hdv⟩ := exists_hasDerivAt_eq_zero hzw (hcont.mono hsubzw)
    (hz.trans hw.symm) (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hu_mem : u ∈ Ioo y b := ⟨hu.1, by linarith [hu.2]⟩
  have hv_mem : v ∈ Ioo y b := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have huQ := hdzero u hu_mem hdu
  have hvQ := hdzero v hv_mem hdv
  have huv : u < v := hu.2.trans hv.1
  have hfactor := quadratic_eq_mul_of_two_roots hA.ne' huv.ne huQ hvQ
  have hsubwb : Icc w b ⊆ Icc y b := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmono : StrictMonoOn f (Icc w b) := by
    apply strictMonoOn_Icc_of_hasDerivAt_pos hwb (hcont.mono hsubwb)
    · intro t ht
      exact hderiv t ⟨by linarith [ht.1], ht.2⟩
    · intro t ht
      apply hdpos t ⟨by linarith [ht.1], ht.2⟩
      rw [hfactor]
      have htu : 0 < t - u := by linarith [ht.1, hv.2, hu.2]
      have htv : 0 < t - v := by linarith [ht.1, hv.2]
      have hpos : 0 < A * ((t - u) * (t - v)) :=
        mul_pos hA (mul_pos htu htv)
      nlinarith [hpos]
  have hlt := hmono (left_mem_Icc.mpr hwb.le) (right_mem_Icc.mpr hwb.le) hwb
  rw [hw] at hlt
  linarith

/-- Two ordered roots are impossible between a nonnegative left endpoint and a
negative right endpoint when the derivative has the sign of an upward quadratic. -/
theorem false_of_two_ordered_roots_of_nonneg_left_neg_right_of_deriv_quadratic
    {f d : ℝ → ℝ} {A B C a y z b : ℝ}
    (hA : 0 < A) (hay : a < y) (hyz : y < z) (hzb : z < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (ha : 0 ≤ f a) (hb : f b < 0) (hy : f y = 0) (hz : f z = 0)
    (hdzero : ∀ t ∈ Ioo a b, d t = 0 → A * t ^ 2 + B * t + C = 0)
    (hdpos : ∀ t ∈ Ioo a b, 0 < A * t ^ 2 + B * t + C → 0 < d t) : False := by
  have hsubyz : Icc y z ⊆ Icc a b := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_zero hyz (hcont.mono hsubyz)
    (hy.trans hz.symm) (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hu_mem : u ∈ Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have huQ := hdzero u hu_mem hdu
  have hfactor (t : ℝ) : A * t ^ 2 + B * t + C =
      (t - u) * (A * (t + u) + B) := by
    have h := huQ
    linear_combination h
  by_cases hleft : A * (u + u) + B ≤ 0
  · have hsubay : Icc a y ⊆ Icc a b := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have hmono : StrictMonoOn f (Icc a y) := by
      apply strictMonoOn_Icc_of_hasDerivAt_pos hay (hcont.mono hsubay)
      · intro t ht
        exact hderiv t ⟨ht.1, by linarith [ht.2]⟩
      · intro t ht
        apply hdpos t ⟨ht.1, by linarith [ht.2]⟩
        rw [hfactor]
        have htu : t - u < 0 := by linarith [ht.2, hu.1]
        have hAt : A * t < A * u := mul_lt_mul_of_pos_left (by linarith [ht.2, hu.1]) hA
        have hL : A * (t + u) + B < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg htu hL
    have hlt := hmono (left_mem_Icc.mpr hay.le) (right_mem_Icc.mpr hay.le) hay
    rw [hy] at hlt
    linarith
  · have hleft' : 0 ≤ A * (u + u) + B := le_of_not_ge hleft
    have hsubzb : Icc z b ⊆ Icc a b := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have hmono : StrictMonoOn f (Icc z b) := by
      apply strictMonoOn_Icc_of_hasDerivAt_pos hzb (hcont.mono hsubzb)
      · intro t ht
        exact hderiv t ⟨by linarith [ht.1], ht.2⟩
      · intro t ht
        apply hdpos t ⟨by linarith [ht.1], ht.2⟩
        rw [hfactor]
        have htu : 0 < t - u := by linarith [ht.1, hu.2]
        have hAt : A * u < A * t := mul_lt_mul_of_pos_left (by linarith [ht.1, hu.2]) hA
        have hL : 0 < A * (t + u) + B := by nlinarith
        exact mul_pos htu hL
    have hlt := hmono (left_mem_Icc.mpr hzb.le) (right_mem_Icc.mpr hzb.le) hzb
    rw [hz] at hlt
    linarith

/-- A fixed point in the strict middle reference regime, with arbitrary strength. -/
def stockGeneralMiddleFixedPoint (γh ζ γr η β x : ℝ) : Prop :=
  stockOwnFixedPoint γh ζ γr η β x ∧
    stockUseAfter γr < stockOwnRef γh ζ γr η x ∧
      stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η

/-- The quadratic satisfied at a zero of the explicit middle-regime derivative. -/
lemma stockOwnMiddleDeriv_eq_zero_quadratic
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {β x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hd : -(β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockOwnLoss γh ζ γr η x))) + (1 / (1 - x) + 1 / x) = 0) :
    β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x ^ 2 -
      (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x +
        Real.log 2 * stockUseLoss γh ζ γr η = 0 := by
  have hL : 0 < stockOwnLoss γh ζ γr η x :=
    stockOwnLoss_pos_on hγh hγr hx0.le hx1.le
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [hx0.ne', hx1.ne', hL.ne', hlog2] at hd ⊢
  unfold stockOwnLoss at hd
  linear_combination hd

/-- There are no four strictly ordered middle-regime fixed points at positive
strength and positive robot discounting. -/
theorem false_of_four_ordered_stockGeneralMiddleFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    {x y z w : ℝ} (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hx : stockGeneralMiddleFixedPoint γh ζ γr η β x)
    (hy : stockGeneralMiddleFixedPoint γh ζ γr η β y)
    (hz : stockGeneralMiddleFixedPoint γh ζ γr η β z)
    (hw : stockGeneralMiddleFixedPoint γh ζ γr η β w) : False := by
  let f : ℝ → ℝ := fun t => stockOwnPhi γh ζ γr η β t
  let d : ℝ → ℝ := fun t =>
    -(β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
      (Real.log 2 * stockOwnLoss γh ζ γr η t))) + (1 / (1 - t) + 1 / t)
  let a : ℝ := β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)
  let b : ℝ := -(β + Real.log 2) *
    (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)
  let c : ℝ := Real.log 2 * stockUseLoss γh ζ γr η
  have hxb := stockOwnFixedPoint_bounds hx.1
  have hyb := stockOwnFixedPoint_bounds hy.1
  have hzb := stockOwnFixedPoint_bounds hz.1
  have hwb := stockOwnFixedPoint_bounds hw.1
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have ha : a ≠ 0 := mul_ne_zero hβ.ne' (sub_ne_zero.mpr hHU.ne')
  have hcont : ContinuousOn f (Icc x w) := by
    exact stockOwnPhi_continuousOn hγh.le hγr.le hxb.1 hwb.2
  have hmiddle : ∀ t ∈ Ioo x w,
      stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
        stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hwb.2
    have hxt : stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t :=
      stockOwnRef_strictMonoOn hγh hθ hγr
        ⟨hxb.1.le, hxb.2.le⟩ ⟨ht0.le, ht1.le⟩ ht.1
    have htw : stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η w :=
      stockOwnRef_strictMonoOn hγh hθ hγr
        ⟨ht0.le, ht1.le⟩ ⟨hwb.1.le, hwb.2.le⟩ ht.2
    exact ⟨hx.2.1.trans hxt, htw.trans hw.2.2⟩
  have hderiv : ∀ t ∈ Ioo x w, HasDerivAt f (d t) t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hwb.2
    exact hasDerivAt_stockOwnPhi_x_of_between hγh.le hγr.le ht0 ht1
      (hmiddle t ht).1 (hmiddle t ht).2
  have hroot : ∀ t ∈ ({x, y, z, w} : Set ℝ), f t = 0 := by
    intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx.1
    · exact (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy.1
    · exact (stockOwnFixedPoint_iff_phi hzb.1 hzb.2).1 hz.1
    · exact (stockOwnFixedPoint_iff_phi hwb.1 hwb.2).1 hw.1
  apply false_of_four_ordered_roots_of_deriv_quadratic
    (f := f) (d := d) (a := a) (b := b) (c := c) ha hxy hyz hzw hcont hderiv
    (hroot x (by simp)) (hroot y (by simp)) (hroot z (by simp)) (hroot w (by simp))
  intro t ht hdt
  have ht0 : 0 < t := hxb.1.trans ht.1
  have ht1 : t < 1 := ht.2.trans hwb.2
  have h := stockOwnMiddleDeriv_eq_zero_quadratic hγh.le hγr.le ht0 ht1 hdt
  dsimp [a, b, c]
  linear_combination h

end SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
