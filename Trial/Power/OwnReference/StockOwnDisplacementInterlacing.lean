import Trial.Power.OwnReference.StockOwnCrossing
import Trial.Power.OwnReference.StockOwnMultiplicityTransitions

/-!
# Displacement signs and derivative roots between own-reference fixed points

The residual `stockOwnNext - id` has one strict sign on every fixed-point-free
open interval.  In the strict middle reference regime, Rolle's theorem also
places a root of the middle derivative (equivalently, of `stockOwnFoldQuad`)
between any two ordered fixed points.  For three ordered middle fixed points,
the upward quadratic forces the residual to be negative on the first gap and
positive on the second.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.DisplacementInterlacing

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.TotalBoundary
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.CrossingAnalysis
open scoped Topology

variable {γh ζ γr η β x y z u v : ℝ}

/-- Strict antitonicity on a closed interval from a negative derivative on its
interior. -/
lemma strictAntiOn_Icc_of_hasDerivAt_neg_aux
    {f d : ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (hdneg : ∀ t ∈ Ioo a b, d t < 0) : StrictAntiOn f (Icc a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hcont
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact hdneg t ht

/-- The residual itself has one strict sign on an open interval containing no
fixed point.  This version works directly with `stockOwnNext - id` and does not
need the endpoints to be fixed points. -/
theorem stockOwnNext_sub_self_eq_neg_or_pos_of_no_fixedPoint_on_Ioo
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hconsec : ∀ t ∈ Ioo a b, ¬ stockOwnFixedPoint γh ζ γr η β t) :
    (∀ t ∈ Ioo a b, stockOwnNext γh ζ γr η β t - t < 0) ∨
      (∀ t ∈ Ioo a b, 0 < stockOwnNext γh ζ γr η β t - t) := by
  have hcont : ContinuousOn (fun t => stockOwnNext γh ζ γr η β t - t) (Icc a b) :=
    ((continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      hγh hγr β).mono (Icc_subset_Icc ha.1 hb.2)).sub continuousOn_id
  have hne : ∀ t ∈ Ioo a b, stockOwnNext γh ζ γr η β t - t ≠ 0 := by
    intro t ht hzero
    apply hconsec t ht
    rw [stockOwnFixedPoint]
    linarith
  rcases sign_eq_neg_or_pos_of_continuousOn_of_ne_zero_on_Ioo hcont hne with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Between any two ordered strict-middle fixed points there is a zero of the
middle derivative, and hence a root of the fold quadratic. -/
theorem exists_stockOwnMiddlePhiDeriv_eq_zero_between_two_middleFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {x y : ℝ} (hxy : x < y)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y) :
    ∃ u ∈ Ioo x y, stockOwnMiddlePhiDeriv γh ζ γr η β u = 0 ∧
      stockOwnFoldQuad γh ζ γr η β u = 0 := by
  let f : ℝ → ℝ := fun t => stockOwnPhi γh ζ γr η β t
  let d : ℝ → ℝ := fun t => stockOwnMiddlePhiDeriv γh ζ γr η β t
  have hxb := stockOwnFixedPoint_bounds hx.1
  have hyb := stockOwnFixedPoint_bounds hy.1
  have hcont : ContinuousOn f (Icc x y) := by
    simpa only [f] using
      (stockOwnPhi_continuousOn (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
        hγh.le hγr.le hxb.1 hyb.2)
  have href_strictMono : StrictMonoOn (fun t => stockOwnRef γh ζ γr η t) (Icc 0 1) :=
    stockOwnRef_strictMonoOn hγh hθ hγr
  have hmiddle : ∀ t ∈ Ioo x y,
      stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
        stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    have hxt : stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t :=
      href_strictMono ⟨hxb.1.le, hxb.2.le⟩ ⟨ht0.le, ht1.le⟩ ht.1
    have hty : stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η y :=
      href_strictMono ⟨ht0.le, ht1.le⟩ ⟨hyb.1.le, hyb.2.le⟩ ht.2
    exact ⟨hx.2.1.trans hxt, hty.trans hy.2.2⟩
  have hderiv : ∀ t ∈ Ioo x y, HasDerivAt f (d t) t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    simpa only [f, d] using
      (hasDerivAt_stockOwnPhi_x_of_between' (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) hγh.le hγr.le ht0 ht1
        (hmiddle t ht).1 (hmiddle t ht).2)
  have hxφ : f x = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx.1
  have hyφ : f y = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy.1
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := d) hxy
    hcont (hxφ.trans hyφ.symm) hderiv
  have hu0 : 0 < u := hxb.1.trans hu.1
  have hu1 : u < 1 := hu.2.trans hyb.2
  have hdu' : stockOwnMiddlePhiDeriv γh ζ γr η β u = 0 := by
    simpa only [d] using hdu
  exact ⟨u, hu, hdu',
    (stockOwnFoldQuad_eq_zero_iff_deriv_eq_zero hγh.le hγr.le hu0 hu1).2 hdu'⟩

/-- Three zeros of a function whose derivative has the sign of an upward
quadratic force positive values on the first gap and negative values on the
second.  The two roots `u` and `v` split the gaps into monotone pieces. -/
lemma pos_on_left_gap_and_neg_on_right_gap_of_deriv_quadratic
    {f d Q : ℝ → ℝ} {A x y z u v : ℝ}
    (hA : 0 < A) (hxy : x < y) (hyz : y < z)
    (hu : u ∈ Ioo x y) (hv : v ∈ Ioo y z)
    (hcont : ContinuousOn f (Icc x z))
    (hderiv : ∀ t ∈ Ioo x z, HasDerivAt f (d t) t)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0)
    (hfactor : ∀ t, Q t = A * (t - u) * (t - v))
    (hdpos : ∀ t ∈ Ioo x z, 0 < Q t → 0 < d t)
    (hdneg : ∀ t ∈ Ioo x z, Q t < 0 → d t < 0) :
    (∀ t ∈ Ioo x y, 0 < f t) ∧ (∀ t ∈ Ioo y z, f t < 0) := by
  have hxu : x < u := hu.1
  have huy : u < y := hu.2
  have hyv : y < v := hv.1
  have hvz : v < z := hv.2
  have hu_z : u ≤ z := (huy.trans hyz).le
  have hx_v : x ≤ v := (hxy.trans hyv).le
  have hmem_sub : ∀ {a b : ℝ}, x ≤ a → b ≤ z →
      ∀ t ∈ Ioo a b, t ∈ Ioo x z := by
    intro a b ha hb t ht
    constructor <;> linarith [ht.1, ht.2]
  have hcont_sub : ∀ {a b : ℝ}, x ≤ a → b ≤ z → ContinuousOn f (Icc a b) := by
    intro a b ha hb
    apply hcont.mono
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hderiv_sub : ∀ {a b : ℝ}, x ≤ a → b ≤ z →
      ∀ t ∈ Ioo a b, HasDerivAt f (d t) t := by
    intro a b ha hb t ht
    exact hderiv t (hmem_sub ha hb t ht)
  have hQpos_xu : ∀ t ∈ Ioo x u, 0 < Q t := by
    intro t ht
    rw [hfactor t]
    have htu : t - u < 0 := sub_neg.mpr ht.2
    have htv : t - v < 0 := sub_neg.mpr (ht.2.trans (huy.trans hyv))
    simpa only [mul_assoc] using mul_pos hA (mul_pos_of_neg_of_neg htu htv)
  have hQneg_uy : ∀ t ∈ Ioo u y, Q t < 0 := by
    intro t ht
    rw [hfactor t]
    exact mul_neg_of_pos_of_neg (mul_pos hA (sub_pos.mpr ht.1))
      (sub_neg.mpr (ht.2.trans hyv))
  have hQneg_yv : ∀ t ∈ Ioo y v, Q t < 0 := by
    intro t ht
    rw [hfactor t]
    exact mul_neg_of_pos_of_neg (mul_pos hA (sub_pos.mpr (huy.trans ht.1)))
      (sub_neg.mpr ht.2)
  have hQpos_vz : ∀ t ∈ Ioo v z, 0 < Q t := by
    intro t ht
    rw [hfactor t]
    exact mul_pos (mul_pos hA (sub_pos.mpr ((huy.trans hyv).trans ht.1)))
      (sub_pos.mpr ht.1)
  have hdpos_xu : ∀ t ∈ Ioo x u, 0 < d t := by
    intro t ht
    exact hdpos t (hmem_sub (a := x) (b := u) le_rfl hu_z t ht) (hQpos_xu t ht)
  have hdneg_uy : ∀ t ∈ Ioo u y, d t < 0 := by
    intro t ht
    exact hdneg t (hmem_sub (a := u) (b := y) hxu.le hyz.le t ht) (hQneg_uy t ht)
  have hdneg_yv : ∀ t ∈ Ioo y v, d t < 0 := by
    intro t ht
    exact hdneg t (hmem_sub (a := y) (b := v) hxy.le hvz.le t ht) (hQneg_yv t ht)
  have hdpos_vz : ∀ t ∈ Ioo v z, 0 < d t := by
    intro t ht
    exact hdpos t (hmem_sub (a := v) (b := z) hx_v le_rfl t ht) (hQpos_vz t ht)
  have hmono_xu : StrictMonoOn f (Icc x u) :=
    strictMonoOn_Icc_of_hasDerivAt_pos hxu
      (hcont_sub (a := x) (b := u) le_rfl hu_z)
      (hderiv_sub (a := x) (b := u) le_rfl hu_z) hdpos_xu
  have hanti_uy : StrictAntiOn f (Icc u y) :=
    strictAntiOn_Icc_of_hasDerivAt_neg_aux huy
      (hcont_sub (a := u) (b := y) hxu.le hyz.le)
      (hderiv_sub (a := u) (b := y) hxu.le hyz.le) hdneg_uy
  have hanti_yv : StrictAntiOn f (Icc y v) :=
    strictAntiOn_Icc_of_hasDerivAt_neg_aux hyv
      (hcont_sub (a := y) (b := v) hxy.le hvz.le)
      (hderiv_sub (a := y) (b := v) hxy.le hvz.le) hdneg_yv
  have hmono_vz : StrictMonoOn f (Icc v z) :=
    strictMonoOn_Icc_of_hasDerivAt_pos hvz
      (hcont_sub (a := v) (b := z) hx_v le_rfl)
      (hderiv_sub (a := v) (b := z) hx_v le_rfl) hdpos_vz
  constructor
  · intro t ht
    by_cases htu : t ≤ u
    · have hlt := hmono_xu (left_mem_Icc.mpr hxu.le)
        (show t ∈ Icc x u from ⟨ht.1.le, htu⟩) ht.1
      rw [hx] at hlt
      exact hlt
    · have hut : u < t := lt_of_not_ge htu
      have hlt := hanti_uy (show t ∈ Icc u y from ⟨hut.le, ht.2.le⟩)
        (right_mem_Icc.mpr huy.le) ht.2
      rw [hy] at hlt
      exact hlt
  · intro t ht
    by_cases htv : t ≤ v
    · have hlt := hanti_yv (left_mem_Icc.mpr hyv.le)
        (show t ∈ Icc y v from ⟨ht.1.le, htv⟩) ht.1
      rw [hy] at hlt
      exact hlt
    · have hvt : v < t := lt_of_not_ge htv
      have hlt := hmono_vz (show t ∈ Icc v z from ⟨hvt.le, ht.2.le⟩)
        (right_mem_Icc.mpr hvz.le) ht.2
      rw [hz] at hlt
      exact hlt

/-- **Displacement interlacing for three middle fixed points.**  Between the
first two the own-reference map is strictly below the diagonal; between the
last two it is strictly above it.  No transversality assumption is needed. -/
theorem stockOwnNext_sub_self_interlaces_three_ordered_middleFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z) :
    (∀ t ∈ Ioo x y, stockOwnNext γh ζ γr η β t - t < 0) ∧
      (∀ t ∈ Ioo y z, 0 < stockOwnNext γh ζ γr η β t - t) := by
  let f : ℝ → ℝ := fun t => stockOwnPhi γh ζ γr η β t
  let d : ℝ → ℝ := fun t => stockOwnMiddlePhiDeriv γh ζ γr η β t
  obtain ⟨u, hu, hdu, huQ⟩ :=
    exists_stockOwnMiddlePhiDeriv_eq_zero_between_two_middleFixedPoint
      hγh hθ hγr hxy hx hy
  obtain ⟨v, hv, hdv, hvQ⟩ :=
    exists_stockOwnMiddlePhiDeriv_eq_zero_between_two_middleFixedPoint
      hγh hθ hγr hyz hy hz
  have huv : u < v := hu.2.trans hv.1
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)
  have hA : 0 < β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) :=
    mul_pos hβ hD
  have huQ' : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * u ^ 2 +
      (-(β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * u +
        Real.log 2 * stockUseLoss γh ζ γr η = 0 := by
    unfold stockOwnFoldQuad at huQ
    linear_combination huQ
  have hvQ' : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * v ^ 2 +
      (-(β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * v +
        Real.log 2 * stockUseLoss γh ζ γr η = 0 := by
    unfold stockOwnFoldQuad at hvQ
    linear_combination hvQ
  have hfactor (t : ℝ) : stockOwnFoldQuad γh ζ γr η β t =
      (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * (t - u) * (t - v) := by
    calc
      stockOwnFoldQuad γh ζ γr η β t =
          β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * t ^ 2 +
            (-(β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) * t +
              Real.log 2 * stockUseLoss γh ζ γr η := by
                unfold stockOwnFoldQuad
                ring
      _ = (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) *
          (t - u) * (t - v) :=
        quadratic_eq_mul_of_two_roots
          (A := β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
          (B := -(β + Real.log 2) *
            (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
          (C := Real.log 2 * stockUseLoss γh ζ γr η) hA.ne' huv.ne huQ' hvQ' t
  have hxb := stockOwnFixedPoint_bounds hx.1
  have hyb := stockOwnFixedPoint_bounds hy.1
  have hzb := stockOwnFixedPoint_bounds hz.1
  have hcont : ContinuousOn f (Icc x z) := by
    simpa only [f] using
      (stockOwnPhi_continuousOn (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
        hγh.le hγr.le hxb.1 hzb.2)
  have href_strictMono : StrictMonoOn (fun t => stockOwnRef γh ζ γr η t) (Icc 0 1) :=
    stockOwnRef_strictMonoOn hγh hθ hγr
  have hmiddle : ∀ t ∈ Ioo x z,
      stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
        stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hzb.2
    have hxt : stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t :=
      href_strictMono ⟨hxb.1.le, hxb.2.le⟩ ⟨ht0.le, ht1.le⟩ ht.1
    have htz : stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η z :=
      href_strictMono ⟨ht0.le, ht1.le⟩ ⟨hzb.1.le, hzb.2.le⟩ ht.2
    exact ⟨hx.2.1.trans hxt, htz.trans hz.2.2⟩
  have hderiv : ∀ t ∈ Ioo x z, HasDerivAt f (d t) t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hzb.2
    simpa only [f, d] using
      (hasDerivAt_stockOwnPhi_x_of_between' (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) hγh.le hγr.le ht0 ht1
        (hmiddle t ht).1 (hmiddle t ht).2)
  have hxφ : f x = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx.1
  have hyφ : f y = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy.1
  have hzφ : f z = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hzb.1 hzb.2).1 hz.1
  have hdpos : ∀ t ∈ Ioo x z,
      0 < stockOwnFoldQuad γh ζ γr η β t → 0 < d t := by
    intro t ht hQt
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hzb.2
    have hden := stockOwnFoldQuadDen_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      hγh.le hγr.le ht0 ht1
    have hid := stockOwnFoldQuad_eq_den_mul_deriv (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (x := t) hγh.le hγr.le ht0 ht1
    change 0 < stockOwnMiddlePhiDeriv γh ζ γr η β t
    by_contra! hd
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hden.le hd
    rw [← hid] at hnonpos
    linarith
  have hdneg : ∀ t ∈ Ioo x z,
      stockOwnFoldQuad γh ζ γr η β t < 0 → d t < 0 := by
    intro t ht hQt
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hzb.2
    have hden := stockOwnFoldQuadDen_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      hγh.le hγr.le ht0 ht1
    have hid := stockOwnFoldQuad_eq_den_mul_deriv (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (x := t) hγh.le hγr.le ht0 ht1
    change stockOwnMiddlePhiDeriv γh ζ γr η β t < 0
    by_contra! hd
    have hnonneg := mul_nonneg hden.le hd
    rw [← hid] at hnonneg
    linarith
  have hphi := pos_on_left_gap_and_neg_on_right_gap_of_deriv_quadratic
    (f := f) (d := d) (Q := fun t => stockOwnFoldQuad γh ζ γr η β t)
    (A := β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
    (x := x) (y := y) (z := z) (u := u) (v := v)
    hA hxy hyz hu hv hcont hderiv hxφ hyφ hzφ hfactor hdpos hdneg
  constructor
  · intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    have hnext : stockOwnNext γh ζ γr η β t < t :=
      (stockOwnPhi_pos_iff_stockOwnNext_lt (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) ht0 ht1).1 (by simpa only [f] using hphi.1 t ht)
    linarith
  · intro t ht
    have ht0 : 0 < t := hyb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hzb.2
    have hnext : t < stockOwnNext γh ζ γr η β t :=
      (stockOwnPhi_neg_iff_lt_stockOwnNext (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) ht0 ht1).1 (by simpa only [f] using hphi.2 t ht)
    linarith

end SafeAgents.StockChain.OwnFixedPoint.DisplacementInterlacing
