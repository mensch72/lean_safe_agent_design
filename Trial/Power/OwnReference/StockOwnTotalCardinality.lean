import Trial.Power.OwnReference.StockOwnTotalBoundary
import Trial.Power.OwnReference.StockOwnIntermediateExample
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

/-!
# Sharp total multiplicity of general-strength own-reference fixed points

The middle-regime derivative has the sign of an upward quadratic.  Together
with the positive derivative in the two outer regimes and the boundary
characterisations, this gives at most three fixed points.  The argument also
covers fixed points on either kink boundary.  The explicit intermediate
three-fixed-point example shows that the bound is sharp.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.TotalCardinality

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.TotalMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.TotalBoundary
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.IntermediateRegime
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-- A reference level strictly between its values at two ordered points has a
root strictly between those points. -/
theorem exists_stockOwnRef_eq_of_lt_of_lt
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {a b k : ℝ} (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (ha_ref : stockOwnRef γh ζ γr η a < k)
    (hb_ref : k < stockOwnRef γh ζ γr η b) :
    ∃ x ∈ Ioo a b, stockOwnRef γh ζ γr η x = k := by
  have hcont : ContinuousOn (stockOwnRef γh ζ γr η) (Icc a b) :=
    (stockOwnRef_continuousOn hγh hγr).mono (Icc_subset_Icc ha hb)
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Ioo hab.le hcont ⟨ha_ref, hb_ref⟩
  exact ⟨x, hx, hxr⟩

/-- After a low fixed point and before a fixed point above the use reference,
the use threshold has nonnegative `stockOwnPhi`.  Equality at the threshold is
allowed, which is essential for a fixed point on the kink. -/
theorem exists_useThreshold_of_fixedPoint_of_fixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {β l y : ℝ} (hly : l < y)
    (hl : stockOwnFixedPoint γh ζ γr η β l)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hlref : stockOwnRef γh ζ γr η l ≤ stockUseAfter γr)
    (hyref : stockUseAfter γr < stockOwnRef γh ζ γr η y) :
    ∃ a : ℝ, l ≤ a ∧ a < y ∧ stockOwnRef γh ζ γr η a = stockUseAfter γr ∧
      0 ≤ stockOwnPhi γh ζ γr η β a := by
  have hlb := stockOwnFixedPoint_bounds hl
  have hyb := stockOwnFixedPoint_bounds hy
  by_cases heq : stockOwnRef γh ζ γr η l = stockUseAfter γr
  · refine ⟨l, le_rfl, hly, heq, ?_⟩
    rw [(stockOwnFixedPoint_iff_phi hlb.1 hlb.2).1 hl]
  · have hlt : stockOwnRef γh ζ γr η l < stockUseAfter γr :=
      lt_of_le_of_ne hlref heq
    obtain ⟨a, ha, haref⟩ := exists_stockOwnRef_eq_of_lt_of_lt
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) hγh.le hγr.le hly
      hlb.1.le hyb.2.le hlt hyref
    refine ⟨a, ha.1.le, ha.2, haref, ?_⟩
    have ha0 : 0 < a := hlb.1.trans ha.1
    have ha1 : a < 1 := ha.2.trans hyb.2
    have hcont : ContinuousOn (fun t => stockOwnPhi γh ζ γr η β t) (Icc l a) :=
      stockOwnPhi_continuousOn hγh.le hγr.le hlb.1 ha1
    have hderiv : ∀ t ∈ Ioo l a,
        HasDerivAt (fun u => stockOwnPhi γh ζ γr η β u) (1 / (1 - t) + 1 / t) t := by
      intro t ht
      have ht0 : 0 < t := hlb.1.trans ht.1
      have ht1 : t < 1 := ht.2.trans ha1
      have htref : stockOwnRef γh ζ γr η t < stockUseAfter γr := by
        have hm := stockOwnRef_strictMonoOn hγh hθ hγr
          (show t ∈ Icc (0 : ℝ) 1 from ⟨ht0.le, ht1.le⟩)
          (show a ∈ Icc (0 : ℝ) 1 from ⟨ha0.le, ha1.le⟩) ht.2
        change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η a at hm
        rwa [haref] at hm
      exact hasDerivAt_stockOwnPhi_x_of_ref_lt_use hγh.le hγr.le
        (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le ht0 ht1 htref
    have hdpos : ∀ t ∈ Ioo l a, 0 < 1 / (1 - t) + 1 / t := by
      intro t ht
      have ht0 : 0 < t := hlb.1.trans ht.1
      have ht1 : t < 1 := ht.2.trans ha1
      positivity
    have hmono : StrictMonoOn (fun t => stockOwnPhi γh ζ γr η β t) (Icc l a) :=
      strictMonoOn_Icc_of_hasDerivAt_pos ha.1 hcont hderiv hdpos
    have hltphi := hmono (left_mem_Icc.mpr ha.1.le) (right_mem_Icc.mpr ha.1.le) ha.1
    change stockOwnPhi γh ζ γr η β l < stockOwnPhi γh ζ γr η β a at hltphi
    rw [(stockOwnFixedPoint_iff_phi hlb.1 hlb.2).1 hl] at hltphi
    exact hltphi.le

/-- Before a high fixed point and after a fixed point below the hold reference,
the hold threshold has nonpositive `stockOwnPhi`.  Equality at the threshold is
allowed, which is essential for a fixed point on the kink. -/
theorem exists_holdThreshold_of_fixedPoint_of_fixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {β z h : ℝ} (hzh : z < h)
    (hz : stockOwnFixedPoint γh ζ γr η β z)
    (hh : stockOwnFixedPoint γh ζ γr η β h)
    (hzref : stockOwnRef γh ζ γr η z < stockHoldAfter γh ζ γr η)
    (hhref : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η h) :
    ∃ b : ℝ, z < b ∧ b ≤ h ∧ stockOwnRef γh ζ γr η b = stockHoldAfter γh ζ γr η ∧
      stockOwnPhi γh ζ γr η β b ≤ 0 := by
  have hzb := stockOwnFixedPoint_bounds hz
  have hhb := stockOwnFixedPoint_bounds hh
  by_cases heq : stockOwnRef γh ζ γr η h = stockHoldAfter γh ζ γr η
  · refine ⟨h, hzh, le_rfl, heq, ?_⟩
    rw [(stockOwnFixedPoint_iff_phi hhb.1 hhb.2).1 hh]
  · have hlt : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η h :=
      lt_of_le_of_ne hhref (Ne.symm heq)
    obtain ⟨b, hb, hbref⟩ := exists_stockOwnRef_eq_of_lt_of_lt
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) hγh.le hγr.le hzh
      hzb.1.le hhb.2.le hzref hlt
    refine ⟨b, hb.1, hb.2.le, hbref, ?_⟩
    have hb0 : 0 < b := hzb.1.trans hb.1
    have hb1 : b < 1 := hb.2.trans hhb.2
    have hcont : ContinuousOn (fun t => stockOwnPhi γh ζ γr η β t) (Icc b h) :=
      stockOwnPhi_continuousOn hγh.le hγr.le hb0 hhb.2
    have hderiv : ∀ t ∈ Ioo b h,
        HasDerivAt (fun u => stockOwnPhi γh ζ γr η β u) (1 / (1 - t) + 1 / t) t := by
      intro t ht
      have ht0 : 0 < t := hb0.trans ht.1
      have ht1 : t < 1 := ht.2.trans hhb.2
      have htref : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η t := by
        have hm := stockOwnRef_strictMonoOn hγh hθ hγr
          (show b ∈ Icc (0 : ℝ) 1 from ⟨hb0.le, hb1.le⟩)
          (show t ∈ Icc (0 : ℝ) 1 from ⟨ht0.le, ht1.le⟩) ht.1
        change stockOwnRef γh ζ γr η b < stockOwnRef γh ζ γr η t at hm
        rwa [hbref] at hm
      exact hasDerivAt_stockOwnPhi_x_of_hold_lt_ref hγh.le hγr.le
        (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le ht0 ht1 htref
    have hdpos : ∀ t ∈ Ioo b h, 0 < 1 / (1 - t) + 1 / t := by
      intro t ht
      have ht0 : 0 < t := hb0.trans ht.1
      have ht1 : t < 1 := ht.2.trans hhb.2
      positivity
    have hmono : StrictMonoOn (fun t => stockOwnPhi γh ζ γr η β t) (Icc b h) :=
      strictMonoOn_Icc_of_hasDerivAt_pos hb.2 hcont hderiv hdpos
    have hltphi := hmono (left_mem_Icc.mpr hb.2.le) (right_mem_Icc.mpr hb.2.le) hb.2
    change stockOwnPhi γh ζ γr η β b < stockOwnPhi γh ζ γr η β h at hltphi
    rw [(stockOwnFixedPoint_iff_phi hhb.1 hhb.2).1 hh] at hltphi
    exact hltphi.le

/-- Nonpositive-right-endpoint version of the three-root quadratic obstruction.
If the right endpoint is itself a root, the nonnegative-left-endpoint theorem
applies to the last three roots instead. -/
theorem false_of_three_ordered_roots_of_nonpos_right_of_deriv_quadratic
    {f d : ℝ → ℝ} {A B C y z w b : ℝ}
    (hA : 0 < A) (hyz : y < z) (hzw : z < w) (hwb : w < b)
    (hcont : ContinuousOn f (Icc y b))
    (hderiv : ∀ t ∈ Ioo y b, HasDerivAt f (d t) t)
    (hb : f b ≤ 0) (hy : f y = 0) (hz : f z = 0) (hw : f w = 0)
    (hdzero : ∀ t ∈ Ioo y b, d t = 0 → A * t ^ 2 + B * t + C = 0)
    (hdpos : ∀ t ∈ Ioo y b, 0 < A * t ^ 2 + B * t + C → 0 < d t) : False := by
  by_cases hb0 : f b = 0
  · exact false_of_three_ordered_roots_of_nonneg_left_of_deriv_quadratic
      (f := f) (d := d) (A := A) (B := B) (C := C)
      (a := y) (y := z) (z := w) (w := b) hA hyz hzw hwb hcont hderiv
      (by rw [hy]) hz hw hb0 hdzero hdpos
  · exact false_of_three_ordered_roots_of_neg_right_of_deriv_quadratic
      hA hyz hzw hwb hcont hderiv (lt_of_le_of_ne hb hb0) hy hz hw hdzero hdpos

/-- Nonpositive-right-endpoint version of the two-root quadratic obstruction.
If the right endpoint is itself a root, there are three roots to which the
nonnegative-left-endpoint theorem applies. -/
theorem false_of_two_ordered_roots_of_nonneg_left_nonpos_right_of_deriv_quadratic
    {f d : ℝ → ℝ} {A B C a y z b : ℝ}
    (hA : 0 < A) (hay : a < y) (hyz : y < z) (hzb : z < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (ha : 0 ≤ f a) (hb : f b ≤ 0) (hy : f y = 0) (hz : f z = 0)
    (hdzero : ∀ t ∈ Ioo a b, d t = 0 → A * t ^ 2 + B * t + C = 0)
    (hdpos : ∀ t ∈ Ioo a b, 0 < A * t ^ 2 + B * t + C → 0 < d t) : False := by
  by_cases hb0 : f b = 0
  · exact false_of_three_ordered_roots_of_nonneg_left_of_deriv_quadratic
      (f := f) (d := d) (A := A) (B := B) (C := C)
      (a := a) (y := y) (z := z) (w := b) hA hay hyz hzb hcont hderiv
      ha hy hz hb0 hdzero hdpos
  · exact false_of_two_ordered_roots_of_nonneg_left_neg_right_of_deriv_quadratic
      hA hay hyz hzb hcont hderiv ha (lt_of_le_of_ne hb hb0) hy hz hdzero hdpos

/-- Four strictly ordered fixed points are impossible at positive discounting
and positive strength.  The first and last points may lie on a kink boundary. -/
theorem false_of_four_ordered_stockOwnFixedPoint_of_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    {x y z w : ℝ} (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z)
    (hw : stockOwnFixedPoint γh ζ γr η β w) : False := by
  have hxb := stockOwnFixedPoint_bounds hx
  have hyb := stockOwnFixedPoint_bounds hy
  have hzb := stockOwnFixedPoint_bounds hz
  have hwb := stockOwnFixedPoint_bounds hw
  have hylow : stockUseAfter γr < stockOwnRef γh ζ γr η y :=
    use_lt_ref_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ.le hxy hx hy
  have hzlow : stockUseAfter γr < stockOwnRef γh ζ γr η z :=
    use_lt_ref_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ.le (hxy.trans hyz) hx hz
  have hwlow : stockUseAfter γr < stockOwnRef γh ζ γr η w :=
    use_lt_ref_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ.le ((hxy.trans hyz).trans hzw) hx hw
  have hxhigh : stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η :=
    ref_lt_hold_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ.le (hxy.trans (hyz.trans hzw)) hx hw
  have hyhigh : stockOwnRef γh ζ γr η y < stockHoldAfter γh ζ γr η :=
    ref_lt_hold_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ.le (hyz.trans hzw) hy hw
  have hzhigh : stockOwnRef γh ζ γr η z < stockHoldAfter γh ζ γr η :=
    ref_lt_hold_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
      hγh hθ hγr.le hβ.le hzw hz hw
  let f : ℝ → ℝ := fun t => stockOwnPhi γh ζ γr η β t
  let d : ℝ → ℝ := fun t => stockOwnMiddlePhiDeriv γh ζ γr η β t
  let A : ℝ := β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)
  let B : ℝ := -(β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)
  let C : ℝ := Real.log 2 * stockUseLoss γh ζ γr η
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos hβ (sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr))
  have hroot : ∀ {t : ℝ}, stockOwnFixedPoint γh ζ γr η β t → f t = 0 := by
    intro t ht
    have htb := stockOwnFixedPoint_bounds ht
    simpa only [f] using (stockOwnFixedPoint_iff_phi htb.1 htb.2).1 ht
  have hcont : ∀ {a b : ℝ}, 0 < a → b < 1 → ContinuousOn f (Icc a b) := by
    intro a b ha hb
    simpa only [f] using
      (stockOwnPhi_continuousOn (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
        hγh.le hγr.le ha hb)
  have hderiv : ∀ {a b : ℝ}, 0 < a → b < 1 →
      (∀ t ∈ Ioo a b, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
        stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η) →
      ∀ t ∈ Ioo a b, HasDerivAt f (d t) t := by
    intro a b ha hb hm t ht
    have ht0 : 0 < t := ha.trans ht.1
    have ht1 : t < 1 := ht.2.trans hb
    simpa only [f, d] using
      (hasDerivAt_stockOwnPhi_x_of_between' (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) hγh.le hγr.le ht0 ht1 (hm t ht).1 (hm t ht).2)
  have hdzero : ∀ {a b : ℝ}, 0 < a → b < 1 →
      ∀ t ∈ Ioo a b, d t = 0 → A * t ^ 2 + B * t + C = 0 := by
    intro a b ha hb t ht hdt
    have ht0 : 0 < t := ha.trans ht.1
    have ht1 : t < 1 := ht.2.trans hb
    have hdt' : stockOwnMiddlePhiDeriv γh ζ γr η β t = 0 := by
      simpa only [d] using hdt
    have hzero := stockOwnMiddleQuad_eq_zero_of_stockOwnMiddlePhiDeriv_eq_zero
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) hγh.le hγr.le ht0 ht1 hdt'
    dsimp [A, B, C]
    convert hzero using 1; ring
  have hdpos : ∀ {a b : ℝ}, 0 < a → b < 1 →
      ∀ t ∈ Ioo a b, 0 < A * t ^ 2 + B * t + C → 0 < d t := by
    intro a b ha hb t ht hQ
    have ht0 : 0 < t := ha.trans ht.1
    have ht1 : t < 1 := ht.2.trans hb
    have hpos : 0 < stockOwnMiddlePhiDeriv γh ζ γr η β t := by
      apply stockOwnMiddlePhiDeriv_pos_of_quadratic_pos hγh hθ hγr ht0 ht1
      dsimp [A, B, C] at hQ
      convert hQ using 1; ring
    simpa only [d] using hpos
  have href_strictMono : StrictMonoOn (fun t => stockOwnRef γh ζ γr η t) (Icc 0 1) :=
    stockOwnRef_strictMonoOn hγh hθ hγr
  by_cases hxlow : stockOwnRef γh ζ γr η x ≤ stockUseAfter γr
  · by_cases hwhigh : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η w
    · obtain ⟨a, hxa, hay, haref, haφ⟩ :=
        exists_useThreshold_of_fixedPoint_of_fixedPoint hγh hθ hγr hxy hx hy hxlow hylow
      obtain ⟨b, hzb', hbw, hbref, hbφ⟩ :=
        exists_holdThreshold_of_fixedPoint_of_fixedPoint hγh hθ hγr hzw hz hw hzhigh hwhigh
      have ha0 : 0 < a := hxb.1.trans_le hxa
      have hb1 : b < 1 := hbw.trans_lt hwb.2
      have hab : a < b := hay.trans (hyz.trans hzb')
      have hm : ∀ t ∈ Ioo a b, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
          stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
        intro t ht
        have ht0 : 0 < t := ha0.trans ht.1
        have ht1 : t < 1 := ht.2.trans hb1
        have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, by linarith⟩
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb1.le⟩
        constructor
        · have hmref := href_strictMono ha_mem ht_mem ht.1
          change stockOwnRef γh ζ γr η a < stockOwnRef γh ζ γr η t at hmref
          rwa [haref] at hmref
        · have hmref := href_strictMono ht_mem hb_mem ht.2
          change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η b at hmref
          rwa [hbref] at hmref
      change 0 ≤ f a at haφ
      change f b ≤ 0 at hbφ
      exact false_of_two_ordered_roots_of_nonneg_left_nonpos_right_of_deriv_quadratic
        (f := f) (d := d) (A := A) (B := B) (C := C) (a := a) (y := y) (z := z) (b := b)
        hA hay hyz hzb' (hcont ha0 hb1) (hderiv ha0 hb1 hm) haφ hbφ
        (hroot hy) (hroot hz) (hdzero ha0 hb1) (hdpos ha0 hb1)
    · have hwmid : stockGeneralMiddleFixedPoint γh ζ γr η β w :=
        ⟨hw, hwlow, lt_of_not_ge hwhigh⟩
      obtain ⟨a, hxa, hay, haref, haφ⟩ :=
        exists_useThreshold_of_fixedPoint_of_fixedPoint hγh hθ hγr hxy hx hy hxlow hylow
      have ha0 : 0 < a := hxb.1.trans_le hxa
      have hm : ∀ t ∈ Ioo a w, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
          stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
        intro t ht
        have ht0 : 0 < t := ha0.trans ht.1
        have ht1 : t < 1 := ht.2.trans hwb.2
        have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, by linarith [ht.2, hwb.2]⟩
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        have hw_mem : w ∈ Icc (0 : ℝ) 1 := ⟨hwb.1.le, hwb.2.le⟩
        constructor
        · have hmref := href_strictMono ha_mem ht_mem ht.1
          change stockOwnRef γh ζ γr η a < stockOwnRef γh ζ γr η t at hmref
          rwa [haref] at hmref
        · have hmref := href_strictMono ht_mem hw_mem ht.2
          change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η w at hmref
          exact hmref.trans hwmid.2.2
      change 0 ≤ f a at haφ
      exact false_of_three_ordered_roots_of_nonneg_left_of_deriv_quadratic
        (f := f) (d := d) (A := A) (B := B) (C := C) (a := a) (y := y) (z := z) (w := w)
        hA hay hyz hzw (hcont ha0 hwb.2) (hderiv ha0 hwb.2 hm) haφ
        (hroot hy) (hroot hz) (hroot hw) (hdzero ha0 hwb.2) (hdpos ha0 hwb.2)
  · have hxlow' : stockUseAfter γr < stockOwnRef γh ζ γr η x := lt_of_not_ge hxlow
    by_cases hwhigh : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η w
    · obtain ⟨b, hzb', hbw, hbref, hbφ⟩ :=
        exists_holdThreshold_of_fixedPoint_of_fixedPoint hγh hθ hγr hzw hz hw hzhigh hwhigh
      have hb0 : 0 < b := hzb.1.trans hzb'
      have hb1 : b < 1 := hbw.trans_lt hwb.2
      have hxb' : x < b := (hxy.trans hyz).trans hzb'
      have hm : ∀ t ∈ Ioo x b, stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
          stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
        intro t ht
        have ht0 : 0 < t := hxb.1.trans ht.1
        have ht1 : t < 1 := ht.2.trans hb1
        have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hxb.1.le, hxb.2.le⟩
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb0.le, hb1.le⟩
        constructor
        · have hmref := href_strictMono hx_mem ht_mem ht.1
          change stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t at hmref
          exact hxlow'.trans hmref
        · have hmref := href_strictMono ht_mem hb_mem ht.2
          change stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η b at hmref
          rwa [hbref] at hmref
      change f b ≤ 0 at hbφ
      exact false_of_three_ordered_roots_of_nonpos_right_of_deriv_quadratic
        (f := f) (d := d) (A := A) (B := B) (C := C) (y := x) (z := y) (w := z) (b := b)
        hA hxy hyz hzb' (hcont hxb.1 hb1) (hderiv hxb.1 hb1 hm) hbφ
        (hroot hx) (hroot hy) (hroot hz) (hdzero hxb.1 hb1) (hdpos hxb.1 hb1)
    · have hxmid : stockGeneralMiddleFixedPoint γh ζ γr η β x := ⟨hx, hxlow', hxhigh⟩
      have hymid : stockGeneralMiddleFixedPoint γh ζ γr η β y := ⟨hy, hylow, hyhigh⟩
      have hzmid : stockGeneralMiddleFixedPoint γh ζ γr η β z := ⟨hz, hzlow, hzhigh⟩
      have hwmid : stockGeneralMiddleFixedPoint γh ζ γr η β w :=
        ⟨hw, hwlow, lt_of_not_ge hwhigh⟩
      exact false_of_four_ordered_stockGeneralMiddleFixedPoint
        hγh hθ hγr hβ hxy hyz hzw hxmid hymid hzmid hwmid

/-- Four strictly ordered fixed points are impossible for arbitrary nonnegative
robot discounting and strength.  The degenerate cases are unique already. -/
theorem false_of_four_ordered_stockOwnFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z w : ℝ} (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z)
    (hw : stockOwnFixedPoint γh ζ γr η β w) : False := by
  by_cases hγr0 : γr = 0
  · subst γr
    exact hxy.ne (stockOwnFixedPoint_zero_discount_unique hγh hθ hx hy)
  by_cases hβ0 : β = 0
  · subst β
    have hxhalf := (stockOwnFixedPoint_zero_beta_iff γh ζ γr η x).1 hx
    have hyhalf := (stockOwnFixedPoint_zero_beta_iff γh ζ γr η y).1 hy
    exact hxy.ne (hxhalf.trans hyhalf.symm)
  exact false_of_four_ordered_stockOwnFixedPoint_of_pos hγh hθ
    (lt_of_le_of_ne hγr (Ne.symm hγr0)) (lt_of_le_of_ne hβ (Ne.symm hβ0))
    hxy hyz hzw hx hy hz hw

/-- A set of reals with no four strictly ordered members has at most three
members.  Sorting a four-element subset supplies the ordered contradiction. -/
theorem encard_le_three_of_false_of_four_ordered {s : Set ℝ}
    (h : ∀ x y z w : ℝ, x < y → y < z → z < w →
      x ∈ s → y ∈ s → z ∈ s → w ∈ s → False) : s.encard ≤ 3 := by
  classical
  by_contra! hs
  have h4 : (4 : ℕ∞) ≤ s.encard := by
    have h := (ENat.natCast_add_one_le_iff (m := 3) (n := s.encard)).2 hs
    norm_num at h
    exact h
  obtain ⟨t, hts, htcard⟩ := Set.exists_subset_encard_eq h4
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  have hcard : htfin.toFinset.card = 4 := by
    exact_mod_cast (htcard.symm.trans htfin.encard_eq_coe_toFinset_card).symm
  let e := htfin.toFinset.orderEmbOfFin hcard
  have he_mem (i : Fin 4) : e i ∈ t := by
    rw [← htfin.mem_toFinset]
    simpa only [e] using (Finset.orderEmbOfFin_mem htfin.toFinset hcard i)
  apply h (e 0) (e 1) (e 2) (e 3)
  · exact e.strictMono (by norm_num)
  · exact e.strictMono (by norm_num)
  · exact e.strictMono (by norm_num)
  · exact hts (he_mem 0)
  · exact hts (he_mem 1)
  · exact hts (he_mem 2)
  · exact hts (he_mem 3)

/-- The set of scalar own-reference fixed points. -/
def stockOwnFixedPoints (γh ζ γr η β : ℝ) : Set ℝ :=
  {x | stockOwnFixedPoint γh ζ γr η β x}

/-- **Sharp total multiplicity bound:** there are at most three own-reference
fixed points for all positive stock parameters, nonnegative robot discounting,
and nonnegative strength. -/
theorem encard_stockOwnFixedPoints_le_three
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    (stockOwnFixedPoints γh ζ γr η β).encard ≤ 3 := by
  apply encard_le_three_of_false_of_four_ordered
  intro x y z w hxy hyz hzw hx hy hz hw
  exact false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ hxy hyz hzw hx hy hz hw

/-- Every own-reference fixed point lies in `[1/2, 1]`. -/
theorem stockOwnFixedPoints_subset_Icc_half_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnFixedPoints γh ζ γr η β ⊆ Icc (1 / 2) 1 := by
  intro x hx
  exact ⟨stockOwnFixedPoint_ge_half hγh hθ hγr hβ hx,
    (stockOwnFixedPoint_bounds hx).2.le⟩

/-- Positive-parameter form of the total multiplicity bound. -/
theorem encard_stockOwnFixedPoints_le_three_of_pos
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    (stockOwnFixedPoints γh ζ γr η β).encard ≤ 3 :=
  encard_stockOwnFixedPoints_le_three hγh (div_pos hη hζ) hγr hβ

/-- The general fixed-point set is finite. -/
theorem finite_stockOwnFixedPoints
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    (stockOwnFixedPoints γh ζ γr η β).Finite :=
  Set.finite_of_encard_le_coe (encard_stockOwnFixedPoints_le_three hγh hθ hγr hβ)

/-- Natural-cardinality form of the total multiplicity bound. -/
theorem ncard_stockOwnFixedPoints_le_three
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    (stockOwnFixedPoints γh ζ γr η β).ncard ≤ 3 :=
  (Set.encard_le_coe_iff_finite_ncard_le.1
    (encard_stockOwnFixedPoints_le_three hγh hθ hγr hβ)).2

/-- The bound is sharp: the explicit intermediate example has exactly three
fixed points. -/
theorem encard_stockOwnFixedPoints_intermediate_example :
    (stockOwnFixedPoints 3 1 (9 / 5) 3 (2 * Real.log 2)).encard = 3 := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hβ : 0 ≤ 2 * Real.log 2 := by positivity
  apply le_antisymm
  · exact encard_stockOwnFixedPoints_le_three (by norm_num) (by norm_num) (by norm_num) hβ
  · obtain ⟨x, y, z, hx, hy, hz, hxhalf, hxu, hylo, hyu, hzlo, hzu⟩ :=
      exists_three_stockOwnFixedPoint_intermediate_example
    have hxy : x < y := by linarith
    have hxz : x < z := by linarith
    have hyz : y < z := by linarith
    have hsub : ({x, y, z} : Set ℝ) ⊆
        stockOwnFixedPoints 3 1 (9 / 5) 3 (2 * Real.log 2) := by
      intro w hw
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    have hcard : ({x, y, z} : Set ℝ).encard = 3 :=
      Set.encard_eq_three.2 ⟨x, y, z, hxy.ne, hxz.ne, hyz.ne, rfl⟩
    rw [← hcard]
    exact Set.encard_le_encard hsub

end SafeAgents.StockChain.OwnFixedPoint.TotalCardinality
