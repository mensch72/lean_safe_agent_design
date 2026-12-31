import Trial.Power.OwnReference.StockOwnMiddleCubicSeparation

/-!
# Critical-point localisation of the middle-regime cubic roots

At strength `2 * log 2`, three ordered middle-regime fixed points give three
ordered roots of the own-loss cubic.  Its two critical points interlace those
roots, yielding explicit sign-change brackets in both the own loss and the hold
probability.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Multiplicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicDiscriminant

variable {γh ζ γr η x y z : ℝ}

/-- The smaller critical point of `t ^ 3 + A * t ^ 2 + B * t + C`. -/
noncomputable def monicCubicLowerCriticalPoint (A B : ℝ) : ℝ :=
  (-A - Real.sqrt (A ^ 2 - 3 * B)) / 3

/-- The larger critical point of `t ^ 3 + A * t ^ 2 + B * t + C`. -/
noncomputable def monicCubicUpperCriticalPoint (A B : ℝ) : ℝ :=
  (-A + Real.sqrt (A ^ 2 - 3 * B)) / 3

/-- The derivative of a monic cubic factors through its two critical points
whenever the critical discriminant is nonnegative. -/
theorem monicCubicDeriv_eq_criticalPoint_factor {A B t : ℝ}
    (hA : 0 ≤ A ^ 2 - 3 * B) :
    3 * t ^ 2 + 2 * A * t + B =
      3 * (t - monicCubicLowerCriticalPoint A B) *
        (t - monicCubicUpperCriticalPoint A B) := by
  have hs : (Real.sqrt (A ^ 2 - 3 * B)) ^ 2 = A ^ 2 - 3 * B :=
    Real.sq_sqrt hA
  unfold monicCubicLowerCriticalPoint monicCubicUpperCriticalPoint
  ring_nf at hs ⊢
  nlinarith

/-- A monic cubic with three ordered roots is their product factorisation. -/
theorem monicCubic_eq_root_factor_of_three_ordered_roots
    {A B C u v w t : ℝ}
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (huv : u < v) (hvw : v < w) :
    t ^ 3 + A * t ^ 2 + B * t + C = (t - u) * (t - v) * (t - w) := by
  have huw : u < w := huv.trans hvw
  obtain ⟨hsum, hpair, hprod⟩ := monicCubic_vieta_of_three_distinct_roots
    hu hv hw huv.ne huw.ne hvw.ne
  have hA : A = -(u + v + w) := by linarith
  have hB : B = u * v + u * w + v * w := hpair.symm
  have hC : C = -(u * v * w) := by linarith
  rw [hA, hB, hC]
  ring

/-- The two critical points of a monic cubic with three ordered roots interlace
those roots.  In particular, three real roots force a positive critical
discriminant. -/
theorem monicCubic_criticalPoints_interlace_of_three_ordered_roots
    {A B C u v w : ℝ}
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (huv : u < v) (hvw : v < w) :
    0 < A ^ 2 - 3 * B ∧
      u < monicCubicLowerCriticalPoint A B ∧
      monicCubicLowerCriticalPoint A B < v ∧
      v < monicCubicUpperCriticalPoint A B ∧
      monicCubicUpperCriticalPoint A B < w := by
  have huw : u < w := huv.trans hvw
  have hs := monicCubic_deriv_signs_of_three_ordered_roots hu hv hw huv hvw
  have hdisc : 0 < A ^ 2 - 3 * B := by
    nlinarith [sq_nonneg (v + A / 3)]
  let l := monicCubicLowerCriticalPoint A B
  let r := monicCubicUpperCriticalPoint A B
  have hspos : 0 < Real.sqrt (A ^ 2 - 3 * B) := Real.sqrt_pos.mpr hdisc
  have hlr : l < r := by
    dsimp [l, r, monicCubicLowerCriticalPoint, monicCubicUpperCriticalPoint]
    linarith
  have hfactor (t : ℝ) : 3 * t ^ 2 + 2 * A * t + B =
      3 * (t - l) * (t - r) := by
    exact monicCubicDeriv_eq_criticalPoint_factor hdisc.le
  have hu' : 0 < 3 * (u - l) * (u - r) := by
    rw [← hfactor u]
    exact hs.1
  have hv' : 3 * (v - l) * (v - r) < 0 := by
    rw [← hfactor v]
    exact hs.2.1
  have hw' : 0 < 3 * (w - l) * (w - r) := by
    rw [← hfactor w]
    exact hs.2.2
  have outside {t : ℝ} (ht : 0 < 3 * (t - l) * (t - r)) : t < l ∨ r < t := by
    by_contra h
    push_neg at h
    have hp : (t - l) * (t - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.1) (sub_nonpos.mpr h.2)
    nlinarith
  have inside {t : ℝ} (ht : 3 * (t - l) * (t - r) < 0) : l < t ∧ t < r := by
    have hp : (t - l) * (t - r) < 0 := by nlinarith
    rcases mul_neg_iff.mp hp with h | h
    · exact ⟨sub_pos.mp h.1, sub_neg.mp h.2⟩
    · have htl : t < l := sub_neg.mp h.1
      have hrt : r < t := sub_pos.mp h.2
      linarith
  have hvinside : l < v ∧ v < r := inside hv'
  have hul : u < l := by
    rcases outside hu' with h | h
    · exact h
    · linarith [hvinside.2]
  have hrw : r < w := by
    rcases outside hw' with h | h
    · linarith [hvinside.1]
    · exact h
  change 0 < A ^ 2 - 3 * B ∧ u < l ∧ l < v ∧ v < r ∧ r < w
  exact ⟨hdisc, hul, hvinside.1, hvinside.2, hrw⟩

/-- At the two critical points, a monic cubic with three ordered roots has a
strictly positive local maximum and a strictly negative local minimum. -/
theorem monicCubic_criticalValues_signs_of_three_ordered_roots
    {A B C u v w : ℝ}
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (huv : u < v) (hvw : v < w) :
    0 < (monicCubicLowerCriticalPoint A B) ^ 3 +
        A * (monicCubicLowerCriticalPoint A B) ^ 2 +
        B * monicCubicLowerCriticalPoint A B + C ∧
      (monicCubicUpperCriticalPoint A B) ^ 3 +
        A * (monicCubicUpperCriticalPoint A B) ^ 2 +
        B * monicCubicUpperCriticalPoint A B + C < 0 := by
  have huw : u < w := huv.trans hvw
  have hi := monicCubic_criticalPoints_interlace_of_three_ordered_roots
    hu hv hw huv hvw
  have hfactor (t : ℝ) : t ^ 3 + A * t ^ 2 + B * t + C =
      (t - u) * (t - v) * (t - w) :=
    monicCubic_eq_root_factor_of_three_ordered_roots hu hv hw huv hvw
  rw [hfactor, hfactor]
  have hul : u < monicCubicLowerCriticalPoint A B := hi.2.1
  have hlv : monicCubicLowerCriticalPoint A B < v := hi.2.2.1
  have hvr : v < monicCubicUpperCriticalPoint A B := hi.2.2.2.1
  have hrw : monicCubicUpperCriticalPoint A B < w := hi.2.2.2.2
  constructor
  · have h₁ : 0 < monicCubicLowerCriticalPoint A B - u := sub_pos.mpr hul
    have h₂ : monicCubicLowerCriticalPoint A B - v < 0 := sub_neg.mpr hlv
    have h₃ : monicCubicLowerCriticalPoint A B - w < 0 :=
      sub_neg.mpr (hlv.trans (hvr.trans hrw))
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₁ h₂) h₃
  · have h₁ : 0 < monicCubicUpperCriticalPoint A B - u :=
      sub_pos.mpr (hul.trans (hlv.trans hvr))
    have h₂ : 0 < monicCubicUpperCriticalPoint A B - v := sub_pos.mpr hvr
    have h₃ : monicCubicUpperCriticalPoint A B - w < 0 := sub_neg.mpr hrw
    exact mul_neg_of_pos_of_neg (mul_pos h₁ h₂) h₃

/-- The smaller critical point of the middle-regime own-loss cubic. -/
noncomputable def stockMiddleLossLowerCriticalPoint (γh ζ γr η : ℝ) : ℝ :=
  monicCubicLowerCriticalPoint (-stockUseLoss γh ζ γr η) (stockUseTailLoss γr ^ 2)

/-- The larger critical point of the middle-regime own-loss cubic. -/
noncomputable def stockMiddleLossUpperCriticalPoint (γh ζ γr η : ℝ) : ℝ :=
  monicCubicUpperCriticalPoint (-stockUseLoss γh ζ γr η) (stockUseTailLoss γr ^ 2)

/-- Explicit formula for the smaller critical point of the own-loss cubic. -/
theorem stockMiddleLossLowerCriticalPoint_eq (γh ζ γr η : ℝ) :
    stockMiddleLossLowerCriticalPoint γh ζ γr η =
      (stockUseLoss γh ζ γr η -
        Real.sqrt (stockUseLoss γh ζ γr η ^ 2 - 3 * stockUseTailLoss γr ^ 2)) / 3 := by
  unfold stockMiddleLossLowerCriticalPoint monicCubicLowerCriticalPoint
  ring_nf

/-- Explicit formula for the larger critical point of the own-loss cubic. -/
theorem stockMiddleLossUpperCriticalPoint_eq (γh ζ γr η : ℝ) :
    stockMiddleLossUpperCriticalPoint γh ζ γr η =
      (stockUseLoss γh ζ γr η +
        Real.sqrt (stockUseLoss γh ζ γr η ^ 2 - 3 * stockUseTailLoss γr ^ 2)) / 3 := by
  unfold stockMiddleLossUpperCriticalPoint monicCubicUpperCriticalPoint
  ring_nf

/-- The critical points of the own-loss cubic interlace the own losses of three
ordered middle-regime fixed points.  Note that increasing hold probability
reverses the order of the losses. -/
theorem stockMiddleFixedPoint_loss_criticalPoints_interlace
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    0 < stockUseLoss γh ζ γr η ^ 2 - 3 * stockUseTailLoss γr ^ 2 ∧
      stockOwnLoss γh ζ γr η z < stockMiddleLossLowerCriticalPoint γh ζ γr η ∧
      stockMiddleLossLowerCriticalPoint γh ζ γr η < stockOwnLoss γh ζ γr η y ∧
      stockOwnLoss γh ζ γr η y < stockMiddleLossUpperCriticalPoint γh ζ γr η ∧
      stockMiddleLossUpperCriticalPoint γh ζ γr η < stockOwnLoss γh ζ γr η x := by
  have hanti := stockOwnLoss_strictAnti hγh hθ hγr
  have hzy : stockOwnLoss γh ζ γr η z < stockOwnLoss γh ζ γr η y := hanti hyz
  have hyx : stockOwnLoss γh ζ γr η y < stockOwnLoss γh ζ γr η x := hanti hxy
  have hroot (t : ℝ) (ht : stockMiddleFixedPoint γh ζ γr η t) :
      stockOwnLoss γh ζ γr η t ^ 3 +
          (-stockUseLoss γh ζ γr η) * stockOwnLoss γh ζ γr η t ^ 2 +
          stockUseTailLoss γr ^ 2 * stockOwnLoss γh ζ γr η t +
          (-(stockHoldLoss γh ζ γr η * stockUseTailLoss γr ^ 2)) = 0 := by
    have h0 := stockMiddleLossCubic_eq_zero_of_stockMiddleFixedPoint
      hγh.le hγr.le ht
    unfold stockMiddleLossCubic at h0
    linear_combination h0
  have hi := monicCubic_criticalPoints_interlace_of_three_ordered_roots
    (hroot z hz) (hroot y hy) (hroot x hx) hzy hyx
  simpa only [neg_sq, stockMiddleLossLowerCriticalPoint,
    stockMiddleLossUpperCriticalPoint] using hi

/-- The own-loss cubic is strictly positive at its smaller critical point and
strictly negative at its larger one when three middle fixed points exist. -/
theorem stockMiddleFixedPoint_loss_criticalValues_signs
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    0 < stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
      stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) < 0 := by
  have hanti := stockOwnLoss_strictAnti hγh hθ hγr
  have hzy : stockOwnLoss γh ζ γr η z < stockOwnLoss γh ζ γr η y := hanti hyz
  have hyx : stockOwnLoss γh ζ γr η y < stockOwnLoss γh ζ γr η x := hanti hxy
  have hroot (t : ℝ) (ht : stockMiddleFixedPoint γh ζ γr η t) :
      stockOwnLoss γh ζ γr η t ^ 3 +
          (-stockUseLoss γh ζ γr η) * stockOwnLoss γh ζ γr η t ^ 2 +
          stockUseTailLoss γr ^ 2 * stockOwnLoss γh ζ γr η t +
          (-(stockHoldLoss γh ζ γr η * stockUseTailLoss γr ^ 2)) = 0 := by
    have h0 := stockMiddleLossCubic_eq_zero_of_stockMiddleFixedPoint
      hγh.le hγr.le ht
    unfold stockMiddleLossCubic at h0
    linear_combination h0
  have hs := monicCubic_criticalValues_signs_of_three_ordered_roots
    (hroot z hz) (hroot y hy) (hroot x hx) hzy hyx
  simpa only [stockMiddleLossLowerCriticalPoint, stockMiddleLossUpperCriticalPoint,
    stockMiddleLossCubic, sub_eq_add_neg, neg_mul] using hs

/-- The middle-regime own-loss cubic is negative at zero. -/
theorem stockMiddleLossCubic_zero_neg
    (hH : 0 < stockHoldLoss γh ζ γr η) (hV : 0 < stockUseTailLoss γr) :
    stockMiddleLossCubic γh ζ γr η 0 < 0 := by
  have heq : stockMiddleLossCubic γh ζ γr η 0 =
      -(stockHoldLoss γh ζ γr η * stockUseTailLoss γr ^ 2) := by
    unfold stockMiddleLossCubic
    ring
  rw [heq]
  exact neg_lt_zero.mpr (mul_pos hH (sq_pos_of_pos hV))

/-- The middle-regime own-loss cubic is negative at the pure hold loss. -/
theorem stockMiddleLossCubic_hold_neg
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η) :
    stockMiddleLossCubic γh ζ γr η (stockHoldLoss γh ζ γr η) < 0 := by
  have heq : stockMiddleLossCubic γh ζ γr η (stockHoldLoss γh ζ γr η) =
      stockHoldLoss γh ζ γr η ^ 2 *
        (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) := by
    unfold stockMiddleLossCubic
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hH) (sub_neg.mpr hHU)

/-- The middle-regime own-loss cubic is positive at the pure use loss. -/
theorem stockMiddleLossCubic_use_pos
    (hV : 0 < stockUseTailLoss γr)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η) :
    0 < stockMiddleLossCubic γh ζ γr η (stockUseLoss γh ζ γr η) := by
  have heq : stockMiddleLossCubic γh ζ γr η (stockUseLoss γh ζ γr η) =
      stockUseTailLoss γr ^ 2 *
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) := by
    unfold stockMiddleLossCubic
    ring
  rw [heq]
  exact mul_pos (sq_pos_of_pos hV) (sub_pos.mpr hHU)

/-- Explicit brackets for the three own-loss roots, using the middle-regime
endpoint `T = stockHoldTailLoss`, the two critical points, and
`V = stockUseTailLoss`. -/
theorem stockMiddleFixedPoint_loss_critical_brackets
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    stockHoldTailLoss γh ζ γr η < stockOwnLoss γh ζ γr η z ∧
      stockOwnLoss γh ζ γr η z < stockMiddleLossLowerCriticalPoint γh ζ γr η ∧
      stockMiddleLossLowerCriticalPoint γh ζ γr η < stockOwnLoss γh ζ γr η y ∧
      stockOwnLoss γh ζ γr η y < stockMiddleLossUpperCriticalPoint γh ζ γr η ∧
      stockMiddleLossUpperCriticalPoint γh ζ γr η < stockOwnLoss γh ζ γr η x ∧
      stockOwnLoss γh ζ γr η x < stockUseTailLoss γr := by
  have hi := stockMiddleFixedPoint_loss_criticalPoints_interlace
    hγh hθ hγr hxy hyz hx hy hz
  exact ⟨hz.2.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2, hx.2.2⟩

/-- The same three loss roots lie in the alternating-sign intervals
`(0, c₋)`, `(c₋, c₊)` and `(c₊, U)`. -/
theorem stockMiddleFixedPoint_loss_signChange_brackets
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    0 < stockOwnLoss γh ζ γr η z ∧
      stockOwnLoss γh ζ γr η z < stockMiddleLossLowerCriticalPoint γh ζ γr η ∧
      stockMiddleLossLowerCriticalPoint γh ζ γr η < stockOwnLoss γh ζ γr η y ∧
      stockOwnLoss γh ζ γr η y < stockMiddleLossUpperCriticalPoint γh ζ γr η ∧
      stockMiddleLossUpperCriticalPoint γh ζ γr η < stockOwnLoss γh ζ γr η x ∧
      stockOwnLoss γh ζ γr η x < stockUseLoss γh ζ γr η := by
  have hi := stockMiddleFixedPoint_loss_criticalPoints_interlace
    hγh hθ hγr hxy hyz hx hy hz
  have hT : 0 < stockHoldTailLoss γh ζ γr η :=
    stockHoldTailLoss_pos hγh.le hγr.le
  have hzero : 0 < stockOwnLoss γh ζ γr η z := hT.trans hz.2.1
  have hanti := stockOwnLoss_strictAnti hγh hθ hγr
  have hxbounds := stockOwnFixedPoint_bounds hx.1
  have hLx : stockOwnLoss γh ζ γr η x < stockOwnLoss γh ζ γr η 0 :=
    hanti hxbounds.1
  have hzeroLoss : stockOwnLoss γh ζ γr η 0 = stockUseLoss γh ζ γr η := by
    unfold stockOwnLoss
    ring
  rw [hzeroLoss] at hLx
  exact ⟨hzero, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2, hLx⟩

/-- The endpoint and critical values of the own-loss cubic alternate in sign,
so the three brackets above are genuine sign-change brackets. -/
theorem stockMiddleFixedPoint_loss_signs_alternate
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    stockMiddleLossCubic γh ζ γr η 0 < 0 ∧
      0 < stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
      stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) < 0 ∧
      0 < stockMiddleLossCubic γh ζ γr η (stockUseLoss γh ζ γr η) := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hV : 0 < stockUseTailLoss γr := stockUseTailLoss_pos hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hc := stockMiddleFixedPoint_loss_criticalValues_signs
    hγh hθ hγr hxy hyz hx hy hz
  exact ⟨stockMiddleLossCubic_zero_neg hH hV, hc.1, hc.2,
    stockMiddleLossCubic_use_pos hV hHU⟩

/-- The inverse of the affine own-loss map, expressed as a function of loss. -/
noncomputable def stockMiddleLossToProbability (γh ζ γr η L : ℝ) : ℝ :=
  (stockUseLoss γh ζ γr η - L) /
    (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)

/-- The inverse-loss map is strictly decreasing when the pure hold loss is
strictly below the pure use loss. -/
theorem stockMiddleLossToProbability_strictAnti
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η) :
    StrictAnti (stockMiddleLossToProbability γh ζ γr η) := by
  intro a b hab
  unfold stockMiddleLossToProbability
  apply div_lt_div_of_pos_right _ (sub_pos.mpr hHU)
  linarith

/-- The inverse-loss map recovers the hold probability from its own loss. -/
theorem stockMiddleLossToProbability_stockOwnLoss
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η) (x : ℝ) :
    stockMiddleLossToProbability γh ζ γr η (stockOwnLoss γh ζ γr η x) = x := by
  have hD : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≠ 0 :=
    sub_ne_zero.mpr hHU.ne'
  unfold stockMiddleLossToProbability stockOwnLoss
  field_simp [hD]
  <;> ring

/-- In hold probabilities, the two critical losses separate the three ordered
middle fixed points as `x < p(c₊) < y < p(c₋) < z`. -/
theorem stockMiddleFixedPoint_probability_criticalPoints_interlace
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    x < stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) ∧
      stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) < y ∧
      y < stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
      stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) < z := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hi := stockMiddleFixedPoint_loss_criticalPoints_interlace
    hγh hθ hγr hxy hyz hx hy hz
  have hanti := stockMiddleLossToProbability_strictAnti
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) hHU
  have hinv (t : ℝ) : stockMiddleLossToProbability γh ζ γr η
      (stockOwnLoss γh ζ γr η t) = t :=
    stockMiddleLossToProbability_stockOwnLoss hHU t
  have h₁ := hanti hi.2.2.2.2
  have h₂ := hanti hi.2.2.2.1
  have h₃ := hanti hi.2.2.1
  have h₄ := hanti hi.2.1
  rw [hinv x] at h₁
  rw [hinv y] at h₂ h₃
  rw [hinv z] at h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Explicit sign-change brackets for the three ordered hold probabilities,
with `0` and `1` as the outer endpoints. -/
theorem stockMiddleFixedPoint_probability_signChange_brackets
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    0 < x ∧
      x < stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) ∧
      stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) < y ∧
      y < stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
      stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) < z ∧
      z < 1 := by
  have hi := stockMiddleFixedPoint_probability_criticalPoints_interlace
    hγh hθ hγr hxy hyz hx hy hz
  have hxbounds := stockOwnFixedPoint_bounds hx.1
  have hzbounds := stockOwnFixedPoint_bounds hz.1
  exact ⟨hxbounds.1, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hzbounds.2⟩

/-- Sharper probability brackets using the losses at the two middle-regime
boundaries as the outer endpoints. -/
theorem stockMiddleFixedPoint_probability_middle_brackets
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    stockMiddleLossToProbability γh ζ γr η (stockUseTailLoss γr) < x ∧
      x < stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) ∧
      stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) < y ∧
      y < stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
      stockMiddleLossToProbability γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) < z ∧
      z < stockMiddleLossToProbability γh ζ γr η
        (stockHoldTailLoss γh ζ γr η) := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hi := stockMiddleFixedPoint_probability_criticalPoints_interlace
    hγh hθ hγr hxy hyz hx hy hz
  have hanti := stockMiddleLossToProbability_strictAnti
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) hHU
  have hinv (t : ℝ) : stockMiddleLossToProbability γh ζ γr η
      (stockOwnLoss γh ζ γr η t) = t :=
    stockMiddleLossToProbability_stockOwnLoss hHU t
  have h₁ := hanti hx.2.2
  have h₂ := hanti hz.2.1
  rw [hinv x] at h₁
  rw [hinv z] at h₂
  exact ⟨h₁, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, h₂⟩

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
