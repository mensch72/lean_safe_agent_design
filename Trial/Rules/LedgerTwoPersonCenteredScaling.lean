import Trial.Rules.LedgerTwoPersonCenteredThree

/-!
# Unit-gain reduction on the centred half-state

The game is already known to be positively homogeneous.  This file packages
that homogeneity in the form needed for the horizon-three calculation: general
positive gains reduce to unit gain, the closed horizon-two formula scales, and
the unit upper bound at `(1/2, -1/2)` is equivalent to all of its scaled
versions.  The scaled lower bound is unconditional.
-/

namespace SafeAgents.Ledger.TwoPersonCenteredScaling

open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonOffers
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonCenteredThree

/-- At zero gain bound every individual gain, and hence every shift, vanishes. -/
lemma shiftMean_eq_zero_of_within_zero {o : Offer Bool Bool} (ho : o.Within 0)
    (a j : Bool) : shiftMean o a j = 0 := by
  have hgain : o.gain a j = 0 := le_antisymm (ho.le a j) (ho.nonneg a j)
  have hmean : o.mean j = 0 := by
    unfold Offer.mean
    apply Finset.sum_eq_zero
    intro b _
    have hb : o.gain b j = 0 := le_antisymm (ho.le b j) (ho.nonneg b j)
    rw [hb, mul_zero]
  simp only [shiftMean, hgain, hmean, sub_self]

/-- A valid zero-gain offer never moves the state. -/
lemma move_eq_self_of_within_zero {o : Offer Bool Bool} (ho : o.Within 0)
    (D : ℝ × ℝ) (a : Bool) : move D o a = D := by
  apply Prod.ext <;>
    simp only [move, shiftMean_eq_zero_of_within_zero ho, add_zero]

/-- At zero gain the game is frozen, so every horizon has the terminal value.
This includes the existing origin formula as a special case. -/
theorem value_zero_gain_eq_max (n : ℕ) (D : ℝ × ℝ) :
    value 0 n D = max D.1 D.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change sSup (nextValues 0 (value 0 n) D) = max D.1 D.2
      apply le_antisymm
      · apply csSup_le (nextValues_nonempty (by norm_num) _ _)
        rintro x ⟨o, ho, rfl⟩
        rw [move_eq_self_of_within_zero ho, move_eq_self_of_within_zero ho,
          min_self, ih]
      · rw [← ih]
        apply le_csSup (nextValues_bddAbove (by norm_num) n D)
        refine ⟨zeroOffer, zeroOffer_within (by norm_num), ?_⟩
        rw [move_zeroOffer, move_zeroOffer, min_self]

/-- Every positive-gain value is the unit-gain value on the inversely scaled
state, multiplied by the gain bound. -/
theorem value_eq_unit_mul {G : ℝ} (hG : 0 < G) (n : ℕ) (D : ℝ × ℝ) :
    value G n D = G * value 1 n (G⁻¹ * D.1, G⁻¹ * D.2) := by
  have h := SafeAgents.Ledger.TwoPersonMetric.value_scale
    (G := G) (c := G⁻¹) hG.le (inv_pos.mpr hG) n D
  rw [inv_mul_cancel₀ hG.ne'] at h
  have h' : value 1 n (G⁻¹ * D.1, G⁻¹ * D.2) = G⁻¹ * value G n D := by
    simpa only [SafeAgents.Ledger.TwoPersonMetric.scaleState] using h
  rw [h', ← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]

/-- The radial value reduces to unit gain by inverse scaling of `h`. -/
theorem radialValue_eq_unit_mul {G : ℝ} (hG : 0 < G) (n : ℕ) (h : ℝ) :
    radialValue G n h = G * radialValue 1 n (h / G) := by
  have hs := SafeAgents.Ledger.TwoPersonMetric.radialValue_scale
    (G := G) (c := G⁻¹) hG.le (inv_pos.mpr hG) n h
  have harg : G⁻¹ * h = h / G := by
    field_simp
  rw [inv_mul_cancel₀ hG.ne', harg] at hs
  rw [hs, ← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]

/-- The explicit horizon-two formula is homogeneous of degree one. -/
theorem radialTwoFormula_scale {G : ℝ} (hG : 0 < G) (h : ℝ) :
    radialTwoFormula G (G * h) = G * radialTwoFormula 1 h := by
  have hcond : G * |h| ≤ G ↔ |h| ≤ 1 := by
    constructor
    · intro hle
      exact le_of_mul_le_mul_left (by simpa using hle) hG
    · intro hle
      simpa using mul_le_mul_of_nonneg_left hle hG.le
  unfold radialTwoFormula
  rw [abs_mul, abs_of_pos hG]
  by_cases hh : |h| ≤ 1
  · rw [ite_eq_left (hcond.mpr hh), ite_eq_left hh]
    norm_num only [div_one, mul_one]
    have hdiv : G * |h| / G = |h| := by
      field_simp
    rw [hdiv]
    ring
  · rw [ite_eq_right (fun hle => hh (hcond.mp hle)), ite_eq_right hh]

/-- Inverse form of the horizon-two scaling identity, with an arbitrary
half-difference on the left. -/
theorem radialTwoFormula_eq_unit_mul {G : ℝ} (hG : 0 < G) (h : ℝ) :
    radialTwoFormula G h = G * radialTwoFormula 1 (h / G) := by
  have hs := radialTwoFormula_scale hG (h / G)
  have harg : G * (h / G) = h := by
    field_simp
  rwa [harg] at hs

/-- The half-state at gain `G` is exactly the `G`-scale of the unit half-state. -/
theorem value_three_half_scale {G : ℝ} (hG : 0 < G) :
    value G 3 (G / 2, -G / 2) = G * value 1 3 (1 / 2, -1 / 2) := by
  have h := SafeAgents.Ledger.TwoPersonMetric.value_scale
    (G := 1) (c := G) (by norm_num) hG 3 (1 / 2, -1 / 2)
  have hstate : SafeAgents.Ledger.TwoPersonMetric.scaleState G (1 / 2, -1 / 2) =
      (G / 2, -G / 2) := by
    apply Prod.ext
    · dsimp only [SafeAgents.Ledger.TwoPersonMetric.scaleState]
      ring
    · dsimp only [SafeAgents.Ledger.TwoPersonMetric.scaleState]
      ring
  rw [mul_one, hstate] at h
  exact h

/-- The same scaling identity in radial coordinates. -/
theorem radialValue_three_half_scale {G : ℝ} (hG : 0 < G) :
    radialValue G 3 (G / 2) = G * radialValue 1 3 (1 / 2) := by
  have h := SafeAgents.Ledger.TwoPersonMetric.radialValue_scale
    (G := 1) (c := G) (by norm_num) hG 3 (1 / 2)
  have harg : G * (1 / 2) = G / 2 := by ring
  rw [mul_one, harg] at h
  exact h

/-- The explicit unit-gain offer gives the lower bound at every nonnegative
gain, including the degenerate zero-gain case. -/
theorem centeredThreeConstant_mul_le_value_three_half {G : ℝ} (hG : 0 ≤ G) :
    centeredThreeConstant * G ≤ value G 3 (G / 2, -G / 2) := by
  rcases hG.eq_or_lt with hzero | hpos
  · have hG0 : G = 0 := hzero.symm
    subst G
    simpa using (max_le_value (G := 0) (by norm_num) 3 (0, 0))
  · rw [value_three_half_scale hpos]
    have h := mul_le_mul_of_nonneg_left
      centeredThreeConstant_le_value_three_half_unit hG
    simpa only [mul_comm] using h

/-- The scaled lower bound in radial coordinates. -/
theorem centeredThreeConstant_mul_le_radialValue_three_half {G : ℝ} (hG : 0 ≤ G) :
    centeredThreeConstant * G ≤ radialValue G 3 (G / 2) := by
  simpa only [radialValue, neg_div] using
    (centeredThreeConstant_mul_le_value_three_half hG)

/-- A unit-gain upper certificate scales to every nonnegative gain. -/
theorem value_three_half_le_of_unit_upper {G : ℝ} (hG : 0 ≤ G)
    (hu : value 1 3 (1 / 2, -1 / 2) ≤ centeredThreeConstant) :
    value G 3 (G / 2, -G / 2) ≤ centeredThreeConstant * G := by
  rcases hG.eq_or_lt with hzero | hpos
  · have hG0 : G = 0 := hzero.symm
    subst G
    norm_num [SafeAgents.Ledger.TwoPersonMetric.value_zero_gain_origin]
  · rw [value_three_half_scale hpos]
    have h := mul_le_mul_of_nonneg_left hu hG
    simpa only [mul_comm] using h

/-- Once the unit upper certificate is supplied, homogeneity gives the exact
general-gain value on the whole scaled half-state family. -/
theorem value_three_half_eq_of_unit_upper {G : ℝ} (hG : 0 ≤ G)
    (hu : value 1 3 (1 / 2, -1 / 2) ≤ centeredThreeConstant) :
    value G 3 (G / 2, -G / 2) = centeredThreeConstant * G :=
  le_antisymm (value_three_half_le_of_unit_upper hG hu)
    (centeredThreeConstant_mul_le_value_three_half hG)

/-- The exact scaled value in radial coordinates, conditional on the same unit
upper certificate. -/
theorem radialValue_three_half_eq_of_unit_upper {G : ℝ} (hG : 0 ≤ G)
    (hu : value 1 3 (1 / 2, -1 / 2) ≤ centeredThreeConstant) :
    radialValue G 3 (G / 2) = centeredThreeConstant * G := by
  simpa only [radialValue, neg_div] using value_three_half_eq_of_unit_upper hG hu

/-- The general scaled upper bound is not an additional analytic assumption:
it is exactly equivalent to its unit-gain specialization. -/
theorem unit_upper_iff_scaled_upper :
    (value 1 3 (1 / 2, -1 / 2) ≤ centeredThreeConstant) ↔
      ∀ G : ℝ, 0 ≤ G →
        value G 3 (G / 2, -G / 2) ≤ centeredThreeConstant * G := by
  constructor
  · intro hu G hG
    exact value_three_half_le_of_unit_upper hG hu
  · intro h
    simpa using h 1 (by norm_num)

/-- Likewise, the exact unit-gain value is equivalent to the exact value on
the entire scaled half-state family. -/
theorem unit_eq_iff_scaled_eq :
    (value 1 3 (1 / 2, -1 / 2) = centeredThreeConstant) ↔
      ∀ G : ℝ, 0 ≤ G →
        value G 3 (G / 2, -G / 2) = centeredThreeConstant * G := by
  constructor
  · intro hu G hG
    exact value_three_half_eq_of_unit_upper hG hu.le
  · intro h
    simpa using h 1 (by norm_num)

end SafeAgents.Ledger.TwoPersonCenteredScaling
