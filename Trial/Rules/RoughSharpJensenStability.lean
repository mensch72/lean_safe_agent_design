import Trial.Rules.RoughSharpJensenArbitraryMeasure

/-!
# Quantitative stability for arbitrary probability measures

The chord remainder controls the *slack* in the fixed-mean sharp upper bound.
It does not give a lower bound for the Jensen gap itself: an interior Dirac
mass is a counterexample to that proposed interpretation.  The main theorem
below quantifies the slack using mass on an interior band.
-/

namespace SafeAgents.SharpMeasureStability

open MeasureTheory Set
open SafeAgents.SharpUniversal

/-- The amount by which the logarithm lies above its secant chord. -/
noncomputable def logChordRemainder (m M x : ℝ) : ℝ :=
  Real.log x - logChord m M x

/-- A uniform positive lower bound for the chord remainder on an interior band. -/
noncomputable def interiorBandConstant (m M a b : ℝ) : ℝ :=
  min (logChordRemainder m M a) (logChordRemainder m M b)

/-- The chord remainder is strictly positive at an interior point. -/
theorem logChordRemainder_pos_of_interior {m M x : ℝ}
    (hm : 0 < m) (hM : m < M) (hx : m < x ∧ x < M) :
    0 < logChordRemainder m M x :=
  sub_pos.mpr (SafeAgents.SharpFixedMean.logChord_lt_log_of_interior hm hM hx)

/-- The endpoint constant of a nonempty band strictly inside `(m,M)` is positive. -/
theorem interiorBandConstant_pos {m M a b : ℝ}
    (hm : 0 < m) (hM : m < M) (ha : m < a) (hab : a ≤ b) (hb : b < M) :
    0 < interiorBandConstant m M a b := by
  have haM : a < M := hab.trans_lt hb
  have hbm : m < b := ha.trans_le hab
  exact lt_min
    (logChordRemainder_pos_of_interior hm hM ⟨ha, haM⟩)
    (logChordRemainder_pos_of_interior hm hM ⟨hbm, hb⟩)

/-- An affine chord commutes with a two-point convex combination. -/
theorem logChord_convex_combination {m M a b x t : ℝ}
    (hcombo : (1 - t) * a + t * b = x) :
    logChord m M x = (1 - t) * logChord m M a + t * logChord m M b := by
  simp only [SafeAgents.SharpMeasure.logChord_eq_affine]
  linear_combination -(SafeAgents.SharpMeasure.logChordSlope m M) * hcombo

/-- On a closed band strictly inside `(m,M)`, the chord remainder is bounded
below by the smaller of its two endpoint values.  This is the minimum principle
for a concave function, proved directly from concavity of `Real.log`. -/
theorem interiorBandConstant_le_logChordRemainder {m M a b x : ℝ}
    (hm : 0 < m) (hM : m < M) (ha : m < a) (hab : a ≤ b) (hb : b < M)
    (hx : x ∈ Set.Icc a b) :
    interiorBandConstant m M a b ≤ logChordRemainder m M x := by
  rcases hab.eq_or_lt with rfl | hablt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst x
    exact min_le_left _ _
  let t := (x - a) / (b - a)
  have ht0 : 0 ≤ t :=
    div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hablt).le
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_one (sub_pos.mpr hablt)).2
    linarith [hx.2]
  have hcombo : (1 - t) * a + t * b = x := by
    dsimp [t]
    field_simp [(sub_pos.mpr hablt).ne']
    <;> ring
  have ha0 : a ∈ Set.Ioi (0 : ℝ) := hm.trans ha
  have hb0 : b ∈ Set.Ioi (0 : ℝ) := (hm.trans ha).trans_le hab
  have hconc : (1 - t) * Real.log a + t * Real.log b ≤ Real.log x := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 ha0 hb0
      (show 0 ≤ 1 - t by linarith) ht0 (show (1 - t) + t = 1 by ring)
    simpa only [smul_eq_mul, hcombo] using h
  have hchord := logChord_convex_combination (m := m) (M := M) hcombo
  have hweighted : (1 - t) * logChordRemainder m M a +
      t * logChordRemainder m M b ≤ logChordRemainder m M x := by
    dsimp only [logChordRemainder]
    rw [hchord]
    linarith
  apply le_trans ?_ hweighted
  have hmina : interiorBandConstant m M a b ≤ logChordRemainder m M a :=
    min_le_left _ _
  have hminb : interiorBandConstant m M a b ≤ logChordRemainder m M b :=
    min_le_right _ _
  have hleft := mul_le_mul_of_nonneg_left hmina (show 0 ≤ 1 - t by linarith)
  have hright := mul_le_mul_of_nonneg_left hminb ht0
  dsimp only [interiorBandConstant] at hleft hright ⊢
  linarith

/-- Interior-band mass quantitatively bounds the expected chord remainder. -/
theorem integral_interiorBandConstant_le_integral_log_sub_chord
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {m M a b η : ℝ}
    (hm : 0 < m) (hM : m < M) (ha : m < a) (hab : a ≤ b) (hb : b < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hη : η ≤ μ.real (Set.Icc a b)) :
    η * interiorBandConstant m M a b ≤
      (∫ x, Real.log x ∂μ) - logChord m M (∫ x, x ∂μ) := by
  have hc : 0 ≤ interiorBandConstant m M a b :=
    (interiorBandConstant_pos hm hM ha hab hb).le
  have hrem : Integrable (fun x => logChordRemainder m M x) μ := by
    change Integrable (Real.log - fun x => logChord m M x) μ
    exact hlog.sub (SafeAgents.SharpMeasure.integrable_logChord (μ := μ) hid)
  have hind : Integrable ((Set.Icc a b).indicator
      (fun _ => interiorBandConstant m M a b)) μ :=
    (integrable_const (μ := μ) (interiorBandConstant m M a b)).indicator
      measurableSet_Icc
  have hae : (Set.Icc a b).indicator (fun _ => interiorBandConstant m M a b) ≤ᵐ[μ]
      (fun x => logChordRemainder m M x) := by
    filter_upwards [hμ] with x hx
    by_cases hxs : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hxs]
      exact interiorBandConstant_le_logChordRemainder hm hM ha hab hb hxs
    · rw [Set.indicator_of_notMem hxs]
      exact sub_nonneg.mpr (logChord_le_log hm hM hx.1 hx.2)
  have hInt := integral_mono_ae hind hrem hae
  rw [integral_indicator_const (interiorBandConstant m M a b) measurableSet_Icc] at hInt
  have hremint : (∫ x, logChordRemainder m M x ∂μ) =
      (∫ x, Real.log x ∂μ) - logChord m M (∫ x, x ∂μ) := by
    change (∫ x, (Real.log x - logChord m M x) ∂μ) = _
    rw [integral_sub hlog (SafeAgents.SharpMeasure.integrable_logChord (μ := μ) hid),
      SafeAgents.SharpMeasure.integral_logChord hid]
  rw [hremint] at hInt
  simp only [smul_eq_mul] at hInt
  exact (mul_le_mul_of_nonneg_right hη hc).trans hInt

/-- **Correct quantitative stability statement.**  Interior-band mass forces the
Jensen gap to lie this far *below* the fixed-mean chord upper bound.  The chord
remainder cannot instead be used as a positive lower bound for the gap itself. -/
theorem integral_log_gap_add_interior_mass_le_chord
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {m M a b η : ℝ}
    (hm : 0 < m) (hM : m < M) (ha : m < a) (hab : a ≤ b) (hb : b < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hη : η ≤ μ.real (Set.Icc a b)) :
    (Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ) +
        η * interiorBandConstant m M a b ≤
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) := by
  have h := integral_interiorBandConstant_le_integral_log_sub_chord
    hm hM ha hab hb hμ hid hlog hη
  linarith

/-- Positive mass on an interior band gives a quantitative strict chord bound. -/
theorem integral_log_gap_lt_chord_of_interiorBand_mass
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {m M a b η : ℝ}
    (hm : 0 < m) (hM : m < M) (ha : m < a) (hab : a ≤ b) (hb : b < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hη : 0 < η) (hηmass : η ≤ μ.real (Set.Icc a b)) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ <
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) := by
  have h := integral_log_gap_add_interior_mass_le_chord
    hm hM ha hab hb hμ hid hlog hηmass
  have hc := interiorBandConstant_pos hm hM ha hab hb
  have hpos : 0 < η * interiorBandConstant m M a b := mul_pos hη hc
  linarith

/-- **Counterexample to the proposed interior-mass lower bound for the gap.**
A Dirac mass at `a` has mass one on `[a,b]`, strictly inside `(m,M)`, and its
Jensen gap is zero, although the endpoint constant is strictly positive. -/
theorem dirac_interiorBand_proposed_lower_bound_false {m M a b : ℝ}
    (hm : 0 < m) (hM : m < M) (ha : m < a) (hab : a ≤ b) (hb : b < M) :
    0 < interiorBandConstant m M a b ∧
      (Measure.dirac a) (Set.Icc a b) = 1 ∧
      ¬ (1 * interiorBandConstant m M a b ≤
        Real.log (∫ x, x ∂Measure.dirac a) - ∫ x, Real.log x ∂Measure.dirac a) := by
  have hc := interiorBandConstant_pos hm hM ha hab hb
  refine ⟨hc, ?_, ?_⟩
  · simp [Measure.dirac_apply, hab]
  · simp only [integral_dirac, sub_self, one_mul]
    exact not_le_of_gt hc

end SafeAgents.SharpMeasureStability
