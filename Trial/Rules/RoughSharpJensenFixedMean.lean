import Trial.Rules.RoughSharpJensenUniversal

/-!
# The fixed-mean sharp logarithmic chord bound

The secant chord inequality is averaged directly, without first maximizing over
the mean.  This gives a bound depending on the actual mean, characterizes its
equality case, and shows that the endpoint law with the prescribed mean attains
it.  A finite-sum version is included at the end.
-/

namespace SafeAgents.SharpFixedMean

open SafeAgents
open SafeAgents.SharpUniversal

/-- The weight on `M` in the endpoint law whose mean is `μ`. -/
noncomputable def endpointWeight (m M μ : ℝ) : ℝ := (μ - m) / (M - m)

@[simp] theorem logChord_left (m M : ℝ) :
    logChord m M m = Real.log m := by
  simp [logChord]

theorem logChord_right {m M : ℝ} (hM : m < M) :
    logChord m M M = Real.log M := by
  have hden : M - m ≠ 0 := (sub_pos.mpr hM).ne'
  dsimp [logChord]
  rw [div_self hden]
  ring

/-- Strict concavity makes the chord strictly smaller at an interior point. -/
theorem logChord_lt_log_of_interior {m M x : ℝ} (hm : 0 < m) (hM : m < M)
    (hx : m < x ∧ x < M) : logChord m M x < Real.log x := by
  let q := (x - m) / (M - m)
  have hq0 : 0 < q := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hM)
  have hq1 : q < 1 := by
    dsimp [q]
    apply (div_lt_one (sub_pos.mpr hM)).2
    linarith [hx.2]
  have hconc := strictConcaveOn_log_Ioi.2
    (show m ∈ Set.Ioi (0 : ℝ) from hm)
    (show M ∈ Set.Ioi (0 : ℝ) from hm.trans hM)
    hM.ne (show 0 < 1 - q by linarith) hq0 (by ring)
  have hcombo : (1 - q) • m + q • M = x := by
    dsimp [q]
    field_simp [(sub_pos.mpr hM).ne'] ; ring
  have hchord : (1 - q) • Real.log m + q • Real.log M = logChord m M x := by
    simp only [smul_eq_mul]
    rfl
  rw [hcombo, hchord] at hconc
  exact hconc

/-- The chord in the single-fraction form. -/
theorem logChord_eq_div {m M μ : ℝ} (hM : m < M) :
    logChord m M μ =
      ((M - μ) * Real.log m + (μ - m) * Real.log M) / (M - m) := by
  dsimp [logChord]
  field_simp [(sub_pos.mpr hM).ne'] ; ring

/-- **Fixed-mean sharp chord bound.**  Averaging the pointwise chord inequality
preserves the actual mean instead of maximizing the resulting gap over it. -/
theorem expect_log_gap_le_chord {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) ≤
      Real.log (Meas.expect law X) - logChord m M (Meas.expect law X) := by
  have hchord : Meas.expect law (fun ω => logChord m M (X ω)) ≤
      Meas.expect law (fun ω => Real.log (X ω)) :=
    Meas.expect_mono hlaw.1 (fun ω hω =>
      logChord_le_log hm hM (hX ω hω).1 (hX ω hω).2)
  calc
    Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) ≤
        Real.log (Meas.expect law X) -
          Meas.expect law (fun ω => logChord m M (X ω)) :=
      sub_le_sub_left hchord _
    _ = Real.log (Meas.expect law X) - logChord m M (Meas.expect law X) := by
      rw [expect_logChord law hlaw]

/-- The fixed-mean bound with the chord written as one explicit fraction. -/
theorem expect_log_gap_le_chord_div {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) ≤
      Real.log (Meas.expect law X) -
        ((M - Meas.expect law X) * Real.log m +
          (Meas.expect law X - m) * Real.log M) / (M - m) := by
  rw [← logChord_eq_div hM]
  exact expect_log_gap_le_chord hlaw hm hM hX

theorem endpointWeight_nonneg {m M μ : ℝ} (hM : m < M) (hμ : m ≤ μ) :
    0 ≤ endpointWeight m M μ :=
  div_nonneg (sub_nonneg.mpr hμ) (sub_pos.mpr hM).le

theorem endpointWeight_le_one {m M μ : ℝ} (hM : m < M) (hμ : μ ≤ M) :
    endpointWeight m M μ ≤ 1 := by
  dsimp [endpointWeight]
  apply (div_le_one (sub_pos.mpr hM)).2
  linarith

theorem weighted_mean_endpointWeight {m M μ : ℝ} (hM : m < M) :
    (1 - endpointWeight m M μ) * m + endpointWeight m M μ * M = μ := by
  dsimp [endpointWeight]
  field_simp [(sub_pos.mpr hM).ne'] ; ring

/-- For a mean in `[m,M]`, its fixed-mean chord gap is at most the universal
sharp constant.  Together with `expect_log_gap_le_chord`, this recovers the
universal bound by a separate maximizing step. -/
theorem log_sub_logChord_le_optimal {m M μ : ℝ} (hm : 0 < m) (hM : m < M)
    (hμlo : m ≤ μ) (hμhi : μ ≤ M) :
    Real.log μ - logChord m M μ ≤ SharpTwoPoint.optimalLogGap m M := by
  let q := endpointWeight m M μ
  have hq0 : 0 ≤ q := endpointWeight_nonneg hM hμlo
  have hq1 : q ≤ 1 := endpointWeight_le_one hM hμhi
  have hcombo : (1 - q) * m + q * M = μ := weighted_mean_endpointWeight hM
  have hchord_mean : logChord m M μ =
      (1 - q) * Real.log m + q * Real.log M := by
    rfl
  calc
    Real.log μ - logChord m M μ =
        Real.log ((1 - q) * m + q * M) -
          ((1 - q) * Real.log m + q * Real.log M) := by
      rw [hcombo, hchord_mean]
    _ ≤ SharpTwoPoint.optimalLogGap m M :=
      SharpTwoPoint.weighted_log_gap_le_optimal hm hM hq0 hq1

/-- The universal optimal bound obtained from the fixed-mean bound. -/
theorem expect_log_gap_le_optimal_via_chord {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) ≤
      SharpTwoPoint.optimalLogGap m M := by
  have hμlo : m ≤ Meas.expect law X :=
    Meas.le_expect_of_isProb_on_support hlaw (fun ω hω => (hX ω hω).1)
  have hμhi : Meas.expect law X ≤ M :=
    Meas.expect_le_of_isProb_on_support hlaw (fun ω hω => (hX ω hω).2)
  exact (expect_log_gap_le_chord hlaw hm hM hX).trans
    (log_sub_logChord_le_optimal hm hM hμlo hμhi)

theorem expect_endpointWeight_count {m M μ : ℝ} (hM : m < M) :
    Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
      (SharpTwoPoint.count m M) = μ := by
  rw [SharpTwoPoint.expect_law]
  simpa only [SharpTwoPoint.count] using weighted_mean_endpointWeight hM

theorem expect_log_endpointWeight_count {m M μ : ℝ} (_hM : m < M) :
    Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
      (fun b => Real.log (SharpTwoPoint.count m M b)) = logChord m M μ := by
  rw [SharpTwoPoint.expect_law]
  simp only [SharpTwoPoint.count]
  rfl

/-- The endpoint law with the prescribed mean attains the fixed-mean bound. -/
theorem expect_log_gap_endpointWeight {m M μ : ℝ} (hM : m < M) :
    Real.log (Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
        (SharpTwoPoint.count m M)) -
      Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
        (fun b => Real.log (SharpTwoPoint.count m M b)) =
      Real.log μ - logChord m M μ := by
  rw [SharpTwoPoint.expect_log_gap, weighted_mean_endpointWeight hM]
  rfl

/-- Sharpness at every prescribed mean: the endpoint law is a probability law,
has the required support range and mean, and attains the chord bound. -/
theorem endpointLaw_attains {m M μ : ℝ} (_hm : 0 < m) (hM : m < M)
    (hμ : m ≤ μ ∧ μ ≤ M) :
    Meas.IsProb (SharpTwoPoint.law (endpointWeight m M μ)) ∧
    (∀ b ∈ (SharpTwoPoint.law (endpointWeight m M μ)).support,
      m ≤ SharpTwoPoint.count m M b ∧ SharpTwoPoint.count m M b ≤ M) ∧
    Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
      (SharpTwoPoint.count m M) = μ ∧
    Real.log (Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
        (SharpTwoPoint.count m M)) -
      Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
        (fun b => Real.log (SharpTwoPoint.count m M b)) =
      Real.log μ - logChord m M μ := by
  refine ⟨SharpTwoPoint.law_isProb (endpointWeight_nonneg hM hμ.1)
    (endpointWeight_le_one hM hμ.2), ?_, expect_endpointWeight_count hM,
    expect_log_gap_endpointWeight hM⟩
  intro b _
  exact count_mem_range hM b

/-- The fixed-mean bound for the additive level, for positive `ζ`. -/
theorem expect_levelI_gap_le_chord {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
      (1 / ζ) * (Real.log (Meas.expect law X) -
        logChord m M (Meas.expect law X)) / Real.log 2 := by
  rw [SharpUniversal.expect_levelI_gap_eq]
  have hgap := expect_log_gap_le_chord hlaw hm hM hX
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ / Real.log 2) *
        (Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω))) ≤
        (1 / ζ / Real.log 2) * (Real.log (Meas.expect law X) -
          logChord m M (Meas.expect law X)) :=
      mul_le_mul_of_nonneg_left hgap hc
    _ = (1 / ζ) * (Real.log (Meas.expect law X) -
        logChord m M (Meas.expect law X)) / Real.log 2 := by ring

/-- The prescribed-mean endpoint law also attains the additive-level bound. -/
theorem expect_levelI_gap_endpointWeight (ζ : ℝ) {m M μ : ℝ} (hM : m < M) :
    levelI ζ (Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
        (SharpTwoPoint.count m M)) -
      Meas.expect (SharpTwoPoint.law (endpointWeight m M μ))
        (fun b => levelI ζ (SharpTwoPoint.count m M b)) =
      (1 / ζ) * (Real.log μ - logChord m M μ) / Real.log 2 := by
  rw [SharpUniversal.expect_levelI_gap_eq, expect_log_gap_endpointWeight hM]
  ring

/-- An interior support atom makes the expected chord strictly smaller than the
expected logarithm. -/
theorem expect_logChord_lt_expect_log {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {m M : ℝ} (hm : 0 < m) (hM : m < M) {X : Ω → ℝ}
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ M) {a : Ω} (ha : a ∈ law.support)
    (haint : m < X a ∧ X a < M) :
    Meas.expect law (fun i => logChord m M (X i)) <
      Meas.expect law (fun i => Real.log (X i)) := by
  classical
  have hsum : (∑ i ∈ law.support, law i * logChord m M (X i)) <
      ∑ i ∈ law.support, law i * Real.log (X i) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_left
        (logChord_le_log hm hM (hX i hi).1 (hX i hi).2) (hlaw.1 i)
    · refine ⟨a, ha, ?_⟩
      have hwa : 0 < law a :=
        lt_of_le_of_ne (hlaw.1 a) (Ne.symm (Finsupp.mem_support_iff.1 ha))
      exact mul_lt_mul_of_pos_left (logChord_lt_log_of_interior hm hM haint) hwa
  simpa only [Meas.expect, Finsupp.sum, smul_eq_mul] using hsum

/-- **Strict fixed-mean inequality for an interior support atom.** -/
theorem expect_log_gap_lt_chord_of_interior_support {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ M)
    (hint : ∃ a ∈ law.support, m < X a ∧ X a < M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) <
      Real.log (Meas.expect law X) - logChord m M (Meas.expect law X) := by
  obtain ⟨a, ha, haint⟩ := hint
  have hstrict := expect_logChord_lt_expect_log hlaw hm hM hX ha haint
  rw [expect_logChord law hlaw] at hstrict
  linarith

/-- On endpoint-supported laws, expected `log X` is exactly the chord at the mean. -/
theorem expect_log_eq_logChord_of_support_endpoints {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {m M : ℝ} (hM : m < M) {X : Ω → ℝ}
    (hends : ∀ a ∈ law.support, X a = m ∨ X a = M) :
    Meas.expect law (fun a => Real.log (X a)) =
      logChord m M (Meas.expect law X) := by
  rw [← expect_logChord law hlaw]
  apply Meas.expect_congr
  intro a ha
  rcases hends a ha with h | h
  · rw [h, logChord_left]
  · rw [h, logChord_right hM]

/-- **Equality characterisation for the fixed-mean chord bound.**  Equality holds
exactly when every value on the law's support is one of the two endpoints. -/
theorem expect_log_gap_eq_chord_iff {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) =
        Real.log (Meas.expect law X) - logChord m M (Meas.expect law X) ↔
      ∀ a ∈ law.support, X a = m ∨ X a = M := by
  constructor
  · intro heq
    by_contra h
    push Not at h
    obtain ⟨a, ha, hnem, hneM⟩ := h
    have hx := hX a ha
    have haint : m < X a ∧ X a < M := by
      constructor
      · exact lt_of_le_of_ne hx.1 (Ne.symm hnem)
      · exact lt_of_le_of_ne hx.2 hneM
    have hlt := expect_log_gap_lt_chord_of_interior_support hlaw hm hM hX
      ⟨a, ha, haint⟩
    linarith
  · intro hends
    rw [expect_log_eq_logChord_of_support_endpoints hlaw hM hends]

/-! ### Arbitrary finite sums

The same argument applies to any finite indexed family of nonnegative weights
summing to one.  No `Fintype` or decidable-equality assumption on the index type
is needed. -/

/-- The expected chord of a finite weighted family is the chord at its mean. -/
theorem finset_sum_logChord {ι : Type} (s : Finset ι) (w X : ι → ℝ) {m M : ℝ}
    (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * logChord m M (X i)) =
      logChord m M (∑ i ∈ s, w i * X i) := by
  let C := (1 + m / (M - m)) * Real.log m - (m / (M - m)) * Real.log M
  let D := (Real.log M - Real.log m) / (M - m)
  calc
    (∑ i ∈ s, w i * logChord m M (X i)) =
        ∑ i ∈ s, (w i * C + D * (w i * X i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [logChord, C, D]
      ring
    _ = (∑ i ∈ s, w i * C) + ∑ i ∈ s, D * (w i * X i) :=
      Finset.sum_add_distrib
    _ = (∑ i ∈ s, w i) * C + D * (∑ i ∈ s, w i * X i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
    _ = logChord m M (∑ i ∈ s, w i * X i) := by
      rw [hw]
      dsimp [logChord, C, D]
      ring

/-- **Fixed-mean chord bound for an arbitrary finite weighted family.** -/
theorem finset_log_gap_le_chord {ι : Type} (s : Finset ι) (w X : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ i ∈ s, m ≤ X i ∧ X i ≤ M) :
    Real.log (∑ i ∈ s, w i * X i) - ∑ i ∈ s, w i * Real.log (X i) ≤
      Real.log (∑ i ∈ s, w i * X i) - logChord m M (∑ i ∈ s, w i * X i) := by
  have hpoint : (∑ i ∈ s, w i * logChord m M (X i)) ≤
      ∑ i ∈ s, w i * Real.log (X i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (logChord_le_log hm hM (hX i hi).1 (hX i hi).2) (hw0 i hi)
  have hchord : logChord m M (∑ i ∈ s, w i * X i) ≤
      ∑ i ∈ s, w i * Real.log (X i) := by
    rw [← finset_sum_logChord s w X hw1]
    exact hpoint
  exact sub_le_sub_left hchord _

/-- The finite-sum bound specialized to finitely many real points. -/
theorem real_finset_log_gap_le_chord (s : Finset ℝ) (w : ℝ → ℝ) {m M : ℝ}
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hm : 0 < m) (hM : m < M) (hx : ∀ x ∈ s, m ≤ x ∧ x ≤ M) :
    Real.log (∑ x ∈ s, w x * x) - ∑ x ∈ s, w x * Real.log x ≤
      Real.log (∑ x ∈ s, w x * x) - logChord m M (∑ x ∈ s, w x * x) := by
  simpa only [id_eq] using
    (finset_log_gap_le_chord s w id hw0 hw1 hm hM hx)

theorem le_finset_mean {ι : Type} (s : Finset ι) (w X : ι → ℝ) {m : ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hX : ∀ i ∈ s, m ≤ X i) : m ≤ ∑ i ∈ s, w i * X i := by
  calc
    m = (∑ i ∈ s, w i) * m := by rw [hw1, one_mul]
    _ = ∑ i ∈ s, w i * m := Finset.sum_mul s w m
    _ ≤ ∑ i ∈ s, w i * X i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hX i hi) (hw0 i hi)

theorem finset_mean_le {ι : Type} (s : Finset ι) (w X : ι → ℝ) {M : ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hX : ∀ i ∈ s, X i ≤ M) : (∑ i ∈ s, w i * X i) ≤ M := by
  calc
    (∑ i ∈ s, w i * X i) ≤ ∑ i ∈ s, w i * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hX i hi) (hw0 i hi)
    _ = (∑ i ∈ s, w i) * M := (Finset.sum_mul s w M).symm
    _ = M := by rw [hw1, one_mul]

/-- Maximizing the finite-sum fixed-mean bound over its mean gives the universal
sharp constant. -/
theorem finset_log_gap_le_optimal_via_chord {ι : Type} (s : Finset ι) (w X : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ i ∈ s, m ≤ X i ∧ X i ≤ M) :
    Real.log (∑ i ∈ s, w i * X i) - ∑ i ∈ s, w i * Real.log (X i) ≤
      SharpTwoPoint.optimalLogGap m M := by
  have hμlo : m ≤ ∑ i ∈ s, w i * X i :=
    le_finset_mean s w X hw0 hw1 (fun i hi => (hX i hi).1)
  have hμhi : (∑ i ∈ s, w i * X i) ≤ M :=
    finset_mean_le s w X hw0 hw1 (fun i hi => (hX i hi).2)
  exact (finset_log_gap_le_chord s w X hw0 hw1 hm hM hX).trans
    (log_sub_logChord_le_optimal hm hM hμlo hμhi)

/-- Exact conversion of a finite-sum additive-level gap to its natural-log gap. -/
theorem finset_levelI_gap_eq {ι : Type} (s : Finset ι) (w X : ι → ℝ) (ζ : ℝ) :
    levelI ζ (∑ i ∈ s, w i * X i) - ∑ i ∈ s, w i * levelI ζ (X i) =
      (1 / ζ / Real.log 2) *
        (Real.log (∑ i ∈ s, w i * X i) - ∑ i ∈ s, w i * Real.log (X i)) := by
  simp only [Meas.levelI_eq_log_mul]
  have hsum :
      (∑ i ∈ s, w i * ((1 / ζ / Real.log 2) * Real.log (X i))) =
        (1 / ζ / Real.log 2) * ∑ i ∈ s, w i * Real.log (X i) := by
    calc
      (∑ i ∈ s, w i * ((1 / ζ / Real.log 2) * Real.log (X i))) =
          ∑ i ∈ s, (1 / ζ / Real.log 2) * (w i * Real.log (X i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (1 / ζ / Real.log 2) * ∑ i ∈ s, w i * Real.log (X i) :=
        (Finset.mul_sum s (fun i => w i * Real.log (X i))
          (1 / ζ / Real.log 2)).symm
  rw [hsum]
  ring

/-- The finite-sum fixed-mean bound in base-2/`levelI` form, for `0 < ζ`. -/
theorem finset_levelI_gap_le_chord {ι : Type} (s : Finset ι) (w X : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hX : ∀ i ∈ s, m ≤ X i ∧ X i ≤ M) :
    levelI ζ (∑ i ∈ s, w i * X i) - ∑ i ∈ s, w i * levelI ζ (X i) ≤
      (1 / ζ) * (Real.log (∑ i ∈ s, w i * X i) -
        logChord m M (∑ i ∈ s, w i * X i)) / Real.log 2 := by
  rw [finset_levelI_gap_eq]
  have hgap := finset_log_gap_le_chord s w X hw0 hw1 hm hM hX
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ / Real.log 2) *
        (Real.log (∑ i ∈ s, w i * X i) - ∑ i ∈ s, w i * Real.log (X i)) ≤
        (1 / ζ / Real.log 2) * (Real.log (∑ i ∈ s, w i * X i) -
          logChord m M (∑ i ∈ s, w i * X i)) :=
      mul_le_mul_of_nonneg_left hgap hc
    _ = (1 / ζ) * (Real.log (∑ i ∈ s, w i * X i) -
        logChord m M (∑ i ∈ s, w i * X i)) / Real.log 2 := by ring

/-- Base-2/`levelI` conversion specialized to finitely many real points. -/
theorem real_finset_levelI_gap_le_chord (s : Finset ℝ) (w : ℝ → ℝ) {m M ζ : ℝ}
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M) (hx : ∀ x ∈ s, m ≤ x ∧ x ≤ M) :
    levelI ζ (∑ x ∈ s, w x * x) - ∑ x ∈ s, w x * levelI ζ x ≤
      (1 / ζ) * (Real.log (∑ x ∈ s, w x * x) -
        logChord m M (∑ x ∈ s, w x * x)) / Real.log 2 := by
  simpa only [id_eq] using
    (finset_levelI_gap_le_chord s w id hw0 hw1 hζ hm hM hx)

end SafeAgents.SharpFixedMean
