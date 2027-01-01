import Trial.Rules.RoughSharpJensenFixedMean

/-!
# Exact two-point stability for the logarithmic Jensen gap

For an endpoint law, the variance and the Jensen gap have explicit scale-free
forms.  The bounds below use only elementary logarithm estimates; in particular,
they do not assert that the generic variance constants are sharp.
-/

namespace SafeAgents.SharpStabilityTwoPoint

open SafeAgents

/-- A quadratic upper bound for `log (1 + x)`, obtained by splitting at `1 + x / 2`
and applying the tangent-line bound to both factors. -/
theorem log_one_add_le_sub_sq_div {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (x + 2)) := by
  have hx2 : 0 < x + 2 := by linarith
  have hhalf : 0 < 1 + x / 2 := by linarith
  have hratio : 0 < (1 + x) / (1 + x / 2) :=
    div_pos (by linarith) hhalf
  have h₁ : Real.log (1 + x / 2) ≤ x / 2 := by
    convert Real.log_le_sub_one_of_pos hhalf using 1 <;> ring
  have h₂ : Real.log ((1 + x) / (1 + x / 2)) ≤ x / (x + 2) := by
    convert Real.log_le_sub_one_of_pos hratio using 1 <;>
      field_simp [hhalf.ne', hx2.ne'] <;> ring
  have hlog : Real.log (1 + x) =
      Real.log (1 + x / 2) + Real.log ((1 + x) / (1 + x / 2)) := by
    rw [← Real.log_mul hhalf.ne' hratio.ne']
    congr 1
    field_simp [hhalf.ne']
  have halg : x / 2 + x / (x + 2) = x - x ^ 2 / (2 * (x + 2)) := by
    field_simp [hx2.ne']
    ring
  rw [hlog, ← halg]
  exact add_le_add h₁ h₂

/-- The scale-free gap of a two-point law with lower endpoint `1`, upper endpoint
`1 + r`, and weight `q` on the upper endpoint. -/
noncomputable def normalizedGap (q r : ℝ) : ℝ :=
  Real.log (1 + q * r) - q * Real.log (1 + r)

/-- An explicit upper bound for the normalized two-point gap. -/
theorem normalizedGap_upper {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    normalizedGap q r ≤ q * r ^ 2 / (r + 2) := by
  have hr2 : 0 < r + 2 := by linarith
  have hqr : 0 ≤ q * r := mul_nonneg hq hr
  have hupper : Real.log (1 + q * r) ≤ q * r := by
    convert Real.log_le_sub_one_of_pos (show 0 < 1 + q * r by linarith) using 1 <;> ring
  have hlower := Real.le_log_one_add_of_nonneg hr
  have hmul := mul_le_mul_of_nonneg_left hlower hq
  dsimp [normalizedGap]
  calc
    Real.log (1 + q * r) - q * Real.log (1 + r) ≤
        q * r - q * (2 * r / (r + 2)) := sub_le_sub hupper hmul
    _ = q * r ^ 2 / (r + 2) := by
      field_simp [hr2.ne']
      ring

/-- An explicit lower bound for the normalized two-point gap.  Its numerator is
positive precisely in the small-weight regime `q * (r + 4) < 2` (when `q, r > 0`). -/
theorem normalizedGap_lower {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    q * r ^ 2 * (2 - q * (r + 4)) / (2 * (r + 2) * (q * r + 2)) ≤
      normalizedGap q r := by
  have hr2 : 0 < r + 2 := by linarith
  have hqr2 : 0 < q * r + 2 := by
    have : 0 ≤ q * r := mul_nonneg hq hr
    linarith
  have hlower := Real.le_log_one_add_of_nonneg (mul_nonneg hq hr)
  have hupper := mul_le_mul_of_nonneg_left (log_one_add_le_sub_sq_div hr) hq
  dsimp [normalizedGap]
  calc
    q * r ^ 2 * (2 - q * (r + 4)) / (2 * (r + 2) * (q * r + 2)) =
        2 * (q * r) / (q * r + 2) - q * (r - r ^ 2 / (2 * (r + 2))) := by
      field_simp [hr2.ne', hqr2.ne']
      ring
    _ ≤ Real.log (1 + q * r) - q * Real.log (1 + r) := sub_le_sub hlower hupper

/-- The normalized gap is strictly positive in the explicit small-weight regime. -/
theorem normalizedGap_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hsmall : q * (r + 4) < 2) : 0 < normalizedGap q r := by
  have hlower := normalizedGap_lower hq.le hr.le (q := q) (r := r)
  have hfactor : 0 < 2 - q * (r + 4) := by linarith
  have hpos : 0 < q * r ^ 2 * (2 - q * (r + 4)) /
      (2 * (r + 2) * (q * r + 2)) := by
    positivity
  linarith

/-- The mean of the endpoint law with weight `q` on `M`. -/
noncomputable def endpointMean (m M q : ℝ) : ℝ := (1 - q) * m + q * M

/-- The exact natural-log Jensen gap of that endpoint law. -/
noncomputable def endpointGap (m M q : ℝ) : ℝ :=
  Real.log (endpointMean m M q) - ((1 - q) * Real.log m + q * Real.log M)

/-- The exact centered second moment of that endpoint law. -/
noncomputable def endpointVariance (m M q : ℝ) : ℝ := q * (1 - q) * (M - m) ^ 2

theorem endpointMean_eq_add (m M q : ℝ) :
    endpointMean m M q = m + q * (M - m) := by
  dsimp [endpointMean]
  ring

theorem endpointMean_pos {m M q : ℝ} (hm : 0 < m) (hM : m < M) (hq : 0 ≤ q) :
    0 < endpointMean m M q := by
  rw [endpointMean_eq_add]
  have : 0 ≤ q * (M - m) := mul_nonneg hq (sub_pos.mpr hM).le
  linarith

/-- The repository's two-point expectation is the explicit endpoint mean. -/
theorem expect_endpointMean (m M q : ℝ) :
    Meas.expect (SharpTwoPoint.law q) (SharpTwoPoint.count m M) = endpointMean m M q := by
  rw [SharpTwoPoint.expect_law]
  rfl

/-- The repository's two-point logarithmic gap is the explicit `endpointGap`. -/
theorem expect_endpointGap (m M q : ℝ) :
    Real.log (Meas.expect (SharpTwoPoint.law q) (SharpTwoPoint.count m M)) -
        Meas.expect (SharpTwoPoint.law q)
          (fun b => Real.log (SharpTwoPoint.count m M b)) = endpointGap m M q := by
  rw [SharpTwoPoint.expect_log_gap]
  rfl

/-- Exact variance of the repository's two-point endpoint law.  The algebraic
identity holds for every real `q`; probability hypotheses are needed only when
interpreting it as a variance. -/
theorem expect_endpointVariance (m M q : ℝ) :
    Meas.expect (SharpTwoPoint.law q) (fun b =>
      (SharpTwoPoint.count m M b -
        Meas.expect (SharpTwoPoint.law q) (SharpTwoPoint.count m M)) ^ 2) =
      endpointVariance m M q := by
  simp only [SharpTwoPoint.expect_law, SharpTwoPoint.count]
  dsimp [endpointVariance, endpointMean]
  ring

/-- In scale-free coordinates `r = (M - m) / m`, the endpoint gap is exactly
`normalizedGap q r`. -/
theorem endpointGap_eq_normalized {m M q : ℝ} (hm : 0 < m) (hM : m < M) (hq : 0 ≤ q) :
    endpointGap m M q = normalizedGap q ((M - m) / m) := by
  have hr : 0 < (M - m) / m := div_pos (sub_pos.mpr hM) hm
  have hqr : 0 ≤ q * ((M - m) / m) := mul_nonneg hq hr.le
  have hMean : endpointMean m M q = m * (1 + q * ((M - m) / m)) := by
    dsimp [endpointMean]
    field_simp [hm.ne']
    ring
  have hMfactor : M = m * (1 + (M - m) / m) := by
    field_simp [hm.ne']
    ring
  have hlogM : Real.log M = Real.log m + Real.log (1 + (M - m) / m) := by
    calc
      Real.log M = Real.log (m * (1 + (M - m) / m)) := congrArg Real.log hMfactor
      _ = Real.log m + Real.log (1 + (M - m) / m) :=
        Real.log_mul hm.ne' (ne_of_gt (show 0 < 1 + (M - m) / m by linarith))
  have hlogMean : Real.log (endpointMean m M q) =
      Real.log m + Real.log (1 + q * ((M - m) / m)) := by
    rw [hMean, Real.log_mul hm.ne' (ne_of_gt (show 0 < 1 + q * ((M - m) / m) by linarith))]
  dsimp [endpointGap, normalizedGap]
  rw [hlogMean, hlogM]
  ring

/-- Explicit upper bound for an endpoint law, in the original endpoint coordinates. -/
theorem endpointGap_upper {m M q : ℝ} (hm : 0 < m) (hM : m < M) (hq : 0 ≤ q) :
    endpointGap m M q ≤ q * (M - m) ^ 2 / (m * (M + m)) := by
  rw [endpointGap_eq_normalized hm hM hq]
  have hr : 0 ≤ (M - m) / m := (div_pos (sub_pos.mpr hM) hm).le
  have hr2 : (M - m) / m + 2 ≠ 0 := by positivity
  have hMpos : 0 < M := hm.trans hM
  calc
    normalizedGap q ((M - m) / m) ≤ q * ((M - m) / m) ^ 2 / ((M - m) / m + 2) :=
      normalizedGap_upper hq hr
    _ = q * (M - m) ^ 2 / (m * (M + m)) := by
      field_simp [hm.ne', hr2, hMpos.ne']
      ring

/-- Explicit lower bound for an endpoint law.  It is positive when
`q * (M + 3 * m) < 2 * m`, which is the original-coordinate form of the
small-weight condition `q * (r + 4) < 2`. -/
theorem endpointGap_lower {m M q : ℝ} (hm : 0 < m) (hM : m < M) (hq : 0 ≤ q) :
    q * (M - m) ^ 2 * (2 * m - q * (M + 3 * m)) /
        (2 * m * (M + m) * (endpointMean m M q + m)) ≤ endpointGap m M q := by
  rw [endpointGap_eq_normalized hm hM hq]
  have hr : 0 < (M - m) / m := div_pos (sub_pos.mpr hM) hm
  have hr2 : (M - m) / m + 2 ≠ 0 := by positivity
  have hqr2 : q * ((M - m) / m) + 2 ≠ 0 := by
    have : 0 ≤ q * ((M - m) / m) := mul_nonneg hq hr.le
    positivity
  have hMpos : 0 < M := hm.trans hM
  have hmean : 0 < endpointMean m M q := endpointMean_pos hm hM hq
  calc
    q * (M - m) ^ 2 * (2 * m - q * (M + 3 * m)) /
        (2 * m * (M + m) * (endpointMean m M q + m)) =
        q * ((M - m) / m) ^ 2 * (2 - q * ((M - m) / m + 4)) /
          (2 * ((M - m) / m + 2) * (q * ((M - m) / m) + 2)) := by
      rw [endpointMean_eq_add]
      field_simp [hm.ne', hr2, hqr2, hMpos.ne', hmean.ne']
      ring
    _ ≤ normalizedGap q ((M - m) / m) := normalizedGap_lower hq hr.le

/-- The explicit lower bound is strictly positive in its stated small-weight regime. -/
theorem endpointGap_pos_of_small {m M q : ℝ} (hm : 0 < m) (hM : m < M) (hq : 0 < q)
    (hsmall : q * (M + 3 * m) < 2 * m) : 0 < endpointGap m M q := by
  have hlower := endpointGap_lower hm hM hq.le (q := q)
  have hfactor : 0 < 2 * m - q * (M + 3 * m) := by linarith
  have hmean : 0 < endpointMean m M q := endpointMean_pos hm hM hq.le
  have hMpos : 0 < M := hm.trans hM
  have hpos : 0 < q * (M - m) ^ 2 * (2 * m - q * (M + 3 * m)) /
      (2 * m * (M + m) * (endpointMean m M q + m)) := by
    positivity
  linarith

/-- Strict concavity gives positivity for every nondegenerate endpoint law,
without the additional small-weight hypothesis. -/
theorem endpointGap_pos {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq0 : 0 < q) (hq1 : q < 1) : 0 < endpointGap m M q := by
  have hMpos : 0 < M := hm.trans hM
  have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hm) (Set.mem_Ioi.mpr hMpos)
    hM.ne (show 0 < 1 - q by linarith) hq0 (by ring)
  simp only [smul_eq_mul] at h
  dsimp [endpointGap, endpointMean]
  linarith

/-- The exact endpoint variance is positive for every nondegenerate law. -/
theorem endpointVariance_pos {m M q : ℝ} (hM : m < M) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < endpointVariance m M q := by
  dsimp [endpointVariance]
  have : 0 < 1 - q := by linarith
  have : 0 < M - m := sub_pos.mpr hM
  positivity

/-- A finite probability law has nonempty support. -/
theorem support_nonempty_of_isProb {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) : law.support.Nonempty := by
  by_contra h
  have hzero : Meas.mass law = 0 := by
    rw [Meas.mass, Finsupp.sum, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  rw [hlaw.2] at hzero
  exact one_ne_zero hzero

/-- If `X` is constant on the support, its centered second moment is zero. -/
theorem expect_variance_eq_zero_of_support_const {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {c : ℝ}
    (hX : ∀ a ∈ law.support, X a = c) :
    Meas.expect law (fun a => (X a - Meas.expect law X) ^ 2) = 0 := by
  have hmean : Meas.expect law X = c := by
    calc
      Meas.expect law X = Meas.expect law (fun _ => c) := Meas.expect_congr hX
      _ = c := by rw [compound_expect_const, hlaw.2, mul_one]
  rw [hmean]
  calc
    Meas.expect law (fun a => (X a - c) ^ 2) = Meas.expect law (fun _ => 0) := by
      apply Meas.expect_congr
      intro a ha
      rw [hX a ha]
      ring
    _ = 0 := by simp [compound_expect_const]

/-- Positive centered second moment forces two distinct values on the support. -/
theorem nonconst_of_variance_pos {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ}
    (hv : 0 < Meas.expect law (fun a => (X a - Meas.expect law X) ^ 2)) :
    ∃ a ∈ law.support, ∃ b ∈ law.support, X a ≠ X b := by
  obtain ⟨a₀, ha₀⟩ := support_nonempty_of_isProb hlaw
  by_cases hnonconst : ∃ a ∈ law.support, ∃ b ∈ law.support, X a ≠ X b
  · exact hnonconst
  · exfalso
    have hconst : ∀ b ∈ law.support, X b = X a₀ := by
      intro b hb
      by_contra hba
      exact hnonconst ⟨b, hb, a₀, ha₀, hba⟩
    have hzero := expect_variance_eq_zero_of_support_const hlaw hconst
    linarith

/-- **Strictness from positive variance.**  No numerical variance lower-bound
constant is needed: positive variance gives nonconstant support, and strict
Jensen for `Real.log` gives a strictly positive gap. -/
theorem expect_log_gap_pos_of_variance_pos {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ}
    (hX : ∀ a ∈ law.support, 0 < X a)
    (hv : 0 < Meas.expect law (fun a => (X a - Meas.expect law X) ^ 2)) :
    0 < Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) := by
  have hnonconst := nonconst_of_variance_pos hlaw hv
  have hstrict := Meas.expect_log_lt_log_expect hlaw hX hnonconst
  linarith

/-- The same strictness statement for the additive level when `ζ > 0`. -/
theorem expect_levelI_gap_pos_of_variance_pos {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hX : ∀ a ∈ law.support, 0 < X a)
    (hv : 0 < Meas.expect law (fun a => (X a - Meas.expect law X) ^ 2)) :
    0 < levelI ζ (Meas.expect law X) - Meas.expect law (fun a => levelI ζ (X a)) := by
  have hnonconst := nonconst_of_variance_pos hlaw hv
  exact sub_pos.mpr (Meas.expect_levelI_lt_levelI_expect hlaw hζ hX hnonconst)

end SafeAgents.SharpStabilityTwoPoint
