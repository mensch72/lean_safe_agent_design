import Trial.Rules.RoughSharpJensenLevelITransfer
import Trial.Rules.RoughSharpJensenMixtureStability
import Trial.Rules.RoughSharpJensenTwoPointStability

/-!
# Quantitative variance bounds for the logarithmic Jensen gap

The two scalar supports are proved by monotonicity on either side of the
tangent point.  Averaging them gives unconditional finite-support variance
bounds and, through the existing level-scale identities, level-I bounds.
-/

namespace SafeAgents.SharpVariance

open SafeAgents

/-- Pointwise lower quadratic support: for `x, μ ≥ c > 0`,
`log x ≥ log μ + (x-μ)/μ - (x-μ)²/(2 c²)`. -/
theorem tangent_sub_quadratic_le_log_of_lower {c μ x : ℝ} (hc : 0 < c) (hμ : c ≤ μ) (hx : c ≤ x) :
    Real.log μ + (x - μ) / μ - (x - μ) ^ 2 / (2 * c ^ 2) ≤ Real.log x := by
  let F : ℝ → ℝ := fun t =>
    Real.log t - (Real.log μ + (t - μ) / μ - (t - μ) ^ 2 / (2 * c ^ 2))
  have hμpos : 0 < μ := lt_of_lt_of_le hc hμ
  have hFμ : F μ = 0 := by
    dsimp [F]
    ring
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt F ((t - μ) * (t * μ - c ^ 2) / (c ^ 2 * t * μ)) t := by
    intro t ht
    have htne : t ≠ 0 := ht.ne'
    have hμne : μ ≠ 0 := hμpos.ne'
    have hcne : c ≠ 0 := hc.ne'
    have hlog : HasDerivAt (fun t : ℝ => Real.log t) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log htne
    have hlin : HasDerivAt (fun t : ℝ => (t - μ) / μ) (1 / μ) t := by
      have h1 : HasDerivAt (fun t : ℝ => t - μ) 1 t := by
        simpa using (hasDerivAt_id t).sub_const μ
      simpa using h1.div_const μ
    have hquad : HasDerivAt (fun t : ℝ => (t - μ) ^ 2 / (2 * c ^ 2)) ((t - μ) / c ^ 2) t := by
      have h1 : HasDerivAt (fun t : ℝ => t - μ) 1 t := by
        simpa using (hasDerivAt_id t).sub_const μ
      have h2 : HasDerivAt (fun t : ℝ => (t - μ) ^ 2) (2 * (t - μ)) t := by
        simpa using h1.fun_pow 2
      have h3 : HasDerivAt (fun t : ℝ => (t - μ) ^ 2 / (2 * c ^ 2))
          ((2 * (t - μ)) / (2 * c ^ 2)) t := h2.div_const (2 * c ^ 2)
      have heq : (2 * (t - μ)) / (2 * c ^ 2) = (t - μ) / c ^ 2 := by
        field_simp [hcne]
      rw [heq] at h3
      exact h3
    have hinner : HasDerivAt
        (fun t : ℝ => Real.log μ + (t - μ) / μ - (t - μ) ^ 2 / (2 * c ^ 2))
        (1 / μ - (t - μ) / c ^ 2) t := by
      have hconst : HasDerivAt (fun _ : ℝ => Real.log μ) 0 t := hasDerivAt_const t _
      convert (hconst.add hlin).sub hquad using 1
      ring
    have hF := hlog.sub hinner
    have hcalc : 1 / t - (1 / μ - (t - μ) / c ^ 2) =
        (t - μ) * (t * μ - c ^ 2) / (c ^ 2 * t * μ) := by
      field_simp [hcne, htne, hμne]
      ring
    rw [hcalc] at hF
    exact hF
  have hdiff : DifferentiableOn ℝ F (Set.Ioi 0) := by
    intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn F (Set.Ici c) := by
    apply hdiff.continuousOn.mono ?_
    intro t ht
    exact lt_of_lt_of_le hc ht
  -- on [c, μ] F is antitone
  have hanti : AntitoneOn F (Set.Icc c μ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc c μ)
    · exact hcont.mono (fun t ht => ht.1)
    · exact hdiff.mono (by
        intro t ht
        have := interior_subset ht
        exact lt_of_lt_of_le hc this.1)
    · intro t ht
      have htI : t ∈ Set.Icc c μ := interior_subset ht
      have htpos : 0 < t := lt_of_lt_of_le hc htI.1
      rw [(hderiv t htpos).deriv]
      have htc : c ≤ t := htI.1
      have htμ : t ≤ μ := htI.2
      have hnum : t * μ - c ^ 2 ≥ 0 := by
        nlinarith [htc, htμ, hc, hμ]
      have hden : 0 < c ^ 2 * t * μ := by positivity
      have hle : t - μ ≤ 0 := by linarith [htμ]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg hle hnum
      · exact hden.le
  -- on [μ, ∞) F is monotone
  have hmono : MonotoneOn F (Set.Ici μ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici μ)
    · exact hcont.mono (fun t ht => le_trans hμ ht)
    · exact hdiff.mono (by
        intro t ht
        exact lt_of_lt_of_le hμpos (interior_subset ht))
    · intro t ht
      have htI : t ∈ Set.Ici μ := interior_subset ht
      have htpos : 0 < t := lt_of_lt_of_le hμpos htI
      rw [(hderiv t htpos).deriv]
      have htge : μ ≤ t := htI
      have hnum : t * μ - c ^ 2 ≥ 0 := by
        nlinarith [htge, hc, hμ]
      have hden : 0 < c ^ 2 * t * μ := by positivity
      have hge : 0 ≤ t - μ := by linarith [htge]
      exact div_nonneg (mul_nonneg hge hnum) hden.le
  -- conclude
  rcases le_total x μ with hxle | hxge
  · have hxI : x ∈ Set.Icc c μ := Set.mem_Icc.mpr ⟨hx, hxle⟩
    have hμI : μ ∈ Set.Icc c μ := Set.mem_Icc.mpr ⟨hμ, le_rfl⟩
    have := hanti hxI hμI hxle
    have hFx : 0 ≤ F x := by
      rw [← hFμ]
      exact this
    dsimp [F] at hFx
    linarith
  · have hxI : x ∈ Set.Ici μ := Set.mem_Ici.mpr hxge
    have hμI : μ ∈ Set.Ici μ := Set.mem_Ici.mpr le_rfl
    have := hmono hμI hxI hxge
    have hFx : 0 ≤ F x := by
      rw [← hFμ]
      exact this
    dsimp [F] at hFx
    linarith


/-- Upper quadratic support for `log`, with both points below `c`. -/
theorem log_le_tangent_sub_quadratic_of_upper {c μ x : ℝ}
    (hμ : 0 < μ) (hx : 0 < x) (hμc : μ ≤ c) (hxc : x ≤ c) :
    Real.log x ≤ Real.log μ + (x - μ) / μ - (x - μ) ^ 2 / (2 * c ^ 2) := by
  have hc : 0 < c := hμ.trans_le hμc
  let F : ℝ → ℝ := fun t =>
    Real.log μ + (t - μ) / μ - (t - μ) ^ 2 / (2 * c ^ 2) - Real.log t
  have hFμ : F μ = 0 := by
    dsimp [F]
    ring
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt F ((t - μ) * (c ^ 2 - t * μ) / (c ^ 2 * t * μ)) t := by
    intro t ht
    have htne : t ≠ 0 := ht.ne'
    have hμne : μ ≠ 0 := hμ.ne'
    have hcne : c ≠ 0 := hc.ne'
    have hlog : HasDerivAt (fun t : ℝ => Real.log t) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log htne
    have hlin : HasDerivAt (fun t : ℝ => (t - μ) / μ) (1 / μ) t := by
      have h1 : HasDerivAt (fun t : ℝ => t - μ) 1 t := by
        simpa using (hasDerivAt_id t).sub_const μ
      simpa using h1.div_const μ
    have hquad : HasDerivAt (fun t : ℝ => (t - μ) ^ 2 / (2 * c ^ 2))
        ((t - μ) / c ^ 2) t := by
      have h1 : HasDerivAt (fun t : ℝ => t - μ) 1 t := by
        simpa using (hasDerivAt_id t).sub_const μ
      have h2 : HasDerivAt (fun t : ℝ => (t - μ) ^ 2) (2 * (t - μ)) t := by
        simpa using h1.fun_pow 2
      have h3 : HasDerivAt (fun t : ℝ => (t - μ) ^ 2 / (2 * c ^ 2))
          ((2 * (t - μ)) / (2 * c ^ 2)) t := h2.div_const (2 * c ^ 2)
      have heq : (2 * (t - μ)) / (2 * c ^ 2) = (t - μ) / c ^ 2 := by
        field_simp [hcne]
      rw [heq] at h3
      exact h3
    have hinner : HasDerivAt
        (fun t : ℝ => Real.log μ + (t - μ) / μ - (t - μ) ^ 2 / (2 * c ^ 2))
        (1 / μ - (t - μ) / c ^ 2) t := by
      have hconst : HasDerivAt (fun _ : ℝ => Real.log μ) 0 t := hasDerivAt_const t _
      convert (hconst.add hlin).sub hquad using 1
      ring
    have hF := hinner.sub hlog
    have hcalc : 1 / μ - (t - μ) / c ^ 2 - 1 / t =
        (t - μ) * (c ^ 2 - t * μ) / (c ^ 2 * t * μ) := by
      field_simp [hcne, htne, hμne]
      ring
    rw [hcalc] at hF
    exact hF
  have hdiff : DifferentiableOn ℝ F (Set.Ioi 0) := by
    intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  rcases le_total x μ with hxμ | hμx
  · have hanti : AntitoneOn F (Set.Icc x μ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x μ)
      · exact hdiff.continuousOn.mono (fun t ht => hx.trans_le ht.1)
      · exact hdiff.mono (fun t ht => hx.trans_le (interior_subset ht).1)
      · intro t ht
        have htI : t ∈ Set.Icc x μ := interior_subset ht
        have htpos : 0 < t := hx.trans_le htI.1
        rw [(hderiv t htpos).deriv]
        have htc : t ≤ c := htI.2.trans hμc
        have hprod : t * μ ≤ c * c :=
          mul_le_mul htc hμc hμ.le hc.le
        have hnum : 0 ≤ c ^ 2 - t * μ := by nlinarith
        have hden : 0 < c ^ 2 * t * μ := by positivity
        apply div_nonpos_of_nonpos_of_nonneg _ hden.le
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htI.2) hnum
    have hxx : x ∈ Set.Icc x μ := Set.left_mem_Icc.mpr hxμ
    have hμm : μ ∈ Set.Icc x μ := Set.right_mem_Icc.mpr hxμ
    have hle := hanti hxx hμm hxμ
    rw [hFμ] at hle
    dsimp [F] at hle
    linarith
  · have hmono : MonotoneOn F (Set.Icc μ x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc μ x)
      · exact hdiff.continuousOn.mono (fun t ht => hμ.trans_le ht.1)
      · exact hdiff.mono (fun t ht => hμ.trans_le (interior_subset ht).1)
      · intro t ht
        have htI : t ∈ Set.Icc μ x := interior_subset ht
        have htpos : 0 < t := hμ.trans_le htI.1
        rw [(hderiv t htpos).deriv]
        have htc : t ≤ c := htI.2.trans hxc
        have hprod : t * μ ≤ c * c :=
          mul_le_mul htc hμc hμ.le hc.le
        have hnum : 0 ≤ c ^ 2 - t * μ := by nlinarith
        have hden : 0 < c ^ 2 * t * μ := by positivity
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr htI.1) hnum) hden.le
    have hμm : μ ∈ Set.Icc μ x := Set.left_mem_Icc.mpr hμx
    have hxx : x ∈ Set.Icc μ x := Set.right_mem_Icc.mpr hμx
    have hle := hmono hμm hxx hμx
    rw [hFμ] at hle
    dsimp [F] at hle
    linarith


/-- The `M`-quadratic upper support on a positive interval `[m,M]`. -/
theorem log_le_tangent_sub_quadratic {m M μ x : ℝ} (hm : 0 < m) (_hM : m < M)
    (hμlo : m ≤ μ) (hμhi : μ ≤ M) (hxlo : m ≤ x) (hxhi : x ≤ M) :
    Real.log x ≤ Real.log μ + (x - μ) / μ - (x - μ) ^ 2 / (2 * M ^ 2) :=
  log_le_tangent_sub_quadratic_of_upper (hm.trans_le hμlo) (hm.trans_le hxlo) hμhi hxhi

/-- The `m`-quadratic lower support on a positive interval `[m,M]`. -/
theorem tangent_sub_quadratic_le_log {m M μ x : ℝ} (hm : 0 < m) (_hM : m < M)
    (hμlo : m ≤ μ) (_hμhi : μ ≤ M) (hxlo : m ≤ x) (_hxhi : x ≤ M) :
    Real.log μ + (x - μ) / μ - (x - μ) ^ 2 / (2 * m ^ 2) ≤ Real.log x :=
  tangent_sub_quadratic_le_log_of_lower hm hμlo hxlo

/-- Both quantitative natural-log Jensen bounds for a finite-support law.
Only the values on `law.support` are constrained. -/
theorem expect_log_gap_variance_bounds {Ω : Type} {law : Meas ℝ Ω} {X : Ω → ℝ}
    {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (_hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.variance law X / (2 * M ^ 2) ≤ SharpStability.logGap law X ∧
      SharpStability.logGap law X ≤ SharpStability.variance law X / (2 * m ^ 2) := by
  let μ := Meas.expect law X
  let v := Meas.expect law (fun ω => (X ω - μ) ^ 2)
  change v / (2 * M ^ 2) ≤ Real.log μ - Meas.expect law (fun ω => Real.log (X ω)) ∧
    Real.log μ - Meas.expect law (fun ω => Real.log (X ω)) ≤ v / (2 * m ^ 2)
  have hμlo : m ≤ μ := by
    dsimp [μ]
    exact Meas.le_expect_of_isProb_on_support hlaw (fun ω hω => (hX ω hω).1)
  have hμhi : μ ≤ M := by
    dsimp [μ]
    exact Meas.expect_le_of_isProb_on_support hlaw (fun ω hω => (hX ω hω).2)
  have hμpos : 0 < μ := hm.trans_le hμlo
  have hpoint_lower : ∀ ω ∈ law.support,
      (X ω - μ) ^ 2 / (2 * M ^ 2) ≤
        Real.log μ - Real.log (X ω) + (X ω - μ) / μ := by
    intro ω hω
    have h := log_le_tangent_sub_quadratic_of_upper (c := M) (μ := μ) (x := X ω)
      hμpos (hm.trans_le (hX ω hω).1) hμhi (hX ω hω).2
    linarith
  have hpoint_upper : ∀ ω ∈ law.support,
      Real.log μ - Real.log (X ω) + (X ω - μ) / μ ≤
        (X ω - μ) ^ 2 / (2 * m ^ 2) := by
    intro ω hω
    have h := tangent_sub_quadratic_le_log_of_lower (c := m) (μ := μ) (x := X ω)
      hm hμlo (hX ω hω).1
    linarith
  have havg_lower := Meas.expect_mono hlaw.1 hpoint_lower
  have havg_upper := Meas.expect_mono hlaw.1 hpoint_upper
  have hcenter : Meas.expect law (fun ω => (X ω - μ) / μ) = 0 := by
    rw [show (fun ω => (X ω - μ) / μ) = (fun ω => μ⁻¹ * (X ω - μ)) by
      funext ω
      ring]
    rw [expect_mul_left, expect_sub_fun, expect_const, hlaw.2]
    dsimp [μ]
    ring
  have hleft (c : ℝ) :
      Meas.expect law (fun ω => (X ω - μ) ^ 2 / (2 * c ^ 2)) = v / (2 * c ^ 2) := by
    rw [show (fun ω => (X ω - μ) ^ 2 / (2 * c ^ 2)) =
      (fun ω => (2 * c ^ 2)⁻¹ * (X ω - μ) ^ 2) by
        funext ω
        ring]
    rw [expect_mul_left]
    dsimp [v]
    ring
  have hright :
      Meas.expect law (fun ω => Real.log μ - Real.log (X ω) + (X ω - μ) / μ) =
        Real.log μ - Meas.expect law (fun ω => Real.log (X ω)) := by
    rw [Meas.expect_add_fun, expect_sub_fun, hcenter]
    rw [compound_expect_const, hlaw.2]
    ring
  rw [hleft M, hright] at havg_lower
  rw [hleft m, hright] at havg_upper
  exact ⟨havg_lower, havg_upper⟩

/-- The lower quantitative Jensen bound, as a separate declaration. -/
theorem expect_log_gap_lower_variance {Ω : Type} {law : Meas ℝ Ω} {X : Ω → ℝ}
    {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.variance law X / (2 * M ^ 2) ≤ SharpStability.logGap law X :=
  (expect_log_gap_variance_bounds hlaw hm hM hX).1

/-- The upper quantitative Jensen bound, as a separate declaration. -/
theorem expect_log_gap_upper_variance {Ω : Type} {law : Meas ℝ Ω} {X : Ω → ℝ}
    {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.logGap law X ≤ SharpStability.variance law X / (2 * m ^ 2) :=
  (expect_log_gap_variance_bounds hlaw hm hM hX).2

/-- The same two bounds when the range hypothesis holds at every outcome. -/
theorem expect_log_gap_variance_bounds_of_forall {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.variance law X / (2 * M ^ 2) ≤ SharpStability.logGap law X ∧
      SharpStability.logGap law X ≤ SharpStability.variance law X / (2 * m ^ 2) :=
  expect_log_gap_variance_bounds hlaw hm hM (fun ω _ => hX ω)

/-- Unconditional additive level-I variance bounds for positive `ζ`. -/
theorem expect_levelI_variance_bounds_of_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M ζ : ℝ} (hlaw : Meas.IsProb law) (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.variance law X / (2 * M ^ 2 * ζ * Real.log 2) ≤
        levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ∧
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
        SharpStability.variance law X / (2 * m ^ 2 * ζ * Real.log 2) := by
  apply SharpStability.levelI_variance_bounds_of_pos
    (v := SharpStability.variance law X) hζ
  · exact expect_log_gap_lower_variance hlaw hm hM hX
  · exact expect_log_gap_upper_variance hlaw hm hM hX

/-- Unconditional additive level-I variance bounds for negative `ζ`.
The scale is negative, so the `m²` bound is below the gap and the `M²` bound
is above it. -/
theorem expect_levelI_variance_bounds_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M ζ : ℝ} (hlaw : Meas.IsProb law) (hζ : ζ < 0)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.variance law X / (2 * m ^ 2 * ζ * Real.log 2) ≤
        levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ∧
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
        SharpStability.variance law X / (2 * M ^ 2 * ζ * Real.log 2) := by
  apply SharpStability.levelI_variance_bounds_of_neg
    (v := SharpStability.variance law X) hζ
  · exact expect_log_gap_lower_variance hlaw hm hM hX
  · exact expect_log_gap_upper_variance hlaw hm hM hX

/-- The centered second moment is nonnegative for every nonnegative finite law. -/
theorem variance_nonneg {Ω : Type} {law : Meas ℝ Ω} (hlaw : Meas.NonNeg law)
    (X : Ω → ℝ) : 0 ≤ SharpStability.variance law X := by
  apply Meas.expect_nonneg hlaw
  intro ω _
  exact sq_nonneg _

/-- Positive variance gives a strictly positive logarithmic Jensen gap,
quantitatively through the `M²` lower bound. -/
theorem expect_log_gap_pos_of_variance_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M)
    (hv : 0 < SharpStability.variance law X) :
    0 < SharpStability.logGap law X := by
  have hlower := expect_log_gap_lower_variance hlaw hm hM hX
  have hMpos : 0 < M := hm.trans hM
  have hpos : 0 < SharpStability.variance law X / (2 * M ^ 2) :=
    div_pos hv (by positivity)
  exact hpos.trans_le hlower

/-- For finite probability laws, the logarithmic Jensen gap vanishes exactly
when the centered second moment vanishes. -/
theorem expect_log_gap_eq_zero_iff_variance_eq_zero {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.logGap law X = 0 ↔ SharpStability.variance law X = 0 := by
  constructor
  · intro hgap
    by_contra hv
    have hvpos : 0 < SharpStability.variance law X :=
      lt_of_le_of_ne (variance_nonneg hlaw.1 X) (Ne.symm hv)
    have hpos := expect_log_gap_pos_of_variance_pos hlaw hm hM hX hvpos
    rw [hgap] at hpos
    exact (lt_irrefl 0 hpos).elim
  · intro hv
    have hu := expect_log_gap_upper_variance hlaw hm hM hX
    have hn : 0 ≤ SharpStability.logGap law X :=
      SharpUniversal.expect_log_gap_nonneg hlaw
        (fun ω hω => hm.trans_le (hX ω hω).1)
    rw [hv] at hu
    simp only [zero_div] at hu
    exact le_antisymm hu hn

/-- Zero centered second moment characterizes constancy on the support. -/
theorem variance_eq_zero_iff_support_const {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.variance law X = 0 ↔ ∃ c, ∀ ω ∈ law.support, X ω = c := by
  constructor
  · intro hv
    have hgap : SharpStability.logGap law X = 0 :=
      (expect_log_gap_eq_zero_iff_variance_eq_zero hlaw hm hM hX).2 hv
    obtain ⟨a, ha⟩ := SharpStabilityTwoPoint.support_nonempty_of_isProb hlaw
    refine ⟨X a, ?_⟩
    intro b hb
    by_contra hba
    have hnonconst : ∃ a ∈ law.support, ∃ b ∈ law.support, X a ≠ X b :=
      ⟨b, hb, a, ha, hba⟩
    have hstrict := Meas.expect_log_lt_log_expect hlaw
      (fun ω hω => hm.trans_le (hX ω hω).1) hnonconst
    have hpos : 0 < SharpStability.logGap law X := sub_pos.mpr hstrict
    rw [hgap] at hpos
    exact (lt_irrefl 0 hpos).elim
  · rintro ⟨c, hc⟩
    simpa only [SharpStability.variance] using
      (SharpStabilityTwoPoint.expect_variance_eq_zero_of_support_const hlaw hc)

/-- The logarithmic Jensen gap is zero exactly for support-constant `X`. -/
theorem expect_log_gap_eq_zero_iff_support_const {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    SharpStability.logGap law X = 0 ↔ ∃ c, ∀ ω ∈ law.support, X ω = c :=
  (expect_log_gap_eq_zero_iff_variance_eq_zero hlaw hm hM hX).trans
    (variance_eq_zero_iff_support_const hlaw hm hM hX)

/-- Positive variance also makes the additive level-I gap strictly positive
when `ζ > 0`. -/
theorem expect_levelI_gap_pos_of_variance_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M ζ : ℝ} (hlaw : Meas.IsProb law) (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M)
    (hv : 0 < SharpStability.variance law X) :
    0 < levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) := by
  rw [SharpStability.expect_levelI_gap_eq_levelScale_mul]
  exact mul_pos (SharpStability.levelScale_pos hζ)
    (expect_log_gap_pos_of_variance_pos hlaw hm hM hX hv)

/-- For negative `ζ`, positive variance makes the additive level-I gap
strictly negative. -/
theorem expect_levelI_gap_neg_of_variance_pos_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M ζ : ℝ} (hlaw : Meas.IsProb law) (hζ : ζ < 0)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M)
    (hv : 0 < SharpStability.variance law X) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) < 0 := by
  rw [SharpStability.expect_levelI_gap_eq_levelScale_mul]
  exact mul_neg_of_neg_of_pos (SharpStability.levelScale_neg hζ)
    (expect_log_gap_pos_of_variance_pos hlaw hm hM hX hv)

end SafeAgents.SharpVariance
