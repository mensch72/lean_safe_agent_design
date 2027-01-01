import Trial.Rules.RoughSharpJensenFixedMean
import SafeAgents.Core.Linear

/-!
# Mixture decomposition and a counterexample to interior-mass lower bounds

The logarithmic Jensen gap of a two-component mixture is the weighted sum of
the within-component gaps plus the Jensen gap between the component means.
The last term gives an explicit positive lower bound when the means differ.
In particular, mass in the interior alone cannot imply a positive gap: a point
mass at an interior point has interior mass one and gap zero.
-/

namespace SafeAgents.SharpStability

open SafeAgents
open SafeAgents.SharpUniversal

noncomputable section

variable {Ω : Type}

/-- A two-component finite-support mixture, with weight `q` on the first law. -/
def mix (q : ℝ) (law₁ law₂ : Meas ℝ Ω) : Meas ℝ Ω :=
  q • law₁ + (1 - q) • law₂

/-- The natural-log Jensen gap of a finite-support law. -/
def logGap (law : Meas ℝ Ω) (X : Ω → ℝ) : ℝ :=
  Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω))

/-- The variance about the expectation under a finite-support law. -/
def variance (law : Meas ℝ Ω) (X : Ω → ℝ) : ℝ :=
  Meas.expect law (fun ω => (X ω - Meas.expect law X) ^ 2)

/-- The additive-level Jensen gap. -/
def levelGap (ζ : ℝ) (law : Meas ℝ Ω) (X : Ω → ℝ) : ℝ :=
  levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω))

/-- The Jensen gap between two positive component means. -/
def betweenGap (q μ₁ μ₂ : ℝ) : ℝ :=
  Real.log (q * μ₁ + (1 - q) * μ₂) -
    (q * Real.log μ₁ + (1 - q) * Real.log μ₂)

/-- The mass assigned by a finite law to values of `X` in the closed interval `[a,b]`. -/
def intervalMass (law : Meas ℝ Ω) (X : Ω → ℝ) (a b : ℝ) : ℝ :=
  Meas.expect law (fun ω => if a ≤ X ω ∧ X ω ≤ b then 1 else 0)

/-- The positive chord-remainder constant proposed in target 3. -/
def proposedInteriorConstant (m M δ : ℝ) : ℝ :=
  min (Real.log (m + δ) - logChord m M (m + δ))
    (Real.log (M - δ) - logChord m M (M - δ))

/-- Expectation is linear in a two-component mixture. -/
theorem expect_mix (q : ℝ) (law₁ law₂ : Meas ℝ Ω) (f : Ω → ℝ) :
    Meas.expect (mix q law₁ law₂) f =
      q * Meas.expect law₁ f + (1 - q) * Meas.expect law₂ f := by
  simp [mix, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

/-- A convex mixture of probability laws is a probability law. -/
theorem isProb_mix {law₁ law₂ : Meas ℝ Ω} (h₁ : Meas.IsProb law₁)
    (h₂ : Meas.IsProb law₂) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Meas.IsProb (mix q law₁ law₂) := by
  refine ⟨?_, ?_⟩
  · intro ω
    have h₁' : 0 ≤ q * law₁ ω := mul_nonneg hq0 (h₁.1 ω)
    have h₂' : 0 ≤ (1 - q) * law₂ ω :=
      mul_nonneg (sub_nonneg.mpr hq1) (h₂.1 ω)
    simpa [mix, smul_eq_mul] using add_nonneg h₁' h₂'
  · change Meas.mass (q • law₁ + (1 - q) • law₂) = 1
    rw [Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
      ← Meas.mass_eq_expect, ← Meas.mass_eq_expect, h₁.2, h₂.2]
    ring

/-- Expanding a squared deviation about an arbitrary center gives the variance
plus the squared distance between the center and the mean. -/
theorem expect_sq_sub_center {law : Meas ℝ Ω} (hlaw : Meas.IsProb law)
    (X : Ω → ℝ) (a : ℝ) :
    Meas.expect law (fun ω => (X ω - a) ^ 2) =
      variance law X + (Meas.expect law X - a) ^ 2 := by
  let μ := Meas.expect law X
  have hcenter : Meas.expect law (fun ω => X ω - μ) = 0 := by
    dsimp [μ]
    rw [expect_sub_fun, expect_const, hlaw.2]
    ring
  rw [show (fun ω => (X ω - a) ^ 2) =
      (fun ω => (X ω - μ) ^ 2 + 2 * (μ - a) * (X ω - μ) + (μ - a) ^ 2) by
    funext ω
    dsimp [μ]
    ring]
  simp only [Meas.expect_add_fun, expect_mul_left, expect_const, hcenter,
    hlaw.2, one_mul, mul_zero, add_zero]
  dsimp [variance, μ]

/-- The exact within/between decomposition of variance for a two-component mixture. -/
theorem variance_mix {law₁ law₂ : Meas ℝ Ω} (h₁ : Meas.IsProb law₁)
    (h₂ : Meas.IsProb law₂) (q : ℝ) (X : Ω → ℝ) :
    variance (mix q law₁ law₂) X =
      q * variance law₁ X + (1 - q) * variance law₂ X +
        q * (1 - q) * (Meas.expect law₁ X - Meas.expect law₂ X) ^ 2 := by
  let μ₁ := Meas.expect law₁ X
  let μ₂ := Meas.expect law₂ X
  let μ := q * μ₁ + (1 - q) * μ₂
  have hμ : Meas.expect (mix q law₁ law₂) X = μ := by
    simp [μ, μ₁, μ₂, expect_mix]
  change variance (mix q law₁ law₂) X =
    q * variance law₁ X + (1 - q) * variance law₂ X + q * (1 - q) * (μ₁ - μ₂) ^ 2
  calc
    variance (mix q law₁ law₂) X =
        Meas.expect (mix q law₁ law₂) (fun ω => (X ω - μ) ^ 2) := by
      rw [variance, hμ]
    _ = q * Meas.expect law₁ (fun ω => (X ω - μ) ^ 2) +
        (1 - q) * Meas.expect law₂ (fun ω => (X ω - μ) ^ 2) :=
      expect_mix q law₁ law₂ _
    _ = q * (variance law₁ X + (μ₁ - μ) ^ 2) +
        (1 - q) * (variance law₂ X + (μ₂ - μ) ^ 2) := by
      rw [expect_sq_sub_center h₁, expect_sq_sub_center h₂]
    _ = q * variance law₁ X + (1 - q) * variance law₂ X +
        q * (1 - q) * (μ₁ - μ₂) ^ 2 := by
      dsimp [μ]
      ring

/-- The exact within/between decomposition of the logarithmic Jensen gap. -/
theorem logGap_mix (q : ℝ) (law₁ law₂ : Meas ℝ Ω) (X : Ω → ℝ) :
    logGap (mix q law₁ law₂) X =
      q * logGap law₁ X + (1 - q) * logGap law₂ X +
        betweenGap q (Meas.expect law₁ X) (Meas.expect law₂ X) := by
  simp only [logGap, betweenGap, expect_mix]
  ring

/-- The between-component gap is a lower bound for the gap of the mixture. -/
theorem betweenGap_le_logGap_mix {law₁ law₂ : Meas ℝ Ω}
    (h₁ : Meas.IsProb law₁) (h₂ : Meas.IsProb law₂) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {X : Ω → ℝ}
    (hX₁ : ∀ ω ∈ law₁.support, 0 < X ω)
    (hX₂ : ∀ ω ∈ law₂.support, 0 < X ω) :
    betweenGap q (Meas.expect law₁ X) (Meas.expect law₂ X) ≤
      logGap (mix q law₁ law₂) X := by
  rw [logGap_mix]
  have hg₁ : 0 ≤ logGap law₁ X := expect_log_gap_nonneg h₁ hX₁
  have hg₂ : 0 ≤ logGap law₂ X := expect_log_gap_nonneg h₂ hX₂
  have ht₁ : 0 ≤ q * logGap law₁ X := mul_nonneg hq0 hg₁
  have ht₂ : 0 ≤ (1 - q) * logGap law₂ X :=
    mul_nonneg (sub_nonneg.mpr hq1) hg₂
  linarith

/-- Strict concavity makes the between-component gap positive for distinct
positive means and genuinely mixed weights. -/
theorem betweenGap_pos {q μ₁ μ₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) :
    0 < betweenGap q μ₁ μ₂ := by
  have h := strictConcaveOn_log_Ioi.2
    (show μ₁ ∈ Set.Ioi (0 : ℝ) from hμ₁)
    (show μ₂ ∈ Set.Ioi (0 : ℝ) from hμ₂)
    hne hq0 (sub_pos.mpr hq1) (by ring)
  exact sub_pos.mpr (by simpa only [betweenGap, smul_eq_mul] using h)

/-- Distinct positive component means give a strictly positive mixture gap. -/
theorem logGap_mix_pos_of_means_ne {law₁ law₂ : Meas ℝ Ω}
    (h₁ : Meas.IsProb law₁) (h₂ : Meas.IsProb law₂) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {X : Ω → ℝ}
    (hX₁ : ∀ ω ∈ law₁.support, 0 < X ω)
    (hX₂ : ∀ ω ∈ law₂.support, 0 < X ω)
    (hμ₁ : 0 < Meas.expect law₁ X) (hμ₂ : 0 < Meas.expect law₂ X)
    (hne : Meas.expect law₁ X ≠ Meas.expect law₂ X) :
    0 < logGap (mix q law₁ law₂) X := by
  have hb := betweenGap_pos hq0 hq1 hμ₁ hμ₂ hne
  have hle := betweenGap_le_logGap_mix h₁ h₂ hq0.le hq1.le hX₁ hX₂
  linarith

/-- The additive-level gap is the natural-log gap with its exact positive scale factor. -/
theorem levelGap_eq (ζ : ℝ) (law : Meas ℝ Ω) (X : Ω → ℝ) :
    levelGap ζ law X = (1 / ζ / Real.log 2) * logGap law X := by
  exact expect_levelI_gap_eq law X ζ

/-- The within/between decomposition transferred to additive level. -/
theorem levelGap_mix (ζ q : ℝ) (law₁ law₂ : Meas ℝ Ω) (X : Ω → ℝ) :
    levelGap ζ (mix q law₁ law₂) X =
      q * levelGap ζ law₁ X + (1 - q) * levelGap ζ law₂ X +
        (1 / ζ / Real.log 2) * betweenGap q (Meas.expect law₁ X) (Meas.expect law₂ X) := by
  simp only [levelGap_eq, logGap_mix]
  ring

/-- The scaled between-component gap is an explicit lower bound for the
additive-level gap of a mixture when `ζ > 0`. -/
theorem scaled_betweenGap_le_levelGap_mix {law₁ law₂ : Meas ℝ Ω}
    (h₁ : Meas.IsProb law₁) (h₂ : Meas.IsProb law₂) {q ζ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hζ : 0 < ζ) {X : Ω → ℝ}
    (hX₁ : ∀ ω ∈ law₁.support, 0 < X ω)
    (hX₂ : ∀ ω ∈ law₂.support, 0 < X ω) :
    (1 / ζ / Real.log 2) * betweenGap q (Meas.expect law₁ X) (Meas.expect law₂ X) ≤
      levelGap ζ (mix q law₁ law₂) X := by
  rw [levelGap_eq]
  apply mul_le_mul_of_nonneg_left
    (betweenGap_le_logGap_mix h₁ h₂ hq0 hq1 hX₁ hX₂)
  exact (div_pos (div_pos zero_lt_one hζ) (Real.log_pos one_lt_two)).le

/-- Distinct positive component means also give a strictly positive
additive-level gap when `ζ > 0`. -/
theorem levelGap_mix_pos_of_means_ne {law₁ law₂ : Meas ℝ Ω}
    (h₁ : Meas.IsProb law₁) (h₂ : Meas.IsProb law₂) {q ζ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hζ : 0 < ζ) {X : Ω → ℝ}
    (hX₁ : ∀ ω ∈ law₁.support, 0 < X ω)
    (hX₂ : ∀ ω ∈ law₂.support, 0 < X ω)
    (hμ₁ : 0 < Meas.expect law₁ X) (hμ₂ : 0 < Meas.expect law₂ X)
    (hne : Meas.expect law₁ X ≠ Meas.expect law₂ X) :
    0 < levelGap ζ (mix q law₁ law₂) X := by
  rw [levelGap_eq]
  exact mul_pos (div_pos (div_pos zero_lt_one hζ) (Real.log_pos one_lt_two))
    (logGap_mix_pos_of_means_ne h₁ h₂ hq0 hq1 hX₁ hX₂ hμ₁ hμ₂ hne)

/-- A point mass in `[a,b]` has interval mass one. -/
theorem intervalMass_pure_of_mem {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    intervalMass (Meas.pure x : Meas ℝ ℝ) id a b = 1 := by
  simp [intervalMass, ha, hb]

/-- A point mass has zero logarithmic Jensen gap. -/
theorem logGap_pure (x : ℝ) :
    logGap (Meas.pure x : Meas ℝ ℝ) id = 0 := by
  simp [logGap]

/-- A point mass has zero additive-level Jensen gap for every `ζ`. -/
theorem levelGap_pure (ζ x : ℝ) :
    levelGap ζ (Meas.pure x : Meas ℝ ℝ) id = 0 := by
  simp [levelGap]

/-- The proposed chord-remainder constant is indeed strictly positive when both
points `m + δ` and `M - δ` are interior. -/
theorem proposedInteriorConstant_pos {m M δ : ℝ} (hm : 0 < m) (hM : m < M)
    (hδ : 0 < δ) (hδM : m + δ < M) :
    0 < proposedInteriorConstant m M δ := by
  apply lt_min
  · apply sub_pos.mpr
    apply SafeAgents.SharpFixedMean.logChord_lt_log_of_interior hm hM
    constructor <;> linarith
  · apply sub_pos.mpr
    apply SafeAgents.SharpFixedMean.logChord_lt_log_of_interior hm hM
    constructor <;> linarith

/-- **Target 3 is false without an additional spread hypothesis.**  This law is
 supported at one interior point, hence has mass one on every interior interval
 containing that point, but its logarithmic Jensen gap is zero. -/
theorem interior_mass_one_and_logGap_zero {m M x δ : ℝ}
    (hxlo : m + δ ≤ x) (hxhi : x ≤ M - δ) :
    Meas.IsProb (Meas.pure x : Meas ℝ ℝ) ∧
      intervalMass (Meas.pure x : Meas ℝ ℝ) id (m + δ) (M - δ) = 1 ∧
      logGap (Meas.pure x : Meas ℝ ℝ) id = 0 := by
  exact ⟨Meas.isProb_pure x, intervalMass_pure_of_mem hxlo hxhi, logGap_pure x⟩

/-- No positive constant `c` can satisfy the proposed interior-mass lower bound
for all laws: for every `0 < η ≤ 1`, the pure interior law satisfies the mass
hypothesis but has gap zero. -/
theorem not_universal_interior_mass_lower_bound {m M x δ η c : ℝ}
    (hxlo : m + δ ≤ x) (hxhi : x ≤ M - δ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c) :
    ¬ (η ≤ intervalMass (Meas.pure x : Meas ℝ ℝ) id (m + δ) (M - δ) ∧
      η * c ≤ logGap (Meas.pure x : Meas ℝ ℝ) id) := by
  rw [intervalMass_pure_of_mem hxlo hxhi, logGap_pure]
  simp only [hη1, true_and, not_le]
  exact mul_pos hη hc

/-- The exact constant proposed in target 3 also cannot work: it is positive,
yet every pure law at a point of the interior interval satisfies the mass
hypothesis and has gap zero. -/
theorem proposed_interior_constant_bound_false {m M x δ η : ℝ}
    (hm : 0 < m) (hM : m < M) (hδ : 0 < δ) (hδM : m + δ < M)
    (hxlo : m + δ ≤ x) (hxhi : x ≤ M - δ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ¬ (η ≤ intervalMass (Meas.pure x : Meas ℝ ℝ) id (m + δ) (M - δ) ∧
      η * proposedInteriorConstant m M δ ≤ logGap (Meas.pure x : Meas ℝ ℝ) id) :=
  not_universal_interior_mass_lower_bound hxlo hxhi hη hη1
    (proposedInteriorConstant_pos hm hM hδ hδM)

end

end SafeAgents.SharpStability
