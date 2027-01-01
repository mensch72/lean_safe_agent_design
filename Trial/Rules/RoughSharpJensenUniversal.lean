import Trial.Rules.RoughPersonLevelSharp
import Trial.Rules.RoughPersonLevelRange


/-!
# The sharp Jensen gap for an arbitrary finite-support law

The secant chord of `Real.log` on `[m, M]` lies below the logarithm.  Averaging
this pointwise inequality reduces an arbitrary finite-support law to the
two-endpoint law with the same mean.  The sharp two-point bound then gives the
universal constant `SharpTwoPoint.optimalLogGap m M`.
-/

namespace SafeAgents.SharpUniversal

open SafeAgents

/-- The secant chord of `Real.log` between `(m, log m)` and `(M, log M)`, evaluated at `x`. -/
noncomputable def logChord (m M x : ℝ) : ℝ :=
  (1 - (x - m) / (M - m)) * Real.log m +
    ((x - m) / (M - m)) * Real.log M

/-- The logarithmic secant chord lies below the logarithm on its interval. -/
theorem logChord_le_log {m M x : ℝ} (hm : 0 < m) (hM : m < M)
    (hxm : m ≤ x) (hxM : x ≤ M) : logChord m M x ≤ Real.log x := by
  let q := (x - m) / (M - m)
  have hq0 : 0 ≤ q :=
    div_nonneg (sub_nonneg.mpr hxm) (sub_pos.mpr hM).le
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_one (sub_pos.mpr hM)).2
    linarith
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show m ∈ Set.Ioi (0 : ℝ) from hm)
    (show M ∈ Set.Ioi (0 : ℝ) from hm.trans hM)
    (show 0 ≤ 1 - q by linarith) hq0 (by ring)
  have hcombo : (1 - q) * m + q * M = x := by
    dsimp [q]
    field_simp [(sub_pos.mpr hM).ne'] <;> ring
  change (1 - q) * Real.log m + q * Real.log M ≤ Real.log x
  rw [← hcombo]
  simpa only [smul_eq_mul] using hconc

/-- Expectation preserves an affine real integrand under a probability law. -/
theorem expect_affine {Ω : Type} {law : Meas ℝ Ω} (hlaw : Meas.IsProb law)
    {X : Ω → ℝ} (A B : ℝ) :
    Meas.expect law (fun ω => A + B * X ω) = A + B * Meas.expect law X := by
  rw [show (fun ω => A + B * X ω) = (fun ω => A + B • X ω) by
    funext ω
    rw [smul_eq_mul]]
  rw [Meas.expect_add_fun, Meas.expect_smul_fun, compound_expect_const, hlaw.2]
  simp only [smul_eq_mul, mul_one]

/-- The expectation of the logarithmic chord is the chord at the expected value. -/
theorem expect_logChord {Ω : Type} (law : Meas ℝ Ω) (hlaw : Meas.IsProb law)
    (X : Ω → ℝ) (m M : ℝ) :
    Meas.expect law (fun ω => logChord m M (X ω)) =
      logChord m M (Meas.expect law X) := by
  let C := (1 + m / (M - m)) * Real.log m - (m / (M - m)) * Real.log M
  let D := (Real.log M - Real.log m) / (M - m)
  rw [show (fun ω => logChord m M (X ω)) = (fun ω => C + D * X ω) by
    funext ω
    dsimp [logChord, C, D]
    ring]
  rw [expect_affine hlaw]
  dsimp [logChord, C, D]
  ring

/-- **Universal sharp natural-log Jensen gap.**  No finite-type assumption on `Ω` is
needed: `law` is finitely supported by definition, and only values on its support matter. -/
theorem expect_log_gap_le_optimal {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) ≤
      SharpTwoPoint.optimalLogGap m M := by
  have hμlo : m ≤ Meas.expect law X :=
    Meas.le_expect_of_isProb_on_support hlaw (fun ω hω => (hX ω hω).1)
  have hμhi : Meas.expect law X ≤ M :=
    Meas.expect_le_of_isProb_on_support hlaw (fun ω hω => (hX ω hω).2)
  have hchord : Meas.expect law (fun ω => logChord m M (X ω)) ≤
      Meas.expect law (fun ω => Real.log (X ω)) :=
    Meas.expect_mono hlaw.1 (fun ω hω =>
      logChord_le_log hm hM (hX ω hω).1 (hX ω hω).2)
  let q := (Meas.expect law X - m) / (M - m)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (sub_nonneg.mpr hμlo) (sub_pos.mpr hM).le
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_one (sub_pos.mpr hM)).2
    linarith
  have hcombo : (1 - q) * m + q * M = Meas.expect law X := by
    dsimp [q]
    field_simp [(sub_pos.mpr hM).ne'] <;> ring
  have hchord_mean : logChord m M (Meas.expect law X) =
      (1 - q) * Real.log m + q * Real.log M := by
    rfl
  calc
    Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) ≤
        Real.log (Meas.expect law X) - Meas.expect law (fun ω => logChord m M (X ω)) :=
      sub_le_sub_left hchord _
    _ = Real.log (Meas.expect law X) - logChord m M (Meas.expect law X) := by
      rw [expect_logChord law hlaw]
    _ = Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) := by
      rw [hchord_mean, hcombo]
    _ ≤ SharpTwoPoint.optimalLogGap m M :=
      SharpTwoPoint.weighted_log_gap_le_optimal hm hM hq0 hq1

/-- The universal bound with bounds on every outcome, as opposed to just the support. -/
theorem expect_log_gap_le_optimal_of_forall {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hX : ∀ ω, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) ≤
      SharpTwoPoint.optimalLogGap m M :=
  expect_log_gap_le_optimal hlaw hm hM (fun ω _ => hX ω)

/-- Non-negativity of the sharp constant follows from `log t ≤ t - 1`. -/
theorem optimalLogGap_nonneg {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 ≤ SharpTwoPoint.optimalLogGap m M := by
  have hlog := Real.log_le_sub_one_of_pos (SharpTwoPoint.gapParameter_pos hm hM)
  dsimp [SharpTwoPoint.optimalLogGap]
  linarith

/-- Jensen's inequality for an arbitrary finite-support probability law. -/
theorem expect_log_le_log_expect {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ}
    (hX : ∀ ω ∈ law.support, 0 < X ω) :
    Meas.expect law (fun ω => Real.log (X ω)) ≤ Real.log (Meas.expect law X) := by
  classical
  have hlog := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := law.support) (w := fun a => law a) (p := X)
    (fun a _ => hlaw.1 a) hlaw.2 (fun a ha => hX a ha)
  simpa only [Meas.expect, Finsupp.sum, smul_eq_mul] using hlog

/-- The natural-log Jensen gap is non-negative. -/
theorem expect_log_gap_nonneg {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ}
    (hX : ∀ ω ∈ law.support, 0 < X ω) :
    0 ≤ Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω)) :=
  sub_nonneg.mpr (expect_log_le_log_expect hlaw hX)

/-- The additive-level gap is exactly the natural-log gap times `1 / ζ / log 2`.
This identity holds for every real `ζ`, including the degenerate Lean value at `ζ = 0`. -/
theorem expect_levelI_gap_eq {Ω : Type} (law : Meas ℝ Ω) (X : Ω → ℝ) (ζ : ℝ) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) =
      (1 / ζ / Real.log 2) *
        (Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω))) := by
  simp only [Meas.levelI_eq_log_mul]
  rw [show (fun ω => (1 / ζ / Real.log 2) * Real.log (X ω)) =
      (fun ω => (1 / ζ / Real.log 2) • Real.log (X ω)) by
    funext ω
    rw [smul_eq_mul]]
  rw [Meas.expect_smul_fun]
  simp only [smul_eq_mul]
  ring

/-- **Sharp universal additive-level drift for positive `ζ`.** -/
theorem expect_levelI_gap_le_optimal {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  rw [expect_levelI_gap_eq]
  have hgap := expect_log_gap_le_optimal hlaw hm hM hX
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ / Real.log 2) *
        (Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω))) ≤
        (1 / ζ / Real.log 2) * SharpTwoPoint.optimalLogGap m M :=
      mul_le_mul_of_nonneg_left hgap hc
    _ = (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by ring

/-- The positive-`ζ` level bound with hypotheses on every outcome. -/
theorem expect_levelI_gap_le_optimal_of_forall {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M) (hX : ∀ ω, m ≤ X ω ∧ X ω ≤ M) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 :=
  expect_levelI_gap_le_optimal hlaw hζ hm hM (fun ω _ => hX ω)

/-- For negative `ζ`, multiplication reverses the natural-log bound, so the same sharp
constant is a lower bound for the additive-level gap. -/
theorem expect_levelI_gap_ge_optimal_of_neg {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {m M ζ : ℝ}
    (hζ : ζ < 0) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 ≤
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) := by
  rw [expect_levelI_gap_eq]
  have hgap := expect_log_gap_le_optimal hlaw hm hM hX
  have hc : 1 / ζ / Real.log 2 ≤ 0 :=
    (div_neg_of_neg_of_pos (one_div_neg.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 =
        (1 / ζ / Real.log 2) * SharpTwoPoint.optimalLogGap m M := by ring
    _ ≤ (1 / ζ / Real.log 2) *
        (Real.log (Meas.expect law X) - Meas.expect law (fun ω => Real.log (X ω))) :=
      mul_le_mul_of_nonpos_left hgap hc

/-- For negative `ζ`, Jensen's inequality gives the reverse sign and hence a non-positive
additive-level gap. -/
theorem expect_levelI_gap_nonpos_of_neg {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) {X : Ω → ℝ} {ζ : ℝ}
    (hζ : ζ < 0) (hX : ∀ ω ∈ law.support, 0 < X ω) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤ 0 := by
  rw [expect_levelI_gap_eq]
  have hgap := expect_log_gap_nonneg hlaw hX
  have hc : 1 / ζ / Real.log 2 ≤ 0 :=
    (div_neg_of_neg_of_pos (one_div_neg.mpr hζ) (Real.log_pos one_lt_two)).le
  exact mul_nonpos_of_nonpos_of_nonneg hc hgap

/-- The symbolic drift constant is non-negative when `ζ > 0` and `0 < m < M`. -/
theorem sharp_levelDrift_nonneg {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M) :
    0 ≤ (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 :=
  div_nonneg
    (mul_nonneg (one_div_pos.mpr hζ).le (optimalLogGap_nonneg hm hM))
    (Real.log_pos one_lt_two).le

/-- The canonical optimizing two-point law is a probability law. -/
theorem optimalWeight_law_isProb {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Meas.IsProb (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M)) :=
  SharpTwoPoint.law_isProb
    (SharpTwoPoint.optimalWeight_nonneg hm hM)
    (SharpTwoPoint.optimalWeight_le_one hm hM)

/-- Both endpoint counts lie in the closed interval `[m, M]`. -/
theorem count_mem_range {m M : ℝ} (hM : m < M) (b : Bool) :
    m ≤ SharpTwoPoint.count m M b ∧ SharpTwoPoint.count m M b ≤ M := by
  cases b <;> simp [SharpTwoPoint.count, hM.le]

/-- The canonical optimizing law attains the natural-log constant exactly. -/
theorem expect_log_gap_optimalWeight {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Real.log (Meas.expect (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
        (SharpTwoPoint.count m M)) -
      Meas.expect (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
        (fun b => Real.log (SharpTwoPoint.count m M b)) =
      SharpTwoPoint.optimalLogGap m M := by
  rw [SharpTwoPoint.expect_log_gap]
  exact SharpTwoPoint.weighted_log_gap_optimalWeight hm hM

/-- Sharpness package: the optimizer is a probability law supported in `[m, M]` and
attains the universal natural-log bound. -/
theorem optimalWeight_attains {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Meas.IsProb (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M)) ∧
    (∀ b ∈ (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M)).support,
      m ≤ SharpTwoPoint.count m M b ∧ SharpTwoPoint.count m M b ≤ M) ∧
    Real.log (Meas.expect (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
        (SharpTwoPoint.count m M)) -
      Meas.expect (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
        (fun b => Real.log (SharpTwoPoint.count m M b)) =
      SharpTwoPoint.optimalLogGap m M := by
  refine ⟨optimalWeight_law_isProb hm hM, ?_, expect_log_gap_optimalWeight hm hM⟩
  intro b _
  exact count_mem_range hM b

/-- The same two-point optimizer attains the additive-level constant for every real `ζ`.
For `ζ > 0` this is sharpness of the upper drift bound; for `ζ < 0` it is sharpness of
the lower bound. -/
theorem expect_levelI_gap_optimalWeight (ζ : ℝ) {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    levelI ζ (Meas.expect (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
        (SharpTwoPoint.count m M)) -
      Meas.expect (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
        (fun b => levelI ζ (SharpTwoPoint.count m M b)) =
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  rw [expect_levelI_gap_eq, expect_log_gap_optimalWeight hm hM]
  ring

/-- The scale-free gap parameter at a ratio `r`.  For `r = M / m`, this is
`log r / (r - 1)`, equivalently `m * log (M / m) / (M - m)`. -/
noncomputable def ratioGapParameter (r : ℝ) : ℝ := Real.log r / (r - 1)

/-- The sharp natural-log gap expressed using only the endpoint ratio. -/
noncomputable def ratioOptimalLogGap (r : ℝ) : ℝ :=
  ratioGapParameter r - 1 - Real.log (ratioGapParameter r)

/-- The repository's gap parameter is exactly `m * log (M / m) / (M - m)`. -/
theorem gapParameter_eq_mul_div {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    SharpTwoPoint.gapParameter m M = m * Real.log (M / m) / (M - m) := by
  dsimp [SharpTwoPoint.gapParameter, SharpTwoPoint.logarithmicMean]
  field_simp [(SharpTwoPoint.log_ratio_pos hm hM).ne', (sub_pos.mpr hM).ne']

/-- The gap parameter depends only on the ratio `M / m`. -/
theorem gapParameter_eq_ratio {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    SharpTwoPoint.gapParameter m M = ratioGapParameter (M / m) := by
  rw [gapParameter_eq_mul_div hm hM]
  have hr : 1 < M / m := (one_lt_div hm).2 hM
  dsimp [ratioGapParameter]
  field_simp [hm.ne', (sub_pos.mpr hM).ne', (sub_pos.mpr hr).ne']

/-- The complete sharp constant is scale invariant and depends only on `M / m`. -/
theorem optimalLogGap_eq_ratio {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    SharpTwoPoint.optimalLogGap m M = ratioOptimalLogGap (M / m) := by
  dsimp [SharpTwoPoint.optimalLogGap, ratioOptimalLogGap]
  rw [gapParameter_eq_ratio hm hM]

/-- The scale-free parameter is positive for a ratio greater than one. -/
theorem ratioGapParameter_pos {r : ℝ} (hr : 1 < r) : 0 < ratioGapParameter r :=
  div_pos (Real.log_pos hr) (sub_pos.mpr hr)

/-- The scale-free sharp constant is non-negative for a ratio greater than one. -/
theorem ratioOptimalLogGap_nonneg {r : ℝ} (hr : 1 < r) : 0 ≤ ratioOptimalLogGap r := by
  have hlog := Real.log_le_sub_one_of_pos (ratioGapParameter_pos hr)
  dsimp [ratioOptimalLogGap]
  linarith

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type}
  {N : SafeAgents.OpenHier H A Ar ι St}

/-- **Sharp hand-over drift.**  The count recursion turns the present count into the
hand-over mean, so the universal finite-law bound applies directly. -/
theorem levelI_hand_le_expect_add_optimal {p : Sit ι St → Ar → ℝ} {h : H}
    (hN : N.Ok) (hNS : N.Sound) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hhand : N.base.hand s = some μ) {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hV : ∀ s' ∈ μ.support, m ≤ N.V p h s' ∧ N.V p h s' ≤ M) :
    levelI N.par.ζ (N.V p h s) ≤
      Meas.expect μ (fun s' => levelI N.par.ζ (N.V p h s')) +
        (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  rw [SafeAgents.OpenHier.V_hand hN p h hhand]
  have hgap := expect_levelI_gap_le_optimal (hNS.handed s μ hhand)
    hNS.zeta hm hM hV
  linarith

/-- **Sharp Jensen gap across an arranged move.**  This compares the level of the mean
count with the mean level; it does not by itself compare either one with the present level. -/
theorem after_levelI_gap_le_optimal (hNS : N.Sound) {s : Sit ι St} (hs : N.Moves s)
    {a : Ar} (ha : a ∈ N.base.menuAt s) {V : Sit ι St → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hV : ∀ s', m ≤ V s' ∧ V s' ≤ M) :
    levelI N.par.ζ (N.after V s a) - N.after (fun s' => levelI N.par.ζ (V s')) s a ≤
      (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  match s, hs, ha with
  | [], hs, _ => exact absurd hs.2 (by simp [SafeAgents.Hierarchy.atEdge])
  | ix :: up, hs, ha =>
      exact expect_levelI_gap_le_optimal (hNS.move ix.1 ix.2 hs.2 a ha)
        hNS.zeta hm hM
        (fun t _ => hV ((⟨ix.1, t.2⟩ : Σ i, St i) :: up))

/-- **Sharp arranged-move drift under a nondecreasing-count hypothesis.**  If the present
count is at most the arranged-move mean count, monotonicity supplies the additional
comparison needed by `Team.person_level_tables` / `Team.bounded_shortfall_tables`. -/
theorem levelI_le_after_add_optimal_of_le (hNS : N.Sound) {s : Sit ι St} (hs : N.Moves s)
    {a : Ar} (ha : a ∈ N.base.menuAt s) {V : Sit ι St → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hV : ∀ s', m ≤ V s' ∧ V s' ≤ M)
    (hVmove : V s ≤ N.after V s a) :
    levelI N.par.ζ (V s) ≤ N.after (fun s' => levelI N.par.ζ (V s')) s a +
      (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  have hmono : levelI N.par.ζ (V s) ≤ levelI N.par.ζ (N.after V s a) :=
    levelI_le_levelI_of_le_of_pos hNS.zeta (hm.trans_le (hV s).1) hVmove
  have hgap := after_levelI_gap_le_optimal hNS hs ha hm hM hV
  linarith

end OpenHier

end SafeAgents.SharpUniversal

namespace SafeAgents.Team

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {N : OpenHier H A (Rb → Act) ι St}
  {c : Sit ι St → Rb → Act} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ} {d : Rb → ℝ} {d' : ℝ}

/-- **Sharp count-range person-level tables.**  The full level range still multiplies
the different-models error, but the additional drift per step is the sharp Jensen
constant rather than that range.  As in `person_count_tables`, arranged moves are
assumed not to decrease the count; this is essential for comparing the present level
with the level of the arranged-move mean. -/
theorem person_level_tables_count_range_optimal {h : H} {m M' : ℝ}
    (hm : 0 < m) (hmM : m < M')
    (hT : T.Ok) (hN : N.Ok) (hNS : N.Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d')
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hcare : T.CarefulBy M c
      (fun _ _ => fun s => levelI N.par.ζ M' -
        levelI N.par.ζ (N.V (together p) h s)) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hV : ∀ s, m ≤ N.V (together p) h s ∧ N.V (together p) h s ≤ M')
    (hpow : ∀ s, T.hier.Moves s →
      N.V (together p) h s ≤ N.after (N.V (together p) h) s (c s))
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    levelI N.par.ζ (N.V (together p) h s) ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len
          (fun s => levelI N.par.ζ (N.V (together p) h s)) s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (((1 / N.par.ζ) * Real.logb 2 (M' / m)) *
            (2 * ∑ i, d i + d') +
              (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M' / Real.log 2) := by
  have hM : 0 < M' := hm.trans hmM
  have hρ : 0 ≤ (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M' / Real.log 2 :=
    SharpUniversal.sharp_levelDrift_nonneg hNS.zeta hm hmM
  have hupper : levelI N.par.ζ m +
      (levelI N.par.ζ M' - levelI N.par.ζ m) = levelI N.par.ζ M' := by ring
  have hR : 0 ≤ levelI N.par.ζ M' - levelI N.par.ζ m :=
    sub_nonneg.2 (levelI_le_levelI_of_le_of_pos hNS.zeta hm hmM.le)
  have hI : ∀ s, levelI N.par.ζ m ≤ levelI N.par.ζ (N.V (together p) h s) ∧
      levelI N.par.ζ (N.V (together p) h s) ≤
        levelI N.par.ζ m + (levelI N.par.ζ M' - levelI N.par.ζ m) := by
    intro s
    have hs := hV s
    constructor
    · exact levelI_le_levelI_of_le_of_pos hNS.zeta hm hs.1
    · rw [hupper]
      exact levelI_le_levelI_of_le_of_pos hNS.zeta (hm.trans_le hs.1) hs.2
  have hIhand : ∀ s μ, N.base.hand s = some μ →
      levelI N.par.ζ (N.V (together p) h s) ≤
        Meas.expect μ (fun s => levelI N.par.ζ (N.V (together p) h s)) +
          (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M' / Real.log 2 := by
    intro s μ hμ
    exact SharpUniversal.OpenHier.levelI_hand_le_expect_add_optimal
      hN hNS hμ hm hmM (fun s' _ => hV s')
  have hImove : ∀ s, T.hier.Moves s →
      levelI N.par.ζ (N.V (together p) h s) ≤
        N.after (fun s => levelI N.par.ζ (N.V (together p) h s)) s (c s) +
          (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M' / Real.log 2 := by
    intro s hs
    have hsN : N.Moves s := ⟨(hNf.hand_none s).1 hs.1, (hNf.atEdge s).trans hs.2⟩
    have haN : c s ∈ N.base.menuAt s := by
      rw [hNf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    exact SharpUniversal.OpenHier.levelI_le_after_add_optimal_of_le
      hNS hsN haN hm hmM hV (hpow s hs)
  have hmain := person_level_tables (T := T) (M := M) (N := N)
    (lo := levelI N.par.ζ m) (R := levelI N.par.ζ M' - levelI N.par.ζ m)
    (ρ := (1 / N.par.ζ) * SharpTwoPoint.optimalLogGap m M' / Real.log 2)
    hT hN hNS hf hNf hW hd0 hd hd0' hd' hR hρ hc
    (by simpa only [hupper] using hcare) hb hj hI hIhand hImove hU0 hU hn hk s past
  have hwidth : levelI N.par.ζ M' - levelI N.par.ζ m =
      (1 / N.par.ζ) * Real.logb 2 (M' / m) :=
    levelI_sub_levelI_eq_logb_div hm hM
  simpa only [hwidth] using hmain

end SafeAgents.Team
