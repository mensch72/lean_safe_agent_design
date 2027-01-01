import Trial.Rules.RoughPersonLevelSharp

/-!
# Ratio normalization and signs for the sharp logarithmic Jensen gap

The sharp constant depends only on `r = M / m`.  This file records the two useful
parameterizations of that constant, its scale invariance and strict monotonicity, and
the exact `levelI` drift identity for either sign of `ζ`.
-/

namespace SafeAgents.SharpRatio

open SafeAgents SafeAgents.SharpTwoPoint

/-- The value `t - 1 - log t` whose maximum over the mean gives the Jensen gap. -/
noncomputable def gapOfParameter (t : ℝ) : ℝ := t - 1 - Real.log t

/-- The ratio parameter agreeing with `SharpTwoPoint.gapParameter`. -/
noncomputable def ratioGapParameter (r : ℝ) : ℝ := Real.log r / (r - 1)

/-- The sharp natural-log Jensen gap as a function of the endpoint ratio alone. -/
noncomputable def ratioOptimalLogGap (r : ℝ) : ℝ := gapOfParameter (ratioGapParameter r)

/-- The alternative ratio parameter `r * log r / (r - 1)`; it gives the same gap. -/
noncomputable def alternativeRatioGapParameter (r : ℝ) : ℝ :=
  r * Real.log r / (r - 1)

/-- The sharp drift constant for `levelI`, before taking the sign of `ζ` into account. -/
noncomputable def sharpLevelDrift (ζ m M : ℝ) : ℝ :=
  (1 / ζ) * optimalLogGap m M / Real.log 2

theorem ratioGapParameter_pos {r : ℝ} (hr : 1 < r) : 0 < ratioGapParameter r := by
  exact div_pos (Real.log_pos hr) (sub_pos.mpr hr)

theorem alternativeRatioGapParameter_pos {r : ℝ} (hr : 1 < r) :
    0 < alternativeRatioGapParameter r := by
  exact div_pos (mul_pos (zero_lt_one.trans hr) (Real.log_pos hr)) (sub_pos.mpr hr)

theorem ratioGapParameter_lt_one {r : ℝ} (hr : 1 < r) : ratioGapParameter r < 1 := by
  have hlog := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hr) hr.ne'
  exact (div_lt_one (sub_pos.mpr hr)).2 hlog

theorem one_lt_alternativeRatioGapParameter {r : ℝ} (hr : 1 < r) :
    1 < alternativeRatioGapParameter r := by
  have hinv := Real.log_lt_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hr))
    (by
      intro h
      have h' : r = 1 := by
        simpa only [inv_inv, inv_one] using congrArg Inv.inv h
      exact hr.ne' h')
  rw [Real.log_inv] at hinv
  have hlower : (r - 1) / r < Real.log r := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hmul := mul_lt_mul_of_pos_right hinv hr0
    have hid : (r⁻¹ - 1) * r = 1 - r := by
      field_simp [hr0.ne']
    rw [hid] at hmul
    apply (div_lt_iff₀ hr0).2
    nlinarith
  rw [alternativeRatioGapParameter, lt_div_iff₀ (sub_pos.mpr hr)]
  have hr0 : 0 < r := zero_lt_one.trans hr
  have := (div_lt_iff₀ hr0).1 hlower
  nlinarith

/-- The two ratio parameters yield exactly the same value of `t - 1 - log t`. -/
theorem gapOfParameter_alternativeRatioGapParameter {r : ℝ} (hr : 1 < r) :
    gapOfParameter (alternativeRatioGapParameter r) = ratioOptimalLogGap r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have ha := ratioGapParameter_pos hr
  have hfactor : alternativeRatioGapParameter r = r * ratioGapParameter r := by
    dsimp [alternativeRatioGapParameter, ratioGapParameter]
    field_simp [(sub_pos.mpr hr).ne']
  have hsub : alternativeRatioGapParameter r - ratioGapParameter r = Real.log r := by
    rw [hfactor]
    dsimp [ratioGapParameter]
    field_simp [(sub_pos.mpr hr).ne']
  have hlog : Real.log (alternativeRatioGapParameter r) =
      Real.log r + Real.log (ratioGapParameter r) := by
    rw [hfactor, Real.log_mul hr0.ne' ha.ne']
  dsimp [gapOfParameter, ratioOptimalLogGap]
  linarith

/-- The alternative parameterization of the sharp ratio gap. -/
theorem ratioOptimalLogGap_eq_alternative {r : ℝ} (hr : 1 < r) :
    ratioOptimalLogGap r =
      alternativeRatioGapParameter r - 1 - Real.log (alternativeRatioGapParameter r) := by
  rw [← gapOfParameter_alternativeRatioGapParameter hr]
  rfl

theorem gapParameter_eq_ratioGapParameter {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    gapParameter m M = ratioGapParameter (M / m) := by
  have hM0 : 0 < M := hm.trans hM
  dsimp [gapParameter, logarithmicMean, ratioGapParameter]
  field_simp [hm.ne', hM0.ne', (sub_pos.mpr hM).ne', (log_ratio_pos hm hM).ne']

/-- The endpoint parameter in the explicit `m * log (M / m) / (M - m)` form. -/
theorem gapParameter_eq_mul_div {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    gapParameter m M = m * Real.log (M / m) / (M - m) := by
  rw [gapParameter_eq_ratioGapParameter hm hM]
  dsimp [ratioGapParameter]
  field_simp [hm.ne', (sub_pos.mpr hM).ne']

/-- Scale-invariant form of the existing sharp two-point constant. -/
theorem optimalLogGap_eq_ratioOptimalLogGap {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    optimalLogGap m M = ratioOptimalLogGap (M / m) := by
  dsimp [optimalLogGap, ratioOptimalLogGap, gapOfParameter]
  rw [gapParameter_eq_ratioGapParameter hm hM]

theorem ratioOptimalLogGap_pos {r : ℝ} (hr : 1 < r) : 0 < ratioOptimalLogGap r := by
  have hpos := ratioGapParameter_pos hr
  have hlt := ratioGapParameter_lt_one hr
  have hlog := Real.log_lt_sub_one_of_pos hpos hlt.ne
  dsimp [ratioOptimalLogGap, gapOfParameter]
  linarith

theorem optimalLogGap_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < optimalLogGap m M := by
  rw [optimalLogGap_eq_ratioOptimalLogGap hm hM]
  exact ratioOptimalLogGap_pos ((one_lt_div hm).2 hM)

theorem optimalLogGap_nonneg {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 ≤ optimalLogGap m M := (optimalLogGap_pos hm hM).le

/-- Multiplying both endpoints by a positive constant leaves the sharp gap unchanged. -/
theorem optimalLogGap_mul_left {m M c : ℝ} (hm : 0 < m) (hM : m < M) (hc : 0 < c) :
    optimalLogGap (c * m) (c * M) = optimalLogGap m M := by
  rw [optimalLogGap_eq_ratioOptimalLogGap (mul_pos hc hm) (mul_lt_mul_of_pos_left hM hc),
    optimalLogGap_eq_ratioOptimalLogGap hm hM]
  have hratio : c * M / (c * m) = M / m := by
    field_simp [hc.ne', hm.ne']
  rw [hratio]

/-- The canonical optimal weight also depends only on the endpoint ratio. -/
theorem optimalWeight_eq_ratio {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    optimalWeight m M = 1 / Real.log (M / m) - 1 / (M / m - 1) := by
  have hM0 : 0 < M := hm.trans hM
  have hr : 1 < M / m := (one_lt_div hm).2 hM
  dsimp [optimalWeight, logarithmicMean]
  field_simp [hm.ne', hM0.ne', (sub_pos.mpr hM).ne', (log_ratio_pos hm hM).ne',
    (sub_pos.mpr hr).ne']

/-- The endpoint law at `optimalWeight` is a probability law. -/
theorem optimal_law_isProb {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Meas.IsProb (law (optimalWeight m M)) :=
  law_isProb (optimalWeight_nonneg hm hM) (optimalWeight_le_one hm hM)

/-- Both values of the endpoint count lie in the closed interval. -/
theorem optimal_count_mem_Icc {m M : ℝ} (_hm : 0 < m) (hM : m < M) (b : Bool) :
    m ≤ count m M b ∧ count m M b ≤ M := by
  cases b <;> simp [count, hM.le]

/-- Sharpness in expectation notation, with the constant normalized by `M / m`. -/
theorem expect_log_gap_optimalWeight_ratio {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Real.log (Meas.expect (law (optimalWeight m M)) (count m M)) -
        Meas.expect (law (optimalWeight m M)) (fun b => Real.log (count m M b)) =
      ratioOptimalLogGap (M / m) := by
  rw [expect_log_gap, weighted_log_gap_optimalWeight hm hM,
    optimalLogGap_eq_ratioOptimalLogGap hm hM]

/-- Jensen's inequality in non-strict form, as nonnegativity of the natural-log gap. -/
theorem expect_log_gap_nonneg {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ)
    {X : α → ℝ} (hX : ∀ a ∈ μ.support, 0 < X a) :
    0 ≤ Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a)) := by
  classical
  exact sub_nonneg.mpr (strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := μ.support) (w := fun a => μ a) (p := X)
    (fun a _ => hμ.1 a) hμ.2 (fun a ha => hX a ha))

/-- The additive-level gap is exactly the natural-log gap times `1 / (ζ * log 2)`.
This identity needs no positivity or nonzero hypothesis on `ζ`. -/
theorem expect_levelI_gap_eq {α : Type} (μ : Meas ℝ α) (ζ : ℝ) (X : α → ℝ) :
    levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) =
      (1 / ζ) * (Real.log (Meas.expect μ X) -
        Meas.expect μ (fun a => Real.log (X a))) / Real.log 2 := by
  simp only [Meas.levelI_eq_log_mul]
  have hscale := Meas.expect_smul_fun μ (1 / ζ / Real.log 2) (fun a => Real.log (X a))
  simp only [smul_eq_mul] at hscale
  rw [hscale]
  ring

/-- A natural-log upper bound becomes an upper `levelI` drift bound when `ζ > 0`. -/
theorem expect_levelI_gap_le_of_pos {α : Type} {μ : Meas ℝ α} {X : α → ℝ} {ζ C : ℝ}
    (hζ : 0 < ζ)
    (hgap : Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a)) ≤ C) :
    levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) ≤
      (1 / ζ) * C / Real.log 2 := by
  rw [expect_levelI_gap_eq]
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  have hmul := mul_le_mul_of_nonneg_left hgap hc
  convert hmul using 1 <;> ring

/-- When `ζ < 0`, the same natural-log upper bound reverses after rescaling. -/
theorem expect_levelI_gap_ge_of_neg {α : Type} {μ : Meas ℝ α} {X : α → ℝ} {ζ C : ℝ}
    (hζ : ζ < 0)
    (hgap : Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a)) ≤ C) :
    (1 / ζ) * C / Real.log 2 ≤
      levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) := by
  rw [expect_levelI_gap_eq]
  have hc : 1 / ζ / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (one_div_nonpos.mpr hζ.le)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hmul := mul_le_mul_of_nonpos_left hgap hc
  convert hmul using 1 <;> ring

/-- Specialized positive-`ζ` interface with the sharp drift constant on the right. -/
theorem expect_levelI_gap_le_sharp_of_pos {α : Type} {μ : Meas ℝ α} {X : α → ℝ}
    {ζ m M : ℝ} (hζ : 0 < ζ)
    (hgap : Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a)) ≤
      optimalLogGap m M) :
    levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) ≤
      sharpLevelDrift ζ m M := by
  simpa only [sharpLevelDrift] using
    (expect_levelI_gap_le_of_pos (C := optimalLogGap m M) hζ hgap)

/-- Specialized negative-`ζ` interface: the sharp constant is a lower drift bound. -/
theorem sharpLevelDrift_le_expect_levelI_gap_of_neg {α : Type} {μ : Meas ℝ α} {X : α → ℝ}
    {ζ m M : ℝ} (hζ : ζ < 0)
    (hgap : Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a)) ≤
      optimalLogGap m M) :
    sharpLevelDrift ζ m M ≤
      levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) := by
  simpa only [sharpLevelDrift] using
    (expect_levelI_gap_ge_of_neg (C := optimalLogGap m M) hζ hgap)

/-- For positive `ζ`, the additive-level Jensen drift is nonnegative. -/
theorem expect_levelI_gap_nonneg_of_pos {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ)
    {X : α → ℝ} (hX : ∀ a ∈ μ.support, 0 < X a) {ζ : ℝ} (hζ : 0 < ζ) :
    0 ≤ levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) := by
  rw [expect_levelI_gap_eq]
  exact div_nonneg
    (mul_nonneg (one_div_nonneg.mpr hζ.le) (expect_log_gap_nonneg hμ hX))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- For negative `ζ`, `levelI` is convex and its Jensen drift is nonpositive. -/
theorem expect_levelI_gap_nonpos_of_neg {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ)
    {X : α → ℝ} (hX : ∀ a ∈ μ.support, 0 < X a) {ζ : ℝ} (hζ : ζ < 0) :
    levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) ≤ 0 := by
  rw [expect_levelI_gap_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (one_div_nonpos.mpr hζ.le) (expect_log_gap_nonneg hμ hX))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

theorem sharpLevelDrift_eq_ratio {ζ m M : ℝ} (hm : 0 < m) (hM : m < M) :
    sharpLevelDrift ζ m M = (1 / ζ) * ratioOptimalLogGap (M / m) / Real.log 2 := by
  dsimp [sharpLevelDrift]
  rw [optimalLogGap_eq_ratioOptimalLogGap hm hM]

theorem sharpLevelDrift_pos {ζ m M : ℝ} (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M) :
    0 < sharpLevelDrift ζ m M := by
  exact div_pos (mul_pos (one_div_pos.mpr hζ) (optimalLogGap_pos hm hM))
    (Real.log_pos one_lt_two)

theorem sharpLevelDrift_neg {ζ m M : ℝ} (hζ : ζ < 0) (hm : 0 < m) (hM : m < M) :
    sharpLevelDrift ζ m M < 0 := by
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (one_div_neg.mpr hζ) (optimalLogGap_pos hm hM))
    (Real.log_pos one_lt_two)

/-- The canonical endpoint law attains the `levelI` drift constant for every `ζ`.
For negative `ζ` this is sharpness of the reversed lower bound, not an upper bound. -/
theorem expect_levelI_gap_optimalWeight {ζ m M : ℝ} (hm : 0 < m) (hM : m < M) :
    levelI ζ (Meas.expect (law (optimalWeight m M)) (count m M)) -
        Meas.expect (law (optimalWeight m M)) (fun b => levelI ζ (count m M b)) =
      sharpLevelDrift ζ m M := by
  rw [expect_levelI_gap_eq, expect_log_gap_optimalWeight_ratio hm hM]
  dsimp [sharpLevelDrift]
  rw [optimalLogGap_eq_ratioOptimalLogGap hm hM]

/-- Strict lower bound for a logarithm difference, obtained from `log x < x - 1`. -/
theorem one_sub_div_lt_log_sub_log {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    1 - r / s < Real.log s - Real.log r := by
  have hs : 0 < s := hr.trans hrs
  have hne : r / s ≠ 1 := fun h => hrs.ne ((div_eq_one_iff_eq hs.ne').1 h)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hr hs) hne
  rw [Real.log_div hr.ne' hs.ne'] at hlog
  linarith

/-- The alternative ratio parameter is strictly increasing for `r > 1`. -/
theorem alternativeRatioGapParameter_strictMono {r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    alternativeRatioGapParameter r < alternativeRatioGapParameter s := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := hr0.trans hrs
  have hs : 1 < s := hr.trans hrs
  have hlower := one_sub_div_lt_log_sub_log hr0 hrs
  have hcoef : 0 < s * (r - 1) := mul_pos hs0 (sub_pos.mpr hr)
  have hmul₁ := mul_lt_mul_of_pos_left hlower hcoef
  have hid : s * (r - 1) * (1 - r / s) = (r - 1) * (s - r) := by
    field_simp [hs0.ne']
  rw [hid] at hmul₁
  have hupper := Real.log_lt_sub_one_of_pos hr0 hr.ne'
  have hmul₂ := mul_lt_mul_of_pos_left hupper (sub_pos.mpr hrs)
  dsimp [alternativeRatioGapParameter]
  apply (div_lt_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr hs)).2
  nlinarith [hmul₁, hmul₂]

/-- `t - 1 - log t` is strictly increasing on `t > 1`. -/
theorem gapOfParameter_strictMono_of_one_lt {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    gapOfParameter x < gapOfParameter y := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans hxy
  have hne : y / x ≠ 1 := fun h => hxy.ne' ((div_eq_one_iff_eq hx0.ne').1 h)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) hne
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hx0
  have hid : x * (y / x - 1) = y - x := by
    field_simp [hx0.ne']
  rw [hid] at hmul
  have hdiff : 0 < Real.log y - Real.log x := sub_pos.mpr (Real.log_lt_log hx0 hxy)
  have hfactor : 0 < (x - 1) * (Real.log y - Real.log x) :=
    mul_pos (sub_pos.mpr hx) hdiff
  dsimp [gapOfParameter]
  nlinarith [hmul, hfactor]

/-- The sharp natural-log Jensen gap strictly increases with the endpoint ratio. -/
theorem ratioOptimalLogGap_strictMono {r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    ratioOptimalLogGap r < ratioOptimalLogGap s := by
  have hs : 1 < s := hr.trans hrs
  rw [ratioOptimalLogGap_eq_alternative hr, ratioOptimalLogGap_eq_alternative hs]
  exact gapOfParameter_strictMono_of_one_lt (one_lt_alternativeRatioGapParameter hr)
    (alternativeRatioGapParameter_strictMono hr hrs)

/-- Non-strict monotonicity of the sharp gap in the endpoint ratio. -/
theorem ratioOptimalLogGap_mono {r s : ℝ} (hr : 1 < r) (hrs : r ≤ s) :
    ratioOptimalLogGap r ≤ ratioOptimalLogGap s := by
  rcases hrs.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (ratioOptimalLogGap_strictMono hr h).le

/-- Bundle the ratio result as strict monotonicity on `(1, ∞)`. -/
theorem strictMonoOn_ratioOptimalLogGap :
    StrictMonoOn ratioOptimalLogGap (Set.Ioi 1) := by
  intro r hr s _ hrs
  exact ratioOptimalLogGap_strictMono hr hrs

/-- Bundle the ratio result as monotonicity on `(1, ∞)`. -/
theorem monotoneOn_ratioOptimalLogGap :
    MonotoneOn ratioOptimalLogGap (Set.Ioi 1) :=
  strictMonoOn_ratioOptimalLogGap.monotoneOn

/-- A larger endpoint ratio gives a strictly larger sharp constant. -/
theorem optimalLogGap_lt_optimalLogGap_of_ratio_lt {m M m' M' : ℝ}
    (hm : 0 < m) (hM : m < M) (hm' : 0 < m') (hM' : m' < M')
    (hratio : M / m < M' / m') :
    optimalLogGap m M < optimalLogGap m' M' := by
  rw [optimalLogGap_eq_ratioOptimalLogGap hm hM,
    optimalLogGap_eq_ratioOptimalLogGap hm' hM']
  exact ratioOptimalLogGap_strictMono ((one_lt_div hm).2 hM) hratio

/-- The sharp constant is monotone under an increase of the endpoint ratio. -/
theorem optimalLogGap_le_optimalLogGap_of_ratio_le {m M m' M' : ℝ}
    (hm : 0 < m) (hM : m < M) (hm' : 0 < m') (hM' : m' < M')
    (hratio : M / m ≤ M' / m') :
    optimalLogGap m M ≤ optimalLogGap m' M' := by
  rw [optimalLogGap_eq_ratioOptimalLogGap hm hM,
    optimalLogGap_eq_ratioOptimalLogGap hm' hM']
  exact ratioOptimalLogGap_mono ((one_lt_div hm).2 hM) hratio

end SafeAgents.SharpRatio
