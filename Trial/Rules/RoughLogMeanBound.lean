import Trial.Rules.RoughExponentialLib
import Trial.Rules.RoughRootCertificates
import Trial.Rules.RoughBoundaryLayer

/-!
# A sharp elementary upper bound for the logarithmic mean

For `0 < w < 1`, the logarithmic mean `(1 - w) / (-log w)` is bounded above by
`((1 + w) / 2 + 2 * sqrt w) / 3`.  The proof uses the odd Taylor series of
`log ((1 + r) / (1 - r))` after `r = (1 - sqrt w) / (1 + sqrt w)`.
-/

namespace SafeAgents.Rough.LogMeanBound

open scoped Real

/-- The explicit upper bound for the logarithmic mean used below. -/
noncomputable def logMeanUpper (w : ℝ) : ℝ :=
  ((1 + w) / 2 + 2 * Real.sqrt w) / 3

/-- Division-free form of the logarithmic-mean upper bound.  This form also
includes the endpoint `w = 1` without a `0 / 0` expression. -/
lemma three_mul_one_sub_le_logMeanUpper_mul_neg_log {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) :
    3 * (1 - w) ≤ (3 * logMeanUpper w) * (-Real.log w) := by
  by_cases hweq : w = 1
  · subst w
    norm_num [logMeanUpper]
  have hwlt : w < 1 := lt_of_le_of_ne hw1 hweq
  let u := Real.sqrt w
  have hu : 0 < u := Real.sqrt_pos.2 hw
  have hu1 : u < 1 := by
    dsimp [u]
    exact (Real.sqrt_lt' zero_lt_one).2 (by simpa using hwlt)
  have husq : u ^ 2 = w := Real.sq_sqrt hw.le
  let r := (1 - u) / (1 + u)
  have hden : 0 < 1 + u := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact (div_lt_one hden).2 (by linarith)
  have hratio : (1 + r) / (1 - r) = 1 / u := by
    have hrn : 1 - r ≠ 0 := by
      have : 0 < 1 - r := sub_pos.2 hr1
      exact this.ne'
    dsimp [r]
    field_simp [hu.ne', hden.ne', hrn]
    <;> ring
  have hseries := Real.sum_range_le_log_div hr hr1 3
  norm_num [Finset.sum_range_succ] at hseries
  rw [hratio] at hseries
  simp only [one_div, Real.log_inv] at hseries
  have hlog : 2 * (r + r ^ 3 / 3 + r ^ 5 / 5) ≤ -Real.log u := by
    linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hfactor : 0 ≤ 3 - r ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlog hfactor
  have hpoly : 6 * r ≤
      (3 - r ^ 2) * (2 * (r + r ^ 3 / 3 + r ^ 5 / 5)) := by
    have hnonneg : 0 ≤ r ^ 4 * (4 - 3 * r ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have hkey : 6 * r ≤ (3 - r ^ 2) * (-Real.log u) :=
    hpoly.trans hmul
  have hu_target : 3 * (1 - u ^ 2) ≤
      (u ^ 2 + 4 * u + 1) * (-Real.log u) := by
    rw [← sub_nonneg]
    have hid : (u ^ 2 + 4 * u + 1) * (-Real.log u) - 3 * (1 - u ^ 2) =
        (2 / (1 + r) ^ 2) * ((3 - r ^ 2) * (-Real.log u) - 6 * r) := by
      have hrn : 1 - r ≠ 0 := by
        have : 0 < 1 - r := sub_pos.2 hr1
        exact this.ne'
      dsimp [r]
      field_simp [hu.ne', hden.ne', hrn]
      <;> ring
    rw [hid]
    exact mul_nonneg (by positivity) (sub_nonneg.2 hkey)
  dsimp [u] at hu_target
  rw [Real.sq_sqrt hw.le, Real.log_sqrt hw.le] at hu_target
  dsimp [logMeanUpper]
  convert hu_target using 1 <;> ring

/-- The logarithmic mean is at most the explicit algebraic bound. -/
lemma logMean_le_logMeanUpper {w : ℝ} (hw : 0 < w) (hw1 : w < 1) :
    (1 - w) / (-Real.log w) ≤ logMeanUpper w := by
  have hlog : 0 < -Real.log w := by
    have := Real.log_neg hw hw1
    linarith
  rw [div_le_iff₀ hlog]
  have h := three_mul_one_sub_le_logMeanUpper_mul_neg_log hw hw1.le
  dsimp [logMeanUpper] at h ⊢
  nlinarith

/-- The quadratic certificate left after the sharp logarithmic-mean bound.
Here `x = -log A` and `u = sqrt w`. -/
noncomputable def quadraticCertificate (x u : ℝ) : ℝ :=
  3 * Real.exp x + 3 + 33 * u ^ 2 + 33 * u ^ 2 * Real.exp (-x) -
    5 * (1 + u ^ 2 + 4 * u) * x

open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge

/-- The `u = 1` endpoint is the existing sharp boundary-profile estimate. -/
lemma endpoint_one_exp {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 3 * Real.exp x + 36 + 33 * Real.exp (-x) - 30 * x := by
  let E := Real.exp x
  let F := Real.exp (-x)
  have hE : 0 < E := Real.exp_pos _
  have hF : 0 < F := Real.exp_pos _
  have hEF : E * F = 1 := by
    dsimp [E, F]
    rw [← Real.exp_add]
    simp
  have hEF2 : E * F ^ 2 = F := by
    calc
      E * F ^ 2 = (E * F) * F := by ring
      _ = F := by rw [hEF]; ring
  have hEFx : E * (x * F) = x := by
    calc
      E * (x * F) = x * (E * F) := by ring
      _ = x := by rw [hEF]; ring
  have hB := RootCertificates.boundaryU_le_eleven_div_ten (y := x) hx
  unfold ExactSupremum.boundaryU at hB
  change (1 + F * (1 + x)) / (1 + F) ^ 2 ≤ (11 / 10 : ℝ) at hB
  rw [div_le_iff₀ (by positivity : 0 < (1 + F) ^ 2)] at hB
  have hclear : 0 ≤ 1 + 12 * F + 11 * F ^ 2 - 10 * x * F := by
    nlinarith [hB]
  have hmul := mul_nonneg (show 0 ≤ 3 * E by positivity) hclear
  have hid : 3 * E * (1 + 12 * F + 11 * F ^ 2 - 10 * x * F) =
      3 * E + 36 + 33 * F - 30 * x := by
    calc
      3 * E * (1 + 12 * F + 11 * F ^ 2 - 10 * x * F) =
          3 * E + 36 * (E * F) + 33 * (E * F ^ 2) - 30 * (E * (x * F)) := by
            ring
      _ = 3 * E + 36 + 33 * F - 30 * x := by
        rw [hEF, hEF2, hEFx]
        ring
  rw [hid] at hmul
  exact hmul

/-- Beyond `x = 12 / 5`, the quadratic is bounded below by its `u = 1`
endpoint.  The numerical constant is certified by `exp (12 / 5) > 11`. -/
lemma quadraticCertificate_nonneg_of_twelve_div_five_le {x u : ℝ}
    (hx : (12 / 5 : ℝ) ≤ x) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ quadraticCertificate x u := by
  have hinv : Real.exp (-(12 / 5 : ℝ)) < (1 / 11 : ℝ) := by
    rw [Real.exp_neg]
    have h := (inv_lt_inv₀ (Real.exp_pos (12 / 5 : ℝ))
      (by norm_num : (0 : ℝ) < 11)).2 ExactSupremum.eleven_lt_exp_twelve_div_five
    simpa only [one_div] using h
  have hF : Real.exp (-x) ≤ Real.exp (-(12 / 5 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcoef : 33 + 33 * Real.exp (-x) - 5 * x ≤ 10 * x := by
    nlinarith [hF, hinv]
  have hline : 0 ≤ 20 * x -
      (33 + 33 * Real.exp (-x) - 5 * x) * (1 + u) := by
    by_cases hB : 0 ≤ 33 + 33 * Real.exp (-x) - 5 * x
    · have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 1 + u by linarith)
      have hxu : 0 ≤ 10 * x * (1 - u) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hmul, hxu]
    · have hB' : 33 + 33 * Real.exp (-x) - 5 * x ≤ 0 := le_of_not_ge hB
      have hmul := mul_nonpos_of_nonpos_of_nonneg hB' (show 0 ≤ 1 + u by linarith)
      nlinarith [hmul]
  have hfactor : 0 ≤ (1 - u) * (20 * x -
      (33 + 33 * Real.exp (-x) - 5 * x) * (1 + u)) :=
    mul_nonneg (by linarith) hline
  have hone := endpoint_one_exp (x := x) (by linarith : 0 ≤ x)
  have hdiff : 0 ≤ quadraticCertificate x u -
      (3 * Real.exp x + 36 + 33 * Real.exp (-x) - 30 * x) := by
    have hid : quadraticCertificate x u -
        (3 * Real.exp x + 36 + 33 * Real.exp (-x) - 30 * x) =
        (1 - u) * (20 * x -
          (33 + 33 * Real.exp (-x) - 5 * x) * (1 + u)) := by
      dsimp [quadraticCertificate]
      ring
    rw [hid]
    exact hfactor
  linarith

/-- The global quadratic certificate reduces exactly to the bounded strip
`0 ≤ x ≤ 12 / 5`, `0 ≤ u ≤ 1`. -/
lemma quadraticCertificate_nonneg_of_bounded_strip
    (hstrip : ∀ x u : ℝ, 0 ≤ x → x ≤ (12 / 5 : ℝ) → 0 ≤ u → u ≤ 1 →
      0 ≤ quadraticCertificate x u)
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ quadraticCertificate x u := by
  by_cases h : x ≤ (12 / 5 : ℝ)
  · exact hstrip x u hx h hu hu1
  · exact quadraticCertificate_nonneg_of_twelve_div_five_le (lt_of_not_ge h).le hu hu1

/-- A proof of the quadratic certificate gives the one-sided `11 / 10` cap. -/
lemma pairU_sub_one_le_tenth_of_quadraticCertificate
    (hcert : ∀ x u : ℝ, 0 ≤ x → 0 ≤ u → u ≤ 1 →
      0 ≤ quadraticCertificate x u)
    {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w - 1 ≤ (1 / 10 : ℝ) := by
  let x := -t * Real.log w
  let u := Real.sqrt w
  have hlog : Real.log w ≤ 0 := Real.log_nonpos hw.le hw1
  have hx : 0 ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 hlog)]
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have husq : u ^ 2 = w := Real.sq_sqrt hw.le
  have hu1 : u ≤ 1 := by
    have hn := Real.sqrt_nonneg w
    dsimp [u] at hn ⊢
    nlinarith [Real.sq_sqrt hw.le]
  have hpow : w ^ t = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hw]
    dsimp [x]
    congr 1
    ring
  have hinv : (w ^ t)⁻¹ = Real.exp x := by
    rw [hpow, Real.exp_neg]
    simp
  have hmean := three_mul_one_sub_le_logMeanUpper_mul_neg_log hw hw1
  have hmulmean := mul_le_mul_of_nonneg_left hmean (show 0 ≤ t / 3 by positivity)
  have hyx : 10 * (t * (1 - w)) ≤ 10 * (logMeanUpper w * x) := by
    dsimp [x] at hmulmean ⊢
    nlinarith [hmulmean]
  have hq : logMeanUpper w = (1 + u ^ 2 + 4 * u) / 6 := by
    dsimp [logMeanUpper, u]
    rw [Real.sq_sqrt hw.le]
    ring
  rw [hq] at hyx
  have hyx' : 10 * (t * (1 - w)) ≤ (5 / 3 : ℝ) * (1 + u ^ 2 + 4 * u) * x := by
    convert hyx using 1 <;> ring
  have hH := hcert x u hx hu hu1
  have hH' : 0 ≤ Real.exp x + 1 + 11 * u ^ 2 +
      11 * u ^ 2 * Real.exp (-x) - (5 / 3 : ℝ) * (1 + u ^ 2 + 4 * u) * x := by
    dsimp [quadraticCertificate] at hH
    nlinarith [hH]
  have hexp : 0 ≤ Real.exp x + 1 + 11 * w + 11 * w * Real.exp (-x) -
      10 * (t * (1 - w)) := by
    rw [← husq]
    nlinarith [hH', hyx']
  rw [← hinv, ← hpow] at hexp
  have hA : 0 < w ^ t := Real.rpow_pos_of_pos hw t
  have hD : 0 < (1 + w ^ t) * (1 + w * w ^ t) := by positivity
  have hmul := mul_nonneg hA.le hexp
  have hAinv : (w ^ t) * (w ^ t)⁻¹ = 1 := by field_simp
  have hscaled : 0 ≤ 1 + w ^ t + 11 * w * w ^ t + 11 * w * (w ^ t) ^ 2 -
      10 * (w ^ t) * (t * (1 - w)) := by
    nlinarith [hmul, hAinv]
  rw [RationalCap.pairU_sub_one_eq_quotient hw]
  rw [div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 10)]
  nlinarith [hscaled]

/-- The bounded-strip certificate gives `pairU ≤ 11 / 10`. -/
lemma pairU_le_eleven_div_ten_of_bounded_strip
    (hstrip : ∀ x u : ℝ, 0 ≤ x → x ≤ (12 / 5 : ℝ) → 0 ≤ u → u ≤ 1 →
      0 ≤ quadraticCertificate x u)
    {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w ≤ (11 / 10 : ℝ) := by
  have h := pairU_sub_one_le_tenth_of_quadraticCertificate
    (fun x u hx hu hu1 => quadraticCertificate_nonneg_of_bounded_strip hstrip hx hu hu1)
    ht hw hw1
  linarith

/-- The bounded-strip certificate gives the desired strict scalar cap. -/
lemma pairValue_le_six_div_five_of_bounded_strip
    (hstrip : ∀ x u : ℝ, 0 ≤ x → x ≤ (12 / 5 : ℝ) → 0 ≤ u → u ≤ 1 →
      0 ≤ quadraticCertificate x u)
    {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue t w ≤ (6 / 5 : ℝ) := by
  rw [BoundaryLayer.pairValue_le_iff_pairU_le ht hw hw1 (by norm_num : (1 : ℝ) ≤ 6 / 5)]
  convert pairU_le_eleven_div_ten_of_bounded_strip hstrip ht hw hw1 using 1 <;> norm_num

end SafeAgents.Rough.LogMeanBound
