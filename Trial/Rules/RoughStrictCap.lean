import Trial.Rules.RoughStripCertificate

/-!
# Strictness of the `6/5` scalar cap

The strip certificate gives `pairValue ≤ 6/5`.  The logarithmic-mean bound used
in the reduction is strict for `w < 1`, which makes the resulting one-sided
cap strict: `pairValue t w < 6/5` for every admissible `t > 0`, `0 < w ≤ 1`.
-/

namespace SafeAgents.Rough.StrictCap

open scoped Real
open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.LogMeanBound

/-- Strict form of the partial-sum lower bound for `½ log((1+x)/(1−x))` on `(0, 1)`. -/
lemma sum_range_lt_log_div {x : ℝ} (h0 : 0 < x) (h : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1) <
      1 / 2 * Real.log ((1 + x) / (1 - x)) := by
  let F : ℝ → ℝ := fun y =>
    1 / 2 * Real.log ((1 + y) / (1 - y)) -
      ∑ i ∈ Finset.range n, y ^ (2 * i + 1) / (2 * i + 1)
  have hcont_raw : ContinuousOn (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
      (Set.Icc 0 x) := by
    apply ContinuousOn.log
    · apply ContinuousOn.div
      · exact ((continuous_const (y := (1 : ℝ))).add continuous_id).continuousOn
      · exact ((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousOn
      · intro y hy
        exact ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hy.2 h))
    · intro y hy
      have hy1 : y < 1 := lt_of_le_of_lt hy.2 h
      have h1 : 0 < 1 - y := sub_pos.mpr hy1
      have h2 : 0 < 1 + y := by linarith [hy.1]
      positivity
  have hcont : ContinuousOn F (Set.Icc 0 x) := by
    apply ContinuousOn.sub
    · exact continuousOn_const.mul hcont_raw
    · exact continuousOn_finsetSum (Finset.range n)
        (fun i _ => (continuous_id.pow (2 * i + 1)).continuousOn.div_const _)
  have hderiv : ∀ y ∈ interior (Set.Icc (0 : ℝ) x),
      HasDerivAt F (((y ^ 2) ^ n) / (1 - y ^ 2)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : -1 < y := by linarith [hy.1]
    have hy1 : y < 1 := by linarith [hy.2, h]
    exact Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n hy0 hy1
  have hpos : ∀ y ∈ interior (Set.Icc (0 : ℝ) x),
      0 < ((y ^ 2) ^ n) / (1 - y ^ 2) := by
    intro y hy
    rw [interior_Icc] at hy
    have hy1 : y < 1 := by linarith [hy.2, h]
    have hden : 0 < 1 - y ^ 2 := by
      have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2, sq_nonneg y]
      linarith
    have hnum : 0 < (y ^ 2) ^ n := pow_pos (sq_pos_of_pos hy.1) n
    exact div_pos hnum hden
  have hmono : StrictMonoOn F (Set.Icc 0 x) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 x) hcont
      (fun y hy => (hderiv y hy).hasDerivWithinAt) hpos
  have hlt := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  have hzero : F 0 = 0 := by simp [F]
  rw [hzero] at hlt
  dsimp only [F] at hlt
  linarith

/-- Strict logarithmic-mean bound for `0 < w < 1`. -/
lemma three_mul_one_sub_lt_logMeanUpper_mul_neg_log {w : ℝ} (hw : 0 < w)
    (hw1 : w < 1) :
    3 * (1 - w) < (3 * logMeanUpper w) * (-Real.log w) := by
  let u := Real.sqrt w
  have hu : 0 < u := Real.sqrt_pos.2 hw
  have hu1 : u < 1 := by
    dsimp [u]
    exact (Real.sqrt_lt' zero_lt_one).2 (by simpa using hw1)
  have husq : u ^ 2 = w := Real.sq_sqrt hw.le
  let r := (1 - u) / (1 + u)
  have hden : 0 < 1 + u := by linarith
  have hrpos : 0 < r := by
    dsimp [r]
    exact div_pos (by linarith) hden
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
  have hseries := sum_range_lt_log_div hrpos hr1 3
  norm_num [Finset.sum_range_succ] at hseries
  rw [hratio] at hseries
  simp only [one_div, Real.log_inv] at hseries
  have hlog : 2 * (r + r ^ 3 / 3 + r ^ 5 / 5) < -Real.log u := by
    linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hfactor : 0 < 3 - r ^ 2 := by nlinarith
  have hmul := mul_lt_mul_of_pos_left hlog hfactor
  have hpoly : 6 * r <
      (3 - r ^ 2) * (2 * (r + r ^ 3 / 3 + r ^ 5 / 5)) := by
    have hnonneg : 0 < r ^ 4 * (4 - 3 * r ^ 2) := by
      have : 0 < 4 - 3 * r ^ 2 := by nlinarith
      positivity
    nlinarith
  have hkey : 6 * r < (3 - r ^ 2) * (-Real.log u) :=
    lt_trans hpoly hmul
  have hu_target : 3 * (1 - u ^ 2) <
      (u ^ 2 + 4 * u + 1) * (-Real.log u) := by
    rw [← sub_pos]
    have hid : (u ^ 2 + 4 * u + 1) * (-Real.log u) - 3 * (1 - u ^ 2) =
        (2 / (1 + r) ^ 2) * ((3 - r ^ 2) * (-Real.log u) - 6 * r) := by
      have hrn : 1 - r ≠ 0 := by
        have : 0 < 1 - r := sub_pos.2 hr1
        exact this.ne'
      dsimp [r]
      field_simp [hu.ne', hden.ne', hrn]
      <;> ring
    rw [hid]
    exact mul_pos (by positivity) (sub_pos.2 hkey)
  dsimp [u] at hu_target
  rw [Real.sq_sqrt hw.le, Real.log_sqrt hw.le] at hu_target
  dsimp [logMeanUpper]
  convert hu_target using 1 <;> ring

/-- The one-sided strict cap `pairU t w < 11/10`. -/
lemma pairU_sub_one_lt_tenth {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) : pairU t w - 1 < (1 / 10 : ℝ) := by
  by_cases hweq : w = 1
  · subst w
    rw [pairU_one_eq_half]
    norm_num
  · have hwlt : w < 1 := lt_of_le_of_ne hw1 hweq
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
    have hmean := three_mul_one_sub_lt_logMeanUpper_mul_neg_log hw hwlt
    have hmulmean := mul_lt_mul_of_pos_left hmean (show 0 < t / 3 by positivity)
    have hyx : 10 * (t * (1 - w)) < 10 * (logMeanUpper w * x) := by
      dsimp [x] at hmulmean ⊢
      nlinarith [hmulmean]
    have hq : logMeanUpper w = (1 + u ^ 2 + 4 * u) / 6 := by
      dsimp [logMeanUpper, u]
      rw [Real.sq_sqrt hw.le]
      ring
    rw [hq] at hyx
    have hyx' : 10 * (t * (1 - w)) <
        (5 / 3 : ℝ) * (1 + u ^ 2 + 4 * u) * x := by
      convert hyx using 1 <;> ring
    have hH := StripBoxes.quadraticCertificate_nonneg_global (x := x) (u := u) hx hu hu1
    have hH' : 0 ≤ Real.exp x + 1 + 11 * u ^ 2 +
        11 * u ^ 2 * Real.exp (-x) - (5 / 3 : ℝ) * (1 + u ^ 2 + 4 * u) * x := by
      dsimp [quadraticCertificate] at hH
      nlinarith [hH]
    have hexp : 0 < Real.exp x + 1 + 11 * w + 11 * w * Real.exp (-x) -
        10 * (t * (1 - w)) := by
      rw [husq] at hH' hyx'
      linarith [hH', hyx']
    rw [← hinv, ← hpow] at hexp
    have hA : 0 < w ^ t := Real.rpow_pos_of_pos hw t
    have hD : 0 < (1 + w ^ t) * (1 + w * w ^ t) := by positivity
    have hmul := mul_pos hA hexp
    have hAinv : (w ^ t) * (w ^ t)⁻¹ = 1 := by field_simp
    have hscaled : 0 < 1 + w ^ t + 11 * w * w ^ t + 11 * w * (w ^ t) ^ 2 -
        10 * (w ^ t) * (t * (1 - w)) := by
      nlinarith [hmul, hAinv]
    rw [RationalCap.pairU_sub_one_eq_quotient hw]
    rw [div_lt_div_iff₀ hD (by norm_num : (0 : ℝ) < 10)]
    nlinarith [hscaled]

/-- The strict one-sided cap `pairU t w < 11/10`. -/
lemma pairU_lt_eleven_div_ten {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) : pairU t w < (11 / 10 : ℝ) := by
  have h := pairU_sub_one_lt_tenth ht hw hw1
  linarith

/-- The strict scalar cap `pairValue t w < 6/5`. -/
lemma pairValue_lt_six_div_five {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) : pairValue t w < (6 / 5 : ℝ) := by
  rw [BoundaryLayer.pairValue_lt_iff_pairU_lt ht hw hw1
    (by norm_num : (1 : ℝ) < 6 / 5)]
  convert pairU_lt_eleven_div_ten ht hw hw1 using 1
  norm_num

end SafeAgents.Rough.StrictCap
