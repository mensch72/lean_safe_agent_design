import Trial.Rules.RoughEven

/-!
# A uniform two-action estimate for the tilted mean

The scalar lemmas in this file bound the two softmax components occurring in the
derivative of `Rough.tiltedMean`. They are independent of the exponent.
-/

namespace SafeAgents.Rough

open scoped Real

/-- The first component of the gradient, after ordering the two actions. -/
noncomputable def pairU (s w : ℝ) : ℝ :=
  (s + 1) / (1 + w ^ (s + 1)) - s / (1 + w ^ s)

lemma pairU_lower {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (hw1 : w ≤ 1) :
    1 / 2 ≤ pairU s w := by
  have hx : 0 < w ^ s := Real.rpow_pos_of_pos hw s
  have hx1 : w ^ s ≤ 1 := Real.rpow_le_one hw.le hw1 hs.le
  have hpow : w ^ (s + 1) = w ^ s * w := Real.rpow_add_one hw.ne' s
  have hD : 0 < 2 * (1 + w ^ s) * (1 + w ^ s * w) := by positivity
  have hsq : (w ^ s) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w ^ s - 1)]
  have hprod : (w ^ s) ^ 2 * w ≤ 1 := by
    calc
      (w ^ s) ^ 2 * w ≤ (w ^ s) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
      _ ≤ 1 := by simpa using hsq
  rw [pairU, hpow, ← sub_nonneg]
  have hid : (s + 1) / (1 + w ^ s * w) - s / (1 + w ^ s) - 1 / 2 =
      (1 + (2 * s + 1) * w ^ s * (1 - w) - (w ^ s) ^ 2 * w) /
        (2 * (1 + w ^ s) * (1 + w ^ s * w)) := by
    field_simp
    ring
  rw [hid]
  apply div_nonneg _ hD.le
  have hnon : 0 ≤ (2 * s + 1) * w ^ s * (1 - w) := by positivity
  linarith

lemma rpow_le_exp_neg_mul_sub_one {s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) :
    w ^ s ≤ Real.exp (-(s * (1 - w))) := by
  rw [Real.rpow_def_of_pos hw]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hw) hs
  convert h using 1 <;> ring

lemma mul_exp_neg_le_half {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 / 2 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  linarith [Real.two_mul_le_exp (x := u)]

lemma pairU_sub_one_le {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU s w - 1 ≤ s * w ^ s * (1 - w) := by
  have hx : 0 < w ^ s := Real.rpow_pos_of_pos hw s
  have hpow : w ^ (s + 1) = w ^ s * w := Real.rpow_add_one hw.ne' s
  have hD : 0 < (1 + w ^ s) * (1 + w ^ s * w) := by positivity
  have hD1 : 1 ≤ (1 + w ^ s) * (1 + w ^ s * w) := by
    have hw0 : 0 ≤ w := hw.le
    nlinarith [mul_nonneg hx.le hw0]
  have hG : 0 ≤ s * w ^ s * (1 - w) := by positivity
  rw [pairU, hpow]
  have hid : (s + 1) / (1 + w ^ s * w) - s / (1 + w ^ s) - 1 =
      (w ^ s * (s - (s + 1) * w - w ^ s * w)) /
        ((1 + w ^ s) * (1 + w ^ s * w)) := by
    field_simp
    ring
  rw [hid]
  by_cases hN : 0 ≤ w ^ s * (s - (s + 1) * w - w ^ s * w)
  · calc
      _ ≤ w ^ s * (s - (s + 1) * w - w ^ s * w) := div_le_self hN hD1
      _ ≤ s * w ^ s * (1 - w) := by
        have hw0 : 0 ≤ w := hw.le
        have hxx : 0 ≤ w ^ s * w := mul_nonneg hx.le hw0
        nlinarith [mul_nonneg hx.le hw0]
  · have hN' : w ^ s * (s - (s + 1) * w - w ^ s * w) < 0 := lt_of_not_ge hN
    exact (div_neg_of_neg_of_pos hN' hD).le.trans hG

lemma pairU_upper {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU s w ≤ 3 / 2 := by
  have h1 := pairU_sub_one_le hs hw hw1
  have h2 : s * w ^ s * (1 - w) ≤ 1 / 2 := by
    have hu : 0 ≤ s * (1 - w) := by positivity
    calc
      s * w ^ s * (1 - w) = (s * (1 - w)) * w ^ s := by ring
      _ ≤ (s * (1 - w)) * Real.exp (-(s * (1 - w))) :=
        mul_le_mul_of_nonneg_left (rpow_le_exp_neg_mul_sub_one hs.le hw) hu
      _ ≤ 1 / 2 := mul_exp_neg_le_half hu
  linarith

lemma abs_pairU_add_abs_one_sub_pairU_le_two {s w : ℝ} (hs : 0 < s)
    (hw : 0 < w) (hw1 : w ≤ 1) : |pairU s w| + |1 - pairU s w| ≤ 2 := by
  have hlo := pairU_lower hs hw hw1
  have hhi := pairU_upper hs hw hw1
  rw [abs_of_nonneg (by linarith : 0 ≤ pairU s w)]
  by_cases h : 1 ≤ pairU s w
  · rw [abs_of_nonpos (by linarith : 1 - pairU s w ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - pairU s w)]
    linarith

/-- The two-action tilted mean, with positive counts `a` and `b`. -/
noncomputable def pairMean (t a b : ℝ) : ℝ :=
  (a ^ (1 - t) + b ^ (1 - t)) / (a ^ (-t) + b ^ (-t))

/-- The first softmax component in the logarithmic derivative of `pairMean`. -/
noncomputable def gradFst (s a b : ℝ) : ℝ :=
  (s + 1) * (a ^ (-(s + 1)) / (a ^ (-(s + 1)) + b ^ (-(s + 1)))) -
    s * (a ^ (-s) / (a ^ (-s) + b ^ (-s)))

/-- The second softmax component in the logarithmic derivative of `pairMean`. -/
noncomputable def gradSnd (s a b : ℝ) : ℝ :=
  (s + 1) * (b ^ (-(s + 1)) / (a ^ (-(s + 1)) + b ^ (-(s + 1)))) -
    s * (b ^ (-s) / (a ^ (-s) + b ^ (-s)))

lemma rpow_neg_eq_mul_div {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ^ (-r) = a ^ (-r) * (a / b) ^ r := by
  rw [Real.div_rpow ha.le hb.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  field_simp

lemma gradFst_eq_pairU {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) : gradFst s a b = pairU s (a / b) := by
  have hab0 : 0 < a / b := div_pos ha hb
  have hab1 : a / b ≤ 1 := (div_le_one hb).2 hab
  have hN := rpow_neg_eq_mul_div (r := s) ha hb
  have hD := rpow_neg_eq_mul_div (r := s + 1) ha hb
  rw [gradFst, pairU, hN, hD]
  have hNs : 0 < a ^ (-s) := Real.rpow_pos_of_pos ha _
  have hDs : 0 < a ^ (-(s + 1)) := Real.rpow_pos_of_pos ha _
  field_simp

end SafeAgents.Rough
