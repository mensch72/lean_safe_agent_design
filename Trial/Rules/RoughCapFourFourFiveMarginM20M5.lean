import Trial.Rules.RoughCapFourFourFiveMarginM16ExactC
import Trial.Rules.RoughCapFourFourFiveMarginM17Narrow
import Trial.Rules.RoughCapFourFourFiveMarginM19ImprovedM3

/-!
# Four-action exponent five: split inner ratio with sharper linear slope

This certificate strictly tightens the four-action exponent-five cap of
`RoughCapFourFourFiveMarginM19ImprovedM3`.  It keeps the split at `certR`,
the narrowed right endpoint `innerBNew`, the shifted quadratic lower bound,
and the rational margin formula of that file, but replaces the coarse
denominator slope bound `108` on `[certR, innerBNew]` by the rational
slope bound `4`, proved using `innerBNew <= 531/1000` and
`12*(531/1000)^3 + 15*(531/1000)^4 + 81*(531/1000)^8 <= 4`.

The resulting perturbation margin is

`293547012049790932837814 / (5 * 10^39)`,

which is strictly larger than the margin of
`RoughCapFourFourFiveMarginM19ImprovedM3` by exactly
`98077 / (5 * 10^39)`.  The induced absolute-coefficient cap is

`14315164278474663749999999999999853226493975104533581093 /
  10105913533523206250000000000000000000000000000000000000`,

strictly below the cap of `RoughCapFourFourFiveMarginM19ImprovedM3` by
exactly

`98077 / 20211827067046412500000000000000000000000000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveMarginM20M5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveScalarDualM9
  (certQ certR certS certC certV certQ_nonneg certC_nonneg certV_nonneg)
open SafeAgents.Rough.Cap4.FourFourFiveMarginM4Refine
  (oldPoly denomPoly innerA innerB certQ_ge_q0)
open SafeAgents.Rough.Cap4.FourFourFiveMarginM13Precision
  (innerBSharp innerDenCap denomPoly_le_innerCap)
open SafeAgents.Rough.Cap4.FourFourFiveMarginM16ExactC
  (innerQCap innerBCap innerShift certQ_ge_innerQCap innerBCap_le_certC
    shift_quadratic_ge inner_oldPoly_ge)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

noncomputable def margin : ℝ :=
  293547012049790932837814 /
    5000000000000000000000000000000000000000

/-- The narrowed right endpoint of the inner denominator interval. -/
noncomputable def innerBNew : ℝ :=
  5300209642319009316714 / 10000000000000000000000

/-- The new positive scalar cap induced by the enlarged margin. -/
noncomputable def positiveCap : ℝ :=
  24421077811997869999999999999999853226493975104533581093 /
    20211827067046412500000000000000000000000000000000000000

/-- The induced absolute-coefficient cap, namely `2 * positiveCap - 1`. -/
noncomputable def absCap : ℝ :=
  14315164278474663749999999999999853226493975104533581093 /
    10105913533523206250000000000000000000000000000000000000

/-- The equalized three-ratio positive scalar. -/
noncomputable def orderedNormFive (t : ℝ) : ℝ :=
  5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4)

lemma positiveCap_eq_scalarDual_sub :
    positiveCap = FourFourFiveScalarDualM9.positiveCap -
      margin / 8084730826818565 := by
  norm_num [positiveCap, FourFourFiveScalarDualM9.positiveCap, margin]

lemma absCap_eq_two_positiveCap_sub_one : absCap = 2 * positiveCap - 1 := by
  norm_num [absCap, positiveCap]

/-- On `[0, certR]`, the denominator polynomial is nondecreasing. -/
lemma denomPoly_le_denomR {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ certR) :
    denomPoly t ≤ denomPoly certR := by
  have h4 : t ^ 4 ≤ certR ^ 4 := pow_le_pow_left₀ ht0 htR 4
  have h5 : t ^ 5 ≤ certR ^ 5 := pow_le_pow_left₀ ht0 htR 5
  have h9 : t ^ 9 ≤ certR ^ 9 := pow_le_pow_left₀ ht0 htR 9
  unfold denomPoly
  linarith

lemma pow_sub_le_mul_sub_bound (n : ℕ) {R t : ℝ} (hR0 : 0 ≤ R)
    (hR_B : R ≤ (531 / 1000 : ℝ)) (hBt : t ≤ (531 / 1000 : ℝ))
    (hRt : R ≤ t) :
    t ^ n - R ^ n ≤
      (n : ℝ) * (531 / 1000 : ℝ) ^ (n - 1) * (t - R) := by
  have hB0 : 0 ≤ (531 / 1000 : ℝ) := by norm_num
  have ht0 : 0 ≤ t := by linarith
  have hsum := geom_sum₂_mul_of_le (x := R) (y := t) hRt n
  have hle : (∑ i ∈ Finset.range n, R ^ i * t ^ (n - 1 - i)) ≤
      (n : ℝ) * (531 / 1000 : ℝ) ^ (n - 1) := by
    calc
      (∑ i ∈ Finset.range n, R ^ i * t ^ (n - 1 - i))
          ≤ ∑ _i ∈ Finset.range n, (531 / 1000 : ℝ) ^ (n - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi_lt : i < n := Finset.mem_range.1 hi
            have hRi : R ^ i ≤ (531 / 1000 : ℝ) ^ i :=
              pow_le_pow_left₀ hR0 hR_B i
            have hti : t ^ (n - 1 - i) ≤
                (531 / 1000 : ℝ) ^ (n - 1 - i) :=
              pow_le_pow_left₀ ht0 hBt _
            calc
              R ^ i * t ^ (n - 1 - i)
                  ≤ (531 / 1000 : ℝ) ^ i *
                      (531 / 1000 : ℝ) ^ (n - 1 - i) :=
                    mul_le_mul hRi hti
                      (pow_nonneg ht0 _) (pow_nonneg hB0 _)
              _ = (531 / 1000 : ℝ) ^ (i + (n - 1 - i)) := by
                    rw [← pow_add]
              _ = (531 / 1000 : ℝ) ^ (n - 1) := by
                    congr 1
                    omega
      _ = (n : ℝ) * (531 / 1000 : ℝ) ^ (n - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hnonneg : 0 ≤ t - R := by linarith
  calc
    t ^ n - R ^ n =
        (∑ i ∈ Finset.range n, R ^ i * t ^ (n - 1 - i)) * (t - R) :=
      hsum.symm
    _ ≤ (n : ℝ) * (531 / 1000 : ℝ) ^ (n - 1) * (t - R) :=
      mul_le_mul_of_nonneg_right hle hnonneg

/-- On `[certR, innerBNew]`, the denominator polynomial grows at slope at
most `4`. -/
lemma denomPoly_le_linear {t : ℝ} (htR : certR ≤ t) (htB : t ≤ innerBNew) :
    denomPoly t ≤ denomPoly certR + 4 * (t - certR) := by
  have hR0 : 0 ≤ certR := by norm_num [certR]
  have hRB : certR ≤ (531 / 1000 : ℝ) := by norm_num [certR]
  have hBt : t ≤ (531 / 1000 : ℝ) := by
    have hB : innerBNew ≤ (531 / 1000 : ℝ) := by norm_num [innerBNew]
    linarith
  have h4 := pow_sub_le_mul_sub_bound 4 hR0 hRB hBt htR
  have h5 := pow_sub_le_mul_sub_bound 5 hR0 hRB hBt htR
  have h9 := pow_sub_le_mul_sub_bound 9 hR0 hRB hBt htR
  have hx : 0 ≤ t - certR := by linarith
  have h4m : 3 * (t ^ 4 - certR ^ 4) ≤
      12 * (531 / 1000 : ℝ) ^ 3 * (t - certR) := by
    nlinarith [h4]
  have h5m : 3 * (t ^ 5 - certR ^ 5) ≤
      15 * (531 / 1000 : ℝ) ^ 4 * (t - certR) := by
    nlinarith [h5]
  have h9m : 9 * (t ^ 9 - certR ^ 9) ≤
      81 * (531 / 1000 : ℝ) ^ 8 * (t - certR) := by
    nlinarith [h9]
  have hcoeff :
      12 * (531 / 1000 : ℝ) ^ 3 +
        15 * (531 / 1000 : ℝ) ^ 4 +
        81 * (531 / 1000 : ℝ) ^ 8 ≤ 4 := by norm_num
  have hsum :
      3 * (t ^ 4 - certR ^ 4) + 3 * (t ^ 5 - certR ^ 5) +
          9 * (t ^ 9 - certR ^ 9) ≤
        (12 * (531 / 1000 : ℝ) ^ 3 +
          15 * (531 / 1000 : ℝ) ^ 4 +
          81 * (531 / 1000 : ℝ) ^ 8) * (t - certR) := by
    nlinarith [h4m, h5m, h9m]
  have hfin := mul_le_mul_of_nonneg_right hcoeff hx
  unfold denomPoly
  linarith

/-- The linear denominator bound on `[certR, innerBNew]` stays below the
shifted quadratic lower bound for every real displacement. -/
lemma margin_linear_le_quadratic (x : ℝ) :
    margin * (denomPoly certR + 4 * x) ≤
      certV + innerShift + (innerQCap + innerBCap) *
        (x - (innerBCap * (1 / 10000000000000000 : ℝ)) /
          (innerQCap + innerBCap)) ^ 2 := by
  set A : ℝ := innerQCap + innerBCap
  set d : ℝ := (1 / 10000000000000000 : ℝ)
  set x0 : ℝ := innerBCap * d / A
  set C : ℝ := certV + innerShift - margin * denomPoly certR
  have hApos : 0 < A := by norm_num [A, innerQCap, innerBCap]
  have hquad :
      margin * 4 * 4 * innerBCap * d + (margin * 4) ^ 2 ≤ C * (4 * A) := by
    norm_num [C, A, d, margin, certV, innerShift, denomPoly, certR,
      innerQCap, innerBCap]
  have hbase : 0 ≤ C - margin * 4 * x0 - (margin * 4) ^ 2 / (4 * A) := by
    have h4A : 0 < 4 * A := by positivity
    have hmul : 0 ≤ (C - margin * 4 * x0 - (margin * 4) ^ 2 / (4 * A)) * (4 * A) := by
      have hid :
          (C - margin * 4 * x0 - (margin * 4) ^ 2 / (4 * A)) * (4 * A) =
            C * (4 * A) - margin * 4 * 4 * innerBCap * d -
              (margin * 4) ^ 2 := by
        dsimp [x0]
        field_simp [hApos.ne']
      rw [hid]
      linarith
    have hmul' : 0 ≤ (4 * A) * (C - margin * 4 * x0 - (margin * 4) ^ 2 / (4 * A)) := by
      rwa [mul_comm] at hmul
    exact nonneg_of_mul_nonneg_right hmul' h4A
  have hmain : 0 ≤ C + A * (x - x0) ^ 2 - margin * 4 * x := by
    have hid :
        C + A * (x - x0) ^ 2 - margin * 4 * x =
          A * (x - x0 - margin * 4 / (2 * A)) ^ 2 +
            (C - margin * 4 * x0 - (margin * 4) ^ 2 / (4 * A)) := by
      field_simp [hApos.ne']
      ring
    rw [hid]
    exact add_nonneg (mul_nonneg hApos.le (sq_nonneg _)) hbase
  dsimp [C, x0, A, d] at hmain ⊢
  linarith

/-- The exact quadratic completion inequality for the shifted lower bound. -/
lemma inner_shift_sq_lower (x : ℝ) :
    innerShift + (innerQCap + innerBCap) *
        (x - (innerBCap * (1 / 10000000000000000 : ℝ)) /
          (innerQCap + innerBCap)) ^ 2 ≤
      innerQCap * x ^ 2 +
        innerBCap * (x - (1 / 10000000000000000 : ℝ)) ^ 2 := by
  set A : ℝ := innerQCap + innerBCap
  set d : ℝ := (1 / 10000000000000000 : ℝ)
  have hApos : 0 < A := by norm_num [A, innerQCap, innerBCap]
  have hm0 : innerShift ≤ innerQCap * innerBCap * d ^ 2 / A := by
    norm_num [innerShift, innerQCap, innerBCap, d, A]
  have hid :
      innerQCap * x ^ 2 + innerBCap * (x - d) ^ 2 =
        innerQCap * innerBCap * d ^ 2 / A +
          A * (x - innerBCap * d / A) ^ 2 := by
    field_simp [hApos.ne']
    ring
  have hmain :
      innerShift + A * (x - innerBCap * d / A) ^ 2 ≤
        innerQCap * x ^ 2 + innerBCap * (x - d) ^ 2 := by
    rw [hid]
    linarith
  simpa [A, d] using hmain

lemma inner_margin_le_new {t : ℝ} (ht : 0 ≤ t) (htB : t ≤ innerBNew)
    (htA : innerA ≤ t) :
    margin * denomPoly t ≤ oldPoly t := by
  have hmargin : 0 ≤ margin := by norm_num [margin]
  have hident : oldPoly t =
      certQ t * (t - certR) ^ 2 + certC * (t - certS) ^ 2 + certV := by
    unfold oldPoly certQ certR certS certC certV
    ring
  by_cases htR : t ≤ certR
  · have hden := denomPoly_le_denomR ht htR
    have hmul : margin * denomPoly t ≤ margin * denomPoly certR :=
      mul_le_mul_of_nonneg_left hden hmargin
    have hbase : margin * denomPoly certR ≤ certV + innerShift := by
      norm_num [margin, certV, innerShift, denomPoly, certR]
    have hOldLow := SafeAgents.Rough.Cap4.FourFourFiveMarginM16ExactC.inner_oldPoly_ge htA
    linarith
  · have hltR : certR < t := lt_of_not_ge htR
    let x : ℝ := t - certR
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hdenlin : denomPoly t ≤ denomPoly certR + 4 * x := by
      dsimp [x]
      exact denomPoly_le_linear (le_of_lt hltR) htB
    have hmul : margin * denomPoly t ≤
        margin * (denomPoly certR + 4 * x) :=
      mul_le_mul_of_nonneg_left hdenlin hmargin
    have hlin := margin_linear_le_quadratic x
    have hshift := inner_shift_sq_lower x
    have hQ := SafeAgents.Rough.Cap4.FourFourFiveMarginM16ExactC.certQ_ge_innerQCap htA
    have hC := SafeAgents.Rough.Cap4.FourFourFiveMarginM16ExactC.innerBCap_le_certC
    have hSR : certS - certR = (1 / 10000000000000000 : ℝ) :=
      SafeAgents.Rough.Cap4.FourFourFiveMarginM16ExactC.certS_sub_certR
    have hxS : x - (1 / 10000000000000000 : ℝ) = t - certS := by
      dsimp [x]
      linarith
    have hQterm : innerQCap * x ^ 2 ≤ certQ t * (t - certR) ^ 2 := by
      dsimp [x]
      exact mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
    have hCterm :
        innerBCap * (x - (1 / 10000000000000000 : ℝ)) ^ 2 ≤
          certC * (t - certS) ^ 2 := by
      rw [hxS]
      exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    have holdLow2 :
        certV + innerShift + (innerQCap + innerBCap) *
            (x - (innerBCap * (1 / 10000000000000000 : ℝ)) /
              (innerQCap + innerBCap)) ^ 2 ≤ oldPoly t := by
      rw [hident]
      linarith
    linarith

lemma sixteen_margin_le_oldPoly_of_outside_left {t : ℝ} (ht : 0 ≤ t)
    (hdist : (82119 / 100000000000000000000 : ℝ) ^ 2 ≤ (t - certR) ^ 2) :
    (16 : ℝ) * margin ≤ oldPoly t := by
  have hident : oldPoly t =
      certQ t * (t - certR) ^ 2 + certC * (t - certS) ^ 2 + certV := by
    unfold oldPoly certQ certR certS certC certV
    ring
  rw [hident]
  have hQ := SafeAgents.Rough.Cap4.FourFourFiveMarginM4Refine.certQ_ge_q0 ht
  have hQnonneg : 0 ≤ certQ t := certQ_nonneg ht
  have hsqnonneg : 0 ≤ (t - certR) ^ 2 := sq_nonneg _
  have hterm :
      (5000000000000000 : ℝ) *
          (82119 / 100000000000000000000 : ℝ) ^ 2 ≤
        certQ t * (t - certR) ^ 2 :=
    mul_le_mul hQ hdist (by positivity) hQnonneg
  have hC : 0 ≤ certC * (t - certS) ^ 2 :=
    mul_nonneg certC_nonneg (sq_nonneg _)
  have hnum :
      (16 : ℝ) * margin ≤
        (5000000000000000 : ℝ) *
            (82119 / 100000000000000000000 : ℝ) ^ 2 + certV := by
    norm_num [margin, certV]
  linarith

lemma sixteen_margin_le_oldPoly_of_outside_right {t : ℝ} (ht : 0 ≤ t)
    (htA : innerA ≤ t)
    (hdist : (1104814 / 10000000000000000000000 : ℝ) ^ 2 ≤ (t - certR) ^ 2) :
    (16 : ℝ) * margin ≤ oldPoly t := by
  have hident : oldPoly t =
      certQ t * (t - certR) ^ 2 + certC * (t - certS) ^ 2 + certV := by
    unfold oldPoly certQ certR certS certC certV
    ring
  rw [hident]
  have hQ := SafeAgents.Rough.Cap4.FourFourFiveMarginM16ExactC.certQ_ge_innerQCap htA
  have hQnonneg : 0 ≤ certQ t := certQ_nonneg ht
  have hterm :
      innerQCap * (1104814 / 10000000000000000000000 : ℝ) ^ 2 ≤
        certQ t * (t - certR) ^ 2 :=
    mul_le_mul hQ hdist (by positivity) hQnonneg
  have hC : 0 ≤ certC * (t - certS) ^ 2 :=
    mul_nonneg certC_nonneg (sq_nonneg _)
  have hnum :
      (16 : ℝ) * margin ≤
        innerQCap * (1104814 / 10000000000000000000000 : ℝ) ^ 2 + certV := by
    norm_num [margin, innerQCap, certV]
  linarith

/-- The enlarged perturbation is dominated by the previous certificate on all
of `[0, ∞)`. -/
lemma margin_mul_denomPoly_le_oldPoly {t : ℝ} (ht : 0 ≤ t) :
    margin * denomPoly t ≤ oldPoly t := by
  have hmargin : 0 ≤ margin := by norm_num [margin]
  rcases le_total t 1 with ht1 | ht1
  · rcases lt_or_ge t innerA with hltA | hgeA
    · -- left of the tiny interval
      have hdistR :
          (82119 / 100000000000000000000 : ℝ) ≤ certR - t := by
        have hRa : certR - innerA =
            (82119 / 100000000000000000000 : ℝ) := by
          norm_num [certR, innerA]
        linarith
      have hd_nonneg : 0 ≤ (82119 / 100000000000000000000 : ℝ) := by
        norm_num
      have hsq : (82119 / 100000000000000000000 : ℝ) ^ 2 ≤
          (t - certR) ^ 2 := by
        have h := pow_le_pow_left₀ hd_nonneg hdistR 2
        have hrew : (certR - t) ^ 2 = (t - certR) ^ 2 := by ring
        rwa [hrew] at h
      have hdom := sixteen_margin_le_oldPoly_of_outside_left ht hsq
      have hB : denomPoly t ≤ 16 := by
        have h4 : t ^ 4 ≤ 1 := pow_le_one₀ ht ht1
        have h5 : t ^ 5 ≤ 1 := pow_le_one₀ ht ht1
        have h9 : t ^ 9 ≤ 1 := pow_le_one₀ ht ht1
        unfold denomPoly
        linarith
      have hmul : margin * denomPoly t ≤ margin * 16 :=
        mul_le_mul_of_nonneg_left hB hmargin
      linarith
    · by_cases htB : t ≤ innerBNew
      · -- inside the narrowed interval, using the shifted quadratic term
        exact inner_margin_le_new ht htB hgeA
      · -- right of the narrowed interval, still in `[0,1]`
        have hgtB : innerBNew < t := lt_of_not_ge htB
        have hdistR :
            (1104814 / 10000000000000000000000 : ℝ) ≤ t - certR := by
          have hbR : innerBNew - certR =
              (1104814 / 10000000000000000000000 : ℝ) := by
            norm_num [innerBNew, certR]
          linarith
        have hd_nonneg : 0 ≤ (1104814 / 10000000000000000000000 : ℝ) := by
          norm_num
        have hsq : (1104814 / 10000000000000000000000 : ℝ) ^ 2 ≤
            (t - certR) ^ 2 :=
          pow_le_pow_left₀ hd_nonneg hdistR 2
        have hdom := sixteen_margin_le_oldPoly_of_outside_right ht hgeA hsq
        have hB : denomPoly t ≤ 16 := by
          have h4 : t ^ 4 ≤ 1 := pow_le_one₀ ht ht1
          have h5 : t ^ 5 ≤ 1 := pow_le_one₀ ht ht1
          have h9 : t ^ 9 ≤ 1 := pow_le_one₀ ht ht1
          unfold denomPoly
          linarith
        have hmul : margin * denomPoly t ≤ margin * 16 :=
          mul_le_mul_of_nonneg_left hB hmargin
        linarith
  · -- `t ≥ 1`
    have h1 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
    have h4 : t ^ 4 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
    have h5 : t ^ 5 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
    have hB : denomPoly t ≤ 16 * t ^ 9 := by
      unfold denomPoly
      linarith
    have hmid : 0 ≤ 126322063296220224 * t ^ 5 -
        91965669027881031 * t ^ 4 := by
      rw [show 126322063296220224 * t ^ 5 - 91965669027881031 * t ^ 4 =
        t ^ 4 * (126322063296220224 * t - 91965669027881031) by ring]
      exact mul_nonneg (by positivity) (by linarith)
    have hlead : 87915880123192332 * t ^ 9 ≤ oldPoly t := by
      unfold oldPoly
      linarith
    calc
      margin * denomPoly t ≤ margin * (16 * t ^ 9) :=
        mul_le_mul_of_nonneg_left hB hmargin
      _ = (margin * 16) * t ^ 9 := by ring
      _ ≤ 87915880123192332 * t ^ 9 :=
        mul_le_mul_of_nonneg_right (by norm_num [margin]) (by positivity)
      _ ≤ oldPoly t := hlead

lemma orderedNormFive_le_positiveCap {t : ℝ} (ht : 0 ≤ t) :
    orderedNormFive t ≤ positiveCap := by
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 3 * t ^ 4 := by positivity
  have hg : orderedNormFive t =
      (1 + 15 * t ^ 4 - 12 * t ^ 5) / ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) := by
    unfold orderedNormFive
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hperturb := margin_mul_denomPoly_le_oldPoly ht
  have hid : positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) =
      (oldPoly t - margin * denomPoly t) / 8084730826818565 := by
    rw [positiveCap_eq_scalarDual_sub]
    unfold FourFourFiveScalarDualM9.positiveCap oldPoly denomPoly margin
    ring
  have hnonneg : 0 ≤ positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) := by
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hperturb) (by norm_num)
  linarith

variable {A : Type} [DecidableEq A]

/-- Propagate the further tightened equal-ratio scalar bound through the
three-term power mean. -/
lemma ratio_pos_le_of_power_mean_three {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 3 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ positiveCap := by
  let t : ℝ := (X / 3) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 4 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 4 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 4) ^ 5 ≤ 3 * Y ^ 4 := by rwa [htX]
  have hfour : (3 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (3 * t ^ 5) ^ 4 = (3 * t ^ 4) ^ 5 / 3 := by ring
    rw [hid]
    linarith
  have htY : 3 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 3 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 3 * t ^ 5) - 4 / (1 + X) := by
      linarith
    _ = 5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4) := by rw [htX]
    _ = orderedNormFive t := rfl
    _ ≤ positiveCap := orderedNormFive_le_positiveCap ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ positiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hpow : (∑ a ∈ s, f a ^ 4) ^ 5 ≤ 3 * (∑ a ∈ s, f a ^ 5) ^ 4 := by
    have h := SafeAgents.Rough.Cap4.FourFourFiveRefined.M8.sum_fourth_fifth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY4 : 0 ≤ (∑ a ∈ s, f a ^ 5) ^ 4 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY4)
  exact ratio_pos_le_of_power_mean_three hX hY hpow

/-- Every exponent-five coefficient on at most four actions is at most
the tightened positive cap. -/
lemma menuCoeff_five_le_positiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ positiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap hcardErase hratio

/-! ## Ordered sign-count cases and the menu bound -/

/-- The further tightened ordered sign-case estimate for the absolute
coefficient sum on at most four actions. -/
lemma sum_abs_menuCoeff_five_le_absCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ absCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCap
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hp1 : p.card = 1
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
    have hap : a ∈ p := by rw [ha_eq]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
    have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
    have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
      calc
        (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
          simpa only [n, p] using
            (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
        _ = 1 := hsum
    rw [hsum_p] at hsum_split
    have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [habs, hneg_sum]
    have hfa : f a ≤ positiveCap := by
      dsimp [f]
      exact menuCoeff_five_le_positiveCap ht hcard hq hat
    have hcap : 2 * positiveCap - 1 = absCap := by
      rw [absCap_eq_two_positiveCap_sub_one]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FourFourFiveRefined.M8.neg_menuCoeff_five_le_one_tenth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn_le
    have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 2 * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ absCap := by
      norm_num [absCap]
    linarith

/-- The further tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_five_absCap :
    MenuMeanBound (Fin 4) 4 5 absCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Explicit-fraction form of the tightened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_five_margin :
    MenuMeanBound (Fin 4) 4 5
      (14315164278474663749999999999999853226493975104533581093 /
        10105913533523206250000000000000000000000000000000000000) := by
  change MenuMeanBound (Fin 4) 4 5 absCap
  exact menuMeanBound_fin_four_five_absCap

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_five_absCap : UniversalMenuBound 4 5 absCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Upper bound for the four-action exponent-five sharp constant. -/
lemma sharpMenuConstant_four_five_le_absCap :
    sharpMenuConstant 4 5 ≤ absCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_five_absCap

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_five_le_margin :
    sharpMenuConstant 4 5 ≤
      (14315164278474663749999999999999853226493975104533581093 /
        10105913533523206250000000000000000000000000000000000000 : ℝ) := by
  change sharpMenuConstant 4 5 ≤ absCap
  exact sharpMenuConstant_four_five_le_absCap

/-- The new margin strictly exceeds the preceding main-line margin. -/
lemma margin_gt_previous :
    SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.margin < margin := by
  norm_num [margin, SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.margin]

lemma margin_gap_previous :
    margin - SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.margin =
      98077 / 5000000000000000000000000000000000000000 := by
  norm_num [margin, SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.margin]

/-- The new absolute cap is strictly below the immediately preceding cap. -/
lemma absCap_lt_previous :
    absCap < SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.absCap := by
  norm_num [absCap, SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.absCap]

lemma absCap_gap_previous :
    SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.absCap - absCap =
      98077 / 20211827067046412500000000000000000000000000000000000000 := by
  norm_num [absCap, SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.absCap]

lemma positiveCap_lt_previous :
    positiveCap < SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.positiveCap := by
  norm_num [positiveCap, SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.positiveCap]

/-- The sharp constant is strictly below the immediately preceding cap. -/
theorem sharpMenuConstant_four_five_lt_previous :
    sharpMenuConstant 4 5 < SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.absCap :=
  sharpMenuConstant_four_five_le_absCap.trans_lt absCap_lt_previous

end SafeAgents.Rough.Cap4.FourFourFiveMarginM20M5

/-! Rational bracket against the audited symmetric witness. -/
namespace SafeAgents.Rough.Cap4.FourFourFiveMarginBracketM20M5

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveMarginM20M5
open SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM13

/-- Rational bracket for the tightened four-action exponent-five cap. -/
theorem sharpMenuConstant_four_five_margin_bracket :
    tightWitnessValue ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 4 5 ≤
        (14315164278474663749999999999999853226493975104533581093 /
          10105913533523206250000000000000000000000000000000000000 : ℝ) := by
  constructor
  · exact tightWitnessValue_le_sharpMenuConstant (by norm_num)
  · exact sharpMenuConstant_four_five_le_margin

/-- The tightened bracket has positive width. -/
lemma margin_bracket_width_pos :
    0 < (14315164278474663749999999999999853226493975104533581093 /
        10105913533523206250000000000000000000000000000000000000 : ℝ) -
      tightWitnessValue := by
  norm_num [tightWitnessValue]

/-- The tightened bracket is strictly narrower than the preceding one. -/
lemma margin_bracket_width_lt_previous :
    (14315164278474663749999999999999853226493975104533581093 /
        10105913533523206250000000000000000000000000000000000000 : ℝ) -
      tightWitnessValue <
    SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.absCap - tightWitnessValue := by
  norm_num [SafeAgents.Rough.Cap4.FourFourFiveMarginM19ImprovedM3.absCap, tightWitnessValue]

end SafeAgents.Rough.Cap4.FourFourFiveMarginBracketM20M5
