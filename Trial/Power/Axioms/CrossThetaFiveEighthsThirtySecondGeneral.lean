import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 5/8`, `g = 1/32`

On the fresh non-balanced three-round slice `a = 5/8`, `g = 1/32`, the
first-interior base is `1/12` and the geometric base is `1/32`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At both `θ = 1` and `θ = 3` the exact values are written in radicals
`s = √2`, `t = √s`, `r = √3` and `u = √r`.  The resulting exact cross-theta-stock
thresholds have positive boundary stocks and explicit reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaFiveEighthsThirtySecondGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb58sA : ℝ := 5 / 8

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb58sG : ℝ := 1 / 32

theorem nb58sA_pos : 0 < nb58sA := by norm_num [nb58sA]

theorem nb58sA_lt_one : nb58sA < 1 := by norm_num [nb58sA]

theorem nb58sG_pos : 0 < nb58sG := by norm_num [nb58sG]

theorem nb58sG_lt_one : nb58sG < 1 := by norm_num [nb58sG]

theorem nb58sA_add_nb58sG_lt_one : nb58sA + nb58sG < 1 := by norm_num [nb58sA, nb58sG]


/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb58s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb58sA + nb58sG * nb58sA ^ (θ + 1) < 1 := by
  have hpow : nb58sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb58sA_pos.le nb58sA_lt_one (by linarith)
  have hmul : nb58sG * nb58sA ^ (θ + 1) < nb58sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb58sG_pos
  linarith [nb58sA_add_nb58sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb58s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb58sA nb58sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb58s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb58s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb58sA nb58sG θ R = roundCandV 3 nb58sA nb58sG θ R := by
  unfold roundOptimalPlan
  rw [nb58s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb58sA nb58sG θ R nb58sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb58s_roundD_three (θ : ℝ) :
    roundD 3 nb58sA nb58sG θ =
      1 + (1 - nb58sA) * roundC0 nb58sA nb58sG θ * (1 + roundK nb58sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb58sA]

/-- The base of the first-interior ratio is `1/12`. -/
theorem nb58s_roundC0_base : nb58sG / (1 - nb58sA) = 1 / 12 := by
  norm_num [nb58sA, nb58sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb58s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb58sG θ < roundK nb58sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb58sG_pos nb58sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb58s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb58sA nb58sG θ < roundC0 nb58sA nb58sG θ' := by
  unfold roundC0
  rw [nb58s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 12) (by norm_num : (1 / 12 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb58s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb58sA nb58sG θ < 1 := by
  unfold roundC0
  rw [nb58s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 12)
    (by norm_num : (1 / 12 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb58s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb58sA nb58sG θ < roundD 3 nb58sA nb58sG θ' := by
  rw [nb58s_roundD_three, nb58s_roundD_three]
  have hc := nb58s_roundC0_strictMono hθ hθθ'
  have hk := nb58s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb58sA nb58sG θ' :=
    roundC0_pos (a := nb58sA) (g := nb58sG) (θ := θ') nb58sA_lt_one nb58sG_pos
  have hkpos : 0 < roundK nb58sG θ := roundK_pos (g := nb58sG) (θ := θ) nb58sG_pos
  have hx : 0 < 1 - nb58sA := by linarith [nb58sA_lt_one]
  have ha : roundC0 nb58sA nb58sG θ * (1 + roundK nb58sG θ) <
      roundC0 nb58sA nb58sG θ' * (1 + roundK nb58sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb58sA nb58sG θ' * (1 + roundK nb58sG θ) <
      roundC0 nb58sA nb58sG θ' * (1 + roundK nb58sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb58sG θ < 1 + roundK nb58sG θ') hc'pos
  have h1 : roundC0 nb58sA nb58sG θ * (1 + roundK nb58sG θ) <
      roundC0 nb58sA nb58sG θ' * (1 + roundK nb58sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb58s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb58sA nb58sG θ * roundK nb58sG θ <
      roundC0 nb58sA nb58sG θ' * roundK nb58sG θ' := by
  have hc := nb58s_roundC0_strictMono hθ hθθ'
  have hk := nb58s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb58sG θ := roundK_pos (g := nb58sG) (θ := θ) nb58sG_pos
  have hc'pos : 0 < roundC0 nb58sA nb58sG θ' :=
    roundC0_pos (a := nb58sA) (g := nb58sG) (θ := θ') nb58sA_lt_one nb58sG_pos
  have h1 : roundC0 nb58sA nb58sG θ * roundK nb58sG θ <
      roundC0 nb58sA nb58sG θ' * roundK nb58sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb58sA nb58sG θ' * roundK nb58sG θ <
      roundC0 nb58sA nb58sG θ' * roundK nb58sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb58s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb58sA nb58sG θ * roundK nb58sG θ / roundD 3 nb58sA nb58sG θ <
      roundC0 nb58sA nb58sG θ' * roundK nb58sG θ' / roundD 3 nb58sA nb58sG θ' := by
  set c0 := roundC0 nb58sA nb58sG θ
  set c0' := roundC0 nb58sA nb58sG θ'
  set k := roundK nb58sG θ
  set k' := roundK nb58sG θ'
  set D := roundD 3 nb58sA nb58sG θ
  set D' := roundD 3 nb58sA nb58sG θ'
  have hDpos : 0 < D := roundD_pos nb58sA_pos nb58sA_lt_one nb58sG_pos
  have hD'pos : 0 < D' := roundD_pos nb58sA_pos nb58sA_lt_one nb58sG_pos
  have hD : D = 1 + (1 - nb58sA) * c0 * (1 + k) := nb58s_roundD_three θ
  have hD' : D' = 1 + (1 - nb58sA) * c0' * (1 + k') := nb58s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb58s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb58sA_lt_one nb58sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb58sA_lt_one nb58sG_pos
  have hk : k < k' := nb58s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb58sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb58sA := by linarith [nb58sA_lt_one]
  have hprodpos : 0 < (1 - nb58sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt


/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb58s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 0 =
      (R / roundD 3 nb58sA nb58sG θ) * (1 - nb58sA * roundC0 nb58sA nb58sG θ) := by
  rw [nb58s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb58sA) (g := nb58sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb58sA) (g := nb58sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb58s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 =
      (R / roundD 3 nb58sA nb58sG θ) * roundC0 nb58sA nb58sG θ *
        (1 - nb58sA * roundK nb58sG θ) := by
  rw [nb58s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb58sA) (g := nb58sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb58sA) (g := nb58sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb58s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 =
      (R / roundD 3 nb58sA nb58sG θ) * roundC0 nb58sA nb58sG θ * roundK nb58sG θ := by
  rw [nb58s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb58sA) (g := nb58sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb58sA nb58sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb58s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 =
      R * ((1 - nb58sA * roundC0 nb58sA nb58sG θ) / roundD 3 nb58sA nb58sG θ) := by
  have h := nb58s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 =
      roundUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb58s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 =
      R * (1 - roundC0 nb58sA nb58sG θ * roundK nb58sG θ / roundD 3 nb58sA nb58sG θ) := by
  have h0 := nb58s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb58s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 =
      roundUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 0 +
        roundUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb58sA nb58sG θ
  set k := roundK nb58sG θ
  set D := roundD 3 nb58sA nb58sG θ
  have hDpos : 0 < D := roundD_pos nb58sA_pos nb58sA_lt_one nb58sG_pos
  have hD : D = 1 + (1 - nb58sA) * c0 * (1 + k) := nb58s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb58sA_lt_one nb58sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb58sG) (θ := θ) nb58sG_pos
  have hden : (8 + 3 * c0 + 3 * c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb58s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ 1) 1 3 =
      roundC0 nb58sA nb58sG θ * (1 + (1 - nb58sA) * roundK nb58sG θ) /
        roundD 3 nb58sA nb58sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb58sA_pos nb58sA_lt_one nb58sG_pos nb58sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb58s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb58sA nb58sG θ
  set k := roundK nb58sG θ
  set D := roundD 3 nb58sA nb58sG θ
  have hDpos : 0 < D := roundD_pos nb58sA_pos nb58sA_lt_one nb58sG_pos
  have hD : D = 1 + (1 - nb58sA) * c0 * (1 + k) := nb58s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb58sA_lt_one nb58sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb58sG) (θ := θ) nb58sG_pos
  have hden : (8 + 3 * c0 + 3 * c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb58s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ 1) 2 3 =
      roundC0 nb58sA nb58sG θ * roundK nb58sG θ / roundD 3 nb58sA nb58sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb58sA_pos nb58sA_lt_one nb58sG_pos nb58sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb58s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb58s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 3 =
      R * (roundC0 nb58sA nb58sG θ * (1 + (1 - nb58sA) * roundK nb58sG θ) /
        roundD 3 nb58sA nb58sG θ) := by
  have hunit := nb58s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb58sA nb58sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb58s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 3 =
      R * (roundC0 nb58sA nb58sG θ * roundK nb58sG θ / roundD 3 nb58sA nb58sG θ) := by
  have hunit := nb58s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb58sA nb58sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb58s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 1 <
      roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb58s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb58s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb58s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb58sA * roundC0 nb58sA nb58sG θ' <
      1 - nb58sA * roundC0 nb58sA nb58sG θ := by
    have hmul : nb58sA * roundC0 nb58sA nb58sG θ < nb58sA * roundC0 nb58sA nb58sG θ' :=
      mul_lt_mul_of_pos_left hc nb58sA_pos
    linarith
  have hApos : 0 < 1 - nb58sA * roundC0 nb58sA nb58sG θ := by
    have hmul : nb58sA * roundC0 nb58sA nb58sG θ < nb58sA := by
      simpa using mul_lt_mul_of_pos_left (nb58s_roundC0_lt_one hθ) nb58sA_pos
    linarith [nb58sA_lt_one]
  have hDpos : 0 < roundD 3 nb58sA nb58sG θ :=
    roundD_pos nb58sA_pos nb58sA_lt_one nb58sG_pos
  have hD'pos : 0 < roundD 3 nb58sA nb58sG θ' :=
    roundD_pos nb58sA_pos nb58sA_lt_one nb58sG_pos
  have hDlt := nb58s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb58sA * roundC0 nb58sA nb58sG θ') / roundD 3 nb58sA nb58sG θ' <
      (1 - nb58sA * roundC0 nb58sA nb58sG θ) / roundD 3 nb58sA nb58sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb58sA * roundC0 nb58sA nb58sG θ') * roundD 3 nb58sA nb58sG θ <
        (1 - nb58sA * roundC0 nb58sA nb58sG θ) * roundD 3 nb58sA nb58sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb58sA * roundC0 nb58sA nb58sG θ) * roundD 3 nb58sA nb58sG θ <
        (1 - nb58sA * roundC0 nb58sA nb58sG θ) * roundD 3 nb58sA nb58sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb58s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 2 <
      roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb58s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb58s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb58s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb58sA nb58sG θ' * roundK nb58sG θ' /
        roundD 3 nb58sA nb58sG θ' <
      1 - roundC0 nb58sA nb58sG θ * roundK nb58sG θ / roundD 3 nb58sA nb58sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb58s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 3 <
      suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb58sA_pos nb58sA_lt_one nb58sG_pos nb58sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb58sA_pos nb58sA_lt_one nb58sG_pos nb58sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb58s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb58s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 3 <
      suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb58s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb58s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb58s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb58s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 1 <
        roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 ∧
      suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 1 3 <
        suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 1 3) ∧
    (roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 2 <
        roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 ∧
      suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 2 3 <
        suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ' R) 2 3) := by
  exact ⟨⟨nb58s_prefix_one_strictAnti hθ hθθ' hR,
      nb58s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb58s_prefix_two_strictAnti hθ hθθ' hR,
      nb58s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb58s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb58sA_pos nb58sA_lt_one nb58sG_pos nb58sG_lt_one
    hθ hR (by norm_num)



/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √2`. -/
noncomputable abbrev nb58sS : ℝ := Real.sqrt 2

/-- The square-root coordinate `r = √3`. -/
noncomputable abbrev nb58sR : ℝ := Real.sqrt 3

/-- The fourth-root coordinate `t = √s`. -/
noncomputable abbrev nb58sT : ℝ := Real.sqrt nb58sS

/-- The fourth-root coordinate `u = √r`. -/
noncomputable abbrev nb58sU : ℝ := Real.sqrt nb58sR

theorem nb58sS_pos : 0 < nb58sS := Real.sqrt_pos.2 (by norm_num)

theorem nb58sR_pos : 0 < nb58sR := Real.sqrt_pos.2 (by norm_num)

theorem nb58sS_sq : nb58sS ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb58sS_cube : nb58sS ^ 3 = 2 * nb58sS := by
  calc
    nb58sS ^ 3 = nb58sS * nb58sS ^ 2 := by ring
    _ = 2 * nb58sS := by rw [nb58sS_sq]; ring

theorem nb58sR_sq : nb58sR ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem nb58sT_pos : 0 < nb58sT := Real.sqrt_pos.2 nb58sS_pos

theorem nb58sT_sq : nb58sT ^ 2 = nb58sS := Real.sq_sqrt nb58sS_pos.le

theorem nb58sU_pos : 0 < nb58sU := Real.sqrt_pos.2 nb58sR_pos

theorem nb58sU_sq : nb58sU ^ 2 = nb58sR := Real.sq_sqrt nb58sR_pos.le

theorem nb58sS_div_eight_sq : (nb58sS / 8) ^ 2 = 1 / 32 := by
  have h := nb58sS_sq
  nlinarith

theorem nb58sR_div_six_sq : (nb58sR / 6) ^ 2 = 1 / 12 := by
  have h := nb58sR_sq
  nlinarith

theorem nb58sST_div_four_pow_four : (nb58sS * nb58sT / 4) ^ 4 = 1 / 32 := by
  have hS := nb58sS_sq
  have hT := nb58sT_sq
  have hS2 : (nb58sS ^ 2) ^ 2 = 4 := by rw [hS]; norm_num
  have hT2 : (nb58sT ^ 2) ^ 2 = 2 := by rw [hT, hS]
  calc
    (nb58sS * nb58sT / 4) ^ 4 =
        (nb58sS ^ 2) ^ 2 * (nb58sT ^ 2) ^ 2 / 256 := by ring
    _ = 4 * 2 / 256 := by rw [hS2, hT2]
    _ = 1 / 32 := by norm_num

theorem nb58sSRU_div_six_pow_four : (nb58sS * nb58sR * nb58sU / 6) ^ 4 = 1 / 12 := by
  have hS := nb58sS_sq
  have hR := nb58sR_sq
  have hU := nb58sU_sq
  have hS2 : (nb58sS ^ 2) ^ 2 = 4 := by rw [hS]; norm_num
  have hR2 : (nb58sR ^ 2) ^ 2 = 9 := by rw [hR]; norm_num
  have hU2 : (nb58sU ^ 2) ^ 2 = 3 := by rw [hU, hR]
  calc
    (nb58sS * nb58sR * nb58sU / 6) ^ 4 =
        (nb58sS ^ 2) ^ 2 * (nb58sR ^ 2) ^ 2 * (nb58sU ^ 2) ^ 2 / 1296 := by ring
    _ = 4 * 9 * 3 / 1296 := by rw [hS2, hR2, hU2]
    _ = 1 / 12 := by norm_num

theorem nb58s_k_one : roundK nb58sG 1 = nb58sS / 8 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (nb58sS / 8 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [show nb58sG = 1 / 32 by norm_num [nb58sG], ← nb58sS_div_eight_sq]
  norm_num

theorem nb58s_c0_one : roundC0 nb58sA nb58sG 1 = nb58sR / 6 := by
  unfold roundC0
  rw [nb58s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb58sR / 6 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [← nb58sR_div_six_sq]
  norm_num

theorem nb58s_k_three : roundK nb58sG 3 = nb58sS * nb58sT / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (nb58sS * nb58sT / 4 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [show nb58sG = 1 / 32 by norm_num [nb58sG], ← nb58sST_div_four_pow_four]
  norm_num

theorem nb58s_c0_three : roundC0 nb58sA nb58sG 3 = nb58sS * nb58sR * nb58sU / 6 := by
  unfold roundC0
  rw [nb58s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb58sS * nb58sR * nb58sU / 6 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [← nb58sSRU_div_six_pow_four]
  norm_num

theorem nb58s_D_one :
    roundD 3 nb58sA nb58sG 1 = (128 + 8 * nb58sR + nb58sR * nb58sS) / 128 := by
  rw [nb58s_roundD_three, nb58s_c0_one, nb58s_k_one]
  norm_num [nb58sA]
  ring

theorem nb58s_D_three :
    roundD 3 nb58sA nb58sG 3 =
      (64 + 4 * nb58sS * nb58sR * nb58sU + 2 * nb58sR * nb58sU * nb58sT) / 64 := by
  rw [nb58s_roundD_three, nb58s_c0_three, nb58s_k_three]
  norm_num [nb58sA]
  ring_nf
  rw [nb58sS_sq]
  ring

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb58sDenOne : ℝ := 384 + 24 * nb58sR + 3 * nb58sR * nb58sS

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb58sDenThree : ℝ :=
  192 + 12 * nb58sS * nb58sR * nb58sU + 6 * nb58sR * nb58sU * nb58sT

theorem nb58sDenOne_pos : 0 < nb58sDenOne := by
  unfold nb58sDenOne
  have hR := nb58sR_pos
  have hS := nb58sS_pos
  positivity

theorem nb58sDenThree_pos : 0 < nb58sDenThree := by
  unfold nb58sDenThree
  have hS := nb58sS_pos
  have hR := nb58sR_pos
  have hU := nb58sU_pos
  have hT := nb58sT_pos
  positivity

theorem nb58sDenOneRaw_pos : 0 < 128 + 8 * nb58sR + nb58sR * nb58sS := by
  have hR := nb58sR_pos
  have hS := nb58sS_pos
  positivity

theorem nb58sDenThreeRaw_pos :
    0 < 64 + 4 * nb58sS * nb58sR * nb58sU + 2 * nb58sR * nb58sU * nb58sT := by
  have hS := nb58sS_pos
  have hR := nb58sR_pos
  have hU := nb58sU_pos
  have hT := nb58sT_pos
  positivity

theorem nb58s_prefix_one_one :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 1) 1 =
      (384 - 40 * nb58sR) / nb58sDenOne := by
  rw [nb58s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb58s_c0_one, nb58s_D_one]
  unfold nb58sDenOne
  field_simp [nb58sA, ne_of_gt nb58sDenOne_pos, ne_of_gt nb58sDenOneRaw_pos]
  ring

theorem nb58s_prefix_one_two :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 1) 2 =
      (384 + 24 * nb58sR - 5 * nb58sR * nb58sS) / nb58sDenOne := by
  rw [nb58s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb58s_c0_one, nb58s_k_one, nb58s_D_one]
  unfold nb58sDenOne
  field_simp [ne_of_gt nb58sDenOne_pos, ne_of_gt nb58sDenOneRaw_pos]
  ring

theorem nb58s_suffix_one_one :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 1) 1 3 =
      (64 * nb58sR + 3 * nb58sR * nb58sS) / nb58sDenOne := by
  rw [nb58s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb58s_c0_one, nb58s_k_one, nb58s_D_one]
  unfold nb58sDenOne
  field_simp [nb58sA, ne_of_gt nb58sDenOne_pos, ne_of_gt nb58sDenOneRaw_pos]
  ring

theorem nb58s_suffix_one_two :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 1) 2 3 =
      8 * nb58sR * nb58sS / nb58sDenOne := by
  rw [nb58s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb58s_c0_one, nb58s_k_one, nb58s_D_one]
  unfold nb58sDenOne
  field_simp [ne_of_gt nb58sDenOne_pos, ne_of_gt nb58sDenOneRaw_pos]
  ring

theorem nb58s_prefix_three_one :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 1) 1 =
      (192 - 20 * nb58sS * nb58sR * nb58sU) / nb58sDenThree := by
  rw [nb58s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb58s_c0_three, nb58s_D_three]
  unfold nb58sDenThree
  field_simp [nb58sA, ne_of_gt nb58sDenThree_pos, ne_of_gt nb58sDenThreeRaw_pos]
  ring

theorem nb58s_prefix_three_two :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 1) 2 =
      (192 + 12 * nb58sS * nb58sR * nb58sU - 10 * nb58sR * nb58sU * nb58sT) /
        nb58sDenThree := by
  rw [nb58s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb58s_c0_three, nb58s_k_three, nb58s_D_three]
  unfold nb58sDenThree
  have hS := nb58sS_sq
  field_simp [ne_of_gt nb58sDenThree_pos, ne_of_gt nb58sDenThreeRaw_pos]
  rw [hS]
  ring

theorem nb58s_suffix_three_one :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 1) 1 3 =
      (32 * nb58sS * nb58sR * nb58sU + 6 * nb58sR * nb58sU * nb58sT) /
        nb58sDenThree := by
  rw [nb58s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb58s_c0_three, nb58s_k_three, nb58s_D_three]
  unfold nb58sDenThree
  field_simp [nb58sA, ne_of_gt nb58sDenThree_pos, ne_of_gt nb58sDenThreeRaw_pos]
  ring_nf
  rw [nb58sS_cube, nb58sS_sq, nb58sT_sq]
  ring

theorem nb58s_suffix_three_two :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 1) 2 3 =
      16 * nb58sR * nb58sU * nb58sT / nb58sDenThree := by
  rw [nb58s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb58s_c0_three, nb58s_k_three, nb58s_D_three]
  unfold nb58sDenThree
  have hS := nb58sS_sq
  field_simp [ne_of_gt nb58sDenThree_pos, ne_of_gt nb58sDenThreeRaw_pos]
  rw [hS]
  ring


/-! ### Stock-scaled exact values -/

theorem nb58s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 1 =
      ((384 - 40 * nb58sR) / nb58sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb58sA nb58sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb58s_prefix_one_one]
  ring

theorem nb58s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 2 =
      ((384 + 24 * nb58sR - 5 * nb58sR * nb58sS) / nb58sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb58sA nb58sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb58s_prefix_one_two]
  ring

theorem nb58s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 R) 1 =
      ((192 - 20 * nb58sS * nb58sR * nb58sU) / nb58sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb58sA nb58sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb58s_prefix_three_one]
  ring

theorem nb58s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 R) 2 =
      ((192 + 12 * nb58sS * nb58sR * nb58sU - 10 * nb58sR * nb58sU * nb58sT) /
        nb58sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb58sA nb58sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb58s_prefix_three_two]
  ring

theorem nb58s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 1 3 =
      ((64 * nb58sR + 3 * nb58sR * nb58sS) / nb58sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb58sA nb58sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb58s_suffix_one_one]
  ring

theorem nb58s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 2 3 =
      (8 * nb58sR * nb58sS / nb58sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb58sA nb58sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb58s_suffix_one_two]
  ring

theorem nb58s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 R) 1 3 =
      ((32 * nb58sS * nb58sR * nb58sU + 6 * nb58sR * nb58sU * nb58sT) /
        nb58sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb58sA nb58sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb58s_suffix_three_one]
  ring

theorem nb58s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 R) 2 3 =
      (16 * nb58sR * nb58sU * nb58sT / nb58sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb58sA nb58sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb58s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb58s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 S) 1 <
      roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 1 ↔
    (192 - 20 * nb58sS * nb58sR * nb58sU) * nb58sDenOne * S <
      (384 - 40 * nb58sR) * nb58sDenThree * R := by
  rw [nb58s_prefix_three_one_mul, nb58s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb58sDenThree_pos nb58sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb58s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 S) 2 <
      roundPrefixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 2 ↔
    (192 + 12 * nb58sS * nb58sR * nb58sU - 10 * nb58sR * nb58sU * nb58sT) *
        nb58sDenOne * S <
      (384 + 24 * nb58sR - 5 * nb58sR * nb58sS) * nb58sDenThree * R := by
  rw [nb58s_prefix_three_two_mul, nb58s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb58sDenThree_pos nb58sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb58s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 1 3 <
      suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 S) 1 3 ↔
    (64 * nb58sR + 3 * nb58sR * nb58sS) * nb58sDenThree * R <
      (32 * nb58sS * nb58sR * nb58sU + 6 * nb58sR * nb58sU * nb58sT) *
        nb58sDenOne * S := by
  rw [nb58s_suffix_one_one_mul, nb58s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb58sDenOne_pos nb58sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb58s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 1 R) 2 3 <
      suffixUse nb58sA (roundOptimalPlan 3 nb58sA nb58sG 3 S) 2 3 ↔
    (8 * nb58sR * nb58sS) * nb58sDenThree * R <
      (16 * nb58sR * nb58sU * nb58sT) * nb58sDenOne * S := by
  rw [nb58s_suffix_one_two_mul, nb58s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb58sDenOne_pos nb58sDenThree_pos]
  constructor <;> intro h <;> nlinarith

end SafeAgents.TwoRates.CrossThetaFiveEighthsThirtySecondGeneral
