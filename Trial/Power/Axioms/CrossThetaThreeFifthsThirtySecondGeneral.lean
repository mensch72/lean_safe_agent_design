import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 3/5`, `g = 1/32`

On the non-balanced three-round slice `a = 3/5`, `g = 1/32`, the
first-interior base is `5/64` and the geometric base is `1/32`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` and `θ = 3` the exact values use `s = √5`, `r = √2`,
`q = √s` and `u = √r`.  The resulting exact cross-theta-stock thresholds are
proved as if-and-only-if inequalities.
-/

namespace SafeAgents.TwoRates.CrossThetaThreeFifthsThirtySecondGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb35sA : ℝ := 3 / 5

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb35sG : ℝ := 1 / 32

theorem nb35sA_pos : 0 < nb35sA := by norm_num [nb35sA]

theorem nb35sA_lt_one : nb35sA < 1 := by norm_num [nb35sA]

theorem nb35sG_pos : 0 < nb35sG := by norm_num [nb35sG]

theorem nb35sG_lt_one : nb35sG < 1 := by norm_num [nb35sG]

theorem nb35sA_add_nb35sG_lt_one : nb35sA + nb35sG < 1 := by norm_num [nb35sA, nb35sG]


/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb35s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb35sA + nb35sG * nb35sA ^ (θ + 1) < 1 := by
  have hpow : nb35sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb35sA_pos.le nb35sA_lt_one (by linarith)
  have hmul : nb35sG * nb35sA ^ (θ + 1) < nb35sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb35sG_pos
  linarith [nb35sA_add_nb35sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb35s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb35sA nb35sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb35s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb35s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb35sA nb35sG θ R = roundCandV 3 nb35sA nb35sG θ R := by
  unfold roundOptimalPlan
  rw [nb35s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb35sA nb35sG θ R nb35sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb35s_roundD_three (θ : ℝ) :
    roundD 3 nb35sA nb35sG θ =
      1 + (1 - nb35sA) * roundC0 nb35sA nb35sG θ * (1 + roundK nb35sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb35sA]

/-- The base of the first-interior ratio is `5/64`. -/
theorem nb35s_roundC0_base : nb35sG / (1 - nb35sA) = 5 / 64 := by
  norm_num [nb35sA, nb35sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb35s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb35sG θ < roundK nb35sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb35sG_pos nb35sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb35s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb35sA nb35sG θ < roundC0 nb35sA nb35sG θ' := by
  unfold roundC0
  rw [nb35s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 5 / 64) (by norm_num : (5 / 64 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb35s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb35sA nb35sG θ < 1 := by
  unfold roundC0
  rw [nb35s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 64)
    (by norm_num : (5 / 64 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb35s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb35sA nb35sG θ < roundD 3 nb35sA nb35sG θ' := by
  rw [nb35s_roundD_three, nb35s_roundD_three]
  have hc := nb35s_roundC0_strictMono hθ hθθ'
  have hk := nb35s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb35sA nb35sG θ' :=
    roundC0_pos (a := nb35sA) (g := nb35sG) (θ := θ') nb35sA_lt_one nb35sG_pos
  have hkpos : 0 < roundK nb35sG θ := roundK_pos (g := nb35sG) (θ := θ) nb35sG_pos
  have hx : 0 < 1 - nb35sA := by linarith [nb35sA_lt_one]
  have ha : roundC0 nb35sA nb35sG θ * (1 + roundK nb35sG θ) <
      roundC0 nb35sA nb35sG θ' * (1 + roundK nb35sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb35sA nb35sG θ' * (1 + roundK nb35sG θ) <
      roundC0 nb35sA nb35sG θ' * (1 + roundK nb35sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb35sG θ < 1 + roundK nb35sG θ') hc'pos
  have h1 : roundC0 nb35sA nb35sG θ * (1 + roundK nb35sG θ) <
      roundC0 nb35sA nb35sG θ' * (1 + roundK nb35sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb35s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb35sA nb35sG θ * roundK nb35sG θ <
      roundC0 nb35sA nb35sG θ' * roundK nb35sG θ' := by
  have hc := nb35s_roundC0_strictMono hθ hθθ'
  have hk := nb35s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb35sG θ := roundK_pos (g := nb35sG) (θ := θ) nb35sG_pos
  have hc'pos : 0 < roundC0 nb35sA nb35sG θ' :=
    roundC0_pos (a := nb35sA) (g := nb35sG) (θ := θ') nb35sA_lt_one nb35sG_pos
  have h1 : roundC0 nb35sA nb35sG θ * roundK nb35sG θ <
      roundC0 nb35sA nb35sG θ' * roundK nb35sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb35sA nb35sG θ' * roundK nb35sG θ <
      roundC0 nb35sA nb35sG θ' * roundK nb35sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb35s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb35sA nb35sG θ * roundK nb35sG θ / roundD 3 nb35sA nb35sG θ <
      roundC0 nb35sA nb35sG θ' * roundK nb35sG θ' / roundD 3 nb35sA nb35sG θ' := by
  set c0 := roundC0 nb35sA nb35sG θ
  set c0' := roundC0 nb35sA nb35sG θ'
  set k := roundK nb35sG θ
  set k' := roundK nb35sG θ'
  set D := roundD 3 nb35sA nb35sG θ
  set D' := roundD 3 nb35sA nb35sG θ'
  have hDpos : 0 < D := roundD_pos nb35sA_pos nb35sA_lt_one nb35sG_pos
  have hD'pos : 0 < D' := roundD_pos nb35sA_pos nb35sA_lt_one nb35sG_pos
  have hD : D = 1 + (1 - nb35sA) * c0 * (1 + k) := nb35s_roundD_three θ
  have hD' : D' = 1 + (1 - nb35sA) * c0' * (1 + k') := nb35s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb35s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb35sA_lt_one nb35sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb35sA_lt_one nb35sG_pos
  have hk : k < k' := nb35s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb35sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb35sA := by linarith [nb35sA_lt_one]
  have hprodpos : 0 < (1 - nb35sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt


/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb35s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 0 =
      (R / roundD 3 nb35sA nb35sG θ) * (1 - nb35sA * roundC0 nb35sA nb35sG θ) := by
  rw [nb35s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb35sA) (g := nb35sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb35sA) (g := nb35sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb35s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 =
      (R / roundD 3 nb35sA nb35sG θ) * roundC0 nb35sA nb35sG θ *
        (1 - nb35sA * roundK nb35sG θ) := by
  rw [nb35s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb35sA) (g := nb35sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb35sA) (g := nb35sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb35s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 =
      (R / roundD 3 nb35sA nb35sG θ) * roundC0 nb35sA nb35sG θ * roundK nb35sG θ := by
  rw [nb35s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb35sA) (g := nb35sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb35sA nb35sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb35s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 =
      R * ((1 - nb35sA * roundC0 nb35sA nb35sG θ) / roundD 3 nb35sA nb35sG θ) := by
  have h := nb35s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 =
      roundUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb35s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 =
      R * (1 - roundC0 nb35sA nb35sG θ * roundK nb35sG θ / roundD 3 nb35sA nb35sG θ) := by
  have h0 := nb35s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb35s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 =
      roundUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 0 +
        roundUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb35sA nb35sG θ
  set k := roundK nb35sG θ
  set D := roundD 3 nb35sA nb35sG θ
  have hDpos : 0 < D := roundD_pos nb35sA_pos nb35sA_lt_one nb35sG_pos
  have hD : D = 1 + (1 - nb35sA) * c0 * (1 + k) := nb35s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb35sA_lt_one nb35sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb35sG) (θ := θ) nb35sG_pos
  have hden : (5 + 2 * c0 + 2 * c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb35s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ 1) 1 3 =
      roundC0 nb35sA nb35sG θ * (1 + (1 - nb35sA) * roundK nb35sG θ) /
        roundD 3 nb35sA nb35sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb35sA_pos nb35sA_lt_one nb35sG_pos nb35sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb35s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb35sA nb35sG θ
  set k := roundK nb35sG θ
  set D := roundD 3 nb35sA nb35sG θ
  have hDpos : 0 < D := roundD_pos nb35sA_pos nb35sA_lt_one nb35sG_pos
  have hD : D = 1 + (1 - nb35sA) * c0 * (1 + k) := nb35s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb35sA_lt_one nb35sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb35sG) (θ := θ) nb35sG_pos
  have hden : (5 + 2 * c0 + 2 * c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb35s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ 1) 2 3 =
      roundC0 nb35sA nb35sG θ * roundK nb35sG θ / roundD 3 nb35sA nb35sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb35sA_pos nb35sA_lt_one nb35sG_pos nb35sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb35s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb35s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 3 =
      R * (roundC0 nb35sA nb35sG θ * (1 + (1 - nb35sA) * roundK nb35sG θ) /
        roundD 3 nb35sA nb35sG θ) := by
  have hunit := nb35s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb35sA nb35sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb35s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 3 =
      R * (roundC0 nb35sA nb35sG θ * roundK nb35sG θ / roundD 3 nb35sA nb35sG θ) := by
  have hunit := nb35s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb35sA nb35sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb35s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 1 <
      roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb35s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb35s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb35s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb35sA * roundC0 nb35sA nb35sG θ' <
      1 - nb35sA * roundC0 nb35sA nb35sG θ := by
    have hmul : nb35sA * roundC0 nb35sA nb35sG θ < nb35sA * roundC0 nb35sA nb35sG θ' :=
      mul_lt_mul_of_pos_left hc nb35sA_pos
    linarith
  have hApos : 0 < 1 - nb35sA * roundC0 nb35sA nb35sG θ := by
    have hmul : nb35sA * roundC0 nb35sA nb35sG θ < nb35sA := by
      simpa using mul_lt_mul_of_pos_left (nb35s_roundC0_lt_one hθ) nb35sA_pos
    linarith [nb35sA_lt_one]
  have hDpos : 0 < roundD 3 nb35sA nb35sG θ :=
    roundD_pos nb35sA_pos nb35sA_lt_one nb35sG_pos
  have hD'pos : 0 < roundD 3 nb35sA nb35sG θ' :=
    roundD_pos nb35sA_pos nb35sA_lt_one nb35sG_pos
  have hDlt := nb35s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb35sA * roundC0 nb35sA nb35sG θ') / roundD 3 nb35sA nb35sG θ' <
      (1 - nb35sA * roundC0 nb35sA nb35sG θ) / roundD 3 nb35sA nb35sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb35sA * roundC0 nb35sA nb35sG θ') * roundD 3 nb35sA nb35sG θ <
        (1 - nb35sA * roundC0 nb35sA nb35sG θ) * roundD 3 nb35sA nb35sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb35sA * roundC0 nb35sA nb35sG θ) * roundD 3 nb35sA nb35sG θ <
        (1 - nb35sA * roundC0 nb35sA nb35sG θ) * roundD 3 nb35sA nb35sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb35s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 2 <
      roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb35s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb35s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb35s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb35sA nb35sG θ' * roundK nb35sG θ' /
        roundD 3 nb35sA nb35sG θ' <
      1 - roundC0 nb35sA nb35sG θ * roundK nb35sG θ / roundD 3 nb35sA nb35sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb35s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 3 <
      suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb35sA_pos nb35sA_lt_one nb35sG_pos nb35sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb35sA_pos nb35sA_lt_one nb35sG_pos nb35sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb35s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb35s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 3 <
      suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb35s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb35s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb35s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb35s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 1 <
        roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 ∧
      suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 1 3 <
        suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 1 3) ∧
    (roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 2 <
        roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 ∧
      suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 2 3 <
        suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ' R) 2 3) := by
  exact ⟨⟨nb35s_prefix_one_strictAnti hθ hθθ' hR,
      nb35s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb35s_prefix_two_strictAnti hθ hθθ' hR,
      nb35s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb35s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb35sA_pos nb35sA_lt_one nb35sG_pos nb35sG_lt_one
    hθ hR (by norm_num)



/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √5`. -/
noncomputable abbrev nb35sS : ℝ := Real.sqrt 5

/-- The square-root coordinate `r = √2`. -/
noncomputable abbrev nb35sR : ℝ := Real.sqrt 2

/-- The fourth-root coordinate `q = √s`. -/
noncomputable abbrev nb35sQ : ℝ := Real.sqrt nb35sS

/-- The fourth-root coordinate `u = √r`. -/
noncomputable abbrev nb35sU : ℝ := Real.sqrt nb35sR

theorem nb35sS_pos : 0 < nb35sS := Real.sqrt_pos.2 (by norm_num)

theorem nb35sR_pos : 0 < nb35sR := Real.sqrt_pos.2 (by norm_num)

theorem nb35sS_sq : nb35sS ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem nb35sR_sq : nb35sR ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb35sQ_pos : 0 < nb35sQ := Real.sqrt_pos.2 nb35sS_pos

theorem nb35sQ_sq : nb35sQ ^ 2 = nb35sS := Real.sq_sqrt nb35sS_pos.le

theorem nb35sU_pos : 0 < nb35sU := Real.sqrt_pos.2 nb35sR_pos

theorem nb35sU_sq : nb35sU ^ 2 = nb35sR := Real.sq_sqrt nb35sR_pos.le

theorem nb35sR_div_eight_sq : (nb35sR / 8) ^ 2 = 1 / 32 := by
  have h := nb35sR_sq
  nlinarith

theorem nb35sS_div_eight_sq : (nb35sS / 8) ^ 2 = 5 / 64 := by
  have h := nb35sS_sq
  nlinarith

theorem nb35sRU_div_four_pow_four : (nb35sR * nb35sU / 4) ^ 4 = 1 / 32 := by
  have hR := nb35sR_sq
  have hU := nb35sU_sq
  have hR2 : (nb35sR ^ 2) ^ 2 = 4 := by rw [hR]; norm_num
  have hU2 : (nb35sU ^ 2) ^ 2 = 2 := by rw [hU, hR]
  calc
    (nb35sR * nb35sU / 4) ^ 4 =
        (nb35sR ^ 2) ^ 2 * (nb35sU ^ 2) ^ 2 / 256 := by ring
    _ = 4 * 2 / 256 := by rw [hR2, hU2]
    _ = 1 / 32 := by norm_num

theorem nb35sQR_div_four_pow_four : (nb35sQ * nb35sR / 4) ^ 4 = 5 / 64 := by
  have hQ := nb35sQ_sq
  have hR := nb35sR_sq
  have hS := nb35sS_sq
  have hQ2 : (nb35sQ ^ 2) ^ 2 = 5 := by rw [hQ, hS]
  have hR2 : (nb35sR ^ 2) ^ 2 = 4 := by rw [hR]; norm_num
  calc
    (nb35sQ * nb35sR / 4) ^ 4 =
        (nb35sQ ^ 2) ^ 2 * (nb35sR ^ 2) ^ 2 / 256 := by ring
    _ = 5 * 4 / 256 := by rw [hQ2, hR2]
    _ = 5 / 64 := by norm_num

theorem nb35s_k_one : roundK nb35sG 1 = nb35sR / 8 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (nb35sR / 8 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [show nb35sG = 1 / 32 by norm_num [nb35sG], ← nb35sR_div_eight_sq]
  norm_num

theorem nb35s_c0_one : roundC0 nb35sA nb35sG 1 = nb35sS / 8 := by
  unfold roundC0
  rw [nb35s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb35sS / 8 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [← nb35sS_div_eight_sq]
  norm_num

theorem nb35s_k_three : roundK nb35sG 3 = nb35sR * nb35sU / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (nb35sR * nb35sU / 4 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [show nb35sG = 1 / 32 by norm_num [nb35sG], ← nb35sRU_div_four_pow_four]
  norm_num

theorem nb35s_c0_three : roundC0 nb35sA nb35sG 3 = nb35sQ * nb35sR / 4 := by
  unfold roundC0
  rw [nb35s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb35sQ * nb35sR / 4 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [← nb35sQR_div_four_pow_four]
  norm_num

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb35sDenOne : ℝ := 320 + 16 * nb35sS + 2 * nb35sS * nb35sR

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb35sDenThree : ℝ := 40 + 4 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU

theorem nb35sDenOne_pos : 0 < nb35sDenOne := by
  unfold nb35sDenOne
  have hS := nb35sS_pos
  have hR := nb35sR_pos
  positivity

theorem nb35sDenThree_pos : 0 < nb35sDenThree := by
  unfold nb35sDenThree
  have hQ := nb35sQ_pos
  have hR := nb35sR_pos
  have hU := nb35sU_pos
  positivity

theorem nb35s_D_one : roundD 3 nb35sA nb35sG 1 = nb35sDenOne / 320 := by
  rw [nb35s_roundD_three, nb35s_c0_one, nb35s_k_one]
  unfold nb35sDenOne
  norm_num [nb35sA]
  ring

theorem nb35s_D_three : roundD 3 nb35sA nb35sG 3 = nb35sDenThree / 40 := by
  rw [nb35s_roundD_three, nb35s_c0_three, nb35s_k_three]
  unfold nb35sDenThree
  have hR := nb35sR_sq
  norm_num [nb35sA]
  ring_nf
  rw [hR]
  ring

theorem nb35s_prefix_one_one :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 1 =
      (320 - 24 * nb35sS) / nb35sDenOne := by
  rw [nb35s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb35s_c0_one, nb35s_D_one]
  unfold nb35sDenOne
  field_simp [nb35sA, ne_of_gt nb35sDenOne_pos]
  ring

theorem nb35s_prefix_one_two :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 2 =
      (320 + 16 * nb35sS - 3 * nb35sS * nb35sR) / nb35sDenOne := by
  rw [nb35s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb35s_c0_one, nb35s_k_one, nb35s_D_one]
  unfold nb35sDenOne
  field_simp [ne_of_gt nb35sDenOne_pos]
  ring

theorem nb35s_suffix_one_one :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 1 3 =
      (40 * nb35sS + 2 * nb35sS * nb35sR) / nb35sDenOne := by
  rw [nb35s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb35s_c0_one, nb35s_k_one, nb35s_D_one]
  unfold nb35sDenOne
  field_simp [nb35sA, ne_of_gt nb35sDenOne_pos]
  ring

theorem nb35s_suffix_one_two :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 2 3 =
      5 * nb35sS * nb35sR / nb35sDenOne := by
  rw [nb35s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb35s_c0_one, nb35s_k_one, nb35s_D_one]
  unfold nb35sDenOne
  field_simp [ne_of_gt nb35sDenOne_pos]
  ring

theorem nb35s_prefix_three_one :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 1 =
      (40 - 6 * nb35sQ * nb35sR) / nb35sDenThree := by
  rw [nb35s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb35s_c0_three, nb35s_D_three]
  unfold nb35sDenThree
  field_simp [nb35sA, ne_of_gt nb35sDenThree_pos]
  ring

theorem nb35s_prefix_three_two :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 2 =
      (40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU) / nb35sDenThree := by
  rw [nb35s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb35s_c0_three, nb35s_k_three, nb35s_D_three]
  unfold nb35sDenThree
  have hR := nb35sR_sq
  field_simp [ne_of_gt nb35sDenThree_pos]
  rw [hR]
  ring

theorem nb35s_suffix_three_one :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 1 3 =
      (10 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU) / nb35sDenThree := by
  rw [nb35s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb35s_c0_three, nb35s_k_three, nb35s_D_three]
  unfold nb35sDenThree
  have hR := nb35sR_sq
  field_simp [nb35sA, ne_of_gt nb35sDenThree_pos]
  ring_nf
  rw [hR]
  ring

theorem nb35s_suffix_three_two :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 2 3 =
      5 * nb35sQ * nb35sU / nb35sDenThree := by
  rw [nb35s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb35s_c0_three, nb35s_k_three, nb35s_D_three]
  unfold nb35sDenThree
  have hR := nb35sR_sq
  field_simp [ne_of_gt nb35sDenThree_pos]
  rw [hR]
  ring

/-! ### Stock-scaled exact values -/

theorem nb35s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 1 =
      ((320 - 24 * nb35sS) / nb35sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb35sA nb35sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb35s_prefix_one_one]
  ring

theorem nb35s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 2 =
      ((320 + 16 * nb35sS - 3 * nb35sS * nb35sR) / nb35sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb35sA nb35sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb35s_prefix_one_two]
  ring

theorem nb35s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 R) 1 =
      ((40 - 6 * nb35sQ * nb35sR) / nb35sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb35sA nb35sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb35s_prefix_three_one]
  ring

theorem nb35s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 R) 2 =
      ((40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU) / nb35sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb35sA nb35sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb35s_prefix_three_two]
  ring

theorem nb35s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 1 3 =
      ((40 * nb35sS + 2 * nb35sS * nb35sR) / nb35sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb35sA nb35sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb35s_suffix_one_one]
  ring

theorem nb35s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 2 3 =
      (5 * nb35sS * nb35sR / nb35sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb35sA nb35sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb35s_suffix_one_two]
  ring

theorem nb35s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 R) 1 3 =
      ((10 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU) / nb35sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb35sA nb35sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb35s_suffix_three_one]
  ring

theorem nb35s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 R) 2 3 =
      (5 * nb35sQ * nb35sU / nb35sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb35sA nb35sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb35s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb35s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 S) 1 <
      roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 1 ↔
    (40 - 6 * nb35sQ * nb35sR) * nb35sDenOne * S <
      (320 - 24 * nb35sS) * nb35sDenThree * R := by
  rw [nb35s_prefix_three_one_mul, nb35s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb35sDenThree_pos nb35sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb35s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 S) 2 <
      roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 2 ↔
    (40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU) *
        nb35sDenOne * S <
      (320 + 16 * nb35sS - 3 * nb35sS * nb35sR) * nb35sDenThree * R := by
  rw [nb35s_prefix_three_two_mul, nb35s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb35sDenThree_pos nb35sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb35s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 1 3 <
      suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 S) 1 3 ↔
    (40 * nb35sS + 2 * nb35sS * nb35sR) * nb35sDenThree * R <
      (10 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU) *
        nb35sDenOne * S := by
  rw [nb35s_suffix_one_one_mul, nb35s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb35sDenOne_pos nb35sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb35s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 R) 2 3 <
      suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 S) 2 3 ↔
    (5 * nb35sS * nb35sR) * nb35sDenThree * R <
      (5 * nb35sQ * nb35sU) * nb35sDenOne * S := by
  rw [nb35s_suffix_one_two_mul, nb35s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb35sDenOne_pos nb35sDenThree_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Sharp algebraic boundaries -/

theorem nb35sS_lt_three : nb35sS < 3 := by
  have h := nb35sS_sq
  have hp := nb35sS_pos
  nlinarith

theorem nb35sR_lt_two : nb35sR < 2 := by
  have h := nb35sR_sq
  have hp := nb35sR_pos
  nlinarith

theorem nb35sQ_lt_two : nb35sQ < 2 := by
  have h := nb35sQ_sq
  have hp := nb35sQ_pos
  have hs := nb35sS_lt_three
  nlinarith

theorem nb35sU_lt_two : nb35sU < 2 := by
  have h := nb35sU_sq
  have hp := nb35sU_pos
  have hr := nb35sR_lt_two
  nlinarith

theorem nb35sQR_lt_four : nb35sQ * nb35sR < 4 := by
  calc
    nb35sQ * nb35sR < 2 * nb35sR :=
      mul_lt_mul_of_pos_right nb35sQ_lt_two nb35sR_pos
    _ < 4 := by linarith [nb35sR_lt_two]

theorem nb35sQU_lt_four : nb35sQ * nb35sU < 4 := by
  calc
    nb35sQ * nb35sU < 2 * nb35sU :=
      mul_lt_mul_of_pos_right nb35sQ_lt_two nb35sU_pos
    _ < 4 := by linarith [nb35sU_lt_two]

theorem nb35sSR_lt_six : nb35sS * nb35sR < 6 := by
  calc
    nb35sS * nb35sR < 3 * nb35sR :=
      mul_lt_mul_of_pos_right nb35sS_lt_three nb35sR_pos
    _ < 6 := by linarith [nb35sR_lt_two]

theorem nb35s_prefix_three_one_numerator_pos :
    0 < 40 - 6 * nb35sQ * nb35sR := by
  linarith [nb35sQR_lt_four]

theorem nb35s_prefix_one_one_numerator_pos :
    0 < 320 - 24 * nb35sS := by
  linarith [nb35sS_lt_three]

theorem nb35s_prefix_three_two_numerator_pos :
    0 < 40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU := by
  have h := nb35sQU_lt_four
  have hp : 0 < nb35sQ * nb35sR := mul_pos nb35sQ_pos nb35sR_pos
  linarith

theorem nb35s_prefix_one_two_numerator_pos :
    0 < 320 + 16 * nb35sS - 3 * nb35sS * nb35sR := by
  have h := nb35sSR_lt_six
  have hp := nb35sS_pos
  linarith

theorem nb35s_suffix_one_one_numerator_pos :
    0 < 40 * nb35sS + 2 * nb35sS * nb35sR := by
  have hS := nb35sS_pos
  have hR := nb35sR_pos
  positivity

theorem nb35s_suffix_three_one_numerator_pos :
    0 < 10 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU := by
  have hQ := nb35sQ_pos
  have hR := nb35sR_pos
  have hU := nb35sU_pos
  positivity

theorem nb35s_suffix_one_two_numerator_pos :
    0 < 5 * nb35sS * nb35sR := by
  have hS := nb35sS_pos
  have hR := nb35sR_pos
  positivity

theorem nb35s_suffix_three_two_numerator_pos :
    0 < 5 * nb35sQ * nb35sU := by
  have hQ := nb35sQ_pos
  have hU := nb35sU_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb35sPrefixOneBoundary : ℝ :=
  (40 - 6 * nb35sQ * nb35sR) * nb35sDenOne /
    ((320 - 24 * nb35sS) * nb35sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb35sPrefixTwoBoundary : ℝ :=
  (40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU) * nb35sDenOne /
    ((320 + 16 * nb35sS - 3 * nb35sS * nb35sR) * nb35sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb35sSuffixOneBoundary : ℝ :=
  (40 * nb35sS + 2 * nb35sS * nb35sR) * nb35sDenThree /
    ((10 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU) * nb35sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb35sSuffixTwoBoundary : ℝ :=
  (5 * nb35sS * nb35sR) * nb35sDenThree /
    ((5 * nb35sQ * nb35sU) * nb35sDenOne)

theorem nb35sPrefixOneBoundary_pos : 0 < nb35sPrefixOneBoundary := by
  unfold nb35sPrefixOneBoundary
  exact div_pos
    (mul_pos nb35s_prefix_three_one_numerator_pos nb35sDenOne_pos)
    (mul_pos nb35s_prefix_one_one_numerator_pos nb35sDenThree_pos)

theorem nb35sPrefixTwoBoundary_pos : 0 < nb35sPrefixTwoBoundary := by
  unfold nb35sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb35s_prefix_three_two_numerator_pos nb35sDenOne_pos)
    (mul_pos nb35s_prefix_one_two_numerator_pos nb35sDenThree_pos)

theorem nb35sSuffixOneBoundary_pos : 0 < nb35sSuffixOneBoundary := by
  unfold nb35sSuffixOneBoundary
  exact div_pos
    (mul_pos nb35s_suffix_one_one_numerator_pos nb35sDenThree_pos)
    (mul_pos nb35s_suffix_three_one_numerator_pos nb35sDenOne_pos)

theorem nb35sSuffixTwoBoundary_pos : 0 < nb35sSuffixTwoBoundary := by
  unfold nb35sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb35s_suffix_one_two_numerator_pos nb35sDenThree_pos)
    (mul_pos nb35s_suffix_three_two_numerator_pos nb35sDenOne_pos)

theorem nb35s_prefix_one_boundary :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 1 =
      roundPrefixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 1 nb35sPrefixOneBoundary) 1 := by
  rw [nb35s_prefix_three_one_mul, nb35s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb35sPrefixOneBoundary
  field_simp [ne_of_gt nb35sDenOne_pos, ne_of_gt nb35sDenThree_pos,
    ne_of_gt nb35s_prefix_one_one_numerator_pos]

theorem nb35s_prefix_two_boundary :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 2 =
      roundPrefixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 1 nb35sPrefixTwoBoundary) 2 := by
  rw [nb35s_prefix_three_two_mul, nb35s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb35sPrefixTwoBoundary
  let A3 : ℝ := 40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU
  let A1 : ℝ := 320 + 16 * nb35sS - 3 * nb35sS * nb35sR
  let D1 : ℝ := nb35sDenOne
  let D3 : ℝ := nb35sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb35s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb35sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb35sDenThree_pos
  field_simp [hA, hDOne, hDThree] <;> ring

theorem nb35s_suffix_one_boundary :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 1 3 =
      suffixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 3 nb35sSuffixOneBoundary) 1 3 := by
  rw [nb35s_suffix_one_one_mul, nb35s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb35sSuffixOneBoundary
  field_simp [ne_of_gt nb35sDenOne_pos, ne_of_gt nb35sDenThree_pos,
    ne_of_gt nb35s_suffix_three_one_numerator_pos] <;> ring

theorem nb35s_suffix_two_boundary :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 2 3 =
      suffixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 3 nb35sSuffixTwoBoundary) 2 3 := by
  rw [nb35s_suffix_one_two_mul, nb35s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb35sSuffixTwoBoundary
  field_simp [ne_of_gt nb35sDenOne_pos, ne_of_gt nb35sDenThree_pos,
    ne_of_gt nb35s_suffix_three_two_numerator_pos] <;> ring

/-! ### Boundary and reversal witnesses -/

theorem nb35s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 1 =
      roundPrefixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 1 nb35sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 1 <
        roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 1 ∧
      roundPrefixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 1 (nb35sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 1) := by
  refine ⟨nb35s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb35s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb35s_prefix_one_boundary
    rw [nb35s_prefix_three_one_mul, nb35s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb35s_prefix_one_one_mul, nb35s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (40 - 6 * nb35sQ * nb35sR) / nb35sDenThree :=
      div_pos nb35s_prefix_three_one_numerator_pos nb35sDenThree_pos
    calc
      ((320 - 24 * nb35sS) / nb35sDenOne) * (nb35sPrefixOneBoundary / 2) =
          (((320 - 24 * nb35sS) / nb35sDenOne) * nb35sPrefixOneBoundary) / 2 := by ring
      _ = ((40 - 6 * nb35sQ * nb35sR) / nb35sDenThree) / 2 := by rw [← hb]
      _ < (40 - 6 * nb35sQ * nb35sR) / nb35sDenThree := by linarith

theorem nb35s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 2 =
      roundPrefixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 1 nb35sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 2 <
        roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 2 ∧
      roundPrefixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 1 (nb35sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 2) := by
  refine ⟨nb35s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb35s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb35s_prefix_two_boundary
    rw [nb35s_prefix_three_two_mul, nb35s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb35s_prefix_one_two_mul, nb35s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU) /
        nb35sDenThree :=
      div_pos nb35s_prefix_three_two_numerator_pos nb35sDenThree_pos
    calc
      ((320 + 16 * nb35sS - 3 * nb35sS * nb35sR) / nb35sDenOne) *
          (nb35sPrefixTwoBoundary / 2) =
        (((320 + 16 * nb35sS - 3 * nb35sS * nb35sR) / nb35sDenOne) *
          nb35sPrefixTwoBoundary) / 2 := by ring
      _ = ((40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU) /
          nb35sDenThree) / 2 := by rw [← hb]
      _ < (40 + 4 * nb35sQ * nb35sR - 3 * nb35sQ * nb35sU) /
          nb35sDenThree := by linarith

theorem nb35s_suffix_one_boundary_and_reversal :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 1 3 =
      suffixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 3 nb35sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 1 3 <
        suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 1 3 ∧
      suffixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 3 (nb35sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 1 3) := by
  refine ⟨nb35s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb35s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb35s_suffix_one_boundary
    rw [nb35s_suffix_one_one_mul, nb35s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb35s_suffix_three_one_mul, nb35s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (40 * nb35sS + 2 * nb35sS * nb35sR) / nb35sDenOne :=
      div_pos nb35s_suffix_one_one_numerator_pos nb35sDenOne_pos
    calc
      ((10 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU) / nb35sDenThree) *
          (nb35sSuffixOneBoundary / 2) =
        (((10 * nb35sQ * nb35sR + 2 * nb35sQ * nb35sU) / nb35sDenThree) *
          nb35sSuffixOneBoundary) / 2 := by ring
      _ = ((40 * nb35sS + 2 * nb35sS * nb35sR) / nb35sDenOne) / 2 := by rw [← hb]
      _ < (40 * nb35sS + 2 * nb35sS * nb35sR) / nb35sDenOne := by linarith

theorem nb35s_suffix_two_boundary_and_reversal :
    suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 2 3 =
      suffixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 3 nb35sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 2 3 <
        suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 3 1) 2 3 ∧
      suffixUse nb35sA
        (roundOptimalPlan 3 nb35sA nb35sG 3 (nb35sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb35sA (roundOptimalPlan 3 nb35sA nb35sG 1 1) 2 3) := by
  refine ⟨nb35s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb35s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb35s_suffix_two_boundary
    rw [nb35s_suffix_one_two_mul, nb35s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb35s_suffix_three_two_mul, nb35s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (5 * nb35sS * nb35sR) / nb35sDenOne :=
      div_pos nb35s_suffix_one_two_numerator_pos nb35sDenOne_pos
    calc
      (5 * nb35sQ * nb35sU / nb35sDenThree) * (nb35sSuffixTwoBoundary / 2) =
          ((5 * nb35sQ * nb35sU / nb35sDenThree) * nb35sSuffixTwoBoundary) / 2 := by ring
      _ = ((5 * nb35sS * nb35sR) / nb35sDenOne) / 2 := by rw [← hb]
      _ < (5 * nb35sS * nb35sR) / nb35sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaThreeFifthsThirtySecondGeneral
