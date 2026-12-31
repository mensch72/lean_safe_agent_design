import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 9/10`, `g = 1/20`

On the non-balanced three-round slice `a = 9/10`, `g = 1/20`, the
first-interior base is `1/2` and the geometric base is `1/20`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` the values involve `s = √2` and `t = √5`, while at
`θ = 3` they involve the fourth root `q = 2^(1/4)` and `u = (1/20)^(1/4)`.
The resulting exact cross-theta-stock thresholds are proved as if-and-only-if
inequalities, with boundary and reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaNineTenthsTwentiethGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb910sA : ℝ := 9 / 10

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb910sG : ℝ := 1 / 20

theorem nb910sA_pos : 0 < nb910sA := by norm_num [nb910sA]

theorem nb910sA_lt_one : nb910sA < 1 := by norm_num [nb910sA]

theorem nb910sG_pos : 0 < nb910sG := by norm_num [nb910sG]

theorem nb910sG_lt_one : nb910sG < 1 := by norm_num [nb910sG]

theorem nb910sA_add_nb910sG_lt_one : nb910sA + nb910sG < 1 := by
  norm_num [nb910sA, nb910sG]

/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb910s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb910sA + nb910sG * nb910sA ^ (θ + 1) < 1 := by
  have hpow : nb910sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb910sA_pos.le nb910sA_lt_one (by linarith)
  have hmul : nb910sG * nb910sA ^ (θ + 1) < nb910sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb910sG_pos
  linarith [nb910sA_add_nb910sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb910s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb910sA nb910sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb910s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb910s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb910sA nb910sG θ R = roundCandV 3 nb910sA nb910sG θ R := by
  unfold roundOptimalPlan
  rw [nb910s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb910sA nb910sG θ R nb910sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb910s_roundD_three (θ : ℝ) :
    roundD 3 nb910sA nb910sG θ =
      1 + (1 - nb910sA) * roundC0 nb910sA nb910sG θ * (1 + roundK nb910sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb910sA]

/-- The base of the first-interior ratio is `1/2`. -/
theorem nb910s_roundC0_base : nb910sG / (1 - nb910sA) = 1 / 2 := by
  norm_num [nb910sA, nb910sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb910s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb910sG θ < roundK nb910sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb910sG_pos nb910sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb910s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb910sA nb910sG θ < roundC0 nb910sA nb910sG θ' := by
  unfold roundC0
  rw [nb910s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb910s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb910sA nb910sG θ < 1 := by
  unfold roundC0
  rw [nb910s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb910s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb910sA nb910sG θ < roundD 3 nb910sA nb910sG θ' := by
  rw [nb910s_roundD_three, nb910s_roundD_three]
  have hc := nb910s_roundC0_strictMono hθ hθθ'
  have hk := nb910s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb910sA nb910sG θ' :=
    roundC0_pos (a := nb910sA) (g := nb910sG) (θ := θ') nb910sA_lt_one nb910sG_pos
  have hkpos : 0 < roundK nb910sG θ := roundK_pos (g := nb910sG) (θ := θ) nb910sG_pos
  have hx : 0 < 1 - nb910sA := by linarith [nb910sA_lt_one]
  have ha : roundC0 nb910sA nb910sG θ * (1 + roundK nb910sG θ) <
      roundC0 nb910sA nb910sG θ' * (1 + roundK nb910sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb910sA nb910sG θ' * (1 + roundK nb910sG θ) <
      roundC0 nb910sA nb910sG θ' * (1 + roundK nb910sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb910sG θ < 1 + roundK nb910sG θ') hc'pos
  have h1 : roundC0 nb910sA nb910sG θ * (1 + roundK nb910sG θ) <
      roundC0 nb910sA nb910sG θ' * (1 + roundK nb910sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb910s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb910sA nb910sG θ * roundK nb910sG θ <
      roundC0 nb910sA nb910sG θ' * roundK nb910sG θ' := by
  have hc := nb910s_roundC0_strictMono hθ hθθ'
  have hk := nb910s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb910sG θ := roundK_pos (g := nb910sG) (θ := θ) nb910sG_pos
  have hc'pos : 0 < roundC0 nb910sA nb910sG θ' :=
    roundC0_pos (a := nb910sA) (g := nb910sG) (θ := θ') nb910sA_lt_one nb910sG_pos
  have h1 : roundC0 nb910sA nb910sG θ * roundK nb910sG θ <
      roundC0 nb910sA nb910sG θ' * roundK nb910sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb910sA nb910sG θ' * roundK nb910sG θ <
      roundC0 nb910sA nb910sG θ' * roundK nb910sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb910s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb910sA nb910sG θ * roundK nb910sG θ / roundD 3 nb910sA nb910sG θ <
      roundC0 nb910sA nb910sG θ' * roundK nb910sG θ' / roundD 3 nb910sA nb910sG θ' := by
  set c0 := roundC0 nb910sA nb910sG θ
  set c0' := roundC0 nb910sA nb910sG θ'
  set k := roundK nb910sG θ
  set k' := roundK nb910sG θ'
  set D := roundD 3 nb910sA nb910sG θ
  set D' := roundD 3 nb910sA nb910sG θ'
  have hDpos : 0 < D := roundD_pos nb910sA_pos nb910sA_lt_one nb910sG_pos
  have hD'pos : 0 < D' := roundD_pos nb910sA_pos nb910sA_lt_one nb910sG_pos
  have hD : D = 1 + (1 - nb910sA) * c0 * (1 + k) := nb910s_roundD_three θ
  have hD' : D' = 1 + (1 - nb910sA) * c0' * (1 + k') := nb910s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb910s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb910sA_lt_one nb910sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb910sA_lt_one nb910sG_pos
  have hk : k < k' := nb910s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb910sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb910sA := by linarith [nb910sA_lt_one]
  have hprodpos : 0 < (1 - nb910sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt

/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb910s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 0 =
      (R / roundD 3 nb910sA nb910sG θ) * (1 - nb910sA * roundC0 nb910sA nb910sG θ) := by
  rw [nb910s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb910sA) (g := nb910sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb910sA) (g := nb910sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb910s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 =
      (R / roundD 3 nb910sA nb910sG θ) * roundC0 nb910sA nb910sG θ *
        (1 - nb910sA * roundK nb910sG θ) := by
  rw [nb910s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb910sA) (g := nb910sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb910sA) (g := nb910sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb910s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 =
      (R / roundD 3 nb910sA nb910sG θ) * roundC0 nb910sA nb910sG θ * roundK nb910sG θ := by
  rw [nb910s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb910sA) (g := nb910sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb910sA nb910sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb910s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 =
      R * ((1 - nb910sA * roundC0 nb910sA nb910sG θ) / roundD 3 nb910sA nb910sG θ) := by
  have h := nb910s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 =
      roundUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb910s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 =
      R * (1 - roundC0 nb910sA nb910sG θ * roundK nb910sG θ / roundD 3 nb910sA nb910sG θ) := by
  have h0 := nb910s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb910s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 =
      roundUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 0 +
        roundUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb910sA nb910sG θ
  set k := roundK nb910sG θ
  set D := roundD 3 nb910sA nb910sG θ
  have hDpos : 0 < D := roundD_pos nb910sA_pos nb910sA_lt_one nb910sG_pos
  have hD : D = 1 + (1 - nb910sA) * c0 * (1 + k) := nb910s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb910sA_lt_one nb910sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb910sG) (θ := θ) nb910sG_pos
  have hden : (10 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb910s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ 1) 1 3 =
      roundC0 nb910sA nb910sG θ * (1 + (1 - nb910sA) * roundK nb910sG θ) /
        roundD 3 nb910sA nb910sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb910sA_pos nb910sA_lt_one nb910sG_pos nb910sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb910s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb910sA nb910sG θ
  set k := roundK nb910sG θ
  set D := roundD 3 nb910sA nb910sG θ
  have hDpos : 0 < D := roundD_pos nb910sA_pos nb910sA_lt_one nb910sG_pos
  have hD : D = 1 + (1 - nb910sA) * c0 * (1 + k) := nb910s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb910sA_lt_one nb910sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb910sG) (θ := θ) nb910sG_pos
  have hden : (10 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb910s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ 1) 2 3 =
      roundC0 nb910sA nb910sG θ * roundK nb910sG θ / roundD 3 nb910sA nb910sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb910sA_pos nb910sA_lt_one nb910sG_pos nb910sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb910s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb910s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 3 =
      R * (roundC0 nb910sA nb910sG θ * (1 + (1 - nb910sA) * roundK nb910sG θ) /
        roundD 3 nb910sA nb910sG θ) := by
  have hunit := nb910s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb910sA nb910sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb910s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 3 =
      R * (roundC0 nb910sA nb910sG θ * roundK nb910sG θ / roundD 3 nb910sA nb910sG θ) := by
  have hunit := nb910s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb910sA nb910sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb910s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 1 <
      roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb910s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb910s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb910s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb910sA * roundC0 nb910sA nb910sG θ' <
      1 - nb910sA * roundC0 nb910sA nb910sG θ := by
    have hmul : nb910sA * roundC0 nb910sA nb910sG θ < nb910sA * roundC0 nb910sA nb910sG θ' :=
      mul_lt_mul_of_pos_left hc nb910sA_pos
    linarith
  have hApos : 0 < 1 - nb910sA * roundC0 nb910sA nb910sG θ := by
    have hmul : nb910sA * roundC0 nb910sA nb910sG θ < nb910sA := by
      simpa using mul_lt_mul_of_pos_left (nb910s_roundC0_lt_one hθ) nb910sA_pos
    linarith [nb910sA_lt_one]
  have hDpos : 0 < roundD 3 nb910sA nb910sG θ :=
    roundD_pos nb910sA_pos nb910sA_lt_one nb910sG_pos
  have hD'pos : 0 < roundD 3 nb910sA nb910sG θ' :=
    roundD_pos nb910sA_pos nb910sA_lt_one nb910sG_pos
  have hDlt := nb910s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb910sA * roundC0 nb910sA nb910sG θ') / roundD 3 nb910sA nb910sG θ' <
      (1 - nb910sA * roundC0 nb910sA nb910sG θ) / roundD 3 nb910sA nb910sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb910sA * roundC0 nb910sA nb910sG θ') * roundD 3 nb910sA nb910sG θ <
        (1 - nb910sA * roundC0 nb910sA nb910sG θ) * roundD 3 nb910sA nb910sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb910sA * roundC0 nb910sA nb910sG θ) * roundD 3 nb910sA nb910sG θ <
        (1 - nb910sA * roundC0 nb910sA nb910sG θ) * roundD 3 nb910sA nb910sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb910s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 2 <
      roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb910s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb910s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb910s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb910sA nb910sG θ' * roundK nb910sG θ' /
        roundD 3 nb910sA nb910sG θ' <
      1 - roundC0 nb910sA nb910sG θ * roundK nb910sG θ / roundD 3 nb910sA nb910sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb910s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 3 <
      suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb910sA_pos nb910sA_lt_one nb910sG_pos nb910sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb910sA_pos nb910sA_lt_one nb910sG_pos nb910sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb910s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb910s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 3 <
      suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb910s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb910s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb910s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb910s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 1 <
        roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 ∧
      suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 1 3 <
        suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 1 3) ∧
    (roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 2 <
        roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 ∧
      suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 2 3 <
        suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ' R) 2 3) := by
  exact ⟨⟨nb910s_prefix_one_strictAnti hθ hθθ' hR,
      nb910s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb910s_prefix_two_strictAnti hθ hθθ' hR,
      nb910s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb910s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb910sA_pos nb910sA_lt_one nb910sG_pos nb910sG_lt_one
    hθ hR (by norm_num)

/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √2`. -/
noncomputable abbrev nb910sS : ℝ := Real.sqrt 2

/-- The fourth-root coordinate `q = √s = 2^(1/4)`. -/
noncomputable abbrev nb910sQ : ℝ := Real.sqrt nb910sS

/-- The square-root coordinate `t = √5`. -/
noncomputable abbrev nb910sT : ℝ := Real.sqrt 5

/-- The fourth-root coordinate `u = (1/20)^(1/4)`. -/
noncomputable abbrev nb910sU : ℝ := Real.sqrt (Real.sqrt (1 / 20))

theorem nb910sS_pos : 0 < nb910sS := Real.sqrt_pos.2 (by norm_num)

theorem nb910sS_sq : nb910sS ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb910sQ_pos : 0 < nb910sQ := Real.sqrt_pos.2 nb910sS_pos

theorem nb910sQ_sq : nb910sQ ^ 2 = nb910sS := Real.sq_sqrt nb910sS_pos.le

theorem nb910sT_pos : 0 < nb910sT := Real.sqrt_pos.2 (by norm_num)

theorem nb910sT_sq : nb910sT ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem nb910sQ_pow_four : nb910sQ ^ 4 = 2 := by
  calc
    nb910sQ ^ 4 = (nb910sQ ^ 2) ^ 2 := by ring
    _ = nb910sS ^ 2 := by rw [nb910sQ_sq]
    _ = 2 := nb910sS_sq

theorem nb910sU_pos : 0 < nb910sU :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))

theorem nb910sU_sq : nb910sU ^ 2 = Real.sqrt (1 / 20) :=
  Real.sq_sqrt (Real.sqrt_pos.2 (by norm_num)).le

theorem nb910sU_pow_four : nb910sU ^ 4 = 1 / 20 := by
  calc
    nb910sU ^ 4 = (nb910sU ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (1 / 20)) ^ 2 := by rw [nb910sU_sq]
    _ = 1 / 20 := Real.sq_sqrt (by norm_num)

theorem nb910sS_div_two_sq : (nb910sS / 2) ^ 2 = 1 / 2 := by
  calc
    (nb910sS / 2) ^ 2 = nb910sS ^ 2 / 4 := by ring
    _ = 2 / 4 := by rw [nb910sS_sq]
    _ = 1 / 2 := by norm_num

theorem nb910sT_div_ten_sq : (nb910sT / 10) ^ 2 = 1 / 20 := by
  calc
    (nb910sT / 10) ^ 2 = nb910sT ^ 2 / 100 := by ring
    _ = 5 / 100 := by rw [nb910sT_sq]
    _ = 1 / 20 := by norm_num

theorem nb910sQ_cube_div_two_pow_four : (nb910sQ ^ 3 / 2) ^ 4 = 1 / 2 := by
  calc
    (nb910sQ ^ 3 / 2) ^ 4 = (nb910sQ ^ 4) ^ 3 / 16 := by ring
    _ = 2 ^ 3 / 16 := by rw [nb910sQ_pow_four]
    _ = 1 / 2 := by norm_num

theorem nb910s_k_one : roundK nb910sG 1 = nb910sT / 10 := by
  unfold roundK
  rw [show nb910sG = 1 / 20 by norm_num [nb910sG]]
  convert (Real.pow_rpow_inv_natCast (x := (nb910sT / 10 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb910sT_div_ten_sq]

theorem nb910s_c0_one : roundC0 nb910sA nb910sG 1 = nb910sS / 2 := by
  unfold roundC0
  rw [nb910s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb910sS / 2 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb910sS_div_two_sq]

theorem nb910s_k_three : roundK nb910sG 3 = nb910sU := by
  unfold roundK
  rw [show nb910sG = 1 / 20 by norm_num [nb910sG]]
  convert (Real.pow_rpow_inv_natCast (x := nb910sU) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb910sU_pow_four]

theorem nb910s_c0_three : roundC0 nb910sA nb910sG 3 = nb910sQ ^ 3 / 2 := by
  unfold roundC0
  rw [nb910s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb910sQ ^ 3 / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb910sQ_cube_div_two_pow_four]

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb910sDenOne : ℝ := 200 + 10 * nb910sS + nb910sS * nb910sT

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb910sDenThree : ℝ := 20 + nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU

theorem nb910sDenOne_pos : 0 < nb910sDenOne := by
  unfold nb910sDenOne
  have hS := nb910sS_pos
  have hT := nb910sT_pos
  positivity

theorem nb910sDenThree_pos : 0 < nb910sDenThree := by
  unfold nb910sDenThree
  have hQ := nb910sQ_pos
  have hQ3 : 0 < nb910sQ ^ 3 := by positivity
  have hU := nb910sU_pos
  positivity

theorem nb910s_D_one : roundD 3 nb910sA nb910sG 1 = nb910sDenOne / 200 := by
  rw [nb910s_roundD_three, nb910s_c0_one, nb910s_k_one]
  unfold nb910sDenOne
  norm_num [nb910sA]
  ring

theorem nb910s_D_three : roundD 3 nb910sA nb910sG 3 = nb910sDenThree / 20 := by
  rw [nb910s_roundD_three, nb910s_c0_three, nb910s_k_three]
  unfold nb910sDenThree
  norm_num [nb910sA]
  ring

theorem nb910s_prefix_one_one :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 1 =
      (200 - 90 * nb910sS) / nb910sDenOne := by
  rw [nb910s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb910s_c0_one, nb910s_D_one]
  unfold nb910sDenOne
  field_simp [nb910sA, ne_of_gt nb910sDenOne_pos]
  ring

theorem nb910s_prefix_one_two :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 2 =
      (200 + 10 * nb910sS - 9 * nb910sS * nb910sT) / nb910sDenOne := by
  rw [nb910s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb910s_c0_one, nb910s_k_one, nb910s_D_one]
  unfold nb910sDenOne
  field_simp [nb910sA, ne_of_gt nb910sDenOne_pos]
  ring

theorem nb910s_suffix_one_one :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 1 3 =
      (100 * nb910sS + nb910sS * nb910sT) / nb910sDenOne := by
  rw [nb910s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb910s_c0_one, nb910s_k_one, nb910s_D_one]
  unfold nb910sDenOne
  field_simp [nb910sA, ne_of_gt nb910sDenOne_pos]
  ring

theorem nb910s_suffix_one_two :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 2 3 =
      (10 * nb910sS * nb910sT) / nb910sDenOne := by
  rw [nb910s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb910s_c0_one, nb910s_k_one, nb910s_D_one]
  unfold nb910sDenOne
  field_simp [nb910sA, ne_of_gt nb910sDenOne_pos]
  ring

theorem nb910s_prefix_three_one :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 1 =
      (20 - 9 * nb910sQ ^ 3) / nb910sDenThree := by
  rw [nb910s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb910s_c0_three, nb910s_D_three]
  unfold nb910sDenThree
  field_simp [nb910sA, ne_of_gt nb910sDenThree_pos]
  ring

theorem nb910s_prefix_three_two :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 2 =
      (20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU) / nb910sDenThree := by
  rw [nb910s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb910s_c0_three, nb910s_k_three, nb910s_D_three]
  unfold nb910sDenThree
  field_simp [nb910sA, ne_of_gt nb910sDenThree_pos]
  ring

theorem nb910s_suffix_three_one :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 1 3 =
      (10 * nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU) / nb910sDenThree := by
  rw [nb910s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb910s_c0_three, nb910s_k_three, nb910s_D_three]
  unfold nb910sDenThree
  field_simp [nb910sA, ne_of_gt nb910sDenThree_pos]
  ring

theorem nb910s_suffix_three_two :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 2 3 =
      (10 * nb910sQ ^ 3 * nb910sU) / nb910sDenThree := by
  rw [nb910s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb910s_c0_three, nb910s_k_three, nb910s_D_three]
  unfold nb910sDenThree
  field_simp [nb910sA, ne_of_gt nb910sDenThree_pos]
  ring

/-! ### Stock-scaled exact values -/

theorem nb910s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 1 =
      ((200 - 90 * nb910sS) / nb910sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb910sA nb910sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb910s_prefix_one_one]
  ring

theorem nb910s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 2 =
      ((200 + 10 * nb910sS - 9 * nb910sS * nb910sT) / nb910sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb910sA nb910sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb910s_prefix_one_two]
  ring

theorem nb910s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 R) 1 =
      ((20 - 9 * nb910sQ ^ 3) / nb910sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb910sA nb910sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb910s_prefix_three_one]
  ring

theorem nb910s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 R) 2 =
      ((20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU) / nb910sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb910sA nb910sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb910s_prefix_three_two]
  ring

theorem nb910s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 1 3 =
      ((100 * nb910sS + nb910sS * nb910sT) / nb910sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb910sA nb910sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb910s_suffix_one_one]
  ring

theorem nb910s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 2 3 =
      ((10 * nb910sS * nb910sT) / nb910sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb910sA nb910sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb910s_suffix_one_two]
  ring

theorem nb910s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 R) 1 3 =
      ((10 * nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU) / nb910sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb910sA nb910sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb910s_suffix_three_one]
  ring

theorem nb910s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 R) 2 3 =
      ((10 * nb910sQ ^ 3 * nb910sU) / nb910sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb910sA nb910sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb910s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb910s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 S) 1 <
      roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 1 ↔
    (20 - 9 * nb910sQ ^ 3) * nb910sDenOne * S <
      (200 - 90 * nb910sS) * nb910sDenThree * R := by
  rw [nb910s_prefix_three_one_mul, nb910s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb910sDenThree_pos nb910sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb910s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 S) 2 <
      roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 2 ↔
    (20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU) * nb910sDenOne * S <
      (200 + 10 * nb910sS - 9 * nb910sS * nb910sT) * nb910sDenThree * R := by
  rw [nb910s_prefix_three_two_mul, nb910s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb910sDenThree_pos nb910sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb910s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 1 3 <
      suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 S) 1 3 ↔
    (100 * nb910sS + nb910sS * nb910sT) * nb910sDenThree * R <
      (10 * nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU) * nb910sDenOne * S := by
  rw [nb910s_suffix_one_one_mul, nb910s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb910sDenOne_pos nb910sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb910s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 R) 2 3 <
      suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 S) 2 3 ↔
    10 * nb910sS * nb910sT * nb910sDenThree * R <
      (10 * nb910sQ ^ 3 * nb910sU) * nb910sDenOne * S := by
  rw [nb910s_suffix_one_two_mul, nb910s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb910sDenOne_pos nb910sDenThree_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Sharp algebraic boundaries -/

theorem nb910sS_lt_two : nb910sS < 2 := by
  nlinarith [nb910sS_pos, nb910sS_sq]

theorem nb910sT_lt_three : nb910sT < 3 := by
  nlinarith [nb910sT_pos, nb910sT_sq]

theorem nb910sQ_gt_one : 1 < nb910sQ := by
  have hs : 1 < nb910sS := by nlinarith [nb910sS_pos, nb910sS_sq]
  nlinarith [nb910sQ_pos, nb910sQ_sq]

theorem nb910sQ_cube_lt_two : nb910sQ ^ 3 < 2 := by
  have hprod : 0 < nb910sQ ^ 3 * (nb910sQ - 1) :=
    mul_pos (pow_pos nb910sQ_pos 3) (by linarith [nb910sQ_gt_one])
  nlinarith [nb910sQ_pow_four]

theorem nb910sS_mul_T_lt_six : nb910sS * nb910sT < 6 := by
  calc
    nb910sS * nb910sT < 2 * nb910sT :=
      mul_lt_mul_of_pos_right nb910sS_lt_two nb910sT_pos
    _ < 2 * 3 := mul_lt_mul_of_pos_left nb910sT_lt_three (by norm_num)
    _ = 6 := by norm_num

theorem nb910sU_lt_one : nb910sU < 1 := by
  have hV_sq : (Real.sqrt (1 / 20)) ^ 2 = 1 / 20 := Real.sq_sqrt (by norm_num)
  have hV : Real.sqrt (1 / 20) < 1 := by
    nlinarith [Real.sqrt_nonneg (1 / 20), hV_sq]
  have hUsq : nb910sU ^ 2 < 1 := by
    rw [nb910sU_sq]
    exact hV
  nlinarith [nb910sU_pos, hUsq, sq_nonneg (nb910sU - 1)]

theorem nb910s_prefix_three_one_numerator_pos :
    0 < 20 - 9 * nb910sQ ^ 3 := by
  linarith [nb910sQ_cube_lt_two]

theorem nb910s_prefix_one_one_numerator_pos :
    0 < 200 - 90 * nb910sS := by
  linarith [nb910sS_lt_two]

theorem nb910s_prefix_three_two_numerator_pos :
    0 < 20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU := by
  have hQ3pos : 0 < nb910sQ ^ 3 := pow_pos nb910sQ_pos 3
  have hQU : nb910sQ ^ 3 * nb910sU < nb910sQ ^ 3 := by
    simpa using mul_lt_mul_of_pos_left nb910sU_lt_one hQ3pos
  linarith [nb910sQ_cube_lt_two, hQU]

theorem nb910s_prefix_one_two_numerator_pos :
    0 < 200 + 10 * nb910sS - 9 * nb910sS * nb910sT := by
  linarith [nb910sS_pos, nb910sS_mul_T_lt_six]

theorem nb910s_suffix_one_one_numerator_pos :
    0 < 100 * nb910sS + nb910sS * nb910sT := by
  have hS := nb910sS_pos
  have hT := nb910sT_pos
  positivity

theorem nb910s_suffix_three_one_numerator_pos :
    0 < 10 * nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU := by
  have hQ := nb910sQ_pos
  have hU := nb910sU_pos
  positivity

theorem nb910s_suffix_one_two_numerator_pos : (0 : ℝ) < 10 * nb910sS * nb910sT := by
  have hS := nb910sS_pos
  have hT := nb910sT_pos
  positivity

theorem nb910s_suffix_three_two_numerator_pos :
    0 < 10 * nb910sQ ^ 3 * nb910sU := by
  have hQ := nb910sQ_pos
  have hU := nb910sU_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb910sPrefixOneBoundary : ℝ :=
  (20 - 9 * nb910sQ ^ 3) * nb910sDenOne /
    ((200 - 90 * nb910sS) * nb910sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb910sPrefixTwoBoundary : ℝ :=
  (20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU) * nb910sDenOne /
    ((200 + 10 * nb910sS - 9 * nb910sS * nb910sT) * nb910sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb910sSuffixOneBoundary : ℝ :=
  (100 * nb910sS + nb910sS * nb910sT) * nb910sDenThree /
    ((10 * nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU) * nb910sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb910sSuffixTwoBoundary : ℝ :=
  10 * nb910sS * nb910sT * nb910sDenThree /
    ((10 * nb910sQ ^ 3 * nb910sU) * nb910sDenOne)

theorem nb910sPrefixOneBoundary_pos : 0 < nb910sPrefixOneBoundary := by
  unfold nb910sPrefixOneBoundary
  exact div_pos
    (mul_pos nb910s_prefix_three_one_numerator_pos nb910sDenOne_pos)
    (mul_pos nb910s_prefix_one_one_numerator_pos nb910sDenThree_pos)

theorem nb910sPrefixTwoBoundary_pos : 0 < nb910sPrefixTwoBoundary := by
  unfold nb910sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb910s_prefix_three_two_numerator_pos nb910sDenOne_pos)
    (mul_pos nb910s_prefix_one_two_numerator_pos nb910sDenThree_pos)

theorem nb910sSuffixOneBoundary_pos : 0 < nb910sSuffixOneBoundary := by
  unfold nb910sSuffixOneBoundary
  exact div_pos
    (mul_pos nb910s_suffix_one_one_numerator_pos nb910sDenThree_pos)
    (mul_pos nb910s_suffix_three_one_numerator_pos nb910sDenOne_pos)

theorem nb910sSuffixTwoBoundary_pos : 0 < nb910sSuffixTwoBoundary := by
  unfold nb910sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb910s_suffix_one_two_numerator_pos nb910sDenThree_pos)
    (mul_pos nb910s_suffix_three_two_numerator_pos nb910sDenOne_pos)


theorem nb910s_prefix_one_boundary :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 1 =
      roundPrefixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 1 nb910sPrefixOneBoundary) 1 := by
  rw [nb910s_prefix_three_one_mul, nb910s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb910sPrefixOneBoundary
  let A3 : ℝ := 20 - 9 * nb910sQ ^ 3
  let A1 : ℝ := 200 - 90 * nb910sS
  let D1 : ℝ := nb910sDenOne
  let D3 : ℝ := nb910sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb910s_prefix_one_one_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb910sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb910sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb910s_prefix_two_boundary :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 2 =
      roundPrefixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 1 nb910sPrefixTwoBoundary) 2 := by
  rw [nb910s_prefix_three_two_mul, nb910s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb910sPrefixTwoBoundary
  let A3 : ℝ := 20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU
  let A1 : ℝ := 200 + 10 * nb910sS - 9 * nb910sS * nb910sT
  let D1 : ℝ := nb910sDenOne
  let D3 : ℝ := nb910sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb910s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb910sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb910sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb910s_suffix_one_boundary :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 1 3 =
      suffixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 3 nb910sSuffixOneBoundary) 1 3 := by
  rw [nb910s_suffix_one_one_mul, nb910s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb910sSuffixOneBoundary
  field_simp [ne_of_gt nb910sDenOne_pos, ne_of_gt nb910sDenThree_pos,
    ne_of_gt nb910s_suffix_three_one_numerator_pos]

theorem nb910s_suffix_two_boundary :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 2 3 =
      suffixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 3 nb910sSuffixTwoBoundary) 2 3 := by
  rw [nb910s_suffix_one_two_mul, nb910s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb910sSuffixTwoBoundary
  field_simp [ne_of_gt nb910sDenOne_pos, ne_of_gt nb910sDenThree_pos,
    ne_of_gt nb910s_suffix_three_two_numerator_pos]

/-! ### Boundary and reversal witnesses -/

theorem nb910s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 1 =
      roundPrefixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 1 nb910sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 1 <
        roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 1 ∧
      roundPrefixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 1 (nb910sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 1) := by
  refine ⟨nb910s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb910s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb910s_prefix_one_boundary
    rw [nb910s_prefix_three_one_mul, nb910s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb910s_prefix_one_one_mul, nb910s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (20 - 9 * nb910sQ ^ 3) / nb910sDenThree :=
      div_pos nb910s_prefix_three_one_numerator_pos nb910sDenThree_pos
    calc
      ((200 - 90 * nb910sS) / nb910sDenOne) * (nb910sPrefixOneBoundary / 2) =
          (((200 - 90 * nb910sS) / nb910sDenOne) * nb910sPrefixOneBoundary) / 2 := by ring
      _ = ((20 - 9 * nb910sQ ^ 3) / nb910sDenThree) / 2 := by rw [← hb]
      _ < (20 - 9 * nb910sQ ^ 3) / nb910sDenThree := by linarith

theorem nb910s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 2 =
      roundPrefixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 1 nb910sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 2 <
        roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 2 ∧
      roundPrefixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 1 (nb910sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 2) := by
  refine ⟨nb910s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb910s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb910s_prefix_two_boundary
    rw [nb910s_prefix_three_two_mul, nb910s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb910s_prefix_one_two_mul, nb910s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU) /
        nb910sDenThree :=
      div_pos nb910s_prefix_three_two_numerator_pos nb910sDenThree_pos
    calc
      ((200 + 10 * nb910sS - 9 * nb910sS * nb910sT) / nb910sDenOne) *
          (nb910sPrefixTwoBoundary / 2) =
          (((200 + 10 * nb910sS - 9 * nb910sS * nb910sT) / nb910sDenOne) *
            nb910sPrefixTwoBoundary) / 2 := by ring
      _ = ((20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU) /
          nb910sDenThree) / 2 := by rw [← hb]
      _ < (20 + nb910sQ ^ 3 - 9 * nb910sQ ^ 3 * nb910sU) /
          nb910sDenThree := by linarith

theorem nb910s_suffix_one_boundary_and_reversal :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 1 3 =
      suffixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 3 nb910sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 1 3 <
        suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 1 3 ∧
      suffixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 3 (nb910sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 1 3) := by
  refine ⟨nb910s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb910s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb910s_suffix_one_boundary
    rw [nb910s_suffix_one_one_mul, nb910s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb910s_suffix_three_one_mul, nb910s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (100 * nb910sS + nb910sS * nb910sT) / nb910sDenOne :=
      div_pos nb910s_suffix_one_one_numerator_pos nb910sDenOne_pos
    calc
      ((10 * nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU) / nb910sDenThree) *
          (nb910sSuffixOneBoundary / 2) =
        (((10 * nb910sQ ^ 3 + nb910sQ ^ 3 * nb910sU) / nb910sDenThree) *
          nb910sSuffixOneBoundary) / 2 := by ring
      _ = ((100 * nb910sS + nb910sS * nb910sT) / nb910sDenOne) / 2 := by rw [← hb]
      _ < (100 * nb910sS + nb910sS * nb910sT) / nb910sDenOne := by linarith

theorem nb910s_suffix_two_boundary_and_reversal :
    suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 2 3 =
      suffixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 3 nb910sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 2 3 <
        suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 3 1) 2 3 ∧
      suffixUse nb910sA
        (roundOptimalPlan 3 nb910sA nb910sG 3 (nb910sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb910sA (roundOptimalPlan 3 nb910sA nb910sG 1 1) 2 3) := by
  refine ⟨nb910s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb910s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb910s_suffix_two_boundary
    rw [nb910s_suffix_one_two_mul, nb910s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb910s_suffix_three_two_mul, nb910s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (10 * nb910sS * nb910sT) / nb910sDenOne :=
      div_pos nb910s_suffix_one_two_numerator_pos nb910sDenOne_pos
    calc
      ((10 * nb910sQ ^ 3 * nb910sU) / nb910sDenThree) *
          (nb910sSuffixTwoBoundary / 2) =
        (((10 * nb910sQ ^ 3 * nb910sU) / nb910sDenThree) *
          nb910sSuffixTwoBoundary) / 2 := by ring
      _ = ((10 * nb910sS * nb910sT) / nb910sDenOne) / 2 := by rw [← hb]
      _ < (10 * nb910sS * nb910sT) / nb910sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaNineTenthsTwentiethGeneral
