import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 2/3`, `g = 1/16`

On the fresh non-balanced three-round slice `a = 2/3`, `g = 1/16`, the
first-interior base is `3/16` and the geometric base is `1/16`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1`, with `s = √3`, we have `k = 1/4` and `c0 = s/4`; at
`θ = 3`, with `t = √s`, we have `k = 1/2` and `c0 = t/2`.  The resulting
exact cross-theta-stock thresholds have positive boundary stocks and explicit
reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaTwoThirdsSixteenthGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb23sA : ℝ := 2 / 3

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb23sG : ℝ := 1 / 16

theorem nb23sA_pos : 0 < nb23sA := by norm_num [nb23sA]

theorem nb23sA_lt_one : nb23sA < 1 := by norm_num [nb23sA]

theorem nb23sG_pos : 0 < nb23sG := by norm_num [nb23sG]

theorem nb23sG_lt_one : nb23sG < 1 := by norm_num [nb23sG]

theorem nb23sA_add_nb23sG_lt_one : nb23sA + nb23sG < 1 := by norm_num [nb23sA, nb23sG]


/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb23s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb23sA + nb23sG * nb23sA ^ (θ + 1) < 1 := by
  have hpow : nb23sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb23sA_pos.le nb23sA_lt_one (by linarith)
  have hmul : nb23sG * nb23sA ^ (θ + 1) < nb23sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb23sG_pos
  linarith [nb23sA_add_nb23sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb23s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb23sA nb23sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb23s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb23s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb23sA nb23sG θ R = roundCandV 3 nb23sA nb23sG θ R := by
  unfold roundOptimalPlan
  rw [nb23s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb23sA nb23sG θ R nb23sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb23s_roundD_three (θ : ℝ) :
    roundD 3 nb23sA nb23sG θ =
      1 + (1 - nb23sA) * roundC0 nb23sA nb23sG θ * (1 + roundK nb23sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb23sA]

/-- The base of the first-interior ratio is `3/16`. -/
theorem nb23s_roundC0_base : nb23sG / (1 - nb23sA) = 3 / 16 := by
  norm_num [nb23sA, nb23sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb23s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb23sG θ < roundK nb23sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb23sG_pos nb23sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb23s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb23sA nb23sG θ < roundC0 nb23sA nb23sG θ' := by
  unfold roundC0
  rw [nb23s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 3 / 16) (by norm_num : (3 / 16 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb23s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb23sA nb23sG θ < 1 := by
  unfold roundC0
  rw [nb23s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 16)
    (by norm_num : (3 / 16 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb23s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb23sA nb23sG θ < roundD 3 nb23sA nb23sG θ' := by
  rw [nb23s_roundD_three, nb23s_roundD_three]
  have hc := nb23s_roundC0_strictMono hθ hθθ'
  have hk := nb23s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb23sA nb23sG θ' :=
    roundC0_pos (a := nb23sA) (g := nb23sG) (θ := θ') nb23sA_lt_one nb23sG_pos
  have hkpos : 0 < roundK nb23sG θ := roundK_pos (g := nb23sG) (θ := θ) nb23sG_pos
  have hx : 0 < 1 - nb23sA := by linarith [nb23sA_lt_one]
  have ha : roundC0 nb23sA nb23sG θ * (1 + roundK nb23sG θ) <
      roundC0 nb23sA nb23sG θ' * (1 + roundK nb23sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb23sA nb23sG θ' * (1 + roundK nb23sG θ) <
      roundC0 nb23sA nb23sG θ' * (1 + roundK nb23sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb23sG θ < 1 + roundK nb23sG θ') hc'pos
  have h1 : roundC0 nb23sA nb23sG θ * (1 + roundK nb23sG θ) <
      roundC0 nb23sA nb23sG θ' * (1 + roundK nb23sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb23s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb23sA nb23sG θ * roundK nb23sG θ <
      roundC0 nb23sA nb23sG θ' * roundK nb23sG θ' := by
  have hc := nb23s_roundC0_strictMono hθ hθθ'
  have hk := nb23s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb23sG θ := roundK_pos (g := nb23sG) (θ := θ) nb23sG_pos
  have hc'pos : 0 < roundC0 nb23sA nb23sG θ' :=
    roundC0_pos (a := nb23sA) (g := nb23sG) (θ := θ') nb23sA_lt_one nb23sG_pos
  have h1 : roundC0 nb23sA nb23sG θ * roundK nb23sG θ <
      roundC0 nb23sA nb23sG θ' * roundK nb23sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb23sA nb23sG θ' * roundK nb23sG θ <
      roundC0 nb23sA nb23sG θ' * roundK nb23sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb23s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb23sA nb23sG θ * roundK nb23sG θ / roundD 3 nb23sA nb23sG θ <
      roundC0 nb23sA nb23sG θ' * roundK nb23sG θ' / roundD 3 nb23sA nb23sG θ' := by
  set c0 := roundC0 nb23sA nb23sG θ
  set c0' := roundC0 nb23sA nb23sG θ'
  set k := roundK nb23sG θ
  set k' := roundK nb23sG θ'
  set D := roundD 3 nb23sA nb23sG θ
  set D' := roundD 3 nb23sA nb23sG θ'
  have hDpos : 0 < D := roundD_pos nb23sA_pos nb23sA_lt_one nb23sG_pos
  have hD'pos : 0 < D' := roundD_pos nb23sA_pos nb23sA_lt_one nb23sG_pos
  have hD : D = 1 + (1 - nb23sA) * c0 * (1 + k) := nb23s_roundD_three θ
  have hD' : D' = 1 + (1 - nb23sA) * c0' * (1 + k') := nb23s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb23s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb23sA_lt_one nb23sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb23sA_lt_one nb23sG_pos
  have hk : k < k' := nb23s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb23sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb23sA := by linarith [nb23sA_lt_one]
  have hprodpos : 0 < (1 - nb23sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt


/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb23s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 0 =
      (R / roundD 3 nb23sA nb23sG θ) * (1 - nb23sA * roundC0 nb23sA nb23sG θ) := by
  rw [nb23s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb23sA) (g := nb23sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb23sA) (g := nb23sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb23s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 =
      (R / roundD 3 nb23sA nb23sG θ) * roundC0 nb23sA nb23sG θ *
        (1 - nb23sA * roundK nb23sG θ) := by
  rw [nb23s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb23sA) (g := nb23sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb23sA) (g := nb23sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb23s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 =
      (R / roundD 3 nb23sA nb23sG θ) * roundC0 nb23sA nb23sG θ * roundK nb23sG θ := by
  rw [nb23s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb23sA) (g := nb23sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb23sA nb23sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb23s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 =
      R * ((1 - nb23sA * roundC0 nb23sA nb23sG θ) / roundD 3 nb23sA nb23sG θ) := by
  have h := nb23s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 =
      roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb23s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 =
      R * (1 - roundC0 nb23sA nb23sG θ * roundK nb23sG θ / roundD 3 nb23sA nb23sG θ) := by
  have h0 := nb23s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb23s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 =
      roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 0 +
        roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb23sA nb23sG θ
  set k := roundK nb23sG θ
  set D := roundD 3 nb23sA nb23sG θ
  have hDpos : 0 < D := roundD_pos nb23sA_pos nb23sA_lt_one nb23sG_pos
  have hD : D = 1 + (1 - nb23sA) * c0 * (1 + k) := nb23s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb23sA_lt_one nb23sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb23sG) (θ := θ) nb23sG_pos
  have hden : (3 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb23s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ 1) 1 3 =
      roundC0 nb23sA nb23sG θ * (1 + (1 - nb23sA) * roundK nb23sG θ) /
        roundD 3 nb23sA nb23sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb23sA_pos nb23sA_lt_one nb23sG_pos nb23sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb23s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb23sA nb23sG θ
  set k := roundK nb23sG θ
  set D := roundD 3 nb23sA nb23sG θ
  have hDpos : 0 < D := roundD_pos nb23sA_pos nb23sA_lt_one nb23sG_pos
  have hD : D = 1 + (1 - nb23sA) * c0 * (1 + k) := nb23s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb23sA_lt_one nb23sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb23sG) (θ := θ) nb23sG_pos
  have hden : (3 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb23s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ 1) 2 3 =
      roundC0 nb23sA nb23sG θ * roundK nb23sG θ / roundD 3 nb23sA nb23sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb23sA_pos nb23sA_lt_one nb23sG_pos nb23sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb23s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb23s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 3 =
      R * (roundC0 nb23sA nb23sG θ * (1 + (1 - nb23sA) * roundK nb23sG θ) /
        roundD 3 nb23sA nb23sG θ) := by
  have hunit := nb23s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb23sA nb23sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb23s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 3 =
      R * (roundC0 nb23sA nb23sG θ * roundK nb23sG θ / roundD 3 nb23sA nb23sG θ) := by
  have hunit := nb23s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb23sA nb23sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb23s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 1 <
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb23s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb23s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb23s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb23sA * roundC0 nb23sA nb23sG θ' <
      1 - nb23sA * roundC0 nb23sA nb23sG θ := by
    have hmul : nb23sA * roundC0 nb23sA nb23sG θ < nb23sA * roundC0 nb23sA nb23sG θ' :=
      mul_lt_mul_of_pos_left hc nb23sA_pos
    linarith
  have hApos : 0 < 1 - nb23sA * roundC0 nb23sA nb23sG θ := by
    have hmul : nb23sA * roundC0 nb23sA nb23sG θ < nb23sA := by
      simpa using mul_lt_mul_of_pos_left (nb23s_roundC0_lt_one hθ) nb23sA_pos
    linarith [nb23sA_lt_one]
  have hDpos : 0 < roundD 3 nb23sA nb23sG θ :=
    roundD_pos nb23sA_pos nb23sA_lt_one nb23sG_pos
  have hD'pos : 0 < roundD 3 nb23sA nb23sG θ' :=
    roundD_pos nb23sA_pos nb23sA_lt_one nb23sG_pos
  have hDlt := nb23s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb23sA * roundC0 nb23sA nb23sG θ') / roundD 3 nb23sA nb23sG θ' <
      (1 - nb23sA * roundC0 nb23sA nb23sG θ) / roundD 3 nb23sA nb23sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb23sA * roundC0 nb23sA nb23sG θ') * roundD 3 nb23sA nb23sG θ <
        (1 - nb23sA * roundC0 nb23sA nb23sG θ) * roundD 3 nb23sA nb23sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb23sA * roundC0 nb23sA nb23sG θ) * roundD 3 nb23sA nb23sG θ <
        (1 - nb23sA * roundC0 nb23sA nb23sG θ) * roundD 3 nb23sA nb23sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb23s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 2 <
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb23s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb23s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb23s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb23sA nb23sG θ' * roundK nb23sG θ' /
        roundD 3 nb23sA nb23sG θ' <
      1 - roundC0 nb23sA nb23sG θ * roundK nb23sG θ / roundD 3 nb23sA nb23sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb23s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 3 <
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb23sA_pos nb23sA_lt_one nb23sG_pos nb23sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb23sA_pos nb23sA_lt_one nb23sG_pos nb23sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb23s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb23s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 3 <
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb23s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb23s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb23s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb23s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 1 <
        roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 ∧
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 1 3 <
        suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 1 3) ∧
    (roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 2 <
        roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 ∧
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 2 3 <
        suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ' R) 2 3) := by
  exact ⟨⟨nb23s_prefix_one_strictAnti hθ hθθ' hR,
      nb23s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb23s_prefix_two_strictAnti hθ hθθ' hR,
      nb23s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb23s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb23sA_pos nb23sA_lt_one nb23sG_pos nb23sG_lt_one
    hθ hR (by norm_num)



/-! ### Exact values at the exponents one and three -/

/-- The square-root coordinate `s = √3`. -/
noncomputable abbrev nb23sS : ℝ := Real.sqrt 3

theorem nb23sS_pos : 0 < nb23sS := by
  exact Real.sqrt_pos.2 (by norm_num)

theorem nb23sS_sq : nb23sS ^ 2 = 3 := by
  exact Real.sq_sqrt (by norm_num)

theorem nb23sS_lt_two : nb23sS < 2 := by
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num)

theorem nb23sS_div_four_sq : (nb23sS / 4) ^ 2 = 3 / 16 := by
  nlinarith [nb23sS_sq]

/-- The fourth-root coordinate `t = √s`. -/
noncomputable abbrev nb23sT : ℝ := Real.sqrt nb23sS

theorem nb23sT_pos : 0 < nb23sT := Real.sqrt_pos.2 nb23sS_pos

theorem nb23sT_sq : nb23sT ^ 2 = nb23sS := Real.sq_sqrt nb23sS_pos.le

theorem nb23sT_lt_three : nb23sT < 3 := by
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).2 (by linarith [nb23sS_lt_two])

theorem nb23sT_div_two_pow_four : (nb23sT / 2) ^ 4 = 3 / 16 := by
  calc
    (nb23sT / 2) ^ 4 = (nb23sT ^ 2) ^ 2 / 16 := by ring
    _ = nb23sS ^ 2 / 16 := by rw [nb23sT_sq]
    _ = 3 / 16 := by rw [nb23sS_sq]

theorem nb23s_k_one : roundK nb23sG 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num [nb23sG]

theorem nb23s_k_three : roundK nb23sG 3 = 1 / 2 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)) using 1
  norm_num [nb23sG]

theorem nb23s_c0_one : roundC0 nb23sA nb23sG 1 = nb23sS / 4 := by
  unfold roundC0
  rw [nb23s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb23sS / 4 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [← nb23sS_div_four_sq]
  norm_num

theorem nb23s_c0_three : roundC0 nb23sA nb23sG 3 = nb23sT / 2 := by
  unfold roundC0
  rw [nb23s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb23sT / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [← nb23sT_div_two_pow_four]
  norm_num

theorem nb23s_D_one : roundD 3 nb23sA nb23sG 1 = (48 + 5 * nb23sS) / 48 := by
  rw [nb23s_roundD_three, nb23s_c0_one, nb23s_k_one]
  norm_num [nb23sA]
  ring

theorem nb23s_D_three : roundD 3 nb23sA nb23sG 3 = (4 + nb23sT) / 4 := by
  rw [nb23s_roundD_three, nb23s_c0_three, nb23s_k_three]
  norm_num [nb23sA]
  ring

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb23sDenOne : ℝ := 144 + 15 * nb23sS

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb23sDenThree : ℝ := 12 + 3 * nb23sT

theorem nb23sDenOne_pos : 0 < nb23sDenOne := by
  unfold nb23sDenOne
  have hS := nb23sS_pos
  positivity

theorem nb23sDenThree_pos : 0 < nb23sDenThree := by
  unfold nb23sDenThree
  have hT := nb23sT_pos
  positivity

theorem nb23sDenOneRaw_pos : 0 < 48 + 5 * nb23sS := by
  have hS := nb23sS_pos
  positivity

theorem nb23sDenThreeRaw_pos : 0 < 4 + nb23sT := by
  have hT := nb23sT_pos
  positivity

theorem nb23s_prefix_one_one :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 =
      (144 - 24 * nb23sS) / nb23sDenOne := by
  rw [nb23s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb23s_c0_one, nb23s_D_one]
  unfold nb23sDenOne
  field_simp [nb23sA, ne_of_gt nb23sDenOne_pos, ne_of_gt nb23sDenOneRaw_pos]
  ring

theorem nb23s_prefix_one_two :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 =
      (144 + 6 * nb23sS) / nb23sDenOne := by
  rw [nb23s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb23s_c0_one, nb23s_k_one, nb23s_D_one]
  unfold nb23sDenOne
  field_simp [ne_of_gt nb23sDenOne_pos, ne_of_gt nb23sDenOneRaw_pos]
  ring

theorem nb23s_suffix_one_one :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 3 =
      39 * nb23sS / nb23sDenOne := by
  rw [nb23s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb23s_c0_one, nb23s_k_one, nb23s_D_one]
  unfold nb23sDenOne
  field_simp [nb23sA, ne_of_gt nb23sDenOne_pos, ne_of_gt nb23sDenOneRaw_pos]
  ring

theorem nb23s_suffix_one_two :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 3 =
      9 * nb23sS / nb23sDenOne := by
  rw [nb23s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb23s_c0_one, nb23s_k_one, nb23s_D_one]
  unfold nb23sDenOne
  field_simp [ne_of_gt nb23sDenOne_pos, ne_of_gt nb23sDenOneRaw_pos]
  ring

theorem nb23s_use_zero_one :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 0 =
      (144 - 24 * nb23sS) / nb23sDenOne := by
  rw [nb23s_use_zero_formula (θ := 1) (R := 1) (by norm_num),
    nb23s_c0_one, nb23s_D_one]
  unfold nb23sDenOne
  field_simp [nb23sA, ne_of_gt nb23sDenOne_pos, ne_of_gt nb23sDenOneRaw_pos]
  ring

theorem nb23s_use_one_one :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 =
      30 * nb23sS / nb23sDenOne := by
  rw [nb23s_use_one_formula (θ := 1) (R := 1) (by norm_num),
    nb23s_c0_one, nb23s_k_one, nb23s_D_one]
  unfold nb23sDenOne
  field_simp [nb23sA, ne_of_gt nb23sDenOne_pos, ne_of_gt nb23sDenOneRaw_pos]
  ring

theorem nb23s_use_two_one :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 =
      9 * nb23sS / nb23sDenOne := by
  rw [nb23s_use_two_formula (θ := 1) (R := 1) (by norm_num),
    nb23s_c0_one, nb23s_k_one, nb23s_D_one]
  unfold nb23sDenOne
  field_simp [ne_of_gt nb23sDenOne_pos, ne_of_gt nb23sDenOneRaw_pos]
  ring

theorem nb23s_prefix_three_one :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1 =
      (12 - 4 * nb23sT) / nb23sDenThree := by
  rw [nb23s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb23s_c0_three, nb23s_D_three]
  unfold nb23sDenThree
  field_simp [nb23sA, ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenThreeRaw_pos]
  ring

theorem nb23s_prefix_three_two :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2 =
      12 / nb23sDenThree := by
  rw [nb23s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb23s_c0_three, nb23s_k_three, nb23s_D_three]
  unfold nb23sDenThree
  field_simp [ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenThreeRaw_pos]
  ring

theorem nb23s_suffix_three_one :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1 3 =
      7 * nb23sT / nb23sDenThree := by
  rw [nb23s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb23s_c0_three, nb23s_k_three, nb23s_D_three]
  unfold nb23sDenThree
  field_simp [nb23sA, ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenThreeRaw_pos]
  ring

theorem nb23s_suffix_three_two :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2 3 =
      3 * nb23sT / nb23sDenThree := by
  rw [nb23s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb23s_c0_three, nb23s_k_three, nb23s_D_three]
  unfold nb23sDenThree
  field_simp [ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenThreeRaw_pos]
  ring

theorem nb23s_use_zero_three :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 0 =
      (12 - 4 * nb23sT) / nb23sDenThree := by
  rw [nb23s_use_zero_formula (θ := 3) (R := 1) (by norm_num),
    nb23s_c0_three, nb23s_D_three]
  unfold nb23sDenThree
  field_simp [nb23sA, ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenThreeRaw_pos]
  ring

theorem nb23s_use_one_three :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1 =
      4 * nb23sT / nb23sDenThree := by
  rw [nb23s_use_one_formula (θ := 3) (R := 1) (by norm_num),
    nb23s_c0_three, nb23s_k_three, nb23s_D_three]
  unfold nb23sDenThree
  field_simp [nb23sA, ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenThreeRaw_pos]
  ring

theorem nb23s_use_two_three :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2 =
      3 * nb23sT / nb23sDenThree := by
  rw [nb23s_use_two_formula (θ := 3) (R := 1) (by norm_num),
    nb23s_c0_three, nb23s_k_three, nb23s_D_three]
  unfold nb23sDenThree
  field_simp [ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenThreeRaw_pos]
  ring

/-! ### Stock-scaled exact values -/

theorem nb23s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 1 =
      ((144 - 24 * nb23sS) / nb23sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb23sA nb23sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb23s_prefix_one_one]
  ring

theorem nb23s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 2 =
      ((144 + 6 * nb23sS) / nb23sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb23sA nb23sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb23s_prefix_one_two]
  ring

theorem nb23s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 R) 1 =
      ((12 - 4 * nb23sT) / nb23sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb23sA nb23sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb23s_prefix_three_one]
  ring

theorem nb23s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 R) 2 =
      (12 / nb23sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb23sA nb23sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb23s_prefix_three_two]
  ring

theorem nb23s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 1 3 =
      (39 * nb23sS / nb23sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb23sA nb23sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb23s_suffix_one_one]
  ring

theorem nb23s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 2 3 =
      (9 * nb23sS / nb23sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb23sA nb23sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb23s_suffix_one_two]
  ring

theorem nb23s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 R) 1 3 =
      (7 * nb23sT / nb23sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb23sA nb23sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb23s_suffix_three_one]
  ring

theorem nb23s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 R) 2 3 =
      (3 * nb23sT / nb23sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb23sA nb23sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb23s_suffix_three_two]
  ring

theorem nb23s_use_zero_one_mul (R : ℝ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 0 =
      ((144 - 24 * nb23sS) / nb23sDenOne) * R := by
  have h := roundUse_roundOptimalPlan_scale 3 0 nb23sA nb23sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb23s_use_zero_one]
  ring

theorem nb23s_use_one_one_mul (R : ℝ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 1 =
      (30 * nb23sS / nb23sDenOne) * R := by
  have h := roundUse_roundOptimalPlan_scale 3 1 nb23sA nb23sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb23s_use_one_one]
  ring

theorem nb23s_use_two_one_mul (R : ℝ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 2 =
      (9 * nb23sS / nb23sDenOne) * R := by
  have h := roundUse_roundOptimalPlan_scale 3 2 nb23sA nb23sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb23s_use_two_one]
  ring

theorem nb23s_use_zero_three_mul (R : ℝ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 R) 0 =
      ((12 - 4 * nb23sT) / nb23sDenThree) * R := by
  have h := roundUse_roundOptimalPlan_scale 3 0 nb23sA nb23sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb23s_use_zero_three]
  ring

theorem nb23s_use_one_three_mul (R : ℝ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 R) 1 =
      (4 * nb23sT / nb23sDenThree) * R := by
  have h := roundUse_roundOptimalPlan_scale 3 1 nb23sA nb23sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb23s_use_one_three]
  ring

theorem nb23s_use_two_three_mul (R : ℝ) :
    roundUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 R) 2 =
      (3 * nb23sT / nb23sDenThree) * R := by
  have h := roundUse_roundOptimalPlan_scale 3 2 nb23sA nb23sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb23s_use_two_three]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb23s_crossThetaStock_prefix_one_three_one_iff (R U : ℝ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 U) 1 <
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 1 ↔
    (12 - 4 * nb23sT) * nb23sDenOne * U <
      (144 - 24 * nb23sS) * nb23sDenThree * R := by
  rw [nb23s_prefix_three_one_mul, nb23s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb23sDenThree_pos nb23sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb23s_crossThetaStock_prefix_two_three_one_iff (R U : ℝ) :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 U) 2 <
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 2 ↔
    12 * nb23sDenOne * U <
      (144 + 6 * nb23sS) * nb23sDenThree * R := by
  rw [nb23s_prefix_three_two_mul, nb23s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb23sDenThree_pos nb23sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb23s_crossThetaStock_suffix_one_one_three_iff (R U : ℝ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 1 3 <
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 U) 1 3 ↔
    (39 * nb23sS) * nb23sDenThree * R <
      (7 * nb23sT) * nb23sDenOne * U := by
  rw [nb23s_suffix_one_one_mul, nb23s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb23sDenOne_pos nb23sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb23s_crossThetaStock_suffix_two_one_three_iff (R U : ℝ) :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 R) 2 3 <
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 U) 2 3 ↔
    (9 * nb23sS) * nb23sDenThree * R <
      (3 * nb23sT) * nb23sDenOne * U := by
  rw [nb23s_suffix_one_two_mul, nb23s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb23sDenOne_pos nb23sDenThree_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Positive exact boundaries and reversal witnesses -/

theorem nb23s_prefix_three_one_numerator_pos : 0 < 12 - 4 * nb23sT := by
  nlinarith [nb23sT_lt_three]

theorem nb23s_prefix_one_one_numerator_pos : 0 < 144 - 24 * nb23sS := by
  nlinarith [nb23sS_lt_two]

theorem nb23s_prefix_one_two_numerator_pos : 0 < 144 + 6 * nb23sS := by
  have hS := nb23sS_pos
  positivity

theorem nb23s_suffix_one_one_numerator_pos : 0 < 39 * nb23sS := by
  have hS := nb23sS_pos
  positivity

theorem nb23s_suffix_one_two_numerator_pos : 0 < 9 * nb23sS := by
  have hS := nb23sS_pos
  positivity

theorem nb23s_suffix_three_one_numerator_pos : 0 < 7 * nb23sT := by
  have hT := nb23sT_pos
  positivity

theorem nb23s_suffix_three_two_numerator_pos : 0 < 3 * nb23sT := by
  have hT := nb23sT_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb23sPrefixOneBoundary : ℝ :=
  (12 - 4 * nb23sT) * nb23sDenOne / ((144 - 24 * nb23sS) * nb23sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb23sPrefixTwoBoundary : ℝ :=
  12 * nb23sDenOne / ((144 + 6 * nb23sS) * nb23sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb23sSuffixOneBoundary : ℝ :=
  (39 * nb23sS) * nb23sDenThree / ((7 * nb23sT) * nb23sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb23sSuffixTwoBoundary : ℝ :=
  (9 * nb23sS) * nb23sDenThree / ((3 * nb23sT) * nb23sDenOne)

theorem nb23sPrefixOneBoundary_pos : 0 < nb23sPrefixOneBoundary := by
  unfold nb23sPrefixOneBoundary
  exact div_pos
    (mul_pos nb23s_prefix_three_one_numerator_pos nb23sDenOne_pos)
    (mul_pos nb23s_prefix_one_one_numerator_pos nb23sDenThree_pos)

theorem nb23sPrefixTwoBoundary_pos : 0 < nb23sPrefixTwoBoundary := by
  unfold nb23sPrefixTwoBoundary
  exact div_pos
    (mul_pos (by norm_num) nb23sDenOne_pos)
    (mul_pos nb23s_prefix_one_two_numerator_pos nb23sDenThree_pos)

theorem nb23sSuffixOneBoundary_pos : 0 < nb23sSuffixOneBoundary := by
  unfold nb23sSuffixOneBoundary
  exact div_pos
    (mul_pos nb23s_suffix_one_one_numerator_pos nb23sDenThree_pos)
    (mul_pos nb23s_suffix_three_one_numerator_pos nb23sDenOne_pos)

theorem nb23sSuffixTwoBoundary_pos : 0 < nb23sSuffixTwoBoundary := by
  unfold nb23sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb23s_suffix_one_two_numerator_pos nb23sDenThree_pos)
    (mul_pos nb23s_suffix_three_two_numerator_pos nb23sDenOne_pos)

theorem nb23s_prefix_one_boundary :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1 =
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 nb23sPrefixOneBoundary) 1 := by
  rw [nb23s_prefix_three_one_mul, nb23s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb23sPrefixOneBoundary
  field_simp [ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenOne_pos,
    ne_of_gt nb23s_prefix_one_one_numerator_pos]

theorem nb23s_prefix_two_boundary :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2 =
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 nb23sPrefixTwoBoundary) 2 := by
  rw [nb23s_prefix_three_two_mul, nb23s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb23sPrefixTwoBoundary
  field_simp [ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenOne_pos,
    ne_of_gt nb23s_prefix_one_two_numerator_pos]

theorem nb23s_suffix_one_boundary :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 3 =
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 nb23sSuffixOneBoundary) 1 3 := by
  rw [nb23s_suffix_one_one_mul, nb23s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb23sSuffixOneBoundary
  field_simp [ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenOne_pos,
    nb23sS_pos.ne', nb23sT_pos.ne']

theorem nb23s_suffix_two_boundary :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 3 =
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 nb23sSuffixTwoBoundary) 2 3 := by
  rw [nb23s_suffix_one_two_mul, nb23s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb23sSuffixTwoBoundary
  field_simp [ne_of_gt nb23sDenThree_pos, ne_of_gt nb23sDenOne_pos,
    nb23sS_pos.ne', nb23sT_pos.ne']

theorem nb23s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1 =
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 nb23sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1 <
        roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 ∧
      roundPrefixUse nb23sA
        (roundOptimalPlan 3 nb23sA nb23sG 1 (nb23sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1) := by
  refine ⟨nb23s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb23s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb23s_prefix_one_boundary
    rw [nb23s_prefix_three_one_mul, nb23s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb23s_prefix_one_one_mul, nb23s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (12 - 4 * nb23sT) / nb23sDenThree :=
      div_pos nb23s_prefix_three_one_numerator_pos nb23sDenThree_pos
    calc
      ((144 - 24 * nb23sS) / nb23sDenOne) * (nb23sPrefixOneBoundary / 2) =
          (((144 - 24 * nb23sS) / nb23sDenOne) * nb23sPrefixOneBoundary) / 2 := by ring
      _ = ((12 - 4 * nb23sT) / nb23sDenThree) / 2 := by rw [← hb]
      _ < (12 - 4 * nb23sT) / nb23sDenThree := by linarith

theorem nb23s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2 =
      roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 nb23sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2 <
        roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 ∧
      roundPrefixUse nb23sA
        (roundOptimalPlan 3 nb23sA nb23sG 1 (nb23sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2) := by
  refine ⟨nb23s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb23s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb23s_prefix_two_boundary
    rw [nb23s_prefix_three_two_mul, nb23s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb23s_prefix_one_two_mul, nb23s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (12 / nb23sDenThree) := by
      positivity
    calc
      ((144 + 6 * nb23sS) / nb23sDenOne) * (nb23sPrefixTwoBoundary / 2) =
          (((144 + 6 * nb23sS) / nb23sDenOne) * nb23sPrefixTwoBoundary) / 2 := by ring
      _ = (12 / nb23sDenThree) / 2 := by rw [← hb]
      _ < 12 / nb23sDenThree := by linarith

theorem nb23s_suffix_one_boundary_and_reversal :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 3 =
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 nb23sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 3 <
        suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 1 3 ∧
      suffixUse nb23sA
        (roundOptimalPlan 3 nb23sA nb23sG 3 (nb23sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 1 3) := by
  refine ⟨nb23s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb23s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb23s_suffix_one_boundary
    rw [nb23s_suffix_one_one_mul, nb23s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb23s_suffix_three_one_mul, nb23s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < 39 * nb23sS / nb23sDenOne :=
      div_pos nb23s_suffix_one_one_numerator_pos nb23sDenOne_pos
    calc
      (7 * nb23sT / nb23sDenThree) * (nb23sSuffixOneBoundary / 2) =
          ((7 * nb23sT / nb23sDenThree) * nb23sSuffixOneBoundary) / 2 := by ring
      _ = (39 * nb23sS / nb23sDenOne) / 2 := by rw [← hb]
      _ < 39 * nb23sS / nb23sDenOne := by linarith

theorem nb23s_suffix_two_boundary_and_reversal :
    suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 3 =
      suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 nb23sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 3 <
        suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 3 1) 2 3 ∧
      suffixUse nb23sA
        (roundOptimalPlan 3 nb23sA nb23sG 3 (nb23sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb23sA (roundOptimalPlan 3 nb23sA nb23sG 1 1) 2 3) := by
  refine ⟨nb23s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb23s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb23s_suffix_two_boundary
    rw [nb23s_suffix_one_two_mul, nb23s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb23s_suffix_three_two_mul, nb23s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < 9 * nb23sS / nb23sDenOne :=
      div_pos nb23s_suffix_one_two_numerator_pos nb23sDenOne_pos
    calc
      (3 * nb23sT / nb23sDenThree) * (nb23sSuffixTwoBoundary / 2) =
          ((3 * nb23sT / nb23sDenThree) * nb23sSuffixTwoBoundary) / 2 := by ring
      _ = (9 * nb23sS / nb23sDenOne) / 2 := by rw [← hb]
      _ < 9 * nb23sS / nb23sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaTwoThirdsSixteenthGeneral
