import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 4/5`, `g = 1/32`

On the non-balanced three-round slice `a = 4/5`, `g = 1/32`, the
first-interior base is `5/32` and the geometric base is `1/32`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` and `θ = 3` the exact values use `s = √5`, `r = √2`,
`q = √s` and `u = √r`.  The resulting exact cross-theta-stock thresholds are
proved as if-and-only-if inequalities.
-/

namespace SafeAgents.TwoRates.CrossThetaFourFifthsThirtySecondGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb45sA : ℝ := 4 / 5

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb45sG : ℝ := 1 / 32

theorem nb45sA_pos : 0 < nb45sA := by norm_num [nb45sA]

theorem nb45sA_lt_one : nb45sA < 1 := by norm_num [nb45sA]

theorem nb45sG_pos : 0 < nb45sG := by norm_num [nb45sG]

theorem nb45sG_lt_one : nb45sG < 1 := by norm_num [nb45sG]

theorem nb45sA_add_nb45sG_lt_one : nb45sA + nb45sG < 1 := by norm_num [nb45sA, nb45sG]

/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb45s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb45sA + nb45sG * nb45sA ^ (θ + 1) < 1 := by
  have hpow : nb45sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb45sA_pos.le nb45sA_lt_one (by linarith)
  have hmul : nb45sG * nb45sA ^ (θ + 1) < nb45sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb45sG_pos
  linarith [nb45sA_add_nb45sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb45s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb45sA nb45sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb45s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb45s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb45sA nb45sG θ R = roundCandV 3 nb45sA nb45sG θ R := by
  unfold roundOptimalPlan
  rw [nb45s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb45sA nb45sG θ R nb45sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb45s_roundD_three (θ : ℝ) :
    roundD 3 nb45sA nb45sG θ =
      1 + (1 - nb45sA) * roundC0 nb45sA nb45sG θ * (1 + roundK nb45sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb45sA]

/-- The base of the first-interior ratio is `5/32`. -/
theorem nb45s_roundC0_base : nb45sG / (1 - nb45sA) = 5 / 32 := by
  norm_num [nb45sA, nb45sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb45s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb45sG θ < roundK nb45sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb45sG_pos nb45sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb45s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb45sA nb45sG θ < roundC0 nb45sA nb45sG θ' := by
  unfold roundC0
  rw [nb45s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 5 / 32) (by norm_num : (5 / 32 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb45s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb45sA nb45sG θ < 1 := by
  unfold roundC0
  rw [nb45s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 32)
    (by norm_num : (5 / 32 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb45s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb45sA nb45sG θ < roundD 3 nb45sA nb45sG θ' := by
  rw [nb45s_roundD_three, nb45s_roundD_three]
  have hc := nb45s_roundC0_strictMono hθ hθθ'
  have hk := nb45s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb45sA nb45sG θ' :=
    roundC0_pos (a := nb45sA) (g := nb45sG) (θ := θ') nb45sA_lt_one nb45sG_pos
  have hkpos : 0 < roundK nb45sG θ := roundK_pos (g := nb45sG) (θ := θ) nb45sG_pos
  have hx : 0 < 1 - nb45sA := by linarith [nb45sA_lt_one]
  have ha : roundC0 nb45sA nb45sG θ * (1 + roundK nb45sG θ) <
      roundC0 nb45sA nb45sG θ' * (1 + roundK nb45sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb45sA nb45sG θ' * (1 + roundK nb45sG θ) <
      roundC0 nb45sA nb45sG θ' * (1 + roundK nb45sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb45sG θ < 1 + roundK nb45sG θ') hc'pos
  have h1 : roundC0 nb45sA nb45sG θ * (1 + roundK nb45sG θ) <
      roundC0 nb45sA nb45sG θ' * (1 + roundK nb45sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb45s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb45sA nb45sG θ * roundK nb45sG θ <
      roundC0 nb45sA nb45sG θ' * roundK nb45sG θ' := by
  have hc := nb45s_roundC0_strictMono hθ hθθ'
  have hk := nb45s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb45sG θ := roundK_pos (g := nb45sG) (θ := θ) nb45sG_pos
  have hc'pos : 0 < roundC0 nb45sA nb45sG θ' :=
    roundC0_pos (a := nb45sA) (g := nb45sG) (θ := θ') nb45sA_lt_one nb45sG_pos
  have h1 : roundC0 nb45sA nb45sG θ * roundK nb45sG θ <
      roundC0 nb45sA nb45sG θ' * roundK nb45sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb45sA nb45sG θ' * roundK nb45sG θ <
      roundC0 nb45sA nb45sG θ' * roundK nb45sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb45s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb45sA nb45sG θ * roundK nb45sG θ / roundD 3 nb45sA nb45sG θ <
      roundC0 nb45sA nb45sG θ' * roundK nb45sG θ' / roundD 3 nb45sA nb45sG θ' := by
  set c0 := roundC0 nb45sA nb45sG θ
  set c0' := roundC0 nb45sA nb45sG θ'
  set k := roundK nb45sG θ
  set k' := roundK nb45sG θ'
  set D := roundD 3 nb45sA nb45sG θ
  set D' := roundD 3 nb45sA nb45sG θ'
  have hDpos : 0 < D := roundD_pos nb45sA_pos nb45sA_lt_one nb45sG_pos
  have hD'pos : 0 < D' := roundD_pos nb45sA_pos nb45sA_lt_one nb45sG_pos
  have hD : D = 1 + (1 - nb45sA) * c0 * (1 + k) := nb45s_roundD_three θ
  have hD' : D' = 1 + (1 - nb45sA) * c0' * (1 + k') := nb45s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb45s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb45sA_lt_one nb45sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb45sA_lt_one nb45sG_pos
  have hk : k < k' := nb45s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb45sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb45sA := by linarith [nb45sA_lt_one]
  have hprodpos : 0 < (1 - nb45sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt

/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb45s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 0 =
      (R / roundD 3 nb45sA nb45sG θ) * (1 - nb45sA * roundC0 nb45sA nb45sG θ) := by
  rw [nb45s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb45sA) (g := nb45sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb45sA) (g := nb45sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb45s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 =
      (R / roundD 3 nb45sA nb45sG θ) * roundC0 nb45sA nb45sG θ *
        (1 - nb45sA * roundK nb45sG θ) := by
  rw [nb45s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb45sA) (g := nb45sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb45sA) (g := nb45sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb45s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 =
      (R / roundD 3 nb45sA nb45sG θ) * roundC0 nb45sA nb45sG θ * roundK nb45sG θ := by
  rw [nb45s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb45sA) (g := nb45sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb45sA nb45sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb45s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 =
      R * ((1 - nb45sA * roundC0 nb45sA nb45sG θ) / roundD 3 nb45sA nb45sG θ) := by
  have h := nb45s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 =
      roundUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb45s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 =
      R * (1 - roundC0 nb45sA nb45sG θ * roundK nb45sG θ / roundD 3 nb45sA nb45sG θ) := by
  have h0 := nb45s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb45s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 =
      roundUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 0 +
        roundUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb45sA nb45sG θ
  set k := roundK nb45sG θ
  set D := roundD 3 nb45sA nb45sG θ
  have hDpos : 0 < D := roundD_pos nb45sA_pos nb45sA_lt_one nb45sG_pos
  have hD : D = 1 + (1 - nb45sA) * c0 * (1 + k) := nb45s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb45sA_lt_one nb45sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb45sG) (θ := θ) nb45sG_pos
  have hden : (5 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb45s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ 1) 1 3 =
      roundC0 nb45sA nb45sG θ * (1 + (1 - nb45sA) * roundK nb45sG θ) /
        roundD 3 nb45sA nb45sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb45sA_pos nb45sA_lt_one nb45sG_pos nb45sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb45s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb45sA nb45sG θ
  set k := roundK nb45sG θ
  set D := roundD 3 nb45sA nb45sG θ
  have hDpos : 0 < D := roundD_pos nb45sA_pos nb45sA_lt_one nb45sG_pos
  have hD : D = 1 + (1 - nb45sA) * c0 * (1 + k) := nb45s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb45sA_lt_one nb45sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb45sG) (θ := θ) nb45sG_pos
  have hden : (5 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb45s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ 1) 2 3 =
      roundC0 nb45sA nb45sG θ * roundK nb45sG θ / roundD 3 nb45sA nb45sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb45sA_pos nb45sA_lt_one nb45sG_pos nb45sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb45s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb45s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 3 =
      R * (roundC0 nb45sA nb45sG θ * (1 + (1 - nb45sA) * roundK nb45sG θ) /
        roundD 3 nb45sA nb45sG θ) := by
  have hunit := nb45s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb45sA nb45sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb45s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 3 =
      R * (roundC0 nb45sA nb45sG θ * roundK nb45sG θ / roundD 3 nb45sA nb45sG θ) := by
  have hunit := nb45s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb45sA nb45sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb45s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 1 <
      roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb45s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb45s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb45s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb45sA * roundC0 nb45sA nb45sG θ' <
      1 - nb45sA * roundC0 nb45sA nb45sG θ := by
    have hmul : nb45sA * roundC0 nb45sA nb45sG θ < nb45sA * roundC0 nb45sA nb45sG θ' :=
      mul_lt_mul_of_pos_left hc nb45sA_pos
    linarith
  have hApos : 0 < 1 - nb45sA * roundC0 nb45sA nb45sG θ := by
    have hmul : nb45sA * roundC0 nb45sA nb45sG θ < nb45sA := by
      simpa using mul_lt_mul_of_pos_left (nb45s_roundC0_lt_one hθ) nb45sA_pos
    linarith [nb45sA_lt_one]
  have hDpos : 0 < roundD 3 nb45sA nb45sG θ :=
    roundD_pos nb45sA_pos nb45sA_lt_one nb45sG_pos
  have hD'pos : 0 < roundD 3 nb45sA nb45sG θ' :=
    roundD_pos nb45sA_pos nb45sA_lt_one nb45sG_pos
  have hDlt := nb45s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb45sA * roundC0 nb45sA nb45sG θ') / roundD 3 nb45sA nb45sG θ' <
      (1 - nb45sA * roundC0 nb45sA nb45sG θ) / roundD 3 nb45sA nb45sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb45sA * roundC0 nb45sA nb45sG θ') * roundD 3 nb45sA nb45sG θ <
        (1 - nb45sA * roundC0 nb45sA nb45sG θ) * roundD 3 nb45sA nb45sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb45sA * roundC0 nb45sA nb45sG θ) * roundD 3 nb45sA nb45sG θ <
        (1 - nb45sA * roundC0 nb45sA nb45sG θ) * roundD 3 nb45sA nb45sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb45s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 2 <
      roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb45s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb45s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb45s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb45sA nb45sG θ' * roundK nb45sG θ' /
        roundD 3 nb45sA nb45sG θ' <
      1 - roundC0 nb45sA nb45sG θ * roundK nb45sG θ / roundD 3 nb45sA nb45sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb45s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 3 <
      suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb45sA_pos nb45sA_lt_one nb45sG_pos nb45sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb45sA_pos nb45sA_lt_one nb45sG_pos nb45sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb45s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb45s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 3 <
      suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb45s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb45s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb45s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb45s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 1 <
        roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 ∧
      suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 1 3 <
        suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 1 3) ∧
    (roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 2 <
        roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 ∧
      suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 2 3 <
        suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ' R) 2 3) := by
  exact ⟨⟨nb45s_prefix_one_strictAnti hθ hθθ' hR,
      nb45s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb45s_prefix_two_strictAnti hθ hθθ' hR,
      nb45s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb45s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb45sA_pos nb45sA_lt_one nb45sG_pos nb45sG_lt_one
    hθ hR (by norm_num)

/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √5`. -/
noncomputable abbrev nb45sS : ℝ := Real.sqrt 5

/-- The square-root coordinate `r = √2`. -/
noncomputable abbrev nb45sR : ℝ := Real.sqrt 2

/-- The fourth-root coordinate `q = √s`. -/
noncomputable abbrev nb45sQ : ℝ := Real.sqrt nb45sS

/-- The fourth-root coordinate `u = √r`. -/
noncomputable abbrev nb45sU : ℝ := Real.sqrt nb45sR

theorem nb45sS_pos : 0 < nb45sS := Real.sqrt_pos.2 (by norm_num)

theorem nb45sR_pos : 0 < nb45sR := Real.sqrt_pos.2 (by norm_num)

theorem nb45sS_sq : nb45sS ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem nb45sR_sq : nb45sR ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb45sQ_pos : 0 < nb45sQ := Real.sqrt_pos.2 nb45sS_pos

theorem nb45sQ_sq : nb45sQ ^ 2 = nb45sS := Real.sq_sqrt nb45sS_pos.le

theorem nb45sU_pos : 0 < nb45sU := Real.sqrt_pos.2 nb45sR_pos

theorem nb45sU_sq : nb45sU ^ 2 = nb45sR := Real.sq_sqrt nb45sR_pos.le

theorem nb45sR_div_eight_sq : (nb45sR / 8) ^ 2 = 1 / 32 := by
  have h := nb45sR_sq
  nlinarith

theorem nb45sSR_div_eight_sq : (nb45sS * nb45sR / 8) ^ 2 = 5 / 32 := by
  have hS := nb45sS_sq
  have hR := nb45sR_sq
  calc
    (nb45sS * nb45sR / 8) ^ 2 = (nb45sS ^ 2) * (nb45sR ^ 2) / 64 := by ring
    _ = 5 * 2 / 64 := by rw [hS, hR]
    _ = 5 / 32 := by norm_num

theorem nb45sRU_div_four_pow_four : (nb45sR * nb45sU / 4) ^ 4 = 1 / 32 := by
  have hR := nb45sR_sq
  have hU := nb45sU_sq
  have hR2 : (nb45sR ^ 2) ^ 2 = 4 := by rw [hR]; norm_num
  have hU2 : (nb45sU ^ 2) ^ 2 = 2 := by rw [hU, hR]
  calc
    (nb45sR * nb45sU / 4) ^ 4 =
        (nb45sR ^ 2) ^ 2 * (nb45sU ^ 2) ^ 2 / 256 := by ring
    _ = 4 * 2 / 256 := by rw [hR2, hU2]
    _ = 1 / 32 := by norm_num

theorem nb45sQRU_div_four_pow_four : (nb45sQ * nb45sR * nb45sU / 4) ^ 4 = 5 / 32 := by
  have hQ := nb45sQ_sq
  have hR := nb45sR_sq
  have hU := nb45sU_sq
  have hS := nb45sS_sq
  have hQ2 : (nb45sQ ^ 2) ^ 2 = 5 := by rw [hQ, hS]
  have hR2 : (nb45sR ^ 2) ^ 2 = 4 := by rw [hR]; norm_num
  have hU2 : (nb45sU ^ 2) ^ 2 = 2 := by rw [hU, hR]
  calc
    (nb45sQ * nb45sR * nb45sU / 4) ^ 4 =
        (nb45sQ ^ 2) ^ 2 * (nb45sR ^ 2) ^ 2 * (nb45sU ^ 2) ^ 2 / 256 := by ring
    _ = 5 * 4 * 2 / 256 := by rw [hQ2, hR2, hU2]
    _ = 5 / 32 := by norm_num

theorem nb45s_k_one : roundK nb45sG 1 = nb45sR / 8 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (nb45sR / 8 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [show nb45sG = 1 / 32 by norm_num [nb45sG], ← nb45sR_div_eight_sq]
  norm_num

theorem nb45s_c0_one : roundC0 nb45sA nb45sG 1 = nb45sS * nb45sR / 8 := by
  unfold roundC0
  rw [nb45s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb45sS * nb45sR / 8 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [← nb45sSR_div_eight_sq]
  norm_num

theorem nb45s_k_three : roundK nb45sG 3 = nb45sR * nb45sU / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (nb45sR * nb45sU / 4 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [show nb45sG = 1 / 32 by norm_num [nb45sG], ← nb45sRU_div_four_pow_four]
  norm_num

theorem nb45s_c0_three : roundC0 nb45sA nb45sG 3 = nb45sQ * nb45sR * nb45sU / 4 := by
  unfold roundC0
  rw [nb45s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb45sQ * nb45sR * nb45sU / 4 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [← nb45sQRU_div_four_pow_four]
  norm_num

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb45sDenOne : ℝ := 160 + nb45sS + 4 * nb45sS * nb45sR

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb45sDenThree : ℝ := 40 + nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU

theorem nb45sDenOne_pos : 0 < nb45sDenOne := by
  unfold nb45sDenOne
  have hS := nb45sS_pos
  have hR := nb45sR_pos
  positivity

theorem nb45sDenThree_pos : 0 < nb45sDenThree := by
  unfold nb45sDenThree
  have hQ := nb45sQ_pos
  have hR := nb45sR_pos
  have hU := nb45sU_pos
  positivity

theorem nb45s_D_one : roundD 3 nb45sA nb45sG 1 = nb45sDenOne / 160 := by
  rw [nb45s_roundD_three, nb45s_c0_one, nb45s_k_one]
  unfold nb45sDenOne
  have hR := nb45sR_sq
  norm_num [nb45sA]
  ring_nf
  rw [hR]
  ring

theorem nb45s_D_three : roundD 3 nb45sA nb45sG 3 = nb45sDenThree / 40 := by
  rw [nb45s_roundD_three, nb45s_c0_three, nb45s_k_three]
  unfold nb45sDenThree
  have hR := nb45sR_sq
  have hU := nb45sU_sq
  norm_num [nb45sA]
  ring_nf
  rw [hR, hU]
  ring

theorem nb45s_prefix_one_one :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 1 =
      (160 - 16 * nb45sS * nb45sR) / nb45sDenOne := by
  rw [nb45s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb45s_c0_one, nb45s_D_one]
  unfold nb45sDenOne
  field_simp [nb45sA, ne_of_gt nb45sDenOne_pos]
  ring

theorem nb45s_prefix_one_two :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 2 =
      (160 - 4 * nb45sS + 4 * nb45sS * nb45sR) / nb45sDenOne := by
  rw [nb45s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb45s_c0_one, nb45s_k_one, nb45s_D_one]
  unfold nb45sDenOne
  have hR := nb45sR_sq
  field_simp [ne_of_gt nb45sDenOne_pos]
  ring_nf
  rw [hR]
  ring

theorem nb45s_suffix_one_one :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 1 3 =
      (nb45sS + 20 * nb45sS * nb45sR) / nb45sDenOne := by
  rw [nb45s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb45s_c0_one, nb45s_k_one, nb45s_D_one]
  unfold nb45sDenOne
  have hR := nb45sR_sq
  field_simp [nb45sA, ne_of_gt nb45sDenOne_pos]
  ring_nf
  rw [hR]
  ring

theorem nb45s_suffix_one_two :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 2 3 =
      5 * nb45sS / nb45sDenOne := by
  rw [nb45s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb45s_c0_one, nb45s_k_one, nb45s_D_one]
  unfold nb45sDenOne
  have hR := nb45sR_sq
  field_simp [ne_of_gt nb45sDenOne_pos]
  ring_nf
  rw [hR]
  ring

theorem nb45s_prefix_three_one :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 1 =
      (40 - 8 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree := by
  rw [nb45s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb45s_c0_three, nb45s_D_three]
  unfold nb45sDenThree
  field_simp [nb45sA, ne_of_gt nb45sDenThree_pos]
  ring

theorem nb45s_prefix_three_two :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 2 =
      (40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree := by
  rw [nb45s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb45s_c0_three, nb45s_k_three, nb45s_D_three]
  unfold nb45sDenThree
  have hR := nb45sR_sq
  have hU := nb45sU_sq
  field_simp [ne_of_gt nb45sDenThree_pos]
  ring_nf
  rw [hR, hU]
  ring

theorem nb45s_suffix_three_one :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 1 3 =
      (nb45sQ * nb45sR + 10 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree := by
  rw [nb45s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb45s_c0_three, nb45s_k_three, nb45s_D_three]
  unfold nb45sDenThree
  have hR := nb45sR_sq
  have hU := nb45sU_sq
  have hRR : nb45sR * nb45sR = 2 := by nlinarith [hR]
  field_simp [nb45sA, ne_of_gt nb45sDenThree_pos]
  ring_nf
  rw [hU, hRR]
  ring

theorem nb45s_suffix_three_two :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 2 3 =
      5 * nb45sQ * nb45sR / nb45sDenThree := by
  rw [nb45s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb45s_c0_three, nb45s_k_three, nb45s_D_three]
  unfold nb45sDenThree
  have hR := nb45sR_sq
  have hU := nb45sU_sq
  have hRR : nb45sR * nb45sR = 2 := by nlinarith [hR]
  field_simp [ne_of_gt nb45sDenThree_pos]
  ring_nf
  rw [hU, hRR]
  ring

/-! ### Stock-scaled exact values -/

theorem nb45s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 1 =
      ((160 - 16 * nb45sS * nb45sR) / nb45sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb45sA nb45sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb45s_prefix_one_one]
  ring

theorem nb45s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 2 =
      ((160 - 4 * nb45sS + 4 * nb45sS * nb45sR) / nb45sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb45sA nb45sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb45s_prefix_one_two]
  ring

theorem nb45s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 R) 1 =
      ((40 - 8 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb45sA nb45sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb45s_prefix_three_one]
  ring

theorem nb45s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 R) 2 =
      ((40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb45sA nb45sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb45s_prefix_three_two]
  ring

theorem nb45s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 1 3 =
      ((nb45sS + 20 * nb45sS * nb45sR) / nb45sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb45sA nb45sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb45s_suffix_one_one]
  ring

theorem nb45s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 2 3 =
      (5 * nb45sS / nb45sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb45sA nb45sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb45s_suffix_one_two]
  ring

theorem nb45s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 R) 1 3 =
      ((nb45sQ * nb45sR + 10 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb45sA nb45sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb45s_suffix_three_one]
  ring

theorem nb45s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 R) 2 3 =
      (5 * nb45sQ * nb45sR / nb45sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb45sA nb45sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb45s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb45s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 S) 1 <
      roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 1 ↔
    (40 - 8 * nb45sQ * nb45sR * nb45sU) * nb45sDenOne * S <
      (160 - 16 * nb45sS * nb45sR) * nb45sDenThree * R := by
  rw [nb45s_prefix_three_one_mul, nb45s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb45sDenThree_pos nb45sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb45s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 S) 2 <
      roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 2 ↔
    (40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU) *
        nb45sDenOne * S <
      (160 - 4 * nb45sS + 4 * nb45sS * nb45sR) * nb45sDenThree * R := by
  rw [nb45s_prefix_three_two_mul, nb45s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb45sDenThree_pos nb45sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb45s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 1 3 <
      suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 S) 1 3 ↔
    (nb45sS + 20 * nb45sS * nb45sR) * nb45sDenThree * R <
      (nb45sQ * nb45sR + 10 * nb45sQ * nb45sR * nb45sU) *
        nb45sDenOne * S := by
  rw [nb45s_suffix_one_one_mul, nb45s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb45sDenOne_pos nb45sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb45s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 R) 2 3 <
      suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 S) 2 3 ↔
    (5 * nb45sS) * nb45sDenThree * R <
      (5 * nb45sQ * nb45sR) * nb45sDenOne * S := by
  rw [nb45s_suffix_one_two_mul, nb45s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb45sDenOne_pos nb45sDenThree_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Sharp algebraic boundaries -/

theorem nb45sS_lt_three : nb45sS < 3 := by
  have h := nb45sS_sq
  have hp := nb45sS_pos
  nlinarith

theorem nb45sR_lt_two : nb45sR < 2 := by
  have h := nb45sR_sq
  have hp := nb45sR_pos
  nlinarith

theorem nb45sQ_lt_two : nb45sQ < 2 := by
  have h := nb45sQ_sq
  have hp := nb45sQ_pos
  have hs := nb45sS_lt_three
  nlinarith

theorem nb45sU_lt_two : nb45sU < 2 := by
  have h := nb45sU_sq
  have hp := nb45sU_pos
  have hr := nb45sR_lt_two
  nlinarith

theorem nb45sRU_lt_two : nb45sR * nb45sU < 2 := by
  have hR := nb45sR_sq
  have hU := nb45sU_sq
  have hsq : (nb45sR * nb45sU) ^ 2 = 2 * nb45sR := by
    rw [mul_pow, hR, hU]
  have hp : 0 < nb45sR * nb45sU := mul_pos nb45sR_pos nb45sU_pos
  have hlt : (nb45sR * nb45sU) ^ 2 < 4 := by
    rw [hsq]
    linarith [nb45sR_lt_two]
  by_contra h
  have hge2 : 2 ≤ nb45sR * nb45sU := le_of_not_gt h
  have hge : 4 ≤ (nb45sR * nb45sU) ^ 2 := by nlinarith
  linarith

theorem nb45sQR_lt_four : nb45sQ * nb45sR < 4 := by
  calc
    nb45sQ * nb45sR < 2 * nb45sR :=
      mul_lt_mul_of_pos_right nb45sQ_lt_two nb45sR_pos
    _ < 4 := by linarith [nb45sR_lt_two]

theorem nb45sQU_lt_four : nb45sQ * nb45sU < 4 := by
  calc
    nb45sQ * nb45sU < 2 * nb45sU :=
      mul_lt_mul_of_pos_right nb45sQ_lt_two nb45sU_pos
    _ < 4 := by linarith [nb45sU_lt_two]

theorem nb45sQRU_lt_four : nb45sQ * nb45sR * nb45sU < 4 := by
  calc
    nb45sQ * nb45sR * nb45sU = nb45sQ * (nb45sR * nb45sU) := by ring
    _ < 2 * (nb45sR * nb45sU) :=
      mul_lt_mul_of_pos_right nb45sQ_lt_two (mul_pos nb45sR_pos nb45sU_pos)
    _ < 2 * 2 := mul_lt_mul_of_pos_left nb45sRU_lt_two (by norm_num)
    _ = 4 := by norm_num

theorem nb45sSR_lt_six : nb45sS * nb45sR < 6 := by
  calc
    nb45sS * nb45sR < 3 * nb45sR :=
      mul_lt_mul_of_pos_right nb45sS_lt_three nb45sR_pos
    _ < 6 := by linarith [nb45sR_lt_two]

theorem nb45s_prefix_three_one_numerator_pos :
    0 < 40 - 8 * nb45sQ * nb45sR * nb45sU := by
  linarith [nb45sQRU_lt_four]

theorem nb45s_prefix_one_one_numerator_pos :
    0 < 160 - 16 * nb45sS * nb45sR := by
  linarith [nb45sSR_lt_six]

theorem nb45s_prefix_three_two_numerator_pos :
    0 < 40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU := by
  have h := nb45sQRU_lt_four
  have hq : 0 < nb45sQ * nb45sR := mul_pos nb45sQ_pos nb45sR_pos
  have hqpos : 0 < nb45sQ * nb45sR * nb45sU := by
    exact mul_pos hq nb45sU_pos
  have hqr := nb45sQR_lt_four
  linarith

theorem nb45s_prefix_one_two_numerator_pos :
    0 < 160 - 4 * nb45sS + 4 * nb45sS * nb45sR := by
  have hs := nb45sS_lt_three
  have hsr : 0 < nb45sS * nb45sR := mul_pos nb45sS_pos nb45sR_pos
  linarith

theorem nb45s_suffix_one_one_numerator_pos :
    0 < nb45sS + 20 * nb45sS * nb45sR := by
  have hS := nb45sS_pos
  have hR := nb45sR_pos
  positivity

theorem nb45s_suffix_three_one_numerator_pos :
    0 < nb45sQ * nb45sR + 10 * nb45sQ * nb45sR * nb45sU := by
  have hQ := nb45sQ_pos
  have hR := nb45sR_pos
  have hU := nb45sU_pos
  positivity

theorem nb45s_suffix_one_two_numerator_pos :
    0 < 5 * nb45sS := by
  have hS := nb45sS_pos
  positivity

theorem nb45s_suffix_three_two_numerator_pos :
    0 < 5 * nb45sQ * nb45sR := by
  have hQ := nb45sQ_pos
  have hR := nb45sR_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb45sPrefixOneBoundary : ℝ :=
  (40 - 8 * nb45sQ * nb45sR * nb45sU) * nb45sDenOne /
    ((160 - 16 * nb45sS * nb45sR) * nb45sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb45sPrefixTwoBoundary : ℝ :=
  (40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU) * nb45sDenOne /
    ((160 - 4 * nb45sS + 4 * nb45sS * nb45sR) * nb45sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb45sSuffixOneBoundary : ℝ :=
  (nb45sS + 20 * nb45sS * nb45sR) * nb45sDenThree /
    ((nb45sQ * nb45sR + 10 * nb45sQ * nb45sR * nb45sU) * nb45sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb45sSuffixTwoBoundary : ℝ :=
  (5 * nb45sS) * nb45sDenThree /
    ((5 * nb45sQ * nb45sR) * nb45sDenOne)

theorem nb45sPrefixOneBoundary_pos : 0 < nb45sPrefixOneBoundary := by
  unfold nb45sPrefixOneBoundary
  exact div_pos
    (mul_pos nb45s_prefix_three_one_numerator_pos nb45sDenOne_pos)
    (mul_pos nb45s_prefix_one_one_numerator_pos nb45sDenThree_pos)

theorem nb45sPrefixTwoBoundary_pos : 0 < nb45sPrefixTwoBoundary := by
  unfold nb45sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb45s_prefix_three_two_numerator_pos nb45sDenOne_pos)
    (mul_pos nb45s_prefix_one_two_numerator_pos nb45sDenThree_pos)

theorem nb45sSuffixOneBoundary_pos : 0 < nb45sSuffixOneBoundary := by
  unfold nb45sSuffixOneBoundary
  exact div_pos
    (mul_pos nb45s_suffix_one_one_numerator_pos nb45sDenThree_pos)
    (mul_pos nb45s_suffix_three_one_numerator_pos nb45sDenOne_pos)

theorem nb45sSuffixTwoBoundary_pos : 0 < nb45sSuffixTwoBoundary := by
  unfold nb45sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb45s_suffix_one_two_numerator_pos nb45sDenThree_pos)
    (mul_pos nb45s_suffix_three_two_numerator_pos nb45sDenOne_pos)

theorem nb45s_prefix_one_boundary :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 1 =
      roundPrefixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 1 nb45sPrefixOneBoundary) 1 := by
  rw [nb45s_prefix_three_one_mul, nb45s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb45sPrefixOneBoundary
  let A3 : ℝ := 40 - 8 * nb45sQ * nb45sR * nb45sU
  let A1 : ℝ := 160 - 16 * nb45sS * nb45sR
  let D1 : ℝ := nb45sDenOne
  let D3 : ℝ := nb45sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb45s_prefix_one_one_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb45sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb45sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb45s_prefix_two_boundary :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 2 =
      roundPrefixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 1 nb45sPrefixTwoBoundary) 2 := by
  rw [nb45s_prefix_three_two_mul, nb45s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb45sPrefixTwoBoundary
  let A3 : ℝ := 40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU
  let A1 : ℝ := 160 - 4 * nb45sS + 4 * nb45sS * nb45sR
  let D1 : ℝ := nb45sDenOne
  let D3 : ℝ := nb45sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb45s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb45sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb45sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb45s_suffix_one_boundary :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 1 3 =
      suffixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 3 nb45sSuffixOneBoundary) 1 3 := by
  rw [nb45s_suffix_one_one_mul, nb45s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb45sSuffixOneBoundary
  field_simp [ne_of_gt nb45sDenOne_pos, ne_of_gt nb45sDenThree_pos,
    ne_of_gt nb45s_suffix_three_one_numerator_pos]

theorem nb45s_suffix_two_boundary :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 2 3 =
      suffixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 3 nb45sSuffixTwoBoundary) 2 3 := by
  rw [nb45s_suffix_one_two_mul, nb45s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb45sSuffixTwoBoundary
  field_simp [ne_of_gt nb45sDenOne_pos, ne_of_gt nb45sDenThree_pos,
    ne_of_gt nb45s_suffix_three_two_numerator_pos]

/-! ### Boundary and reversal witnesses -/

theorem nb45s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 1 =
      roundPrefixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 1 nb45sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 1 <
        roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 1 ∧
      roundPrefixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 1 (nb45sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 1) := by
  refine ⟨nb45s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb45s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb45s_prefix_one_boundary
    rw [nb45s_prefix_three_one_mul, nb45s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb45s_prefix_one_one_mul, nb45s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (40 - 8 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree :=
      div_pos nb45s_prefix_three_one_numerator_pos nb45sDenThree_pos
    calc
      ((160 - 16 * nb45sS * nb45sR) / nb45sDenOne) * (nb45sPrefixOneBoundary / 2) =
          (((160 - 16 * nb45sS * nb45sR) / nb45sDenOne) * nb45sPrefixOneBoundary) / 2 := by ring
      _ = ((40 - 8 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree) / 2 := by rw [← hb]
      _ < (40 - 8 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree := by linarith

theorem nb45s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 2 =
      roundPrefixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 1 nb45sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 2 <
        roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 2 ∧
      roundPrefixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 1 (nb45sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 2) := by
  refine ⟨nb45s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb45s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb45s_prefix_two_boundary
    rw [nb45s_prefix_three_two_mul, nb45s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb45s_prefix_one_two_mul, nb45s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU) /
        nb45sDenThree :=
      div_pos nb45s_prefix_three_two_numerator_pos nb45sDenThree_pos
    calc
      ((160 - 4 * nb45sS + 4 * nb45sS * nb45sR) / nb45sDenOne) *
          (nb45sPrefixTwoBoundary / 2) =
        (((160 - 4 * nb45sS + 4 * nb45sS * nb45sR) / nb45sDenOne) *
          nb45sPrefixTwoBoundary) / 2 := by ring
      _ = ((40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU) /
          nb45sDenThree) / 2 := by rw [← hb]
      _ < (40 - 4 * nb45sQ * nb45sR + 2 * nb45sQ * nb45sR * nb45sU) /
          nb45sDenThree := by linarith

theorem nb45s_suffix_one_boundary_and_reversal :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 1 3 =
      suffixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 3 nb45sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 1 3 <
        suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 1 3 ∧
      suffixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 3 (nb45sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 1 3) := by
  refine ⟨nb45s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb45s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb45s_suffix_one_boundary
    rw [nb45s_suffix_one_one_mul, nb45s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb45s_suffix_three_one_mul, nb45s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (nb45sS + 20 * nb45sS * nb45sR) / nb45sDenOne :=
      div_pos nb45s_suffix_one_one_numerator_pos nb45sDenOne_pos
    calc
      ((nb45sQ * nb45sR + 10 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree) *
          (nb45sSuffixOneBoundary / 2) =
        (((nb45sQ * nb45sR + 10 * nb45sQ * nb45sR * nb45sU) / nb45sDenThree) *
          nb45sSuffixOneBoundary) / 2 := by ring
      _ = ((nb45sS + 20 * nb45sS * nb45sR) / nb45sDenOne) / 2 := by rw [← hb]
      _ < (nb45sS + 20 * nb45sS * nb45sR) / nb45sDenOne := by linarith

theorem nb45s_suffix_two_boundary_and_reversal :
    suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 2 3 =
      suffixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 3 nb45sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 2 3 <
        suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 3 1) 2 3 ∧
      suffixUse nb45sA
        (roundOptimalPlan 3 nb45sA nb45sG 3 (nb45sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb45sA (roundOptimalPlan 3 nb45sA nb45sG 1 1) 2 3) := by
  refine ⟨nb45s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb45s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb45s_suffix_two_boundary
    rw [nb45s_suffix_one_two_mul, nb45s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb45s_suffix_three_two_mul, nb45s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (5 * nb45sS) / nb45sDenOne :=
      div_pos nb45s_suffix_one_two_numerator_pos nb45sDenOne_pos
    calc
      (5 * nb45sQ * nb45sR / nb45sDenThree) * (nb45sSuffixTwoBoundary / 2) =
          ((5 * nb45sQ * nb45sR / nb45sDenThree) * nb45sSuffixTwoBoundary) / 2 := by ring
      _ = ((5 * nb45sS) / nb45sDenOne) / 2 := by rw [← hb]
      _ < (5 * nb45sS) / nb45sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaFourFifthsThirtySecondGeneral
