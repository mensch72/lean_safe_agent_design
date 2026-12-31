import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 8/9`, `g = 1/18`

On the non-balanced three-round slice `a = 8/9`, `g = 1/18`, the
first-interior base is `1/2` and the geometric base is `1/18`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` the values are quadratic (`s = √2`), and at `θ = 3`
they involve the fourth root `q = √s` and `t = √3`; specifically at `θ = 1`
we get `k = s/6`, `c0 = s/2`, `D = (55 + 3s)/54`, while at `θ = 3` we get
`k = q^3 t/6`, `c0 = q^3/2`, `D = (54 + 3q^3 + q^2 t)/54`.  The resulting
exact cross-theta-stock thresholds are proved as if-and-only-if inequalities.
-/

namespace SafeAgents.TwoRates.CrossThetaEightNinthsEighteenthGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb89sA : ℝ := 8 / 9

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb89sG : ℝ := 1 / 18

theorem nb89sA_pos : 0 < nb89sA := by norm_num [nb89sA]

theorem nb89sA_lt_one : nb89sA < 1 := by norm_num [nb89sA]

theorem nb89sG_pos : 0 < nb89sG := by norm_num [nb89sG]

theorem nb89sG_lt_one : nb89sG < 1 := by norm_num [nb89sG]

theorem nb89sA_add_nb89sG_lt_one : nb89sA + nb89sG < 1 := by norm_num [nb89sA, nb89sG]

/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb89s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb89sA + nb89sG * nb89sA ^ (θ + 1) < 1 := by
  have hpow : nb89sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb89sA_pos.le nb89sA_lt_one (by linarith)
  have hmul : nb89sG * nb89sA ^ (θ + 1) < nb89sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb89sG_pos
  linarith [nb89sA_add_nb89sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb89s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb89sA nb89sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb89s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb89s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb89sA nb89sG θ R = roundCandV 3 nb89sA nb89sG θ R := by
  unfold roundOptimalPlan
  rw [nb89s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb89sA nb89sG θ R nb89sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb89s_roundD_three (θ : ℝ) :
    roundD 3 nb89sA nb89sG θ =
      1 + (1 - nb89sA) * roundC0 nb89sA nb89sG θ * (1 + roundK nb89sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb89sA]

/-- The base of the first-interior ratio is `5/32`. -/
theorem nb89s_roundC0_base : nb89sG / (1 - nb89sA) = 1 / 2 := by
  norm_num [nb89sA, nb89sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb89s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb89sG θ < roundK nb89sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb89sG_pos nb89sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb89s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb89sA nb89sG θ < roundC0 nb89sA nb89sG θ' := by
  unfold roundC0
  rw [nb89s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb89s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb89sA nb89sG θ < 1 := by
  unfold roundC0
  rw [nb89s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb89s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb89sA nb89sG θ < roundD 3 nb89sA nb89sG θ' := by
  rw [nb89s_roundD_three, nb89s_roundD_three]
  have hc := nb89s_roundC0_strictMono hθ hθθ'
  have hk := nb89s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb89sA nb89sG θ' :=
    roundC0_pos (a := nb89sA) (g := nb89sG) (θ := θ') nb89sA_lt_one nb89sG_pos
  have hkpos : 0 < roundK nb89sG θ := roundK_pos (g := nb89sG) (θ := θ) nb89sG_pos
  have hx : 0 < 1 - nb89sA := by linarith [nb89sA_lt_one]
  have ha : roundC0 nb89sA nb89sG θ * (1 + roundK nb89sG θ) <
      roundC0 nb89sA nb89sG θ' * (1 + roundK nb89sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb89sA nb89sG θ' * (1 + roundK nb89sG θ) <
      roundC0 nb89sA nb89sG θ' * (1 + roundK nb89sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb89sG θ < 1 + roundK nb89sG θ') hc'pos
  have h1 : roundC0 nb89sA nb89sG θ * (1 + roundK nb89sG θ) <
      roundC0 nb89sA nb89sG θ' * (1 + roundK nb89sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb89s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb89sA nb89sG θ * roundK nb89sG θ <
      roundC0 nb89sA nb89sG θ' * roundK nb89sG θ' := by
  have hc := nb89s_roundC0_strictMono hθ hθθ'
  have hk := nb89s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb89sG θ := roundK_pos (g := nb89sG) (θ := θ) nb89sG_pos
  have hc'pos : 0 < roundC0 nb89sA nb89sG θ' :=
    roundC0_pos (a := nb89sA) (g := nb89sG) (θ := θ') nb89sA_lt_one nb89sG_pos
  have h1 : roundC0 nb89sA nb89sG θ * roundK nb89sG θ <
      roundC0 nb89sA nb89sG θ' * roundK nb89sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb89sA nb89sG θ' * roundK nb89sG θ <
      roundC0 nb89sA nb89sG θ' * roundK nb89sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb89s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb89sA nb89sG θ * roundK nb89sG θ / roundD 3 nb89sA nb89sG θ <
      roundC0 nb89sA nb89sG θ' * roundK nb89sG θ' / roundD 3 nb89sA nb89sG θ' := by
  set c0 := roundC0 nb89sA nb89sG θ
  set c0' := roundC0 nb89sA nb89sG θ'
  set k := roundK nb89sG θ
  set k' := roundK nb89sG θ'
  set D := roundD 3 nb89sA nb89sG θ
  set D' := roundD 3 nb89sA nb89sG θ'
  have hDpos : 0 < D := roundD_pos nb89sA_pos nb89sA_lt_one nb89sG_pos
  have hD'pos : 0 < D' := roundD_pos nb89sA_pos nb89sA_lt_one nb89sG_pos
  have hD : D = 1 + (1 - nb89sA) * c0 * (1 + k) := nb89s_roundD_three θ
  have hD' : D' = 1 + (1 - nb89sA) * c0' * (1 + k') := nb89s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb89s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb89sA_lt_one nb89sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb89sA_lt_one nb89sG_pos
  have hk : k < k' := nb89s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb89sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb89sA := by linarith [nb89sA_lt_one]
  have hprodpos : 0 < (1 - nb89sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt

/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb89s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 0 =
      (R / roundD 3 nb89sA nb89sG θ) * (1 - nb89sA * roundC0 nb89sA nb89sG θ) := by
  rw [nb89s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb89sA) (g := nb89sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb89sA) (g := nb89sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb89s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 =
      (R / roundD 3 nb89sA nb89sG θ) * roundC0 nb89sA nb89sG θ *
        (1 - nb89sA * roundK nb89sG θ) := by
  rw [nb89s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb89sA) (g := nb89sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb89sA) (g := nb89sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb89s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 =
      (R / roundD 3 nb89sA nb89sG θ) * roundC0 nb89sA nb89sG θ * roundK nb89sG θ := by
  rw [nb89s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb89sA) (g := nb89sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb89sA nb89sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb89s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 =
      R * ((1 - nb89sA * roundC0 nb89sA nb89sG θ) / roundD 3 nb89sA nb89sG θ) := by
  have h := nb89s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 =
      roundUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb89s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 =
      R * (1 - roundC0 nb89sA nb89sG θ * roundK nb89sG θ / roundD 3 nb89sA nb89sG θ) := by
  have h0 := nb89s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb89s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 =
      roundUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 0 +
        roundUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb89sA nb89sG θ
  set k := roundK nb89sG θ
  set D := roundD 3 nb89sA nb89sG θ
  have hDpos : 0 < D := roundD_pos nb89sA_pos nb89sA_lt_one nb89sG_pos
  have hD : D = 1 + (1 - nb89sA) * c0 * (1 + k) := nb89s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb89sA_lt_one nb89sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb89sG) (θ := θ) nb89sG_pos
  have hden : (9 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb89s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ 1) 1 3 =
      roundC0 nb89sA nb89sG θ * (1 + (1 - nb89sA) * roundK nb89sG θ) /
        roundD 3 nb89sA nb89sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb89sA_pos nb89sA_lt_one nb89sG_pos nb89sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb89s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb89sA nb89sG θ
  set k := roundK nb89sG θ
  set D := roundD 3 nb89sA nb89sG θ
  have hDpos : 0 < D := roundD_pos nb89sA_pos nb89sA_lt_one nb89sG_pos
  have hD : D = 1 + (1 - nb89sA) * c0 * (1 + k) := nb89s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb89sA_lt_one nb89sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb89sG) (θ := θ) nb89sG_pos
  have hden : (9 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb89s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ 1) 2 3 =
      roundC0 nb89sA nb89sG θ * roundK nb89sG θ / roundD 3 nb89sA nb89sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb89sA_pos nb89sA_lt_one nb89sG_pos nb89sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb89s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb89s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 3 =
      R * (roundC0 nb89sA nb89sG θ * (1 + (1 - nb89sA) * roundK nb89sG θ) /
        roundD 3 nb89sA nb89sG θ) := by
  have hunit := nb89s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb89sA nb89sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb89s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 3 =
      R * (roundC0 nb89sA nb89sG θ * roundK nb89sG θ / roundD 3 nb89sA nb89sG θ) := by
  have hunit := nb89s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb89sA nb89sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb89s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 1 <
      roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb89s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb89s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb89s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb89sA * roundC0 nb89sA nb89sG θ' <
      1 - nb89sA * roundC0 nb89sA nb89sG θ := by
    have hmul : nb89sA * roundC0 nb89sA nb89sG θ < nb89sA * roundC0 nb89sA nb89sG θ' :=
      mul_lt_mul_of_pos_left hc nb89sA_pos
    linarith
  have hApos : 0 < 1 - nb89sA * roundC0 nb89sA nb89sG θ := by
    have hmul : nb89sA * roundC0 nb89sA nb89sG θ < nb89sA := by
      simpa using mul_lt_mul_of_pos_left (nb89s_roundC0_lt_one hθ) nb89sA_pos
    linarith [nb89sA_lt_one]
  have hDpos : 0 < roundD 3 nb89sA nb89sG θ :=
    roundD_pos nb89sA_pos nb89sA_lt_one nb89sG_pos
  have hD'pos : 0 < roundD 3 nb89sA nb89sG θ' :=
    roundD_pos nb89sA_pos nb89sA_lt_one nb89sG_pos
  have hDlt := nb89s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb89sA * roundC0 nb89sA nb89sG θ') / roundD 3 nb89sA nb89sG θ' <
      (1 - nb89sA * roundC0 nb89sA nb89sG θ) / roundD 3 nb89sA nb89sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb89sA * roundC0 nb89sA nb89sG θ') * roundD 3 nb89sA nb89sG θ <
        (1 - nb89sA * roundC0 nb89sA nb89sG θ) * roundD 3 nb89sA nb89sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb89sA * roundC0 nb89sA nb89sG θ) * roundD 3 nb89sA nb89sG θ <
        (1 - nb89sA * roundC0 nb89sA nb89sG θ) * roundD 3 nb89sA nb89sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb89s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 2 <
      roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb89s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb89s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb89s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb89sA nb89sG θ' * roundK nb89sG θ' /
        roundD 3 nb89sA nb89sG θ' <
      1 - roundC0 nb89sA nb89sG θ * roundK nb89sG θ / roundD 3 nb89sA nb89sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb89s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 3 <
      suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb89sA_pos nb89sA_lt_one nb89sG_pos nb89sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb89sA_pos nb89sA_lt_one nb89sG_pos nb89sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb89s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb89s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 3 <
      suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb89s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb89s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb89s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb89s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 1 <
        roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 ∧
      suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 1 3 <
        suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 1 3) ∧
    (roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 2 <
        roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 ∧
      suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 2 3 <
        suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ' R) 2 3) := by
  exact ⟨⟨nb89s_prefix_one_strictAnti hθ hθθ' hR,
      nb89s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb89s_prefix_two_strictAnti hθ hθθ' hR,
      nb89s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb89s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb89sA_pos nb89sA_lt_one nb89sG_pos nb89sG_lt_one
    hθ hR (by norm_num)



/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √2`. -/
noncomputable abbrev nb89sS : ℝ := Real.sqrt 2

/-- The fourth-root coordinate `q = √s = 2^(1/4)`. -/
noncomputable abbrev nb89sQ : ℝ := Real.sqrt nb89sS

/-- The square-root coordinate `t = √3`. -/
noncomputable abbrev nb89sT : ℝ := Real.sqrt 3

theorem nb89sS_pos : 0 < nb89sS := Real.sqrt_pos.2 (by norm_num)

theorem nb89sS_sq : nb89sS ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb89sQ_pos : 0 < nb89sQ := Real.sqrt_pos.2 nb89sS_pos

theorem nb89sQ_sq : nb89sQ ^ 2 = nb89sS := Real.sq_sqrt nb89sS_pos.le

theorem nb89sT_pos : 0 < nb89sT := Real.sqrt_pos.2 (by norm_num)

theorem nb89sT_sq : nb89sT ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem nb89sQ_pow_four : nb89sQ ^ 4 = 2 := by
  calc
    nb89sQ ^ 4 = (nb89sQ ^ 2) ^ 2 := by ring
    _ = nb89sS ^ 2 := by rw [nb89sQ_sq]
    _ = 2 := nb89sS_sq

theorem nb89sS_div_six_sq : (nb89sS / 6) ^ 2 = 1 / 18 := by
  calc
    (nb89sS / 6) ^ 2 = nb89sS ^ 2 / 36 := by ring
    _ = 2 / 36 := by rw [nb89sS_sq]
    _ = 1 / 18 := by norm_num

theorem nb89sS_div_two_sq : (nb89sS / 2) ^ 2 = 1 / 2 := by
  calc
    (nb89sS / 2) ^ 2 = nb89sS ^ 2 / 4 := by ring
    _ = 2 / 4 := by rw [nb89sS_sq]
    _ = 1 / 2 := by norm_num

theorem nb89sQ_cube_div_two_pow_four : (nb89sQ ^ 3 / 2) ^ 4 = 1 / 2 := by
  calc
    (nb89sQ ^ 3 / 2) ^ 4 = (nb89sQ ^ 4) ^ 3 / 16 := by ring
    _ = 2 ^ 3 / 16 := by rw [nb89sQ_pow_four]
    _ = 1 / 2 := by norm_num

theorem nb89sQ_cube_mul_T_div_six_pow_four :
    (nb89sQ ^ 3 * nb89sT / 6) ^ 4 = 1 / 18 := by
  have ht4 : nb89sT ^ 4 = 9 := by
    calc
      nb89sT ^ 4 = (nb89sT ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [nb89sT_sq]
      _ = 9 := by norm_num
  calc
    (nb89sQ ^ 3 * nb89sT / 6) ^ 4 = (nb89sQ ^ 4) ^ 3 * nb89sT ^ 4 / 6 ^ 4 := by ring
    _ = 2 ^ 3 * 9 / 6 ^ 4 := by rw [nb89sQ_pow_four, ht4]
    _ = 1 / 18 := by norm_num

theorem nb89s_k_one : roundK nb89sG 1 = nb89sS / 6 := by
  unfold roundK
  rw [show nb89sG = 1 / 18 by norm_num [nb89sG]]
  convert (Real.pow_rpow_inv_natCast (x := (nb89sS / 6 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb89sS_div_six_sq]

theorem nb89s_c0_one : roundC0 nb89sA nb89sG 1 = nb89sS / 2 := by
  unfold roundC0
  rw [nb89s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb89sS / 2 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb89sS_div_two_sq]

theorem nb89s_k_three : roundK nb89sG 3 = nb89sQ ^ 3 * nb89sT / 6 := by
  unfold roundK
  rw [show nb89sG = 1 / 18 by norm_num [nb89sG]]
  convert (Real.pow_rpow_inv_natCast (x := (nb89sQ ^ 3 * nb89sT / 6 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb89sQ_cube_mul_T_div_six_pow_four]

theorem nb89s_c0_three : roundC0 nb89sA nb89sG 3 = nb89sQ ^ 3 / 2 := by
  unfold roundC0
  rw [nb89s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb89sQ ^ 3 / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb89sQ_cube_div_two_pow_four]

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb89sDenOne : ℝ := 55 + 3 * nb89sS

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb89sDenThree : ℝ := 54 + 3 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT

theorem nb89sDenOne_pos : 0 < nb89sDenOne := by
  unfold nb89sDenOne
  have hS := nb89sS_pos
  positivity

theorem nb89sDenThree_pos : 0 < nb89sDenThree := by
  unfold nb89sDenThree
  have hQ := nb89sQ_pos
  have hQ2 : 0 < nb89sQ ^ 2 := by positivity
  have hQ3 : 0 < nb89sQ ^ 3 := by positivity
  have hT := nb89sT_pos
  positivity

theorem nb89s_D_one : roundD 3 nb89sA nb89sG 1 = nb89sDenOne / 54 := by
  rw [nb89s_roundD_three, nb89s_c0_one, nb89s_k_one]
  unfold nb89sDenOne
  norm_num [nb89sA]
  ring_nf
  rw [nb89sS_sq]
  ring

theorem nb89s_D_three : roundD 3 nb89sA nb89sG 3 = nb89sDenThree / 54 := by
  rw [nb89s_roundD_three, nb89s_c0_three, nb89s_k_three]
  unfold nb89sDenThree
  have hq6 : nb89sQ ^ 6 = 2 * nb89sQ ^ 2 := by
    calc
      nb89sQ ^ 6 = nb89sQ ^ 2 * nb89sQ ^ 4 := by ring
      _ = nb89sQ ^ 2 * 2 := by rw [nb89sQ_pow_four]
      _ = 2 * nb89sQ ^ 2 := by ring
  norm_num [nb89sA]
  ring_nf
  rw [hq6, nb89sQ_sq]
  ring

theorem nb89s_prefix_one_one :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 1 =
      (54 - 24 * nb89sS) / nb89sDenOne := by
  rw [nb89s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb89s_c0_one, nb89s_D_one]
  unfold nb89sDenOne
  field_simp [nb89sA, ne_of_gt nb89sDenOne_pos]
  ring

theorem nb89s_prefix_one_two :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 2 =
      (46 + 3 * nb89sS) / nb89sDenOne := by
  rw [nb89s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb89s_c0_one, nb89s_k_one, nb89s_D_one]
  unfold nb89sDenOne
  field_simp [ne_of_gt nb89sDenOne_pos]
  rw [nb89sS_sq]
  ring

theorem nb89s_suffix_one_one :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 1 3 =
      (1 + 27 * nb89sS) / nb89sDenOne := by
  rw [nb89s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb89s_c0_one, nb89s_k_one, nb89s_D_one]
  unfold nb89sDenOne
  field_simp [nb89sA, ne_of_gt nb89sDenOne_pos]
  ring_nf
  rw [nb89sS_sq]
  ring

theorem nb89s_suffix_one_two :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 2 3 =
      (9 : ℝ) / nb89sDenOne := by
  rw [nb89s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb89s_c0_one, nb89s_k_one, nb89s_D_one]
  unfold nb89sDenOne
  field_simp [ne_of_gt nb89sDenOne_pos]
  rw [nb89sS_sq]
  norm_num

theorem nb89s_prefix_three_one :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 1 =
      (54 - 24 * nb89sQ ^ 3) / nb89sDenThree := by
  rw [nb89s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb89s_c0_three, nb89s_D_three]
  unfold nb89sDenThree
  field_simp [nb89sA, ne_of_gt nb89sDenThree_pos]
  ring

theorem nb89s_prefix_three_two :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 2 =
      (54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT) / nb89sDenThree := by
  rw [nb89s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb89s_c0_three, nb89s_k_three, nb89s_D_three]
  unfold nb89sDenThree
  have hq6 : nb89sQ ^ 6 = 2 * nb89sQ ^ 2 := by
    calc
      nb89sQ ^ 6 = nb89sQ ^ 2 * nb89sQ ^ 4 := by ring
      _ = nb89sQ ^ 2 * 2 := by rw [nb89sQ_pow_four]
      _ = 2 * nb89sQ ^ 2 := by ring
  field_simp [ne_of_gt nb89sDenThree_pos]
  ring_nf
  rw [hq6]
  ring

theorem nb89s_suffix_three_one :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 1 3 =
      (27 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT) / nb89sDenThree := by
  rw [nb89s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb89s_c0_three, nb89s_k_three, nb89s_D_three]
  unfold nb89sDenThree
  have hq6 : nb89sQ ^ 6 = 2 * nb89sQ ^ 2 := by
    calc
      nb89sQ ^ 6 = nb89sQ ^ 2 * nb89sQ ^ 4 := by ring
      _ = nb89sQ ^ 2 * 2 := by rw [nb89sQ_pow_four]
      _ = 2 * nb89sQ ^ 2 := by ring
  field_simp [nb89sA, ne_of_gt nb89sDenThree_pos]
  ring_nf
  rw [nb89sQ_pow_four]
  ring

theorem nb89s_suffix_three_two :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 2 3 =
      (9 * nb89sQ ^ 2 * nb89sT) / nb89sDenThree := by
  rw [nb89s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb89s_c0_three, nb89s_k_three, nb89s_D_three]
  unfold nb89sDenThree
  have hq6 : nb89sQ ^ 6 = 2 * nb89sQ ^ 2 := by
    calc
      nb89sQ ^ 6 = nb89sQ ^ 2 * nb89sQ ^ 4 := by ring
      _ = nb89sQ ^ 2 * 2 := by rw [nb89sQ_pow_four]
      _ = 2 * nb89sQ ^ 2 := by ring
  field_simp [ne_of_gt nb89sDenThree_pos]
  ring_nf
  rw [nb89sQ_pow_four]
  norm_num


/-! ### Stock-scaled exact values -/

theorem nb89s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 1 =
      ((54 - 24 * nb89sS) / nb89sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb89sA nb89sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb89s_prefix_one_one]
  ring

theorem nb89s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 2 =
      ((46 + 3 * nb89sS) / nb89sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb89sA nb89sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb89s_prefix_one_two]
  ring

theorem nb89s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 R) 1 =
      ((54 - 24 * nb89sQ ^ 3) / nb89sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb89sA nb89sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb89s_prefix_three_one]
  ring

theorem nb89s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 R) 2 =
      ((54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT) / nb89sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb89sA nb89sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb89s_prefix_three_two]
  ring

theorem nb89s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 1 3 =
      ((1 + 27 * nb89sS) / nb89sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb89sA nb89sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb89s_suffix_one_one]
  ring

theorem nb89s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 2 3 =
      ((9 : ℝ) / nb89sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb89sA nb89sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb89s_suffix_one_two]
  ring

theorem nb89s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 R) 1 3 =
      ((27 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT) / nb89sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb89sA nb89sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb89s_suffix_three_one]
  ring

theorem nb89s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 R) 2 3 =
      ((9 * nb89sQ ^ 2 * nb89sT) / nb89sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb89sA nb89sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb89s_suffix_three_two]
  ring


/-! ### Sharp cross-theta-stock thresholds -/

theorem nb89s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 S) 1 <
      roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 1 ↔
    (54 - 24 * nb89sQ ^ 3) * nb89sDenOne * S <
      (54 - 24 * nb89sS) * nb89sDenThree * R := by
  rw [nb89s_prefix_three_one_mul, nb89s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb89sDenThree_pos nb89sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb89s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 S) 2 <
      roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 2 ↔
    (54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT) * nb89sDenOne * S <
      (46 + 3 * nb89sS) * nb89sDenThree * R := by
  rw [nb89s_prefix_three_two_mul, nb89s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb89sDenThree_pos nb89sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb89s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 1 3 <
      suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 S) 1 3 ↔
    (1 + 27 * nb89sS) * nb89sDenThree * R <
      (27 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT) * nb89sDenOne * S := by
  rw [nb89s_suffix_one_one_mul, nb89s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb89sDenOne_pos nb89sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb89s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 R) 2 3 <
      suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 S) 2 3 ↔
    9 * nb89sDenThree * R <
      (9 * nb89sQ ^ 2 * nb89sT) * nb89sDenOne * S := by
  rw [nb89s_suffix_one_two_mul, nb89s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb89sDenOne_pos nb89sDenThree_pos]
  constructor <;> intro h <;> nlinarith


/-! ### Sharp algebraic boundaries -/

theorem nb89sS_lt_two : nb89sS < 2 := by
  nlinarith [nb89sS_pos, nb89sS_sq]

theorem nb89sQ_gt_one : 1 < nb89sQ := by
  have hs : 1 < nb89sS := by nlinarith [nb89sS_pos, nb89sS_sq]
  nlinarith [nb89sQ_pos, nb89sQ_sq]

theorem nb89sQ_cube_lt_two : nb89sQ ^ 3 < 2 := by
  have hprod : 0 < nb89sQ ^ 3 * (nb89sQ - 1) :=
    mul_pos (pow_pos nb89sQ_pos 3) (by linarith [nb89sQ_gt_one])
  nlinarith [nb89sQ_pow_four]

theorem nb89sQ_sq_lt_two : nb89sQ ^ 2 < 2 := by
  rw [nb89sQ_sq]
  exact nb89sS_lt_two

theorem nb89sT_lt_two : nb89sT < 2 := by
  nlinarith [nb89sT_pos, nb89sT_sq]

theorem nb89sQ_sq_mul_T_lt_four : nb89sQ ^ 2 * nb89sT < 4 := by
  calc
    nb89sQ ^ 2 * nb89sT < 2 * nb89sT :=
      mul_lt_mul_of_pos_right nb89sQ_sq_lt_two nb89sT_pos
    _ < 2 * 2 := mul_lt_mul_of_pos_left nb89sT_lt_two (by norm_num)
    _ = 4 := by norm_num

theorem nb89s_prefix_three_one_numerator_pos :
    0 < 54 - 24 * nb89sQ ^ 3 := by
  linarith [nb89sQ_cube_lt_two]

theorem nb89s_prefix_one_one_numerator_pos :
    0 < 54 - 24 * nb89sS := by
  linarith [nb89sS_lt_two]

theorem nb89s_prefix_three_two_numerator_pos :
    0 < 54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT := by
  have hq3 : 0 < nb89sQ ^ 3 := pow_pos nb89sQ_pos 3
  linarith [nb89sQ_sq_mul_T_lt_four]

theorem nb89s_prefix_one_two_numerator_pos :
    0 < 46 + 3 * nb89sS := by
  have hS := nb89sS_pos
  positivity

theorem nb89s_suffix_one_one_numerator_pos :
    0 < 1 + 27 * nb89sS := by
  have hS := nb89sS_pos
  positivity

theorem nb89s_suffix_three_one_numerator_pos :
    0 < 27 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT := by
  have hQ := nb89sQ_pos
  have hT := nb89sT_pos
  positivity

theorem nb89s_suffix_one_two_numerator_pos : (0 : ℝ) < 9 := by norm_num

theorem nb89s_suffix_three_two_numerator_pos :
    0 < 9 * nb89sQ ^ 2 * nb89sT := by
  have hQ := nb89sQ_pos
  have hT := nb89sT_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb89sPrefixOneBoundary : ℝ :=
  (54 - 24 * nb89sQ ^ 3) * nb89sDenOne /
    ((54 - 24 * nb89sS) * nb89sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb89sPrefixTwoBoundary : ℝ :=
  (54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT) * nb89sDenOne /
    ((46 + 3 * nb89sS) * nb89sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb89sSuffixOneBoundary : ℝ :=
  (1 + 27 * nb89sS) * nb89sDenThree /
    ((27 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT) * nb89sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb89sSuffixTwoBoundary : ℝ :=
  9 * nb89sDenThree /
    ((9 * nb89sQ ^ 2 * nb89sT) * nb89sDenOne)

theorem nb89sPrefixOneBoundary_pos : 0 < nb89sPrefixOneBoundary := by
  unfold nb89sPrefixOneBoundary
  exact div_pos
    (mul_pos nb89s_prefix_three_one_numerator_pos nb89sDenOne_pos)
    (mul_pos nb89s_prefix_one_one_numerator_pos nb89sDenThree_pos)

theorem nb89sPrefixTwoBoundary_pos : 0 < nb89sPrefixTwoBoundary := by
  unfold nb89sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb89s_prefix_three_two_numerator_pos nb89sDenOne_pos)
    (mul_pos nb89s_prefix_one_two_numerator_pos nb89sDenThree_pos)

theorem nb89sSuffixOneBoundary_pos : 0 < nb89sSuffixOneBoundary := by
  unfold nb89sSuffixOneBoundary
  exact div_pos
    (mul_pos nb89s_suffix_one_one_numerator_pos nb89sDenThree_pos)
    (mul_pos nb89s_suffix_three_one_numerator_pos nb89sDenOne_pos)

theorem nb89sSuffixTwoBoundary_pos : 0 < nb89sSuffixTwoBoundary := by
  unfold nb89sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb89s_suffix_one_two_numerator_pos nb89sDenThree_pos)
    (mul_pos nb89s_suffix_three_two_numerator_pos nb89sDenOne_pos)


theorem nb89s_prefix_one_boundary :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 1 =
      roundPrefixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 1 nb89sPrefixOneBoundary) 1 := by
  rw [nb89s_prefix_three_one_mul, nb89s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb89sPrefixOneBoundary
  let A3 : ℝ := 54 - 24 * nb89sQ ^ 3
  let A1 : ℝ := 54 - 24 * nb89sS
  let D1 : ℝ := nb89sDenOne
  let D3 : ℝ := nb89sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb89s_prefix_one_one_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb89sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb89sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb89s_prefix_two_boundary :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 2 =
      roundPrefixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 1 nb89sPrefixTwoBoundary) 2 := by
  rw [nb89s_prefix_three_two_mul, nb89s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb89sPrefixTwoBoundary
  let A3 : ℝ := 54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT
  let A1 : ℝ := 46 + 3 * nb89sS
  let D1 : ℝ := nb89sDenOne
  let D3 : ℝ := nb89sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb89s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb89sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb89sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb89s_suffix_one_boundary :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 1 3 =
      suffixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 3 nb89sSuffixOneBoundary) 1 3 := by
  rw [nb89s_suffix_one_one_mul, nb89s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb89sSuffixOneBoundary
  field_simp [ne_of_gt nb89sDenOne_pos, ne_of_gt nb89sDenThree_pos,
    ne_of_gt nb89s_suffix_three_one_numerator_pos]

theorem nb89s_suffix_two_boundary :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 2 3 =
      suffixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 3 nb89sSuffixTwoBoundary) 2 3 := by
  rw [nb89s_suffix_one_two_mul, nb89s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb89sSuffixTwoBoundary
  field_simp [ne_of_gt nb89sDenOne_pos, ne_of_gt nb89sDenThree_pos,
    ne_of_gt nb89s_suffix_three_two_numerator_pos]

/-! ### Boundary and reversal witnesses -/

theorem nb89s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 1 =
      roundPrefixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 1 nb89sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 1 <
        roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 1 ∧
      roundPrefixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 1 (nb89sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 1) := by
  refine ⟨nb89s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb89s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb89s_prefix_one_boundary
    rw [nb89s_prefix_three_one_mul, nb89s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb89s_prefix_one_one_mul, nb89s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (54 - 24 * nb89sQ ^ 3) / nb89sDenThree :=
      div_pos nb89s_prefix_three_one_numerator_pos nb89sDenThree_pos
    calc
      ((54 - 24 * nb89sS) / nb89sDenOne) * (nb89sPrefixOneBoundary / 2) =
          (((54 - 24 * nb89sS) / nb89sDenOne) * nb89sPrefixOneBoundary) / 2 := by ring
      _ = ((54 - 24 * nb89sQ ^ 3) / nb89sDenThree) / 2 := by rw [← hb]
      _ < (54 - 24 * nb89sQ ^ 3) / nb89sDenThree := by linarith

theorem nb89s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 2 =
      roundPrefixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 1 nb89sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 2 <
        roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 2 ∧
      roundPrefixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 1 (nb89sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 2) := by
  refine ⟨nb89s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb89s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb89s_prefix_two_boundary
    rw [nb89s_prefix_three_two_mul, nb89s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb89s_prefix_one_two_mul, nb89s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT) /
        nb89sDenThree :=
      div_pos nb89s_prefix_three_two_numerator_pos nb89sDenThree_pos
    calc
      ((46 + 3 * nb89sS) / nb89sDenOne) * (nb89sPrefixTwoBoundary / 2) =
          (((46 + 3 * nb89sS) / nb89sDenOne) * nb89sPrefixTwoBoundary) / 2 := by ring
      _ = ((54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT) /
          nb89sDenThree) / 2 := by rw [← hb]
      _ < (54 + 3 * nb89sQ ^ 3 - 8 * nb89sQ ^ 2 * nb89sT) /
          nb89sDenThree := by linarith

theorem nb89s_suffix_one_boundary_and_reversal :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 1 3 =
      suffixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 3 nb89sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 1 3 <
        suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 1 3 ∧
      suffixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 3 (nb89sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 1 3) := by
  refine ⟨nb89s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb89s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb89s_suffix_one_boundary
    rw [nb89s_suffix_one_one_mul, nb89s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb89s_suffix_three_one_mul, nb89s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (1 + 27 * nb89sS) / nb89sDenOne :=
      div_pos nb89s_suffix_one_one_numerator_pos nb89sDenOne_pos
    calc
      ((27 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT) / nb89sDenThree) *
          (nb89sSuffixOneBoundary / 2) =
        (((27 * nb89sQ ^ 3 + nb89sQ ^ 2 * nb89sT) / nb89sDenThree) *
          nb89sSuffixOneBoundary) / 2 := by ring
      _ = ((1 + 27 * nb89sS) / nb89sDenOne) / 2 := by rw [← hb]
      _ < (1 + 27 * nb89sS) / nb89sDenOne := by linarith

theorem nb89s_suffix_two_boundary_and_reversal :
    suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 2 3 =
      suffixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 3 nb89sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 2 3 <
        suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 3 1) 2 3 ∧
      suffixUse nb89sA
        (roundOptimalPlan 3 nb89sA nb89sG 3 (nb89sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb89sA (roundOptimalPlan 3 nb89sA nb89sG 1 1) 2 3) := by
  refine ⟨nb89s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb89s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb89s_suffix_two_boundary
    rw [nb89s_suffix_one_two_mul, nb89s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb89s_suffix_three_two_mul, nb89s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (9 : ℝ) / nb89sDenOne :=
      div_pos nb89s_suffix_one_two_numerator_pos nb89sDenOne_pos
    calc
      ((9 * nb89sQ ^ 2 * nb89sT) / nb89sDenThree) *
          (nb89sSuffixTwoBoundary / 2) =
        (((9 * nb89sQ ^ 2 * nb89sT) / nb89sDenThree) *
          nb89sSuffixTwoBoundary) / 2 := by ring
      _ = ((9 : ℝ) / nb89sDenOne) / 2 := by rw [← hb]
      _ < (9 : ℝ) / nb89sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaEightNinthsEighteenthGeneral
