import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 5/6`, `g = 1/16`

On the non-balanced three-round slice `a = 5/6`, `g = 1/16`, the
first-interior base is `3/8` and the geometric base is `1/16`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` the values are rational or quadratic (`s = √6`), and at
`θ = 3` they involve the fourth root `q = √s`; specifically at `θ = 1` we get
`k = 1/4`, `c0 = s/4`, `D = (96 + 5s)/96`, while at `θ = 3` we get
`k = 1/2`, `c0 = q/2`, `D = (24 + 3q)/24`.  The resulting exact
cross-theta-stock thresholds are proved as if-and-only-if inequalities.
-/

namespace SafeAgents.TwoRates.CrossThetaFiveSixthsSixteenthGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb56sA : ℝ := 5 / 6

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb56sG : ℝ := 1 / 16

theorem nb56sA_pos : 0 < nb56sA := by norm_num [nb56sA]

theorem nb56sA_lt_one : nb56sA < 1 := by norm_num [nb56sA]

theorem nb56sG_pos : 0 < nb56sG := by norm_num [nb56sG]

theorem nb56sG_lt_one : nb56sG < 1 := by norm_num [nb56sG]

theorem nb56sA_add_nb56sG_lt_one : nb56sA + nb56sG < 1 := by norm_num [nb56sA, nb56sG]

/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb56s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb56sA + nb56sG * nb56sA ^ (θ + 1) < 1 := by
  have hpow : nb56sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb56sA_pos.le nb56sA_lt_one (by linarith)
  have hmul : nb56sG * nb56sA ^ (θ + 1) < nb56sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb56sG_pos
  linarith [nb56sA_add_nb56sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb56s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb56sA nb56sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb56s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb56s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb56sA nb56sG θ R = roundCandV 3 nb56sA nb56sG θ R := by
  unfold roundOptimalPlan
  rw [nb56s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb56sA nb56sG θ R nb56sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb56s_roundD_three (θ : ℝ) :
    roundD 3 nb56sA nb56sG θ =
      1 + (1 - nb56sA) * roundC0 nb56sA nb56sG θ * (1 + roundK nb56sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb56sA]

/-- The base of the first-interior ratio is `5/32`. -/
theorem nb56s_roundC0_base : nb56sG / (1 - nb56sA) = 3 / 8 := by
  norm_num [nb56sA, nb56sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb56s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb56sG θ < roundK nb56sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb56sG_pos nb56sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb56s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb56sA nb56sG θ < roundC0 nb56sA nb56sG θ' := by
  unfold roundC0
  rw [nb56s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 / 8 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb56s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb56sA nb56sG θ < 1 := by
  unfold roundC0
  rw [nb56s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 8)
    (by norm_num : (3 / 8 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb56s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb56sA nb56sG θ < roundD 3 nb56sA nb56sG θ' := by
  rw [nb56s_roundD_three, nb56s_roundD_three]
  have hc := nb56s_roundC0_strictMono hθ hθθ'
  have hk := nb56s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb56sA nb56sG θ' :=
    roundC0_pos (a := nb56sA) (g := nb56sG) (θ := θ') nb56sA_lt_one nb56sG_pos
  have hkpos : 0 < roundK nb56sG θ := roundK_pos (g := nb56sG) (θ := θ) nb56sG_pos
  have hx : 0 < 1 - nb56sA := by linarith [nb56sA_lt_one]
  have ha : roundC0 nb56sA nb56sG θ * (1 + roundK nb56sG θ) <
      roundC0 nb56sA nb56sG θ' * (1 + roundK nb56sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb56sA nb56sG θ' * (1 + roundK nb56sG θ) <
      roundC0 nb56sA nb56sG θ' * (1 + roundK nb56sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb56sG θ < 1 + roundK nb56sG θ') hc'pos
  have h1 : roundC0 nb56sA nb56sG θ * (1 + roundK nb56sG θ) <
      roundC0 nb56sA nb56sG θ' * (1 + roundK nb56sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb56s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb56sA nb56sG θ * roundK nb56sG θ <
      roundC0 nb56sA nb56sG θ' * roundK nb56sG θ' := by
  have hc := nb56s_roundC0_strictMono hθ hθθ'
  have hk := nb56s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb56sG θ := roundK_pos (g := nb56sG) (θ := θ) nb56sG_pos
  have hc'pos : 0 < roundC0 nb56sA nb56sG θ' :=
    roundC0_pos (a := nb56sA) (g := nb56sG) (θ := θ') nb56sA_lt_one nb56sG_pos
  have h1 : roundC0 nb56sA nb56sG θ * roundK nb56sG θ <
      roundC0 nb56sA nb56sG θ' * roundK nb56sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb56sA nb56sG θ' * roundK nb56sG θ <
      roundC0 nb56sA nb56sG θ' * roundK nb56sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb56s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb56sA nb56sG θ * roundK nb56sG θ / roundD 3 nb56sA nb56sG θ <
      roundC0 nb56sA nb56sG θ' * roundK nb56sG θ' / roundD 3 nb56sA nb56sG θ' := by
  set c0 := roundC0 nb56sA nb56sG θ
  set c0' := roundC0 nb56sA nb56sG θ'
  set k := roundK nb56sG θ
  set k' := roundK nb56sG θ'
  set D := roundD 3 nb56sA nb56sG θ
  set D' := roundD 3 nb56sA nb56sG θ'
  have hDpos : 0 < D := roundD_pos nb56sA_pos nb56sA_lt_one nb56sG_pos
  have hD'pos : 0 < D' := roundD_pos nb56sA_pos nb56sA_lt_one nb56sG_pos
  have hD : D = 1 + (1 - nb56sA) * c0 * (1 + k) := nb56s_roundD_three θ
  have hD' : D' = 1 + (1 - nb56sA) * c0' * (1 + k') := nb56s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb56s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb56sA_lt_one nb56sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb56sA_lt_one nb56sG_pos
  have hk : k < k' := nb56s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb56sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb56sA := by linarith [nb56sA_lt_one]
  have hprodpos : 0 < (1 - nb56sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt

/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb56s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 0 =
      (R / roundD 3 nb56sA nb56sG θ) * (1 - nb56sA * roundC0 nb56sA nb56sG θ) := by
  rw [nb56s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb56sA) (g := nb56sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb56sA) (g := nb56sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb56s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 =
      (R / roundD 3 nb56sA nb56sG θ) * roundC0 nb56sA nb56sG θ *
        (1 - nb56sA * roundK nb56sG θ) := by
  rw [nb56s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb56sA) (g := nb56sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb56sA) (g := nb56sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb56s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 =
      (R / roundD 3 nb56sA nb56sG θ) * roundC0 nb56sA nb56sG θ * roundK nb56sG θ := by
  rw [nb56s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb56sA) (g := nb56sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb56sA nb56sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb56s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 =
      R * ((1 - nb56sA * roundC0 nb56sA nb56sG θ) / roundD 3 nb56sA nb56sG θ) := by
  have h := nb56s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 =
      roundUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb56s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 =
      R * (1 - roundC0 nb56sA nb56sG θ * roundK nb56sG θ / roundD 3 nb56sA nb56sG θ) := by
  have h0 := nb56s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb56s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 =
      roundUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 0 +
        roundUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb56sA nb56sG θ
  set k := roundK nb56sG θ
  set D := roundD 3 nb56sA nb56sG θ
  have hDpos : 0 < D := roundD_pos nb56sA_pos nb56sA_lt_one nb56sG_pos
  have hD : D = 1 + (1 - nb56sA) * c0 * (1 + k) := nb56s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb56sA_lt_one nb56sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb56sG) (θ := θ) nb56sG_pos
  have hden : (6 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb56s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ 1) 1 3 =
      roundC0 nb56sA nb56sG θ * (1 + (1 - nb56sA) * roundK nb56sG θ) /
        roundD 3 nb56sA nb56sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb56sA_pos nb56sA_lt_one nb56sG_pos nb56sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb56s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb56sA nb56sG θ
  set k := roundK nb56sG θ
  set D := roundD 3 nb56sA nb56sG θ
  have hDpos : 0 < D := roundD_pos nb56sA_pos nb56sA_lt_one nb56sG_pos
  have hD : D = 1 + (1 - nb56sA) * c0 * (1 + k) := nb56s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb56sA_lt_one nb56sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb56sG) (θ := θ) nb56sG_pos
  have hden : (6 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb56s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ 1) 2 3 =
      roundC0 nb56sA nb56sG θ * roundK nb56sG θ / roundD 3 nb56sA nb56sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb56sA_pos nb56sA_lt_one nb56sG_pos nb56sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb56s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb56s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 3 =
      R * (roundC0 nb56sA nb56sG θ * (1 + (1 - nb56sA) * roundK nb56sG θ) /
        roundD 3 nb56sA nb56sG θ) := by
  have hunit := nb56s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb56sA nb56sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb56s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 3 =
      R * (roundC0 nb56sA nb56sG θ * roundK nb56sG θ / roundD 3 nb56sA nb56sG θ) := by
  have hunit := nb56s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb56sA nb56sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb56s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 1 <
      roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb56s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb56s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb56s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb56sA * roundC0 nb56sA nb56sG θ' <
      1 - nb56sA * roundC0 nb56sA nb56sG θ := by
    have hmul : nb56sA * roundC0 nb56sA nb56sG θ < nb56sA * roundC0 nb56sA nb56sG θ' :=
      mul_lt_mul_of_pos_left hc nb56sA_pos
    linarith
  have hApos : 0 < 1 - nb56sA * roundC0 nb56sA nb56sG θ := by
    have hmul : nb56sA * roundC0 nb56sA nb56sG θ < nb56sA := by
      simpa using mul_lt_mul_of_pos_left (nb56s_roundC0_lt_one hθ) nb56sA_pos
    linarith [nb56sA_lt_one]
  have hDpos : 0 < roundD 3 nb56sA nb56sG θ :=
    roundD_pos nb56sA_pos nb56sA_lt_one nb56sG_pos
  have hD'pos : 0 < roundD 3 nb56sA nb56sG θ' :=
    roundD_pos nb56sA_pos nb56sA_lt_one nb56sG_pos
  have hDlt := nb56s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb56sA * roundC0 nb56sA nb56sG θ') / roundD 3 nb56sA nb56sG θ' <
      (1 - nb56sA * roundC0 nb56sA nb56sG θ) / roundD 3 nb56sA nb56sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb56sA * roundC0 nb56sA nb56sG θ') * roundD 3 nb56sA nb56sG θ <
        (1 - nb56sA * roundC0 nb56sA nb56sG θ) * roundD 3 nb56sA nb56sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb56sA * roundC0 nb56sA nb56sG θ) * roundD 3 nb56sA nb56sG θ <
        (1 - nb56sA * roundC0 nb56sA nb56sG θ) * roundD 3 nb56sA nb56sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb56s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 2 <
      roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb56s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb56s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb56s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb56sA nb56sG θ' * roundK nb56sG θ' /
        roundD 3 nb56sA nb56sG θ' <
      1 - roundC0 nb56sA nb56sG θ * roundK nb56sG θ / roundD 3 nb56sA nb56sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb56s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 3 <
      suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb56sA_pos nb56sA_lt_one nb56sG_pos nb56sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb56sA_pos nb56sA_lt_one nb56sG_pos nb56sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb56s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb56s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 3 <
      suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb56s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb56s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb56s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb56s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 1 <
        roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 ∧
      suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 1 3 <
        suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 1 3) ∧
    (roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 2 <
        roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 ∧
      suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 2 3 <
        suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ' R) 2 3) := by
  exact ⟨⟨nb56s_prefix_one_strictAnti hθ hθθ' hR,
      nb56s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb56s_prefix_two_strictAnti hθ hθθ' hR,
      nb56s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb56s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb56sA_pos nb56sA_lt_one nb56sG_pos nb56sG_lt_one
    hθ hR (by norm_num)

/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √6`. -/
noncomputable abbrev nb56sS : ℝ := Real.sqrt 6

/-- The fourth-root coordinate `q = √s`. -/
noncomputable abbrev nb56sQ : ℝ := Real.sqrt nb56sS

theorem nb56sS_pos : 0 < nb56sS := Real.sqrt_pos.2 (by norm_num)

theorem nb56sS_sq : nb56sS ^ 2 = 6 := Real.sq_sqrt (by norm_num)

theorem nb56sQ_pos : 0 < nb56sQ := Real.sqrt_pos.2 nb56sS_pos

theorem nb56sQ_sq : nb56sQ ^ 2 = nb56sS := Real.sq_sqrt nb56sS_pos.le

theorem nb56sS_div_four_sq : (nb56sS / 4) ^ 2 = 3 / 8 := by
  calc
    (nb56sS / 4) ^ 2 = nb56sS ^ 2 / 16 := by ring
    _ = 6 / 16 := by rw [nb56sS_sq]
    _ = 3 / 8 := by norm_num

theorem nb56sQ_div_two_pow_four : (nb56sQ / 2) ^ 4 = 3 / 8 := by
  have hQ := nb56sQ_sq
  have hS := nb56sS_sq
  have hQ2 : (nb56sQ ^ 2) ^ 2 = 6 := by rw [hQ, hS]
  calc
    (nb56sQ / 2) ^ 4 = (nb56sQ ^ 2) ^ 2 / 16 := by ring
    _ = 6 / 16 := by rw [hQ2]
    _ = 3 / 8 := by norm_num

theorem nb56s_k_one : roundK nb56sG 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [show nb56sG = 1 / 16 by norm_num [nb56sG]]
  norm_num

theorem nb56s_c0_one : roundC0 nb56sA nb56sG 1 = nb56sS / 4 := by
  unfold roundC0
  rw [nb56s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb56sS / 4 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [← nb56sS_div_four_sq]
  norm_num

theorem nb56s_k_three : roundK nb56sG 3 = 1 / 2 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [show nb56sG = 1 / 16 by norm_num [nb56sG]]
  norm_num

theorem nb56s_c0_three : roundC0 nb56sA nb56sG 3 = nb56sQ / 2 := by
  unfold roundC0
  rw [nb56s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb56sQ / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [← nb56sQ_div_two_pow_four]
  norm_num

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb56sDenOne : ℝ := 96 + 5 * nb56sS

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb56sDenThree : ℝ := 24 + 3 * nb56sQ

theorem nb56sDenOne_pos : 0 < nb56sDenOne := by
  unfold nb56sDenOne
  have hS := nb56sS_pos
  positivity

theorem nb56sDenThree_pos : 0 < nb56sDenThree := by
  unfold nb56sDenThree
  have hQ := nb56sQ_pos
  positivity

theorem nb56s_D_one : roundD 3 nb56sA nb56sG 1 = nb56sDenOne / 96 := by
  rw [nb56s_roundD_three, nb56s_c0_one, nb56s_k_one]
  unfold nb56sDenOne
  norm_num [nb56sA]
  ring

theorem nb56s_D_three : roundD 3 nb56sA nb56sG 3 = nb56sDenThree / 24 := by
  rw [nb56s_roundD_three, nb56s_c0_three, nb56s_k_three]
  unfold nb56sDenThree
  norm_num [nb56sA]
  ring

theorem nb56s_prefix_one_one :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 1 =
      (96 - 20 * nb56sS) / nb56sDenOne := by
  rw [nb56s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb56s_c0_one, nb56s_D_one]
  unfold nb56sDenOne
  field_simp [nb56sA, ne_of_gt nb56sDenOne_pos]
  ring

theorem nb56s_prefix_one_two :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 2 =
      (96 - nb56sS) / nb56sDenOne := by
  rw [nb56s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb56s_c0_one, nb56s_k_one, nb56s_D_one]
  unfold nb56sDenOne
  field_simp [ne_of_gt nb56sDenOne_pos]
  ring

theorem nb56s_suffix_one_one :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 1 3 =
      (25 * nb56sS) / nb56sDenOne := by
  rw [nb56s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb56s_c0_one, nb56s_k_one, nb56s_D_one]
  unfold nb56sDenOne
  field_simp [nb56sA, ne_of_gt nb56sDenOne_pos]
  ring

theorem nb56s_suffix_one_two :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 2 3 =
      (6 * nb56sS) / nb56sDenOne := by
  rw [nb56s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb56s_c0_one, nb56s_k_one, nb56s_D_one]
  unfold nb56sDenOne
  field_simp [ne_of_gt nb56sDenOne_pos]
  ring

theorem nb56s_prefix_three_one :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 1 =
      (24 - 10 * nb56sQ) / nb56sDenThree := by
  rw [nb56s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb56s_c0_three, nb56s_D_three]
  unfold nb56sDenThree
  field_simp [nb56sA, ne_of_gt nb56sDenThree_pos]
  ring

theorem nb56s_prefix_three_two :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 2 =
      (24 - 3 * nb56sQ) / nb56sDenThree := by
  rw [nb56s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb56s_c0_three, nb56s_k_three, nb56s_D_three]
  unfold nb56sDenThree
  field_simp [ne_of_gt nb56sDenThree_pos]
  ring

theorem nb56s_suffix_three_one :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 1 3 =
      (13 * nb56sQ) / nb56sDenThree := by
  rw [nb56s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb56s_c0_three, nb56s_k_three, nb56s_D_three]
  unfold nb56sDenThree
  field_simp [nb56sA, ne_of_gt nb56sDenThree_pos]
  ring

theorem nb56s_suffix_three_two :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 2 3 =
      (6 * nb56sQ) / nb56sDenThree := by
  rw [nb56s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb56s_c0_three, nb56s_k_three, nb56s_D_three]
  unfold nb56sDenThree
  field_simp [ne_of_gt nb56sDenThree_pos]
  ring

/-! ### Stock-scaled exact values -/

theorem nb56s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 1 =
      ((96 - 20 * nb56sS) / nb56sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb56sA nb56sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb56s_prefix_one_one]
  ring

theorem nb56s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 2 =
      ((96 - nb56sS) / nb56sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb56sA nb56sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb56s_prefix_one_two]
  ring

theorem nb56s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 R) 1 =
      ((24 - 10 * nb56sQ) / nb56sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb56sA nb56sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb56s_prefix_three_one]
  ring

theorem nb56s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 R) 2 =
      ((24 - 3 * nb56sQ) / nb56sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb56sA nb56sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb56s_prefix_three_two]
  ring

theorem nb56s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 1 3 =
      ((25 * nb56sS) / nb56sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb56sA nb56sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb56s_suffix_one_one]
  ring

theorem nb56s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 2 3 =
      ((6 * nb56sS) / nb56sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb56sA nb56sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb56s_suffix_one_two]
  ring

theorem nb56s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 R) 1 3 =
      ((13 * nb56sQ) / nb56sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb56sA nb56sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb56s_suffix_three_one]
  ring

theorem nb56s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 R) 2 3 =
      ((6 * nb56sQ) / nb56sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb56sA nb56sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb56s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb56s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 S) 1 <
      roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 1 ↔
    (24 - 10 * nb56sQ) * nb56sDenOne * S <
      (96 - 20 * nb56sS) * nb56sDenThree * R := by
  rw [nb56s_prefix_three_one_mul, nb56s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb56sDenThree_pos nb56sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb56s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 S) 2 <
      roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 2 ↔
    (24 - 3 * nb56sQ) * nb56sDenOne * S <
      (96 - nb56sS) * nb56sDenThree * R := by
  rw [nb56s_prefix_three_two_mul, nb56s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb56sDenThree_pos nb56sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb56s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 1 3 <
      suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 S) 1 3 ↔
    (25 * nb56sS) * nb56sDenThree * R <
      (13 * nb56sQ) * nb56sDenOne * S := by
  rw [nb56s_suffix_one_one_mul, nb56s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb56sDenOne_pos nb56sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb56s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 R) 2 3 <
      suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 S) 2 3 ↔
    (6 * nb56sS) * nb56sDenThree * R <
      (6 * nb56sQ) * nb56sDenOne * S := by
  rw [nb56s_suffix_one_two_mul, nb56s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb56sDenOne_pos nb56sDenThree_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Sharp algebraic boundaries -/

theorem nb56sS_lt_three : nb56sS < 3 := by
  have h := nb56sS_sq
  have hp := nb56sS_pos
  nlinarith

theorem nb56sQ_lt_two : nb56sQ < 2 := by
  have h := nb56sQ_sq
  have hp := nb56sQ_pos
  have hs := nb56sS_lt_three
  nlinarith

theorem nb56s_prefix_three_one_numerator_pos :
    0 < 24 - 10 * nb56sQ := by
  linarith [nb56sQ_lt_two]

theorem nb56s_prefix_one_one_numerator_pos :
    0 < 96 - 20 * nb56sS := by
  linarith [nb56sS_lt_three]

theorem nb56s_prefix_three_two_numerator_pos :
    0 < 24 - 3 * nb56sQ := by
  linarith [nb56sQ_lt_two]

theorem nb56s_prefix_one_two_numerator_pos :
    0 < 96 - nb56sS := by
  linarith [nb56sS_lt_three]

theorem nb56s_suffix_one_one_numerator_pos :
    0 < 25 * nb56sS := by
  have hS := nb56sS_pos
  positivity

theorem nb56s_suffix_three_one_numerator_pos :
    0 < 13 * nb56sQ := by
  have hQ := nb56sQ_pos
  positivity

theorem nb56s_suffix_one_two_numerator_pos :
    0 < 6 * nb56sS := by
  have hS := nb56sS_pos
  positivity

theorem nb56s_suffix_three_two_numerator_pos :
    0 < 6 * nb56sQ := by
  have hQ := nb56sQ_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb56sPrefixOneBoundary : ℝ :=
  (24 - 10 * nb56sQ) * nb56sDenOne /
    ((96 - 20 * nb56sS) * nb56sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb56sPrefixTwoBoundary : ℝ :=
  (24 - 3 * nb56sQ) * nb56sDenOne /
    ((96 - nb56sS) * nb56sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb56sSuffixOneBoundary : ℝ :=
  (25 * nb56sS) * nb56sDenThree /
    ((13 * nb56sQ) * nb56sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb56sSuffixTwoBoundary : ℝ :=
  (6 * nb56sS) * nb56sDenThree /
    ((6 * nb56sQ) * nb56sDenOne)

theorem nb56sPrefixOneBoundary_pos : 0 < nb56sPrefixOneBoundary := by
  unfold nb56sPrefixOneBoundary
  exact div_pos
    (mul_pos nb56s_prefix_three_one_numerator_pos nb56sDenOne_pos)
    (mul_pos nb56s_prefix_one_one_numerator_pos nb56sDenThree_pos)

theorem nb56sPrefixTwoBoundary_pos : 0 < nb56sPrefixTwoBoundary := by
  unfold nb56sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb56s_prefix_three_two_numerator_pos nb56sDenOne_pos)
    (mul_pos nb56s_prefix_one_two_numerator_pos nb56sDenThree_pos)

theorem nb56sSuffixOneBoundary_pos : 0 < nb56sSuffixOneBoundary := by
  unfold nb56sSuffixOneBoundary
  exact div_pos
    (mul_pos nb56s_suffix_one_one_numerator_pos nb56sDenThree_pos)
    (mul_pos nb56s_suffix_three_one_numerator_pos nb56sDenOne_pos)

theorem nb56sSuffixTwoBoundary_pos : 0 < nb56sSuffixTwoBoundary := by
  unfold nb56sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb56s_suffix_one_two_numerator_pos nb56sDenThree_pos)
    (mul_pos nb56s_suffix_three_two_numerator_pos nb56sDenOne_pos)

theorem nb56s_prefix_one_boundary :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 1 =
      roundPrefixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 1 nb56sPrefixOneBoundary) 1 := by
  rw [nb56s_prefix_three_one_mul, nb56s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb56sPrefixOneBoundary
  let A3 : ℝ := 24 - 10 * nb56sQ
  let A1 : ℝ := 96 - 20 * nb56sS
  let D1 : ℝ := nb56sDenOne
  let D3 : ℝ := nb56sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb56s_prefix_one_one_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb56sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb56sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb56s_prefix_two_boundary :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 2 =
      roundPrefixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 1 nb56sPrefixTwoBoundary) 2 := by
  rw [nb56s_prefix_three_two_mul, nb56s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb56sPrefixTwoBoundary
  let A3 : ℝ := 24 - 3 * nb56sQ
  let A1 : ℝ := 96 - nb56sS
  let D1 : ℝ := nb56sDenOne
  let D3 : ℝ := nb56sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb56s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb56sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb56sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb56s_suffix_one_boundary :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 1 3 =
      suffixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 3 nb56sSuffixOneBoundary) 1 3 := by
  rw [nb56s_suffix_one_one_mul, nb56s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb56sSuffixOneBoundary
  field_simp [ne_of_gt nb56sDenOne_pos, ne_of_gt nb56sDenThree_pos,
    ne_of_gt nb56s_suffix_three_one_numerator_pos]

theorem nb56s_suffix_two_boundary :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 2 3 =
      suffixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 3 nb56sSuffixTwoBoundary) 2 3 := by
  rw [nb56s_suffix_one_two_mul, nb56s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb56sSuffixTwoBoundary
  field_simp [ne_of_gt nb56sDenOne_pos, ne_of_gt nb56sDenThree_pos,
    ne_of_gt nb56s_suffix_three_two_numerator_pos]

/-! ### Boundary and reversal witnesses -/

theorem nb56s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 1 =
      roundPrefixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 1 nb56sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 1 <
        roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 1 ∧
      roundPrefixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 1 (nb56sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 1) := by
  refine ⟨nb56s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb56s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb56s_prefix_one_boundary
    rw [nb56s_prefix_three_one_mul, nb56s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb56s_prefix_one_one_mul, nb56s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (24 - 10 * nb56sQ) / nb56sDenThree :=
      div_pos nb56s_prefix_three_one_numerator_pos nb56sDenThree_pos
    calc
      ((96 - 20 * nb56sS) / nb56sDenOne) * (nb56sPrefixOneBoundary / 2) =
          (((96 - 20 * nb56sS) / nb56sDenOne) * nb56sPrefixOneBoundary) / 2 := by ring
      _ = ((24 - 10 * nb56sQ) / nb56sDenThree) / 2 := by rw [← hb]
      _ < (24 - 10 * nb56sQ) / nb56sDenThree := by linarith

theorem nb56s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 2 =
      roundPrefixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 1 nb56sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 2 <
        roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 2 ∧
      roundPrefixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 1 (nb56sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 2) := by
  refine ⟨nb56s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb56s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb56s_prefix_two_boundary
    rw [nb56s_prefix_three_two_mul, nb56s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb56s_prefix_one_two_mul, nb56s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (24 - 3 * nb56sQ) /
        nb56sDenThree :=
      div_pos nb56s_prefix_three_two_numerator_pos nb56sDenThree_pos
    calc
      ((96 - nb56sS) / nb56sDenOne) *
          (nb56sPrefixTwoBoundary / 2) =
        (((96 - nb56sS) / nb56sDenOne) *
          nb56sPrefixTwoBoundary) / 2 := by ring
      _ = ((24 - 3 * nb56sQ) /
          nb56sDenThree) / 2 := by rw [← hb]
      _ < (24 - 3 * nb56sQ) /
          nb56sDenThree := by linarith

theorem nb56s_suffix_one_boundary_and_reversal :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 1 3 =
      suffixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 3 nb56sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 1 3 <
        suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 1 3 ∧
      suffixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 3 (nb56sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 1 3) := by
  refine ⟨nb56s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb56s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb56s_suffix_one_boundary
    rw [nb56s_suffix_one_one_mul, nb56s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb56s_suffix_three_one_mul, nb56s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (25 * nb56sS) / nb56sDenOne :=
      div_pos nb56s_suffix_one_one_numerator_pos nb56sDenOne_pos
    calc
      ((13 * nb56sQ) / nb56sDenThree) *
          (nb56sSuffixOneBoundary / 2) =
        (((13 * nb56sQ) / nb56sDenThree) *
          nb56sSuffixOneBoundary) / 2 := by ring
      _ = ((25 * nb56sS) / nb56sDenOne) / 2 := by rw [← hb]
      _ < (25 * nb56sS) / nb56sDenOne := by linarith

theorem nb56s_suffix_two_boundary_and_reversal :
    suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 2 3 =
      suffixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 3 nb56sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 2 3 <
        suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 3 1) 2 3 ∧
      suffixUse nb56sA
        (roundOptimalPlan 3 nb56sA nb56sG 3 (nb56sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb56sA (roundOptimalPlan 3 nb56sA nb56sG 1 1) 2 3) := by
  refine ⟨nb56s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb56s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb56s_suffix_two_boundary
    rw [nb56s_suffix_one_two_mul, nb56s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb56s_suffix_three_two_mul, nb56s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (6 * nb56sS) / nb56sDenOne :=
      div_pos nb56s_suffix_one_two_numerator_pos nb56sDenOne_pos
    calc
      ((6 * nb56sQ) / nb56sDenThree) * (nb56sSuffixTwoBoundary / 2) =
          (((6 * nb56sQ) / nb56sDenThree) * nb56sSuffixTwoBoundary) / 2 := by ring
      _ = ((6 * nb56sS) / nb56sDenOne) / 2 := by rw [← hb]
      _ < (6 * nb56sS) / nb56sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaFiveSixthsSixteenthGeneral
