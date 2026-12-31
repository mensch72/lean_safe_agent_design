import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 3/4`, `g = 1/16`

On the fresh non-balanced three-round slice `a = 3/4`, `g = 1/16`, the
first-interior base is `1/4` and the geometric base is `1/16`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` all values are rational; at `θ = 3`, with `s = √2`, we
have `k = 1/2` and `c0 = s/2`.  The resulting exact cross-theta-stock
thresholds have positive boundary stocks and explicit reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaThreeQuartersSixteenthGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb34sA : ℝ := 3 / 4

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb34sG : ℝ := 1 / 16

theorem nb34sA_pos : 0 < nb34sA := by norm_num [nb34sA]

theorem nb34sA_lt_one : nb34sA < 1 := by norm_num [nb34sA]

theorem nb34sG_pos : 0 < nb34sG := by norm_num [nb34sG]

theorem nb34sG_lt_one : nb34sG < 1 := by norm_num [nb34sG]

theorem nb34sA_add_nb34sG_lt_one : nb34sA + nb34sG < 1 := by norm_num [nb34sA, nb34sG]


/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb34s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb34sA + nb34sG * nb34sA ^ (θ + 1) < 1 := by
  have hpow : nb34sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb34sA_pos.le nb34sA_lt_one (by linarith)
  have hmul : nb34sG * nb34sA ^ (θ + 1) < nb34sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb34sG_pos
  linarith [nb34sA_add_nb34sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb34s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb34sA nb34sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb34s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb34s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb34sA nb34sG θ R = roundCandV 3 nb34sA nb34sG θ R := by
  unfold roundOptimalPlan
  rw [nb34s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb34sA nb34sG θ R nb34sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb34s_roundD_three (θ : ℝ) :
    roundD 3 nb34sA nb34sG θ =
      1 + (1 - nb34sA) * roundC0 nb34sA nb34sG θ * (1 + roundK nb34sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb34sA]

/-- The base of the first-interior ratio is `1/4`. -/
theorem nb34s_roundC0_base : nb34sG / (1 - nb34sA) = 1 / 4 := by
  norm_num [nb34sA, nb34sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb34s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb34sG θ < roundK nb34sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb34sG_pos nb34sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb34s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb34sA nb34sG θ < roundC0 nb34sA nb34sG θ' := by
  unfold roundC0
  rw [nb34s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb34s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb34sA nb34sG θ < 1 := by
  unfold roundC0
  rw [nb34s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb34s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb34sA nb34sG θ < roundD 3 nb34sA nb34sG θ' := by
  rw [nb34s_roundD_three, nb34s_roundD_three]
  have hc := nb34s_roundC0_strictMono hθ hθθ'
  have hk := nb34s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb34sA nb34sG θ' :=
    roundC0_pos (a := nb34sA) (g := nb34sG) (θ := θ') nb34sA_lt_one nb34sG_pos
  have hkpos : 0 < roundK nb34sG θ := roundK_pos (g := nb34sG) (θ := θ) nb34sG_pos
  have hx : 0 < 1 - nb34sA := by linarith [nb34sA_lt_one]
  have ha : roundC0 nb34sA nb34sG θ * (1 + roundK nb34sG θ) <
      roundC0 nb34sA nb34sG θ' * (1 + roundK nb34sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb34sA nb34sG θ' * (1 + roundK nb34sG θ) <
      roundC0 nb34sA nb34sG θ' * (1 + roundK nb34sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb34sG θ < 1 + roundK nb34sG θ') hc'pos
  have h1 : roundC0 nb34sA nb34sG θ * (1 + roundK nb34sG θ) <
      roundC0 nb34sA nb34sG θ' * (1 + roundK nb34sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb34s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb34sA nb34sG θ * roundK nb34sG θ <
      roundC0 nb34sA nb34sG θ' * roundK nb34sG θ' := by
  have hc := nb34s_roundC0_strictMono hθ hθθ'
  have hk := nb34s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb34sG θ := roundK_pos (g := nb34sG) (θ := θ) nb34sG_pos
  have hc'pos : 0 < roundC0 nb34sA nb34sG θ' :=
    roundC0_pos (a := nb34sA) (g := nb34sG) (θ := θ') nb34sA_lt_one nb34sG_pos
  have h1 : roundC0 nb34sA nb34sG θ * roundK nb34sG θ <
      roundC0 nb34sA nb34sG θ' * roundK nb34sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb34sA nb34sG θ' * roundK nb34sG θ <
      roundC0 nb34sA nb34sG θ' * roundK nb34sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb34s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb34sA nb34sG θ * roundK nb34sG θ / roundD 3 nb34sA nb34sG θ <
      roundC0 nb34sA nb34sG θ' * roundK nb34sG θ' / roundD 3 nb34sA nb34sG θ' := by
  set c0 := roundC0 nb34sA nb34sG θ
  set c0' := roundC0 nb34sA nb34sG θ'
  set k := roundK nb34sG θ
  set k' := roundK nb34sG θ'
  set D := roundD 3 nb34sA nb34sG θ
  set D' := roundD 3 nb34sA nb34sG θ'
  have hDpos : 0 < D := roundD_pos nb34sA_pos nb34sA_lt_one nb34sG_pos
  have hD'pos : 0 < D' := roundD_pos nb34sA_pos nb34sA_lt_one nb34sG_pos
  have hD : D = 1 + (1 - nb34sA) * c0 * (1 + k) := nb34s_roundD_three θ
  have hD' : D' = 1 + (1 - nb34sA) * c0' * (1 + k') := nb34s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb34s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb34sA_lt_one nb34sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb34sA_lt_one nb34sG_pos
  have hk : k < k' := nb34s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb34sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb34sA := by linarith [nb34sA_lt_one]
  have hprodpos : 0 < (1 - nb34sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt


/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb34s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 0 =
      (R / roundD 3 nb34sA nb34sG θ) * (1 - nb34sA * roundC0 nb34sA nb34sG θ) := by
  rw [nb34s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb34sA) (g := nb34sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb34sA) (g := nb34sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb34s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 =
      (R / roundD 3 nb34sA nb34sG θ) * roundC0 nb34sA nb34sG θ *
        (1 - nb34sA * roundK nb34sG θ) := by
  rw [nb34s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb34sA) (g := nb34sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb34sA) (g := nb34sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb34s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 =
      (R / roundD 3 nb34sA nb34sG θ) * roundC0 nb34sA nb34sG θ * roundK nb34sG θ := by
  rw [nb34s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb34sA) (g := nb34sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb34sA nb34sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb34s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 =
      R * ((1 - nb34sA * roundC0 nb34sA nb34sG θ) / roundD 3 nb34sA nb34sG θ) := by
  have h := nb34s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 =
      roundUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb34s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 =
      R * (1 - roundC0 nb34sA nb34sG θ * roundK nb34sG θ / roundD 3 nb34sA nb34sG θ) := by
  have h0 := nb34s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb34s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 =
      roundUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 0 +
        roundUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb34sA nb34sG θ
  set k := roundK nb34sG θ
  set D := roundD 3 nb34sA nb34sG θ
  have hDpos : 0 < D := roundD_pos nb34sA_pos nb34sA_lt_one nb34sG_pos
  have hD : D = 1 + (1 - nb34sA) * c0 * (1 + k) := nb34s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb34sA_lt_one nb34sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb34sG) (θ := θ) nb34sG_pos
  have hden : (4 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb34s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ 1) 1 3 =
      roundC0 nb34sA nb34sG θ * (1 + (1 - nb34sA) * roundK nb34sG θ) /
        roundD 3 nb34sA nb34sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb34sA_pos nb34sA_lt_one nb34sG_pos nb34sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb34s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb34sA nb34sG θ
  set k := roundK nb34sG θ
  set D := roundD 3 nb34sA nb34sG θ
  have hDpos : 0 < D := roundD_pos nb34sA_pos nb34sA_lt_one nb34sG_pos
  have hD : D = 1 + (1 - nb34sA) * c0 * (1 + k) := nb34s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb34sA_lt_one nb34sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb34sG) (θ := θ) nb34sG_pos
  have hden : (4 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb34s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ 1) 2 3 =
      roundC0 nb34sA nb34sG θ * roundK nb34sG θ / roundD 3 nb34sA nb34sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb34sA_pos nb34sA_lt_one nb34sG_pos nb34sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb34s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb34s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 3 =
      R * (roundC0 nb34sA nb34sG θ * (1 + (1 - nb34sA) * roundK nb34sG θ) /
        roundD 3 nb34sA nb34sG θ) := by
  have hunit := nb34s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb34sA nb34sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb34s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 3 =
      R * (roundC0 nb34sA nb34sG θ * roundK nb34sG θ / roundD 3 nb34sA nb34sG θ) := by
  have hunit := nb34s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb34sA nb34sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb34s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 1 <
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb34s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb34s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb34s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb34sA * roundC0 nb34sA nb34sG θ' <
      1 - nb34sA * roundC0 nb34sA nb34sG θ := by
    have hmul : nb34sA * roundC0 nb34sA nb34sG θ < nb34sA * roundC0 nb34sA nb34sG θ' :=
      mul_lt_mul_of_pos_left hc nb34sA_pos
    linarith
  have hApos : 0 < 1 - nb34sA * roundC0 nb34sA nb34sG θ := by
    have hmul : nb34sA * roundC0 nb34sA nb34sG θ < nb34sA := by
      simpa using mul_lt_mul_of_pos_left (nb34s_roundC0_lt_one hθ) nb34sA_pos
    linarith [nb34sA_lt_one]
  have hDpos : 0 < roundD 3 nb34sA nb34sG θ :=
    roundD_pos nb34sA_pos nb34sA_lt_one nb34sG_pos
  have hD'pos : 0 < roundD 3 nb34sA nb34sG θ' :=
    roundD_pos nb34sA_pos nb34sA_lt_one nb34sG_pos
  have hDlt := nb34s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb34sA * roundC0 nb34sA nb34sG θ') / roundD 3 nb34sA nb34sG θ' <
      (1 - nb34sA * roundC0 nb34sA nb34sG θ) / roundD 3 nb34sA nb34sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb34sA * roundC0 nb34sA nb34sG θ') * roundD 3 nb34sA nb34sG θ <
        (1 - nb34sA * roundC0 nb34sA nb34sG θ) * roundD 3 nb34sA nb34sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb34sA * roundC0 nb34sA nb34sG θ) * roundD 3 nb34sA nb34sG θ <
        (1 - nb34sA * roundC0 nb34sA nb34sG θ) * roundD 3 nb34sA nb34sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb34s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 2 <
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb34s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb34s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb34s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb34sA nb34sG θ' * roundK nb34sG θ' /
        roundD 3 nb34sA nb34sG θ' <
      1 - roundC0 nb34sA nb34sG θ * roundK nb34sG θ / roundD 3 nb34sA nb34sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb34s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 3 <
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb34sA_pos nb34sA_lt_one nb34sG_pos nb34sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb34sA_pos nb34sA_lt_one nb34sG_pos nb34sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb34s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb34s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 3 <
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb34s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb34s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb34s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb34s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 1 <
        roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 ∧
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 1 3 <
        suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 1 3) ∧
    (roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 2 <
        roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 ∧
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 2 3 <
        suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ' R) 2 3) := by
  exact ⟨⟨nb34s_prefix_one_strictAnti hθ hθθ' hR,
      nb34s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb34s_prefix_two_strictAnti hθ hθθ' hR,
      nb34s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb34s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb34sA_pos nb34sA_lt_one nb34sG_pos nb34sG_lt_one
    hθ hR (by norm_num)

/-! ### Exact values at the exponents one and three -/

/-- The single radical needed at exponent three. -/
noncomputable abbrev nb34sS : ℝ := Real.sqrt 2

theorem nb34sS_pos : 0 < nb34sS := by
  exact Real.sqrt_pos.2 (by norm_num)

theorem nb34sS_sq : nb34sS ^ 2 = 2 := by
  exact Real.sq_sqrt (by norm_num)

theorem nb34sS_lt_two : nb34sS < 2 := by
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num)

theorem nb34sS_div_two_sq : (nb34sS / 2) ^ 2 = 1 / 2 := by
  nlinarith [nb34sS_sq]

theorem nb34sS_div_two_pow_four : (nb34sS / 2) ^ 4 = 1 / 4 := by
  calc
    (nb34sS / 2) ^ 4 = ((nb34sS / 2) ^ 2) ^ 2 := by ring
    _ = (1 / 2 : ℝ) ^ 2 := by rw [nb34sS_div_two_sq]
    _ = 1 / 4 := by norm_num

theorem nb34s_k_one : roundK nb34sG 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num [nb34sG]

theorem nb34s_k_three : roundK nb34sG 3 = 1 / 2 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)) using 1
  norm_num [nb34sG]

theorem nb34s_c0_one : roundC0 nb34sA nb34sG 1 = 1 / 2 := by
  unfold roundC0
  rw [nb34s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem nb34s_c0_three : roundC0 nb34sA nb34sG 3 = nb34sS / 2 := by
  unfold roundC0
  rw [nb34s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb34sS / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [← nb34sS_div_two_pow_four]
  norm_num

theorem nb34s_D_one : roundD 3 nb34sA nb34sG 1 = 37 / 32 := by
  rw [nb34s_roundD_three, nb34s_c0_one, nb34s_k_one]
  norm_num [nb34sA]

theorem nb34s_D_three : roundD 3 nb34sA nb34sG 3 = (16 + 3 * nb34sS) / 16 := by
  rw [nb34s_roundD_three, nb34s_c0_three, nb34s_k_three]
  norm_num [nb34sA]
  ring

theorem nb34s_den_three_pos : 0 < 16 + 3 * nb34sS := by positivity

theorem nb34s_prefix_one_one :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 1 = 20 / 37 := by
  rw [nb34s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb34s_c0_one, nb34s_D_one]
  norm_num [nb34sA]

theorem nb34s_prefix_one_two :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 2 = 33 / 37 := by
  rw [nb34s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb34s_c0_one, nb34s_k_one, nb34s_D_one]
  norm_num

theorem nb34s_suffix_one_one :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 1 3 = 17 / 37 := by
  rw [nb34s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb34s_c0_one, nb34s_k_one, nb34s_D_one]
  norm_num [nb34sA]

theorem nb34s_suffix_one_two :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 2 3 = 4 / 37 := by
  rw [nb34s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb34s_c0_one, nb34s_k_one, nb34s_D_one]
  norm_num

theorem nb34s_prefix_three_one :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 1 =
      (16 - 6 * nb34sS) / (16 + 3 * nb34sS) := by
  rw [nb34s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb34s_c0_three, nb34s_D_three]
  field_simp [nb34sA, ne_of_gt nb34s_den_three_pos]
  ring

theorem nb34s_prefix_three_two :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 2 =
      (16 - nb34sS) / (16 + 3 * nb34sS) := by
  rw [nb34s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb34s_c0_three, nb34s_k_three, nb34s_D_three]
  field_simp [ne_of_gt nb34s_den_three_pos]
  ring

theorem nb34s_suffix_three_one :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 1 3 =
      9 * nb34sS / (16 + 3 * nb34sS) := by
  rw [nb34s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb34s_c0_three, nb34s_k_three, nb34s_D_three]
  field_simp [nb34sA, ne_of_gt nb34s_den_three_pos]
  ring

theorem nb34s_suffix_three_two :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 2 3 =
      4 * nb34sS / (16 + 3 * nb34sS) := by
  rw [nb34s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb34s_c0_three, nb34s_k_three, nb34s_D_three]
  field_simp [ne_of_gt nb34s_den_three_pos]
  ring

/-! ### Stock-scaled exact values -/

theorem nb34s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 1 = (20 / 37) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb34sA nb34sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb34s_prefix_one_one]
  ring

theorem nb34s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 2 = (33 / 37) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb34sA nb34sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb34s_prefix_one_two]
  ring

theorem nb34s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 R) 1 =
      ((16 - 6 * nb34sS) / (16 + 3 * nb34sS)) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb34sA nb34sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb34s_prefix_three_one]
  ring

theorem nb34s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 R) 2 =
      ((16 - nb34sS) / (16 + 3 * nb34sS)) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb34sA nb34sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb34s_prefix_three_two]
  ring

theorem nb34s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 1 3 = (17 / 37) * R := by
  have h := suffixUse_scale 3 1 nb34sA nb34sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb34s_suffix_one_one]
  ring

theorem nb34s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 2 3 = (4 / 37) * R := by
  have h := suffixUse_scale 3 2 nb34sA nb34sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb34s_suffix_one_two]
  ring

theorem nb34s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 R) 1 3 =
      (9 * nb34sS / (16 + 3 * nb34sS)) * R := by
  have h := suffixUse_scale 3 1 nb34sA nb34sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb34s_suffix_three_one]
  ring

theorem nb34s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 R) 2 3 =
      (4 * nb34sS / (16 + 3 * nb34sS)) * R := by
  have h := suffixUse_scale 3 2 nb34sA nb34sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb34s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb34s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 S) 1 <
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 1 ↔
    37 * (16 - 6 * nb34sS) * S < 20 * (16 + 3 * nb34sS) * R := by
  rw [nb34s_prefix_three_one_mul, nb34s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb34s_den_three_pos (by norm_num : (0 : ℝ) < 37)]
  constructor <;> intro h <;> nlinarith

theorem nb34s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 S) 2 <
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 2 ↔
    37 * (16 - nb34sS) * S < 33 * (16 + 3 * nb34sS) * R := by
  rw [nb34s_prefix_three_two_mul, nb34s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb34s_den_three_pos (by norm_num : (0 : ℝ) < 37)]
  constructor <;> intro h <;> nlinarith

theorem nb34s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 1 3 <
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 S) 1 3 ↔
    17 * (16 + 3 * nb34sS) * R < 333 * nb34sS * S := by
  rw [nb34s_suffix_one_one_mul, nb34s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 37) nb34s_den_three_pos]
  constructor <;> intro h <;> nlinarith

theorem nb34s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 R) 2 3 <
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 S) 2 3 ↔
    (16 + 3 * nb34sS) * R < 37 * nb34sS * S := by
  rw [nb34s_suffix_one_two_mul, nb34s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 37) nb34s_den_three_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Positive exact boundaries and reversal witnesses -/

theorem nb34s_prefix_three_one_numerator_pos : 0 < 16 - 6 * nb34sS := by
  nlinarith [nb34sS_lt_two]

theorem nb34s_prefix_three_two_numerator_pos : 0 < 16 - nb34sS := by
  nlinarith [nb34sS_lt_two]

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb34sPrefixOneBoundary : ℝ :=
  37 * (16 - 6 * nb34sS) / (20 * (16 + 3 * nb34sS))

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb34sPrefixTwoBoundary : ℝ :=
  37 * (16 - nb34sS) / (33 * (16 + 3 * nb34sS))

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb34sSuffixOneBoundary : ℝ :=
  17 * (16 + 3 * nb34sS) / (333 * nb34sS)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb34sSuffixTwoBoundary : ℝ :=
  (16 + 3 * nb34sS) / (37 * nb34sS)

theorem nb34sPrefixOneBoundary_pos : 0 < nb34sPrefixOneBoundary := by
  unfold nb34sPrefixOneBoundary
  exact div_pos
    (mul_pos (by norm_num) nb34s_prefix_three_one_numerator_pos)
    (mul_pos (by norm_num) nb34s_den_three_pos)

theorem nb34sPrefixTwoBoundary_pos : 0 < nb34sPrefixTwoBoundary := by
  unfold nb34sPrefixTwoBoundary
  exact div_pos
    (mul_pos (by norm_num) nb34s_prefix_three_two_numerator_pos)
    (mul_pos (by norm_num) nb34s_den_three_pos)

theorem nb34sSuffixOneBoundary_pos : 0 < nb34sSuffixOneBoundary := by
  unfold nb34sSuffixOneBoundary
  positivity

theorem nb34sSuffixTwoBoundary_pos : 0 < nb34sSuffixTwoBoundary := by
  unfold nb34sSuffixTwoBoundary
  positivity

theorem nb34s_prefix_one_boundary :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 1 =
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 nb34sPrefixOneBoundary) 1 := by
  rw [nb34s_prefix_three_one_mul, nb34s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb34sPrefixOneBoundary
  field_simp [ne_of_gt nb34s_den_three_pos]

theorem nb34s_prefix_two_boundary :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 2 =
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 nb34sPrefixTwoBoundary) 2 := by
  rw [nb34s_prefix_three_two_mul, nb34s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb34sPrefixTwoBoundary
  field_simp [ne_of_gt nb34s_den_three_pos]

theorem nb34s_suffix_one_boundary :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 1 3 =
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 nb34sSuffixOneBoundary) 1 3 := by
  rw [nb34s_suffix_one_one_mul, nb34s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb34sSuffixOneBoundary
  field_simp [ne_of_gt nb34s_den_three_pos, nb34sS_pos.ne']
  ring

theorem nb34s_suffix_two_boundary :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 2 3 =
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 nb34sSuffixTwoBoundary) 2 3 := by
  rw [nb34s_suffix_one_two_mul, nb34s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb34sSuffixTwoBoundary
  field_simp [ne_of_gt nb34s_den_three_pos, nb34sS_pos.ne']

theorem nb34s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 1 =
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 nb34sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 1 <
        roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 1 ∧
      roundPrefixUse nb34sA
        (roundOptimalPlan 3 nb34sA nb34sG 1 (nb34sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 1) := by
  refine ⟨nb34s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb34s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb34s_prefix_one_boundary
    rw [nb34s_prefix_three_one_mul, nb34s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb34s_prefix_one_one_mul, nb34s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (16 - 6 * nb34sS) / (16 + 3 * nb34sS) :=
      div_pos nb34s_prefix_three_one_numerator_pos nb34s_den_three_pos
    calc
      (20 / 37) * (nb34sPrefixOneBoundary / 2) =
          ((20 / 37) * nb34sPrefixOneBoundary) / 2 := by ring
      _ = ((16 - 6 * nb34sS) / (16 + 3 * nb34sS)) / 2 := by rw [← hb]
      _ < (16 - 6 * nb34sS) / (16 + 3 * nb34sS) := by linarith

theorem nb34s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 2 =
      roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 nb34sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 2 <
        roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 2 ∧
      roundPrefixUse nb34sA
        (roundOptimalPlan 3 nb34sA nb34sG 1 (nb34sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 2) := by
  refine ⟨nb34s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb34s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb34s_prefix_two_boundary
    rw [nb34s_prefix_three_two_mul, nb34s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb34s_prefix_one_two_mul, nb34s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (16 - nb34sS) / (16 + 3 * nb34sS) :=
      div_pos nb34s_prefix_three_two_numerator_pos nb34s_den_three_pos
    calc
      (33 / 37) * (nb34sPrefixTwoBoundary / 2) =
          ((33 / 37) * nb34sPrefixTwoBoundary) / 2 := by ring
      _ = ((16 - nb34sS) / (16 + 3 * nb34sS)) / 2 := by rw [← hb]
      _ < (16 - nb34sS) / (16 + 3 * nb34sS) := by linarith

theorem nb34s_suffix_one_boundary_and_reversal :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 1 3 =
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 nb34sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 1 3 <
        suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 1 3 ∧
      suffixUse nb34sA
        (roundOptimalPlan 3 nb34sA nb34sG 3 (nb34sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 1 3) := by
  refine ⟨nb34s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb34s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb34s_suffix_one_boundary
    rw [nb34s_suffix_one_one_mul, nb34s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb34s_suffix_three_one_mul, nb34s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (17 / 37 : ℝ) := by norm_num
    calc
      (9 * nb34sS / (16 + 3 * nb34sS)) * (nb34sSuffixOneBoundary / 2) =
          ((9 * nb34sS / (16 + 3 * nb34sS)) * nb34sSuffixOneBoundary) / 2 := by ring
      _ = (17 / 37 : ℝ) / 2 := by rw [← hb]
      _ < 17 / 37 := by linarith

theorem nb34s_suffix_two_boundary_and_reversal :
    suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 2 3 =
      suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 nb34sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 2 3 <
        suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 3 1) 2 3 ∧
      suffixUse nb34sA
        (roundOptimalPlan 3 nb34sA nb34sG 3 (nb34sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb34sA (roundOptimalPlan 3 nb34sA nb34sG 1 1) 2 3) := by
  refine ⟨nb34s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb34s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb34s_suffix_two_boundary
    rw [nb34s_suffix_one_two_mul, nb34s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb34s_suffix_three_two_mul, nb34s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (4 / 37 : ℝ) := by norm_num
    calc
      (4 * nb34sS / (16 + 3 * nb34sS)) * (nb34sSuffixTwoBoundary / 2) =
          ((4 * nb34sS / (16 + 3 * nb34sS)) * nb34sSuffixTwoBoundary) / 2 := by ring
      _ = (4 / 37 : ℝ) / 2 := by rw [← hb]
      _ < 4 / 37 := by linarith

end SafeAgents.TwoRates.CrossThetaThreeQuartersSixteenthGeneral
