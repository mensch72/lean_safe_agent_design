import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 17/18`, `g = 1/36`

On the non-balanced three-round slice `a = 17/18`, `g = 1/36`, the
first-interior base is `1/2` and the geometric base is `1/36`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` the values are quadratic (`s = √2`), and at `θ = 3`
they involve the fourth root `q = √s = 2^(1/4)` and `t = √3`; specifically at
`θ = 1` we get `k = 1/6`, `c0 = s/2`, `D = (216 + 7s)/216`, while at `θ = 3`
we get `k = q^2 t/6`, `c0 = q^3/2`, `D = (108 + 3q^3 + q t)/108`.  The
resulting exact cross-theta-stock thresholds are proved as if-and-only-if
inequalities, with sharp boundary stocks and reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaSeventeenEighteenthsThirtySixthGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb1718sA : ℝ := 17 / 18

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb1718sG : ℝ := 1 / 36

theorem nb1718sA_pos : 0 < nb1718sA := by norm_num [nb1718sA]

theorem nb1718sA_lt_one : nb1718sA < 1 := by norm_num [nb1718sA]

theorem nb1718sG_pos : 0 < nb1718sG := by norm_num [nb1718sG]

theorem nb1718sG_lt_one : nb1718sG < 1 := by norm_num [nb1718sG]

theorem nb1718sA_add_nb1718sG_lt_one : nb1718sA + nb1718sG < 1 := by norm_num [nb1718sA, nb1718sG]

/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb1718s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb1718sA + nb1718sG * nb1718sA ^ (θ + 1) < 1 := by
  have hpow : nb1718sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb1718sA_pos.le nb1718sA_lt_one (by linarith)
  have hmul : nb1718sG * nb1718sA ^ (θ + 1) < nb1718sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb1718sG_pos
  linarith [nb1718sA_add_nb1718sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb1718s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb1718sA nb1718sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb1718s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb1718s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb1718sA nb1718sG θ R = roundCandV 3 nb1718sA nb1718sG θ R := by
  unfold roundOptimalPlan
  rw [nb1718s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb1718sA nb1718sG θ R nb1718sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb1718s_roundD_three (θ : ℝ) :
    roundD 3 nb1718sA nb1718sG θ =
      1 + (1 - nb1718sA) * roundC0 nb1718sA nb1718sG θ * (1 + roundK nb1718sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb1718sA]

/-- The base of the first-interior ratio is `5/32`. -/
theorem nb1718s_roundC0_base : nb1718sG / (1 - nb1718sA) = 1 / 2 := by
  norm_num [nb1718sA, nb1718sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb1718s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb1718sG θ < roundK nb1718sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb1718sG_pos nb1718sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb1718s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1718sA nb1718sG θ < roundC0 nb1718sA nb1718sG θ' := by
  unfold roundC0
  rw [nb1718s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb1718s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb1718sA nb1718sG θ < 1 := by
  unfold roundC0
  rw [nb1718s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb1718s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb1718sA nb1718sG θ < roundD 3 nb1718sA nb1718sG θ' := by
  rw [nb1718s_roundD_three, nb1718s_roundD_three]
  have hc := nb1718s_roundC0_strictMono hθ hθθ'
  have hk := nb1718s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb1718sA nb1718sG θ' :=
    roundC0_pos (a := nb1718sA) (g := nb1718sG) (θ := θ') nb1718sA_lt_one nb1718sG_pos
  have hkpos : 0 < roundK nb1718sG θ := roundK_pos (g := nb1718sG) (θ := θ) nb1718sG_pos
  have hx : 0 < 1 - nb1718sA := by linarith [nb1718sA_lt_one]
  have ha : roundC0 nb1718sA nb1718sG θ * (1 + roundK nb1718sG θ) <
      roundC0 nb1718sA nb1718sG θ' * (1 + roundK nb1718sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb1718sA nb1718sG θ' * (1 + roundK nb1718sG θ) <
      roundC0 nb1718sA nb1718sG θ' * (1 + roundK nb1718sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb1718sG θ < 1 + roundK nb1718sG θ') hc'pos
  have h1 : roundC0 nb1718sA nb1718sG θ * (1 + roundK nb1718sG θ) <
      roundC0 nb1718sA nb1718sG θ' * (1 + roundK nb1718sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb1718s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ <
      roundC0 nb1718sA nb1718sG θ' * roundK nb1718sG θ' := by
  have hc := nb1718s_roundC0_strictMono hθ hθθ'
  have hk := nb1718s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb1718sG θ := roundK_pos (g := nb1718sG) (θ := θ) nb1718sG_pos
  have hc'pos : 0 < roundC0 nb1718sA nb1718sG θ' :=
    roundC0_pos (a := nb1718sA) (g := nb1718sG) (θ := θ') nb1718sA_lt_one nb1718sG_pos
  have h1 : roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ <
      roundC0 nb1718sA nb1718sG θ' * roundK nb1718sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb1718sA nb1718sG θ' * roundK nb1718sG θ <
      roundC0 nb1718sA nb1718sG θ' * roundK nb1718sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb1718s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ / roundD 3 nb1718sA nb1718sG θ <
      roundC0 nb1718sA nb1718sG θ' * roundK nb1718sG θ' / roundD 3 nb1718sA nb1718sG θ' := by
  set c0 := roundC0 nb1718sA nb1718sG θ
  set c0' := roundC0 nb1718sA nb1718sG θ'
  set k := roundK nb1718sG θ
  set k' := roundK nb1718sG θ'
  set D := roundD 3 nb1718sA nb1718sG θ
  set D' := roundD 3 nb1718sA nb1718sG θ'
  have hDpos : 0 < D := roundD_pos nb1718sA_pos nb1718sA_lt_one nb1718sG_pos
  have hD'pos : 0 < D' := roundD_pos nb1718sA_pos nb1718sA_lt_one nb1718sG_pos
  have hD : D = 1 + (1 - nb1718sA) * c0 * (1 + k) := nb1718s_roundD_three θ
  have hD' : D' = 1 + (1 - nb1718sA) * c0' * (1 + k') := nb1718s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb1718s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb1718sA_lt_one nb1718sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb1718sA_lt_one nb1718sG_pos
  have hk : k < k' := nb1718s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb1718sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb1718sA := by linarith [nb1718sA_lt_one]
  have hprodpos : 0 < (1 - nb1718sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt

/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb1718s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 0 =
      (R / roundD 3 nb1718sA nb1718sG θ) * (1 - nb1718sA * roundC0 nb1718sA nb1718sG θ) := by
  rw [nb1718s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb1718sA) (g := nb1718sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb1718sA) (g := nb1718sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb1718s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 =
      (R / roundD 3 nb1718sA nb1718sG θ) * roundC0 nb1718sA nb1718sG θ *
        (1 - nb1718sA * roundK nb1718sG θ) := by
  rw [nb1718s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb1718sA) (g := nb1718sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb1718sA) (g := nb1718sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb1718s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 =
      (R / roundD 3 nb1718sA nb1718sG θ) * roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ := by
  rw [nb1718s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb1718sA) (g := nb1718sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb1718sA nb1718sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb1718s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 =
      R * ((1 - nb1718sA * roundC0 nb1718sA nb1718sG θ) / roundD 3 nb1718sA nb1718sG θ) := by
  have h := nb1718s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 =
      roundUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb1718s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 =
      R * (1 - roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ / roundD 3 nb1718sA nb1718sG θ) := by
  have h0 := nb1718s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb1718s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 =
      roundUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 0 +
        roundUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb1718sA nb1718sG θ
  set k := roundK nb1718sG θ
  set D := roundD 3 nb1718sA nb1718sG θ
  have hDpos : 0 < D := roundD_pos nb1718sA_pos nb1718sA_lt_one nb1718sG_pos
  have hD : D = 1 + (1 - nb1718sA) * c0 * (1 + k) := nb1718s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb1718sA_lt_one nb1718sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb1718sG) (θ := θ) nb1718sG_pos
  have hden : (18 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb1718s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ 1) 1 3 =
      roundC0 nb1718sA nb1718sG θ * (1 + (1 - nb1718sA) * roundK nb1718sG θ) /
        roundD 3 nb1718sA nb1718sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb1718sA_pos nb1718sA_lt_one nb1718sG_pos nb1718sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb1718s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb1718sA nb1718sG θ
  set k := roundK nb1718sG θ
  set D := roundD 3 nb1718sA nb1718sG θ
  have hDpos : 0 < D := roundD_pos nb1718sA_pos nb1718sA_lt_one nb1718sG_pos
  have hD : D = 1 + (1 - nb1718sA) * c0 * (1 + k) := nb1718s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb1718sA_lt_one nb1718sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb1718sG) (θ := θ) nb1718sG_pos
  have hden : (18 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb1718s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ 1) 2 3 =
      roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ / roundD 3 nb1718sA nb1718sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb1718sA_pos nb1718sA_lt_one nb1718sG_pos nb1718sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb1718s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb1718s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 3 =
      R * (roundC0 nb1718sA nb1718sG θ * (1 + (1 - nb1718sA) * roundK nb1718sG θ) /
        roundD 3 nb1718sA nb1718sG θ) := by
  have hunit := nb1718s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb1718sA nb1718sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb1718s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 3 =
      R * (roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ / roundD 3 nb1718sA nb1718sG θ) := by
  have hunit := nb1718s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb1718sA nb1718sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb1718s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 1 <
      roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1718s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb1718s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb1718s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb1718sA * roundC0 nb1718sA nb1718sG θ' <
      1 - nb1718sA * roundC0 nb1718sA nb1718sG θ := by
    have hmul : nb1718sA * roundC0 nb1718sA nb1718sG θ < nb1718sA * roundC0 nb1718sA nb1718sG θ' :=
      mul_lt_mul_of_pos_left hc nb1718sA_pos
    linarith
  have hApos : 0 < 1 - nb1718sA * roundC0 nb1718sA nb1718sG θ := by
    have hmul : nb1718sA * roundC0 nb1718sA nb1718sG θ < nb1718sA := by
      simpa using mul_lt_mul_of_pos_left (nb1718s_roundC0_lt_one hθ) nb1718sA_pos
    linarith [nb1718sA_lt_one]
  have hDpos : 0 < roundD 3 nb1718sA nb1718sG θ :=
    roundD_pos nb1718sA_pos nb1718sA_lt_one nb1718sG_pos
  have hD'pos : 0 < roundD 3 nb1718sA nb1718sG θ' :=
    roundD_pos nb1718sA_pos nb1718sA_lt_one nb1718sG_pos
  have hDlt := nb1718s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb1718sA * roundC0 nb1718sA nb1718sG θ') / roundD 3 nb1718sA nb1718sG θ' <
      (1 - nb1718sA * roundC0 nb1718sA nb1718sG θ) / roundD 3 nb1718sA nb1718sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb1718sA * roundC0 nb1718sA nb1718sG θ') * roundD 3 nb1718sA nb1718sG θ <
        (1 - nb1718sA * roundC0 nb1718sA nb1718sG θ) * roundD 3 nb1718sA nb1718sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb1718sA * roundC0 nb1718sA nb1718sG θ) * roundD 3 nb1718sA nb1718sG θ <
        (1 - nb1718sA * roundC0 nb1718sA nb1718sG θ) * roundD 3 nb1718sA nb1718sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb1718s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 2 <
      roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1718s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb1718s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb1718s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb1718sA nb1718sG θ' * roundK nb1718sG θ' /
        roundD 3 nb1718sA nb1718sG θ' <
      1 - roundC0 nb1718sA nb1718sG θ * roundK nb1718sG θ / roundD 3 nb1718sA nb1718sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb1718s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 3 <
      suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb1718sA_pos nb1718sA_lt_one nb1718sG_pos nb1718sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb1718sA_pos nb1718sA_lt_one nb1718sG_pos nb1718sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb1718s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb1718s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 3 <
      suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1718s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb1718s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb1718s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb1718s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 1 <
        roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 ∧
      suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 1 3 <
        suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 1 3) ∧
    (roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 2 <
        roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 ∧
      suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 2 3 <
        suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ' R) 2 3) := by
  exact ⟨⟨nb1718s_prefix_one_strictAnti hθ hθθ' hR,
      nb1718s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb1718s_prefix_two_strictAnti hθ hθθ' hR,
      nb1718s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb1718s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb1718sA_pos nb1718sA_lt_one nb1718sG_pos nb1718sG_lt_one
    hθ hR (by norm_num)



/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √2`. -/
noncomputable abbrev nb1718sS : ℝ := Real.sqrt 2

/-- The fourth-root coordinate `q = √s = 2^(1/4)`. -/
noncomputable abbrev nb1718sQ : ℝ := Real.sqrt nb1718sS

/-- The square-root coordinate `t = √3`. -/
noncomputable abbrev nb1718sT : ℝ := Real.sqrt 3

theorem nb1718sS_pos : 0 < nb1718sS := Real.sqrt_pos.2 (by norm_num)

theorem nb1718sS_sq : nb1718sS ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb1718sQ_pos : 0 < nb1718sQ := Real.sqrt_pos.2 nb1718sS_pos

theorem nb1718sQ_sq : nb1718sQ ^ 2 = nb1718sS := Real.sq_sqrt nb1718sS_pos.le

theorem nb1718sT_pos : 0 < nb1718sT := Real.sqrt_pos.2 (by norm_num)

theorem nb1718sT_sq : nb1718sT ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem nb1718sQ_pow_four : nb1718sQ ^ 4 = 2 := by
  calc
    nb1718sQ ^ 4 = (nb1718sQ ^ 2) ^ 2 := by ring
    _ = nb1718sS ^ 2 := by rw [nb1718sQ_sq]
    _ = 2 := nb1718sS_sq

theorem nb1718sS_div_two_sq : (nb1718sS / 2) ^ 2 = 1 / 2 := by
  calc
    (nb1718sS / 2) ^ 2 = nb1718sS ^ 2 / 4 := by ring
    _ = 2 / 4 := by rw [nb1718sS_sq]
    _ = 1 / 2 := by norm_num

theorem nb1718sQ_cube_div_two_pow_four : (nb1718sQ ^ 3 / 2) ^ 4 = 1 / 2 := by
  calc
    (nb1718sQ ^ 3 / 2) ^ 4 = (nb1718sQ ^ 4) ^ 3 / 16 := by ring
    _ = 2 ^ 3 / 16 := by rw [nb1718sQ_pow_four]
    _ = 1 / 2 := by norm_num

theorem nb1718sS_mul_T_div_six_pow_four :
    (nb1718sS * nb1718sT / 6) ^ 4 = 1 / 36 := by
  have ht4 : nb1718sT ^ 4 = 9 := by
    calc
      nb1718sT ^ 4 = (nb1718sT ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [nb1718sT_sq]
      _ = 9 := by norm_num
  calc
    (nb1718sS * nb1718sT / 6) ^ 4 =
        (nb1718sS ^ 2) ^ 2 * nb1718sT ^ 4 / 6 ^ 4 := by ring
    _ = 2 ^ 2 * 9 / 6 ^ 4 := by rw [nb1718sS_sq, ht4]
    _ = 1 / 36 := by norm_num

theorem nb1718s_k_one : roundK nb1718sG 1 = 1 / 6 := by
  unfold roundK
  rw [show nb1718sG = 1 / 36 by norm_num [nb1718sG]]
  convert (Real.pow_rpow_inv_natCast (x := (1 / 6 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem nb1718s_c0_one : roundC0 nb1718sA nb1718sG 1 = nb1718sS / 2 := by
  unfold roundC0
  rw [nb1718s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb1718sS / 2 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1718sS_div_two_sq]

theorem nb1718s_k_three : roundK nb1718sG 3 = nb1718sQ ^ 2 * nb1718sT / 6 := by
  unfold roundK
  rw [show nb1718sG = 1 / 36 by norm_num [nb1718sG]]
  rw [show nb1718sQ ^ 2 * nb1718sT / 6 = nb1718sS * nb1718sT / 6 by
    rw [nb1718sQ_sq]]
  have h36 : (1 / 36 : ℝ) = (nb1718sS * nb1718sT / 6) ^ 4 := by
    rw [nb1718sS_mul_T_div_six_pow_four]
  rw [h36]
  have h := Real.pow_rpow_inv_natCast
    (x := (nb1718sS * nb1718sT / 6 : ℝ)) (n := 4)
    (by positivity) (by norm_num)
  convert h using 1; norm_num

theorem nb1718s_c0_three : roundC0 nb1718sA nb1718sG 3 = nb1718sQ ^ 3 / 2 := by
  unfold roundC0
  rw [nb1718s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb1718sQ ^ 3 / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1718sQ_cube_div_two_pow_four]

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb1718sDenOne : ℝ := 216 + 7 * nb1718sS

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb1718sDenThree : ℝ := 108 + 3 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT

theorem nb1718sDenOne_pos : 0 < nb1718sDenOne := by
  unfold nb1718sDenOne
  have hS := nb1718sS_pos
  positivity

theorem nb1718sDenThree_pos : 0 < nb1718sDenThree := by
  unfold nb1718sDenThree
  have hQ := nb1718sQ_pos
  have hQ3 : 0 < nb1718sQ ^ 3 := by positivity
  have hT := nb1718sT_pos
  positivity

theorem nb1718s_D_one : roundD 3 nb1718sA nb1718sG 1 = nb1718sDenOne / 216 := by
  rw [nb1718s_roundD_three, nb1718s_c0_one, nb1718s_k_one]
  unfold nb1718sDenOne
  norm_num [nb1718sA]
  ring

theorem nb1718s_D_three : roundD 3 nb1718sA nb1718sG 3 = nb1718sDenThree / 108 := by
  rw [nb1718s_roundD_three, nb1718s_c0_three, nb1718s_k_three]
  unfold nb1718sDenThree
  have hq5 : nb1718sQ ^ 5 = 2 * nb1718sQ := by
    calc
      nb1718sQ ^ 5 = nb1718sQ * nb1718sQ ^ 4 := by ring
      _ = nb1718sQ * 2 := by rw [nb1718sQ_pow_four]
      _ = 2 * nb1718sQ := by ring
  have hq3S : nb1718sQ ^ 3 * nb1718sS = 2 * nb1718sQ := by
    calc
      nb1718sQ ^ 3 * nb1718sS = nb1718sQ ^ 3 * nb1718sQ ^ 2 := by
        rw [nb1718sQ_sq]
      _ = nb1718sQ ^ 5 := by ring
      _ = 2 * nb1718sQ := hq5
  norm_num [nb1718sA]
  ring_nf
  rw [hq3S]
  ring

theorem nb1718s_prefix_one_one :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 1 =
      (216 - 102 * nb1718sS) / nb1718sDenOne := by
  rw [nb1718s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb1718s_c0_one, nb1718s_D_one]
  unfold nb1718sDenOne
  field_simp [nb1718sA, ne_of_gt nb1718sDenOne_pos]
  ring

theorem nb1718s_prefix_one_two :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 2 =
      (216 - 11 * nb1718sS) / nb1718sDenOne := by
  rw [nb1718s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb1718s_c0_one, nb1718s_k_one, nb1718s_D_one]
  unfold nb1718sDenOne
  field_simp [ne_of_gt nb1718sDenOne_pos]
  ring

theorem nb1718s_suffix_one_one :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 1 3 =
      (109 * nb1718sS) / nb1718sDenOne := by
  rw [nb1718s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb1718s_c0_one, nb1718s_k_one, nb1718s_D_one]
  unfold nb1718sDenOne
  field_simp [nb1718sA, ne_of_gt nb1718sDenOne_pos]
  ring

theorem nb1718s_suffix_one_two :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 2 3 =
      (18 * nb1718sS) / nb1718sDenOne := by
  rw [nb1718s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb1718s_c0_one, nb1718s_k_one, nb1718s_D_one]
  unfold nb1718sDenOne
  field_simp [ne_of_gt nb1718sDenOne_pos]
  ring

theorem nb1718s_prefix_three_one :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 1 =
      (108 - 51 * nb1718sQ ^ 3) / nb1718sDenThree := by
  rw [nb1718s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb1718s_c0_three, nb1718s_D_three]
  unfold nb1718sDenThree
  field_simp [nb1718sA, ne_of_gt nb1718sDenThree_pos]
  ring

theorem nb1718s_prefix_three_two :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 2 =
      (108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT) /
        nb1718sDenThree := by
  rw [nb1718s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb1718s_c0_three, nb1718s_k_three, nb1718s_D_three]
  unfold nb1718sDenThree
  have hq5 : nb1718sQ ^ 5 = 2 * nb1718sQ := by
    calc
      nb1718sQ ^ 5 = nb1718sQ * nb1718sQ ^ 4 := by ring
      _ = nb1718sQ * 2 := by rw [nb1718sQ_pow_four]
      _ = 2 * nb1718sQ := by ring
  field_simp [ne_of_gt nb1718sDenThree_pos]
  ring_nf
  rw [hq5]
  ring

theorem nb1718s_suffix_three_one :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 1 3 =
      (54 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT) / nb1718sDenThree := by
  rw [nb1718s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb1718s_c0_three, nb1718s_k_three, nb1718s_D_three]
  unfold nb1718sDenThree
  field_simp [nb1718sA, ne_of_gt nb1718sDenThree_pos]
  ring_nf
  rw [nb1718sQ_pow_four]
  ring

theorem nb1718s_suffix_three_two :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 2 3 =
      (18 * nb1718sQ * nb1718sT) / nb1718sDenThree := by
  rw [nb1718s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb1718s_c0_three, nb1718s_k_three, nb1718s_D_three]
  unfold nb1718sDenThree
  field_simp [ne_of_gt nb1718sDenThree_pos]
  ring_nf
  rw [nb1718sQ_pow_four]
  ring


/-! ### Stock-scaled exact values -/

theorem nb1718s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 1 =
      ((216 - 102 * nb1718sS) / nb1718sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb1718sA nb1718sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_prefix_one_one]
  ring

theorem nb1718s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 2 =
      ((216 - 11 * nb1718sS) / nb1718sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb1718sA nb1718sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_prefix_one_two]
  ring

theorem nb1718s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 R) 1 =
      ((108 - 51 * nb1718sQ ^ 3) / nb1718sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb1718sA nb1718sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_prefix_three_one]
  ring

theorem nb1718s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 R) 2 =
      ((108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT) /
        nb1718sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb1718sA nb1718sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_prefix_three_two]
  ring

theorem nb1718s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 1 3 =
      ((109 * nb1718sS) / nb1718sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb1718sA nb1718sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_suffix_one_one]
  ring

theorem nb1718s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 2 3 =
      ((18 * nb1718sS) / nb1718sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb1718sA nb1718sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_suffix_one_two]
  ring

theorem nb1718s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 R) 1 3 =
      ((54 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT) / nb1718sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb1718sA nb1718sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_suffix_three_one]
  ring

theorem nb1718s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 R) 2 3 =
      ((18 * nb1718sQ * nb1718sT) / nb1718sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb1718sA nb1718sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1718s_suffix_three_two]
  ring


/-! ### Sharp cross-theta-stock thresholds -/

theorem nb1718s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 S) 1 <
      roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 1 ↔
    (108 - 51 * nb1718sQ ^ 3) * nb1718sDenOne * S <
      (216 - 102 * nb1718sS) * nb1718sDenThree * R := by
  rw [nb1718s_prefix_three_one_mul, nb1718s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1718sDenThree_pos nb1718sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1718s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 S) 2 <
      roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 2 ↔
    (108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT) *
        nb1718sDenOne * S <
      (216 - 11 * nb1718sS) * nb1718sDenThree * R := by
  rw [nb1718s_prefix_three_two_mul, nb1718s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1718sDenThree_pos nb1718sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1718s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 1 3 <
      suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 S) 1 3 ↔
    109 * nb1718sS * nb1718sDenThree * R <
      (54 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT) * nb1718sDenOne * S := by
  rw [nb1718s_suffix_one_one_mul, nb1718s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1718sDenOne_pos nb1718sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1718s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 R) 2 3 <
      suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 S) 2 3 ↔
    18 * nb1718sS * nb1718sDenThree * R <
      18 * nb1718sQ * nb1718sT * nb1718sDenOne * S := by
  rw [nb1718s_suffix_one_two_mul, nb1718s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1718sDenOne_pos nb1718sDenThree_pos]
  constructor <;> intro h <;> nlinarith


/-! ### Sharp algebraic boundaries -/

theorem nb1718sS_lt_two : nb1718sS < 2 := by
  nlinarith [nb1718sS_pos, nb1718sS_sq]

theorem nb1718sQ_gt_one : 1 < nb1718sQ := by
  have hs : 1 < nb1718sS := by nlinarith [nb1718sS_pos, nb1718sS_sq]
  nlinarith [nb1718sQ_pos, nb1718sQ_sq]

theorem nb1718sQ_cube_lt_two : nb1718sQ ^ 3 < 2 := by
  have hprod : 0 < nb1718sQ ^ 3 * (nb1718sQ - 1) :=
    mul_pos (pow_pos nb1718sQ_pos 3) (by linarith [nb1718sQ_gt_one])
  nlinarith [nb1718sQ_pow_four]

theorem nb1718sQ_lt_two : nb1718sQ < 2 := by
  have hmul_eq : (nb1718sQ - 2) * (nb1718sQ + 2) = nb1718sQ ^ 2 - 4 := by ring
  have hmul_neg : (nb1718sQ - 2) * (nb1718sQ + 2) < 0 := by
    rw [hmul_eq, nb1718sQ_sq]
    linarith [nb1718sS_lt_two]
  have hpos : 0 < nb1718sQ + 2 := by linarith [nb1718sQ_pos]
  by_contra hnot
  push_neg at hnot
  have hnonneg : 0 ≤ nb1718sQ - 2 := by linarith
  have hprod : 0 ≤ (nb1718sQ - 2) * (nb1718sQ + 2) :=
    mul_nonneg hnonneg hpos.le
  linarith

theorem nb1718sT_lt_two : nb1718sT < 2 := by
  nlinarith [nb1718sT_pos, nb1718sT_sq]

theorem nb1718sQ_mul_T_lt_four : nb1718sQ * nb1718sT < 4 := by
  calc
    nb1718sQ * nb1718sT < 2 * nb1718sT :=
      mul_lt_mul_of_pos_right nb1718sQ_lt_two nb1718sT_pos
    _ < 2 * 2 := mul_lt_mul_of_pos_left nb1718sT_lt_two (by norm_num)
    _ = 4 := by norm_num

theorem nb1718s_prefix_three_one_numerator_pos :
    0 < 108 - 51 * nb1718sQ ^ 3 := by
  linarith [nb1718sQ_cube_lt_two]

theorem nb1718s_prefix_one_one_numerator_pos :
    0 < 216 - 102 * nb1718sS := by
  linarith [nb1718sS_lt_two]

theorem nb1718s_prefix_three_two_numerator_pos :
    0 < 108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT := by
  have h17QT : 17 * nb1718sQ * nb1718sT < 68 := by
    nlinarith [nb1718sQ_mul_T_lt_four]
  have hQ3pos : 0 < nb1718sQ ^ 3 := pow_pos nb1718sQ_pos 3
  nlinarith

theorem nb1718s_prefix_one_two_numerator_pos :
    0 < 216 - 11 * nb1718sS := by
  linarith [nb1718sS_lt_two]

theorem nb1718s_suffix_one_one_numerator_pos :
    0 < 109 * nb1718sS := by
  have hS := nb1718sS_pos
  positivity

theorem nb1718s_suffix_three_one_numerator_pos :
    0 < 54 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT := by
  have hQ := nb1718sQ_pos
  have hT := nb1718sT_pos
  positivity

theorem nb1718s_suffix_one_two_numerator_pos :
    0 < 18 * nb1718sS := by
  have hS := nb1718sS_pos
  positivity

theorem nb1718s_suffix_three_two_numerator_pos :
    0 < 18 * nb1718sQ * nb1718sT := by
  have hQ := nb1718sQ_pos
  have hT := nb1718sT_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb1718sPrefixOneBoundary : ℝ :=
  (108 - 51 * nb1718sQ ^ 3) * nb1718sDenOne /
    ((216 - 102 * nb1718sS) * nb1718sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb1718sPrefixTwoBoundary : ℝ :=
  (108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT) * nb1718sDenOne /
    ((216 - 11 * nb1718sS) * nb1718sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb1718sSuffixOneBoundary : ℝ :=
  109 * nb1718sS * nb1718sDenThree /
    ((54 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT) * nb1718sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb1718sSuffixTwoBoundary : ℝ :=
  18 * nb1718sS * nb1718sDenThree /
    ((18 * nb1718sQ * nb1718sT) * nb1718sDenOne)

theorem nb1718sPrefixOneBoundary_pos : 0 < nb1718sPrefixOneBoundary := by
  unfold nb1718sPrefixOneBoundary
  exact div_pos
    (mul_pos nb1718s_prefix_three_one_numerator_pos nb1718sDenOne_pos)
    (mul_pos nb1718s_prefix_one_one_numerator_pos nb1718sDenThree_pos)

theorem nb1718sPrefixTwoBoundary_pos : 0 < nb1718sPrefixTwoBoundary := by
  unfold nb1718sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb1718s_prefix_three_two_numerator_pos nb1718sDenOne_pos)
    (mul_pos nb1718s_prefix_one_two_numerator_pos nb1718sDenThree_pos)

theorem nb1718sSuffixOneBoundary_pos : 0 < nb1718sSuffixOneBoundary := by
  unfold nb1718sSuffixOneBoundary
  exact div_pos
    (mul_pos nb1718s_suffix_one_one_numerator_pos nb1718sDenThree_pos)
    (mul_pos nb1718s_suffix_three_one_numerator_pos nb1718sDenOne_pos)

theorem nb1718sSuffixTwoBoundary_pos : 0 < nb1718sSuffixTwoBoundary := by
  unfold nb1718sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb1718s_suffix_one_two_numerator_pos nb1718sDenThree_pos)
    (mul_pos nb1718s_suffix_three_two_numerator_pos nb1718sDenOne_pos)

theorem nb1718s_prefix_one_boundary :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 1 =
      roundPrefixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 1 nb1718sPrefixOneBoundary) 1 := by
  rw [nb1718s_prefix_three_one_mul, nb1718s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb1718sPrefixOneBoundary
  let A3 : ℝ := 108 - 51 * nb1718sQ ^ 3
  let A1 : ℝ := 216 - 102 * nb1718sS
  let D1 : ℝ := nb1718sDenOne
  let D3 : ℝ := nb1718sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb1718s_prefix_one_one_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb1718sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb1718sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb1718s_prefix_two_boundary :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 2 =
      roundPrefixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 1 nb1718sPrefixTwoBoundary) 2 := by
  rw [nb1718s_prefix_three_two_mul, nb1718s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb1718sPrefixTwoBoundary
  let A3 : ℝ := 108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT
  let A1 : ℝ := 216 - 11 * nb1718sS
  let D1 : ℝ := nb1718sDenOne
  let D3 : ℝ := nb1718sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb1718s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb1718sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb1718sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb1718s_suffix_one_boundary :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 1 3 =
      suffixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 3 nb1718sSuffixOneBoundary) 1 3 := by
  rw [nb1718s_suffix_one_one_mul, nb1718s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb1718sSuffixOneBoundary
  field_simp [ne_of_gt nb1718sDenOne_pos, ne_of_gt nb1718sDenThree_pos,
    ne_of_gt nb1718s_suffix_three_one_numerator_pos]

theorem nb1718s_suffix_two_boundary :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 2 3 =
      suffixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 3 nb1718sSuffixTwoBoundary) 2 3 := by
  rw [nb1718s_suffix_one_two_mul, nb1718s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb1718sSuffixTwoBoundary
  field_simp [ne_of_gt nb1718sDenOne_pos, ne_of_gt nb1718sDenThree_pos,
    ne_of_gt nb1718s_suffix_three_two_numerator_pos]

/-! ### Boundary and reversal witnesses -/

theorem nb1718s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 1 =
      roundPrefixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 1 nb1718sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 1 <
        roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 1 ∧
      roundPrefixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 1 (nb1718sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 1) := by
  refine ⟨nb1718s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb1718s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1718s_prefix_one_boundary
    rw [nb1718s_prefix_three_one_mul, nb1718s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb1718s_prefix_one_one_mul, nb1718s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (108 - 51 * nb1718sQ ^ 3) / nb1718sDenThree :=
      div_pos nb1718s_prefix_three_one_numerator_pos nb1718sDenThree_pos
    calc
      ((216 - 102 * nb1718sS) / nb1718sDenOne) *
          (nb1718sPrefixOneBoundary / 2) =
          (((216 - 102 * nb1718sS) / nb1718sDenOne) *
            nb1718sPrefixOneBoundary) / 2 := by ring
      _ = ((108 - 51 * nb1718sQ ^ 3) / nb1718sDenThree) / 2 := by rw [← hb]
      _ < (108 - 51 * nb1718sQ ^ 3) / nb1718sDenThree := by linarith

theorem nb1718s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 2 =
      roundPrefixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 1 nb1718sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 2 <
        roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 2 ∧
      roundPrefixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 1 (nb1718sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 2) := by
  refine ⟨nb1718s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb1718s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1718s_prefix_two_boundary
    rw [nb1718s_prefix_three_two_mul, nb1718s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb1718s_prefix_one_two_mul, nb1718s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT) /
        nb1718sDenThree :=
      div_pos nb1718s_prefix_three_two_numerator_pos nb1718sDenThree_pos
    calc
      ((216 - 11 * nb1718sS) / nb1718sDenOne) *
          (nb1718sPrefixTwoBoundary / 2) =
          (((216 - 11 * nb1718sS) / nb1718sDenOne) *
            nb1718sPrefixTwoBoundary) / 2 := by ring
      _ = ((108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT) /
          nb1718sDenThree) / 2 := by rw [← hb]
      _ < (108 + 3 * nb1718sQ ^ 3 - 17 * nb1718sQ * nb1718sT) /
          nb1718sDenThree := by linarith

theorem nb1718s_suffix_one_boundary_and_reversal :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 1 3 =
      suffixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 3 nb1718sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 1 3 <
        suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 1 3 ∧
      suffixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 3 (nb1718sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 1 3) := by
  refine ⟨nb1718s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb1718s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1718s_suffix_one_boundary
    rw [nb1718s_suffix_one_one_mul, nb1718s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb1718s_suffix_three_one_mul, nb1718s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (109 * nb1718sS) / nb1718sDenOne :=
      div_pos nb1718s_suffix_one_one_numerator_pos nb1718sDenOne_pos
    calc
      ((54 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT) / nb1718sDenThree) *
          (nb1718sSuffixOneBoundary / 2) =
        (((54 * nb1718sQ ^ 3 + nb1718sQ * nb1718sT) / nb1718sDenThree) *
          nb1718sSuffixOneBoundary) / 2 := by ring
      _ = ((109 * nb1718sS) / nb1718sDenOne) / 2 := by rw [← hb]
      _ < (109 * nb1718sS) / nb1718sDenOne := by linarith

theorem nb1718s_suffix_two_boundary_and_reversal :
    suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 2 3 =
      suffixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 3 nb1718sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 2 3 <
        suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 3 1) 2 3 ∧
      suffixUse nb1718sA
        (roundOptimalPlan 3 nb1718sA nb1718sG 3 (nb1718sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb1718sA (roundOptimalPlan 3 nb1718sA nb1718sG 1 1) 2 3) := by
  refine ⟨nb1718s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb1718s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1718s_suffix_two_boundary
    rw [nb1718s_suffix_one_two_mul, nb1718s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb1718s_suffix_three_two_mul, nb1718s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (18 * nb1718sS) / nb1718sDenOne :=
      div_pos nb1718s_suffix_one_two_numerator_pos nb1718sDenOne_pos
    calc
      ((18 * nb1718sQ * nb1718sT) / nb1718sDenThree) *
          (nb1718sSuffixTwoBoundary / 2) =
        (((18 * nb1718sQ * nb1718sT) / nb1718sDenThree) *
          nb1718sSuffixTwoBoundary) / 2 := by ring
      _ = ((18 * nb1718sS) / nb1718sDenOne) / 2 := by rw [← hb]
      _ < (18 * nb1718sS) / nb1718sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaSeventeenEighteenthsThirtySixthGeneral
