import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 11/12`, `g = 1/24`

On the non-balanced three-round slice `a = 11/12`, `g = 1/24`, the
first-interior base is `1/2` and the geometric base is `1/24`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` the values involve `s = √2` and `t = √6`, while at
`θ = 3` they involve the fourth root `q = 2^(1/4)` and `u = (1/24)^(1/4)`.
The resulting exact cross-theta-stock thresholds are proved as if-and-only-if
inequalities, with boundary and reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaElevenTwelfthsTwentyFourthGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb1112sA : ℝ := 11 / 12

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb1112sG : ℝ := 1 / 24

theorem nb1112sA_pos : 0 < nb1112sA := by norm_num [nb1112sA]

theorem nb1112sA_lt_one : nb1112sA < 1 := by norm_num [nb1112sA]

theorem nb1112sG_pos : 0 < nb1112sG := by norm_num [nb1112sG]

theorem nb1112sG_lt_one : nb1112sG < 1 := by norm_num [nb1112sG]

theorem nb1112sA_add_nb1112sG_lt_one : nb1112sA + nb1112sG < 1 := by
  norm_num [nb1112sA, nb1112sG]

/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb1112s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb1112sA + nb1112sG * nb1112sA ^ (θ + 1) < 1 := by
  have hpow : nb1112sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb1112sA_pos.le nb1112sA_lt_one (by linarith)
  have hmul : nb1112sG * nb1112sA ^ (θ + 1) < nb1112sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb1112sG_pos
  linarith [nb1112sA_add_nb1112sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb1112s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb1112sA nb1112sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb1112s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb1112s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb1112sA nb1112sG θ R = roundCandV 3 nb1112sA nb1112sG θ R := by
  unfold roundOptimalPlan
  rw [nb1112s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb1112sA nb1112sG θ R nb1112sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb1112s_roundD_three (θ : ℝ) :
    roundD 3 nb1112sA nb1112sG θ =
      1 + (1 - nb1112sA) * roundC0 nb1112sA nb1112sG θ * (1 + roundK nb1112sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb1112sA]

/-- The base of the first-interior ratio is `1/2`. -/
theorem nb1112s_roundC0_base : nb1112sG / (1 - nb1112sA) = 1 / 2 := by
  norm_num [nb1112sA, nb1112sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb1112s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb1112sG θ < roundK nb1112sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb1112sG_pos nb1112sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb1112s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1112sA nb1112sG θ < roundC0 nb1112sA nb1112sG θ' := by
  unfold roundC0
  rw [nb1112s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb1112s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb1112sA nb1112sG θ < 1 := by
  unfold roundC0
  rw [nb1112s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb1112s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb1112sA nb1112sG θ < roundD 3 nb1112sA nb1112sG θ' := by
  rw [nb1112s_roundD_three, nb1112s_roundD_three]
  have hc := nb1112s_roundC0_strictMono hθ hθθ'
  have hk := nb1112s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb1112sA nb1112sG θ' :=
    roundC0_pos (a := nb1112sA) (g := nb1112sG) (θ := θ') nb1112sA_lt_one nb1112sG_pos
  have hkpos : 0 < roundK nb1112sG θ := roundK_pos (g := nb1112sG) (θ := θ) nb1112sG_pos
  have hx : 0 < 1 - nb1112sA := by linarith [nb1112sA_lt_one]
  have ha : roundC0 nb1112sA nb1112sG θ * (1 + roundK nb1112sG θ) <
      roundC0 nb1112sA nb1112sG θ' * (1 + roundK nb1112sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb1112sA nb1112sG θ' * (1 + roundK nb1112sG θ) <
      roundC0 nb1112sA nb1112sG θ' * (1 + roundK nb1112sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb1112sG θ < 1 + roundK nb1112sG θ') hc'pos
  have h1 : roundC0 nb1112sA nb1112sG θ * (1 + roundK nb1112sG θ) <
      roundC0 nb1112sA nb1112sG θ' * (1 + roundK nb1112sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb1112s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ <
      roundC0 nb1112sA nb1112sG θ' * roundK nb1112sG θ' := by
  have hc := nb1112s_roundC0_strictMono hθ hθθ'
  have hk := nb1112s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb1112sG θ := roundK_pos (g := nb1112sG) (θ := θ) nb1112sG_pos
  have hc'pos : 0 < roundC0 nb1112sA nb1112sG θ' :=
    roundC0_pos (a := nb1112sA) (g := nb1112sG) (θ := θ') nb1112sA_lt_one nb1112sG_pos
  have h1 : roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ <
      roundC0 nb1112sA nb1112sG θ' * roundK nb1112sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb1112sA nb1112sG θ' * roundK nb1112sG θ <
      roundC0 nb1112sA nb1112sG θ' * roundK nb1112sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb1112s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ / roundD 3 nb1112sA nb1112sG θ <
      roundC0 nb1112sA nb1112sG θ' * roundK nb1112sG θ' / roundD 3 nb1112sA nb1112sG θ' := by
  set c0 := roundC0 nb1112sA nb1112sG θ
  set c0' := roundC0 nb1112sA nb1112sG θ'
  set k := roundK nb1112sG θ
  set k' := roundK nb1112sG θ'
  set D := roundD 3 nb1112sA nb1112sG θ
  set D' := roundD 3 nb1112sA nb1112sG θ'
  have hDpos : 0 < D := roundD_pos nb1112sA_pos nb1112sA_lt_one nb1112sG_pos
  have hD'pos : 0 < D' := roundD_pos nb1112sA_pos nb1112sA_lt_one nb1112sG_pos
  have hD : D = 1 + (1 - nb1112sA) * c0 * (1 + k) := nb1112s_roundD_three θ
  have hD' : D' = 1 + (1 - nb1112sA) * c0' * (1 + k') := nb1112s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb1112s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb1112sA_lt_one nb1112sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb1112sA_lt_one nb1112sG_pos
  have hk : k < k' := nb1112s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb1112sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb1112sA := by linarith [nb1112sA_lt_one]
  have hprodpos : 0 < (1 - nb1112sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt

/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb1112s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 0 =
      (R / roundD 3 nb1112sA nb1112sG θ) * (1 - nb1112sA * roundC0 nb1112sA nb1112sG θ) := by
  rw [nb1112s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb1112sA) (g := nb1112sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb1112sA) (g := nb1112sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb1112s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 =
      (R / roundD 3 nb1112sA nb1112sG θ) * roundC0 nb1112sA nb1112sG θ *
        (1 - nb1112sA * roundK nb1112sG θ) := by
  rw [nb1112s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb1112sA) (g := nb1112sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb1112sA) (g := nb1112sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb1112s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 =
      (R / roundD 3 nb1112sA nb1112sG θ) * roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ := by
  rw [nb1112s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb1112sA) (g := nb1112sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb1112sA nb1112sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb1112s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 =
      R * ((1 - nb1112sA * roundC0 nb1112sA nb1112sG θ) / roundD 3 nb1112sA nb1112sG θ) := by
  have h := nb1112s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 =
      roundUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb1112s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 =
      R * (1 - roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ / roundD 3 nb1112sA nb1112sG θ) := by
  have h0 := nb1112s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb1112s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 =
      roundUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 0 +
        roundUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb1112sA nb1112sG θ
  set k := roundK nb1112sG θ
  set D := roundD 3 nb1112sA nb1112sG θ
  have hDpos : 0 < D := roundD_pos nb1112sA_pos nb1112sA_lt_one nb1112sG_pos
  have hD : D = 1 + (1 - nb1112sA) * c0 * (1 + k) := nb1112s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb1112sA_lt_one nb1112sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb1112sG) (θ := θ) nb1112sG_pos
  have hden : (12 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb1112s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ 1) 1 3 =
      roundC0 nb1112sA nb1112sG θ * (1 + (1 - nb1112sA) * roundK nb1112sG θ) /
        roundD 3 nb1112sA nb1112sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb1112sA_pos nb1112sA_lt_one nb1112sG_pos nb1112sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb1112s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb1112sA nb1112sG θ
  set k := roundK nb1112sG θ
  set D := roundD 3 nb1112sA nb1112sG θ
  have hDpos : 0 < D := roundD_pos nb1112sA_pos nb1112sA_lt_one nb1112sG_pos
  have hD : D = 1 + (1 - nb1112sA) * c0 * (1 + k) := nb1112s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb1112sA_lt_one nb1112sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb1112sG) (θ := θ) nb1112sG_pos
  have hden : (12 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb1112s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ 1) 2 3 =
      roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ / roundD 3 nb1112sA nb1112sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb1112sA_pos nb1112sA_lt_one nb1112sG_pos nb1112sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb1112s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb1112s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 3 =
      R * (roundC0 nb1112sA nb1112sG θ * (1 + (1 - nb1112sA) * roundK nb1112sG θ) /
        roundD 3 nb1112sA nb1112sG θ) := by
  have hunit := nb1112s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb1112sA nb1112sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb1112s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 3 =
      R * (roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ / roundD 3 nb1112sA nb1112sG θ) := by
  have hunit := nb1112s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb1112sA nb1112sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb1112s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 1 <
      roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1112s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb1112s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb1112s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb1112sA * roundC0 nb1112sA nb1112sG θ' <
      1 - nb1112sA * roundC0 nb1112sA nb1112sG θ := by
    have hmul : nb1112sA * roundC0 nb1112sA nb1112sG θ < nb1112sA * roundC0 nb1112sA nb1112sG θ' :=
      mul_lt_mul_of_pos_left hc nb1112sA_pos
    linarith
  have hApos : 0 < 1 - nb1112sA * roundC0 nb1112sA nb1112sG θ := by
    have hmul : nb1112sA * roundC0 nb1112sA nb1112sG θ < nb1112sA := by
      simpa using mul_lt_mul_of_pos_left (nb1112s_roundC0_lt_one hθ) nb1112sA_pos
    linarith [nb1112sA_lt_one]
  have hDpos : 0 < roundD 3 nb1112sA nb1112sG θ :=
    roundD_pos nb1112sA_pos nb1112sA_lt_one nb1112sG_pos
  have hD'pos : 0 < roundD 3 nb1112sA nb1112sG θ' :=
    roundD_pos nb1112sA_pos nb1112sA_lt_one nb1112sG_pos
  have hDlt := nb1112s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb1112sA * roundC0 nb1112sA nb1112sG θ') / roundD 3 nb1112sA nb1112sG θ' <
      (1 - nb1112sA * roundC0 nb1112sA nb1112sG θ) / roundD 3 nb1112sA nb1112sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb1112sA * roundC0 nb1112sA nb1112sG θ') * roundD 3 nb1112sA nb1112sG θ <
        (1 - nb1112sA * roundC0 nb1112sA nb1112sG θ) * roundD 3 nb1112sA nb1112sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb1112sA * roundC0 nb1112sA nb1112sG θ) * roundD 3 nb1112sA nb1112sG θ <
        (1 - nb1112sA * roundC0 nb1112sA nb1112sG θ) * roundD 3 nb1112sA nb1112sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb1112s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 2 <
      roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1112s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb1112s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb1112s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb1112sA nb1112sG θ' * roundK nb1112sG θ' /
        roundD 3 nb1112sA nb1112sG θ' <
      1 - roundC0 nb1112sA nb1112sG θ * roundK nb1112sG θ / roundD 3 nb1112sA nb1112sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb1112s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 3 <
      suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb1112sA_pos nb1112sA_lt_one nb1112sG_pos nb1112sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb1112sA_pos nb1112sA_lt_one nb1112sG_pos nb1112sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb1112s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb1112s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 3 <
      suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1112s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb1112s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb1112s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb1112s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 1 <
        roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 ∧
      suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 1 3 <
        suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 1 3) ∧
    (roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 2 <
        roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 ∧
      suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 2 3 <
        suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ' R) 2 3) := by
  exact ⟨⟨nb1112s_prefix_one_strictAnti hθ hθθ' hR,
      nb1112s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb1112s_prefix_two_strictAnti hθ hθθ' hR,
      nb1112s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb1112s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb1112sA_pos nb1112sA_lt_one nb1112sG_pos nb1112sG_lt_one
    hθ hR (by norm_num)

/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √2`. -/
noncomputable abbrev nb1112sS : ℝ := Real.sqrt 2

/-- The fourth-root coordinate `q = √s = 2^(1/4)`. -/
noncomputable abbrev nb1112sQ : ℝ := Real.sqrt nb1112sS

/-- The square-root coordinate `t = √6`. -/
noncomputable abbrev nb1112sT : ℝ := Real.sqrt 6

/-- The fourth-root coordinate `u = (1/24)^(1/4)`. -/
noncomputable abbrev nb1112sU : ℝ := Real.sqrt (Real.sqrt (1 / 24))

theorem nb1112sS_pos : 0 < nb1112sS := Real.sqrt_pos.2 (by norm_num)

theorem nb1112sS_sq : nb1112sS ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb1112sQ_pos : 0 < nb1112sQ := Real.sqrt_pos.2 nb1112sS_pos

theorem nb1112sQ_sq : nb1112sQ ^ 2 = nb1112sS := Real.sq_sqrt nb1112sS_pos.le

theorem nb1112sT_pos : 0 < nb1112sT := Real.sqrt_pos.2 (by norm_num)

theorem nb1112sT_sq : nb1112sT ^ 2 = 6 := Real.sq_sqrt (by norm_num)

theorem nb1112sQ_pow_four : nb1112sQ ^ 4 = 2 := by
  calc
    nb1112sQ ^ 4 = (nb1112sQ ^ 2) ^ 2 := by ring
    _ = nb1112sS ^ 2 := by rw [nb1112sQ_sq]
    _ = 2 := nb1112sS_sq

theorem nb1112sU_pos : 0 < nb1112sU :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))

theorem nb1112sU_sq : nb1112sU ^ 2 = Real.sqrt (1 / 24) :=
  Real.sq_sqrt (Real.sqrt_pos.2 (by norm_num)).le

theorem nb1112sU_pow_four : nb1112sU ^ 4 = 1 / 24 := by
  calc
    nb1112sU ^ 4 = (nb1112sU ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (1 / 24)) ^ 2 := by rw [nb1112sU_sq]
    _ = 1 / 24 := Real.sq_sqrt (by norm_num)

theorem nb1112sS_div_two_sq : (nb1112sS / 2) ^ 2 = 1 / 2 := by
  calc
    (nb1112sS / 2) ^ 2 = nb1112sS ^ 2 / 4 := by ring
    _ = 2 / 4 := by rw [nb1112sS_sq]
    _ = 1 / 2 := by norm_num

theorem nb1112sT_div_twelve_sq : (nb1112sT / 12) ^ 2 = 1 / 24 := by
  calc
    (nb1112sT / 12) ^ 2 = nb1112sT ^ 2 / 144 := by ring
    _ = 6 / 144 := by rw [nb1112sT_sq]
    _ = 1 / 24 := by norm_num

theorem nb1112sQ_cube_div_two_pow_four : (nb1112sQ ^ 3 / 2) ^ 4 = 1 / 2 := by
  calc
    (nb1112sQ ^ 3 / 2) ^ 4 = (nb1112sQ ^ 4) ^ 3 / 16 := by ring
    _ = 2 ^ 3 / 16 := by rw [nb1112sQ_pow_four]
    _ = 1 / 2 := by norm_num

theorem nb1112s_k_one : roundK nb1112sG 1 = nb1112sT / 12 := by
  unfold roundK
  rw [show nb1112sG = 1 / 24 by norm_num [nb1112sG]]
  convert (Real.pow_rpow_inv_natCast (x := (nb1112sT / 12 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1112sT_div_twelve_sq]

theorem nb1112s_c0_one : roundC0 nb1112sA nb1112sG 1 = nb1112sS / 2 := by
  unfold roundC0
  rw [nb1112s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb1112sS / 2 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1112sS_div_two_sq]

theorem nb1112s_k_three : roundK nb1112sG 3 = nb1112sU := by
  unfold roundK
  rw [show nb1112sG = 1 / 24 by norm_num [nb1112sG]]
  convert (Real.pow_rpow_inv_natCast (x := nb1112sU) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1112sU_pow_four]

theorem nb1112s_c0_three : roundC0 nb1112sA nb1112sG 3 = nb1112sQ ^ 3 / 2 := by
  unfold roundC0
  rw [nb1112s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb1112sQ ^ 3 / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1112sQ_cube_div_two_pow_four]

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb1112sDenOne : ℝ := 288 + 12 * nb1112sS + nb1112sS * nb1112sT

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb1112sDenThree : ℝ := 24 + nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU

theorem nb1112sDenOne_pos : 0 < nb1112sDenOne := by
  unfold nb1112sDenOne
  have hS := nb1112sS_pos
  have hT := nb1112sT_pos
  positivity

theorem nb1112sDenThree_pos : 0 < nb1112sDenThree := by
  unfold nb1112sDenThree
  have hQ := nb1112sQ_pos
  have hQ3 : 0 < nb1112sQ ^ 3 := by positivity
  have hU := nb1112sU_pos
  positivity

theorem nb1112s_D_one : roundD 3 nb1112sA nb1112sG 1 = nb1112sDenOne / 288 := by
  rw [nb1112s_roundD_three, nb1112s_c0_one, nb1112s_k_one]
  unfold nb1112sDenOne
  norm_num [nb1112sA]
  ring

theorem nb1112s_D_three : roundD 3 nb1112sA nb1112sG 3 = nb1112sDenThree / 24 := by
  rw [nb1112s_roundD_three, nb1112s_c0_three, nb1112s_k_three]
  unfold nb1112sDenThree
  norm_num [nb1112sA]
  ring

theorem nb1112s_prefix_one_one :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 1 =
      (288 - 132 * nb1112sS) / nb1112sDenOne := by
  rw [nb1112s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb1112s_c0_one, nb1112s_D_one]
  unfold nb1112sDenOne
  field_simp [nb1112sA, ne_of_gt nb1112sDenOne_pos]
  ring

theorem nb1112s_prefix_one_two :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 2 =
      (288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT) / nb1112sDenOne := by
  rw [nb1112s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb1112s_c0_one, nb1112s_k_one, nb1112s_D_one]
  unfold nb1112sDenOne
  field_simp [nb1112sA, ne_of_gt nb1112sDenOne_pos]
  ring

theorem nb1112s_suffix_one_one :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 1 3 =
      (144 * nb1112sS + nb1112sS * nb1112sT) / nb1112sDenOne := by
  rw [nb1112s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb1112s_c0_one, nb1112s_k_one, nb1112s_D_one]
  unfold nb1112sDenOne
  field_simp [nb1112sA, ne_of_gt nb1112sDenOne_pos]
  ring

theorem nb1112s_suffix_one_two :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 2 3 =
      (12 * nb1112sS * nb1112sT) / nb1112sDenOne := by
  rw [nb1112s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb1112s_c0_one, nb1112s_k_one, nb1112s_D_one]
  unfold nb1112sDenOne
  field_simp [nb1112sA, ne_of_gt nb1112sDenOne_pos]
  ring

theorem nb1112s_prefix_three_one :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 1 =
      (24 - 11 * nb1112sQ ^ 3) / nb1112sDenThree := by
  rw [nb1112s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb1112s_c0_three, nb1112s_D_three]
  unfold nb1112sDenThree
  field_simp [nb1112sA, ne_of_gt nb1112sDenThree_pos]
  ring

theorem nb1112s_prefix_three_two :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 2 =
      (24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree := by
  rw [nb1112s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb1112s_c0_three, nb1112s_k_three, nb1112s_D_three]
  unfold nb1112sDenThree
  field_simp [nb1112sA, ne_of_gt nb1112sDenThree_pos]
  ring

theorem nb1112s_suffix_three_one :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 1 3 =
      (12 * nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree := by
  rw [nb1112s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb1112s_c0_three, nb1112s_k_three, nb1112s_D_three]
  unfold nb1112sDenThree
  field_simp [nb1112sA, ne_of_gt nb1112sDenThree_pos]
  ring

theorem nb1112s_suffix_three_two :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 2 3 =
      (12 * nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree := by
  rw [nb1112s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb1112s_c0_three, nb1112s_k_three, nb1112s_D_three]
  unfold nb1112sDenThree
  field_simp [nb1112sA, ne_of_gt nb1112sDenThree_pos]
  ring

/-! ### Stock-scaled exact values -/

theorem nb1112s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 1 =
      ((288 - 132 * nb1112sS) / nb1112sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb1112sA nb1112sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_prefix_one_one]
  ring

theorem nb1112s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 2 =
      ((288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT) / nb1112sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb1112sA nb1112sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_prefix_one_two]
  ring

theorem nb1112s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 R) 1 =
      ((24 - 11 * nb1112sQ ^ 3) / nb1112sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb1112sA nb1112sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_prefix_three_one]
  ring

theorem nb1112s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 R) 2 =
      ((24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb1112sA nb1112sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_prefix_three_two]
  ring

theorem nb1112s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 1 3 =
      ((144 * nb1112sS + nb1112sS * nb1112sT) / nb1112sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb1112sA nb1112sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_suffix_one_one]
  ring

theorem nb1112s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 2 3 =
      ((12 * nb1112sS * nb1112sT) / nb1112sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb1112sA nb1112sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_suffix_one_two]
  ring

theorem nb1112s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 R) 1 3 =
      ((12 * nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb1112sA nb1112sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_suffix_three_one]
  ring

theorem nb1112s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 R) 2 3 =
      ((12 * nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb1112sA nb1112sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1112s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb1112s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 S) 1 <
      roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 1 ↔
    (24 - 11 * nb1112sQ ^ 3) * nb1112sDenOne * S <
      (288 - 132 * nb1112sS) * nb1112sDenThree * R := by
  rw [nb1112s_prefix_three_one_mul, nb1112s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1112sDenThree_pos nb1112sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1112s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 S) 2 <
      roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 2 ↔
    (24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU) * nb1112sDenOne * S <
      (288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT) * nb1112sDenThree * R := by
  rw [nb1112s_prefix_three_two_mul, nb1112s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1112sDenThree_pos nb1112sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1112s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 1 3 <
      suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 S) 1 3 ↔
    (144 * nb1112sS + nb1112sS * nb1112sT) * nb1112sDenThree * R <
      (12 * nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU) * nb1112sDenOne * S := by
  rw [nb1112s_suffix_one_one_mul, nb1112s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1112sDenOne_pos nb1112sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1112s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 R) 2 3 <
      suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 S) 2 3 ↔
    12 * nb1112sS * nb1112sT * nb1112sDenThree * R <
      (12 * nb1112sQ ^ 3 * nb1112sU) * nb1112sDenOne * S := by
  rw [nb1112s_suffix_one_two_mul, nb1112s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1112sDenOne_pos nb1112sDenThree_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Sharp algebraic boundaries -/

theorem nb1112sS_lt_two : nb1112sS < 2 := by
  nlinarith [nb1112sS_pos, nb1112sS_sq]

theorem nb1112sT_lt_three : nb1112sT < 3 := by
  nlinarith [nb1112sT_pos, nb1112sT_sq]

theorem nb1112sQ_gt_one : 1 < nb1112sQ := by
  have hs : 1 < nb1112sS := by nlinarith [nb1112sS_pos, nb1112sS_sq]
  nlinarith [nb1112sQ_pos, nb1112sQ_sq]

theorem nb1112sQ_cube_lt_two : nb1112sQ ^ 3 < 2 := by
  have hprod : 0 < nb1112sQ ^ 3 * (nb1112sQ - 1) :=
    mul_pos (pow_pos nb1112sQ_pos 3) (by linarith [nb1112sQ_gt_one])
  nlinarith [nb1112sQ_pow_four]

theorem nb1112sS_mul_T_lt_six : nb1112sS * nb1112sT < 6 := by
  calc
    nb1112sS * nb1112sT < 2 * nb1112sT :=
      mul_lt_mul_of_pos_right nb1112sS_lt_two nb1112sT_pos
    _ < 2 * 3 := mul_lt_mul_of_pos_left nb1112sT_lt_three (by norm_num)
    _ = 6 := by norm_num

theorem nb1112sU_lt_one : nb1112sU < 1 := by
  have hV_sq : (Real.sqrt (1 / 24)) ^ 2 = 1 / 24 := Real.sq_sqrt (by norm_num)
  have hV : Real.sqrt (1 / 24) < 1 := by
    nlinarith [Real.sqrt_nonneg (1 / 24), hV_sq]
  have hUsq : nb1112sU ^ 2 < 1 := by
    rw [nb1112sU_sq]
    exact hV
  nlinarith [nb1112sU_pos, hUsq, sq_nonneg (nb1112sU - 1)]

theorem nb1112s_prefix_three_one_numerator_pos :
    0 < 24 - 11 * nb1112sQ ^ 3 := by
  linarith [nb1112sQ_cube_lt_two]

theorem nb1112s_prefix_one_one_numerator_pos :
    0 < 288 - 132 * nb1112sS := by
  linarith [nb1112sS_lt_two]

theorem nb1112s_prefix_three_two_numerator_pos :
    0 < 24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU := by
  have hQ3pos : 0 < nb1112sQ ^ 3 := pow_pos nb1112sQ_pos 3
  have hQU : nb1112sQ ^ 3 * nb1112sU < nb1112sQ ^ 3 := by
    simpa using mul_lt_mul_of_pos_left nb1112sU_lt_one hQ3pos
  linarith [nb1112sQ_cube_lt_two, hQU]

theorem nb1112s_prefix_one_two_numerator_pos :
    0 < 288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT := by
  linarith [nb1112sS_pos, nb1112sS_mul_T_lt_six]

theorem nb1112s_suffix_one_one_numerator_pos :
    0 < 144 * nb1112sS + nb1112sS * nb1112sT := by
  have hS := nb1112sS_pos
  have hT := nb1112sT_pos
  positivity

theorem nb1112s_suffix_three_one_numerator_pos :
    0 < 12 * nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU := by
  have hQ := nb1112sQ_pos
  have hU := nb1112sU_pos
  positivity

theorem nb1112s_suffix_one_two_numerator_pos : (0 : ℝ) < 12 * nb1112sS * nb1112sT := by
  have hS := nb1112sS_pos
  have hT := nb1112sT_pos
  positivity

theorem nb1112s_suffix_three_two_numerator_pos :
    0 < 12 * nb1112sQ ^ 3 * nb1112sU := by
  have hQ := nb1112sQ_pos
  have hU := nb1112sU_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb1112sPrefixOneBoundary : ℝ :=
  (24 - 11 * nb1112sQ ^ 3) * nb1112sDenOne /
    ((288 - 132 * nb1112sS) * nb1112sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb1112sPrefixTwoBoundary : ℝ :=
  (24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU) * nb1112sDenOne /
    ((288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT) * nb1112sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb1112sSuffixOneBoundary : ℝ :=
  (144 * nb1112sS + nb1112sS * nb1112sT) * nb1112sDenThree /
    ((12 * nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU) * nb1112sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb1112sSuffixTwoBoundary : ℝ :=
  12 * nb1112sS * nb1112sT * nb1112sDenThree /
    ((12 * nb1112sQ ^ 3 * nb1112sU) * nb1112sDenOne)

theorem nb1112sPrefixOneBoundary_pos : 0 < nb1112sPrefixOneBoundary := by
  unfold nb1112sPrefixOneBoundary
  exact div_pos
    (mul_pos nb1112s_prefix_three_one_numerator_pos nb1112sDenOne_pos)
    (mul_pos nb1112s_prefix_one_one_numerator_pos nb1112sDenThree_pos)

theorem nb1112sPrefixTwoBoundary_pos : 0 < nb1112sPrefixTwoBoundary := by
  unfold nb1112sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb1112s_prefix_three_two_numerator_pos nb1112sDenOne_pos)
    (mul_pos nb1112s_prefix_one_two_numerator_pos nb1112sDenThree_pos)

theorem nb1112sSuffixOneBoundary_pos : 0 < nb1112sSuffixOneBoundary := by
  unfold nb1112sSuffixOneBoundary
  exact div_pos
    (mul_pos nb1112s_suffix_one_one_numerator_pos nb1112sDenThree_pos)
    (mul_pos nb1112s_suffix_three_one_numerator_pos nb1112sDenOne_pos)

theorem nb1112sSuffixTwoBoundary_pos : 0 < nb1112sSuffixTwoBoundary := by
  unfold nb1112sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb1112s_suffix_one_two_numerator_pos nb1112sDenThree_pos)
    (mul_pos nb1112s_suffix_three_two_numerator_pos nb1112sDenOne_pos)


theorem nb1112s_prefix_one_boundary :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 1 =
      roundPrefixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 1 nb1112sPrefixOneBoundary) 1 := by
  rw [nb1112s_prefix_three_one_mul, nb1112s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb1112sPrefixOneBoundary
  let A3 : ℝ := 24 - 11 * nb1112sQ ^ 3
  let A1 : ℝ := 288 - 132 * nb1112sS
  let D1 : ℝ := nb1112sDenOne
  let D3 : ℝ := nb1112sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb1112s_prefix_one_one_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb1112sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb1112sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb1112s_prefix_two_boundary :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 2 =
      roundPrefixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 1 nb1112sPrefixTwoBoundary) 2 := by
  rw [nb1112s_prefix_three_two_mul, nb1112s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb1112sPrefixTwoBoundary
  let A3 : ℝ := 24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU
  let A1 : ℝ := 288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT
  let D1 : ℝ := nb1112sDenOne
  let D3 : ℝ := nb1112sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb1112s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb1112sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb1112sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb1112s_suffix_one_boundary :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 1 3 =
      suffixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 3 nb1112sSuffixOneBoundary) 1 3 := by
  rw [nb1112s_suffix_one_one_mul, nb1112s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb1112sSuffixOneBoundary
  field_simp [ne_of_gt nb1112sDenOne_pos, ne_of_gt nb1112sDenThree_pos,
    ne_of_gt nb1112s_suffix_three_one_numerator_pos]

theorem nb1112s_suffix_two_boundary :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 2 3 =
      suffixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 3 nb1112sSuffixTwoBoundary) 2 3 := by
  rw [nb1112s_suffix_one_two_mul, nb1112s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb1112sSuffixTwoBoundary
  field_simp [ne_of_gt nb1112sDenOne_pos, ne_of_gt nb1112sDenThree_pos,
    ne_of_gt nb1112s_suffix_three_two_numerator_pos]

/-! ### Boundary and reversal witnesses -/

theorem nb1112s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 1 =
      roundPrefixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 1 nb1112sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 1 <
        roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 1 ∧
      roundPrefixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 1 (nb1112sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 1) := by
  refine ⟨nb1112s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb1112s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1112s_prefix_one_boundary
    rw [nb1112s_prefix_three_one_mul, nb1112s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb1112s_prefix_one_one_mul, nb1112s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (24 - 11 * nb1112sQ ^ 3) / nb1112sDenThree :=
      div_pos nb1112s_prefix_three_one_numerator_pos nb1112sDenThree_pos
    calc
      ((288 - 132 * nb1112sS) / nb1112sDenOne) * (nb1112sPrefixOneBoundary / 2) =
          (((288 - 132 * nb1112sS) / nb1112sDenOne) * nb1112sPrefixOneBoundary) / 2 := by ring
      _ = ((24 - 11 * nb1112sQ ^ 3) / nb1112sDenThree) / 2 := by rw [← hb]
      _ < (24 - 11 * nb1112sQ ^ 3) / nb1112sDenThree := by linarith

theorem nb1112s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 2 =
      roundPrefixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 1 nb1112sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 2 <
        roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 2 ∧
      roundPrefixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 1 (nb1112sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 2) := by
  refine ⟨nb1112s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb1112s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1112s_prefix_two_boundary
    rw [nb1112s_prefix_three_two_mul, nb1112s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb1112s_prefix_one_two_mul, nb1112s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU) /
        nb1112sDenThree :=
      div_pos nb1112s_prefix_three_two_numerator_pos nb1112sDenThree_pos
    calc
      ((288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT) / nb1112sDenOne) *
          (nb1112sPrefixTwoBoundary / 2) =
          (((288 + 12 * nb1112sS - 11 * nb1112sS * nb1112sT) / nb1112sDenOne) *
            nb1112sPrefixTwoBoundary) / 2 := by ring
      _ = ((24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU) /
          nb1112sDenThree) / 2 := by rw [← hb]
      _ < (24 + nb1112sQ ^ 3 - 11 * nb1112sQ ^ 3 * nb1112sU) /
          nb1112sDenThree := by linarith

theorem nb1112s_suffix_one_boundary_and_reversal :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 1 3 =
      suffixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 3 nb1112sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 1 3 <
        suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 1 3 ∧
      suffixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 3 (nb1112sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 1 3) := by
  refine ⟨nb1112s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb1112s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1112s_suffix_one_boundary
    rw [nb1112s_suffix_one_one_mul, nb1112s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb1112s_suffix_three_one_mul, nb1112s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (144 * nb1112sS + nb1112sS * nb1112sT) / nb1112sDenOne :=
      div_pos nb1112s_suffix_one_one_numerator_pos nb1112sDenOne_pos
    calc
      ((12 * nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree) *
          (nb1112sSuffixOneBoundary / 2) =
        (((12 * nb1112sQ ^ 3 + nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree) *
          nb1112sSuffixOneBoundary) / 2 := by ring
      _ = ((144 * nb1112sS + nb1112sS * nb1112sT) / nb1112sDenOne) / 2 := by rw [← hb]
      _ < (144 * nb1112sS + nb1112sS * nb1112sT) / nb1112sDenOne := by linarith

theorem nb1112s_suffix_two_boundary_and_reversal :
    suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 2 3 =
      suffixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 3 nb1112sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 2 3 <
        suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 3 1) 2 3 ∧
      suffixUse nb1112sA
        (roundOptimalPlan 3 nb1112sA nb1112sG 3 (nb1112sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb1112sA (roundOptimalPlan 3 nb1112sA nb1112sG 1 1) 2 3) := by
  refine ⟨nb1112s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb1112s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1112s_suffix_two_boundary
    rw [nb1112s_suffix_one_two_mul, nb1112s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb1112s_suffix_three_two_mul, nb1112s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < (12 * nb1112sS * nb1112sT) / nb1112sDenOne :=
      div_pos nb1112s_suffix_one_two_numerator_pos nb1112sDenOne_pos
    calc
      ((12 * nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree) *
          (nb1112sSuffixTwoBoundary / 2) =
        (((12 * nb1112sQ ^ 3 * nb1112sU) / nb1112sDenThree) *
          nb1112sSuffixTwoBoundary) / 2 := by ring
      _ = ((12 * nb1112sS * nb1112sT) / nb1112sDenOne) / 2 := by rw [← hb]
      _ < (12 * nb1112sS * nb1112sT) / nb1112sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaElevenTwelfthsTwentyFourthGeneral
