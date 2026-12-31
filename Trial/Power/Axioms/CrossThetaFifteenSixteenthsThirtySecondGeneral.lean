import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons at `a = 15/16`, `g = 1/32`

On the non-balanced three-round slice `a = 15/16`, `g = 1/32`, the
first-interior base is `1/2` and the geometric base is `1/32`.  For arbitrary
`θ > 0` we prove the strict no-ban regime, closed forms for every dated use,
prefix and suffix, and strict prefix-decrease/suffix-increase comparative
statics.  At `θ = 1` the values involve `s = √2`, while at `θ = 3`
they involve the fourth roots `q = 2^(1/4)` and `u = (1/32)^(1/4)`.
The resulting exact cross-theta-stock thresholds are proved as if-and-only-if
inequalities, with boundary and reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaFifteenSixteenthsThirtySecondGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb1516sA : ℝ := 15 / 16

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb1516sG : ℝ := 1 / 32

theorem nb1516sA_pos : 0 < nb1516sA := by norm_num [nb1516sA]

theorem nb1516sA_lt_one : nb1516sA < 1 := by norm_num [nb1516sA]

theorem nb1516sG_pos : 0 < nb1516sG := by norm_num [nb1516sG]

theorem nb1516sG_lt_one : nb1516sG < 1 := by norm_num [nb1516sG]

theorem nb1516sA_add_nb1516sG_lt_one : nb1516sA + nb1516sG < 1 := by
  norm_num [nb1516sA, nb1516sG]

/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb1516s_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb1516sA + nb1516sG * nb1516sA ^ (θ + 1) < 1 := by
  have hpow : nb1516sA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb1516sA_pos.le nb1516sA_lt_one (by linarith)
  have hmul : nb1516sG * nb1516sA ^ (θ + 1) < nb1516sG := by
    simpa using mul_lt_mul_of_pos_left hpow nb1516sG_pos
  linarith [nb1516sA_add_nb1516sG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb1516s_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb1516sA nb1516sG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb1516s_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb1516s_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb1516sA nb1516sG θ R = roundCandV 3 nb1516sA nb1516sG θ R := by
  unfold roundOptimalPlan
  rw [nb1516s_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb1516sA nb1516sG θ R nb1516sA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb1516s_roundD_three (θ : ℝ) :
    roundD 3 nb1516sA nb1516sG θ =
      1 + (1 - nb1516sA) * roundC0 nb1516sA nb1516sG θ * (1 + roundK nb1516sG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb1516sA]

/-- The base of the first-interior ratio is `1/2`. -/
theorem nb1516s_roundC0_base : nb1516sG / (1 - nb1516sA) = 1 / 2 := by
  norm_num [nb1516sA, nb1516sG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb1516s_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb1516sG θ < roundK nb1516sG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb1516sG_pos nb1516sG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb1516s_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1516sA nb1516sG θ < roundC0 nb1516sA nb1516sG θ' := by
  unfold roundC0
  rw [nb1516s_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb1516s_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb1516sA nb1516sG θ < 1 := by
  unfold roundC0
  rw [nb1516s_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb1516s_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb1516sA nb1516sG θ < roundD 3 nb1516sA nb1516sG θ' := by
  rw [nb1516s_roundD_three, nb1516s_roundD_three]
  have hc := nb1516s_roundC0_strictMono hθ hθθ'
  have hk := nb1516s_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb1516sA nb1516sG θ' :=
    roundC0_pos (a := nb1516sA) (g := nb1516sG) (θ := θ') nb1516sA_lt_one nb1516sG_pos
  have hkpos : 0 < roundK nb1516sG θ := roundK_pos (g := nb1516sG) (θ := θ) nb1516sG_pos
  have hx : 0 < 1 - nb1516sA := by linarith [nb1516sA_lt_one]
  have ha : roundC0 nb1516sA nb1516sG θ * (1 + roundK nb1516sG θ) <
      roundC0 nb1516sA nb1516sG θ' * (1 + roundK nb1516sG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb1516sA nb1516sG θ' * (1 + roundK nb1516sG θ) <
      roundC0 nb1516sA nb1516sG θ' * (1 + roundK nb1516sG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb1516sG θ < 1 + roundK nb1516sG θ') hc'pos
  have h1 : roundC0 nb1516sA nb1516sG θ * (1 + roundK nb1516sG θ) <
      roundC0 nb1516sA nb1516sG θ' * (1 + roundK nb1516sG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb1516s_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ <
      roundC0 nb1516sA nb1516sG θ' * roundK nb1516sG θ' := by
  have hc := nb1516s_roundC0_strictMono hθ hθθ'
  have hk := nb1516s_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb1516sG θ := roundK_pos (g := nb1516sG) (θ := θ) nb1516sG_pos
  have hc'pos : 0 < roundC0 nb1516sA nb1516sG θ' :=
    roundC0_pos (a := nb1516sA) (g := nb1516sG) (θ := θ') nb1516sA_lt_one nb1516sG_pos
  have h1 : roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ <
      roundC0 nb1516sA nb1516sG θ' * roundK nb1516sG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb1516sA nb1516sG θ' * roundK nb1516sG θ <
      roundC0 nb1516sA nb1516sG θ' * roundK nb1516sG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb1516s_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ / roundD 3 nb1516sA nb1516sG θ <
      roundC0 nb1516sA nb1516sG θ' * roundK nb1516sG θ' / roundD 3 nb1516sA nb1516sG θ' := by
  set c0 := roundC0 nb1516sA nb1516sG θ
  set c0' := roundC0 nb1516sA nb1516sG θ'
  set k := roundK nb1516sG θ
  set k' := roundK nb1516sG θ'
  set D := roundD 3 nb1516sA nb1516sG θ
  set D' := roundD 3 nb1516sA nb1516sG θ'
  have hDpos : 0 < D := roundD_pos nb1516sA_pos nb1516sA_lt_one nb1516sG_pos
  have hD'pos : 0 < D' := roundD_pos nb1516sA_pos nb1516sA_lt_one nb1516sG_pos
  have hD : D = 1 + (1 - nb1516sA) * c0 * (1 + k) := nb1516s_roundD_three θ
  have hD' : D' = 1 + (1 - nb1516sA) * c0' * (1 + k') := nb1516s_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb1516s_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb1516sA_lt_one nb1516sG_pos
  have hc'pos : 0 < c0' := roundC0_pos nb1516sA_lt_one nb1516sG_pos
  have hk : k < k' := nb1516s_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb1516sA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb1516sA := by linarith [nb1516sA_lt_one]
  have hprodpos : 0 < (1 - nb1516sA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt

/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb1516s_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 0 =
      (R / roundD 3 nb1516sA nb1516sG θ) * (1 - nb1516sA * roundC0 nb1516sA nb1516sG θ) := by
  rw [nb1516s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb1516sA) (g := nb1516sG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb1516sA) (g := nb1516sG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb1516s_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 =
      (R / roundD 3 nb1516sA nb1516sG θ) * roundC0 nb1516sA nb1516sG θ *
        (1 - nb1516sA * roundK nb1516sG θ) := by
  rw [nb1516s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb1516sA) (g := nb1516sG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb1516sA) (g := nb1516sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb1516s_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 =
      (R / roundD 3 nb1516sA nb1516sG θ) * roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ := by
  rw [nb1516s_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb1516sA) (g := nb1516sG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb1516sA nb1516sG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb1516s_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 =
      R * ((1 - nb1516sA * roundC0 nb1516sA nb1516sG θ) / roundD 3 nb1516sA nb1516sG θ) := by
  have h := nb1516s_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 =
      roundUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb1516s_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 =
      R * (1 - roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ / roundD 3 nb1516sA nb1516sG θ) := by
  have h0 := nb1516s_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb1516s_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 =
      roundUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 0 +
        roundUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb1516sA nb1516sG θ
  set k := roundK nb1516sG θ
  set D := roundD 3 nb1516sA nb1516sG θ
  have hDpos : 0 < D := roundD_pos nb1516sA_pos nb1516sA_lt_one nb1516sG_pos
  have hD : D = 1 + (1 - nb1516sA) * c0 * (1 + k) := nb1516s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb1516sA_lt_one nb1516sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb1516sG) (θ := θ) nb1516sG_pos
  have hden : (16 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb1516s_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ 1) 1 3 =
      roundC0 nb1516sA nb1516sG θ * (1 + (1 - nb1516sA) * roundK nb1516sG θ) /
        roundD 3 nb1516sA nb1516sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb1516sA_pos nb1516sA_lt_one nb1516sG_pos nb1516sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb1516s_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb1516sA nb1516sG θ
  set k := roundK nb1516sG θ
  set D := roundD 3 nb1516sA nb1516sG θ
  have hDpos : 0 < D := roundD_pos nb1516sA_pos nb1516sA_lt_one nb1516sG_pos
  have hD : D = 1 + (1 - nb1516sA) * c0 * (1 + k) := nb1516s_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb1516sA_lt_one nb1516sG_pos
  have hkpos : 0 < k := roundK_pos (g := nb1516sG) (θ := θ) nb1516sG_pos
  have hden : (16 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb1516s_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ 1) 2 3 =
      roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ / roundD 3 nb1516sA nb1516sG θ := by
  rw [suffixUse_eq_stock_sub_prefix nb1516sA_pos nb1516sA_lt_one nb1516sG_pos nb1516sG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb1516s_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb1516s_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 3 =
      R * (roundC0 nb1516sA nb1516sG θ * (1 + (1 - nb1516sA) * roundK nb1516sG θ) /
        roundD 3 nb1516sA nb1516sG θ) := by
  have hunit := nb1516s_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb1516sA nb1516sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb1516s_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 3 =
      R * (roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ / roundD 3 nb1516sA nb1516sG θ) := by
  have hunit := nb1516s_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb1516sA nb1516sG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb1516s_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 1 <
      roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1516s_prefix_one_formula (θ := θ') (R := R) hθ',
    nb1516s_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb1516s_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb1516sA * roundC0 nb1516sA nb1516sG θ' <
      1 - nb1516sA * roundC0 nb1516sA nb1516sG θ := by
    have hmul : nb1516sA * roundC0 nb1516sA nb1516sG θ < nb1516sA * roundC0 nb1516sA nb1516sG θ' :=
      mul_lt_mul_of_pos_left hc nb1516sA_pos
    linarith
  have hApos : 0 < 1 - nb1516sA * roundC0 nb1516sA nb1516sG θ := by
    have hmul : nb1516sA * roundC0 nb1516sA nb1516sG θ < nb1516sA := by
      simpa using mul_lt_mul_of_pos_left (nb1516s_roundC0_lt_one hθ) nb1516sA_pos
    linarith [nb1516sA_lt_one]
  have hDpos : 0 < roundD 3 nb1516sA nb1516sG θ :=
    roundD_pos nb1516sA_pos nb1516sA_lt_one nb1516sG_pos
  have hD'pos : 0 < roundD 3 nb1516sA nb1516sG θ' :=
    roundD_pos nb1516sA_pos nb1516sA_lt_one nb1516sG_pos
  have hDlt := nb1516s_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb1516sA * roundC0 nb1516sA nb1516sG θ') / roundD 3 nb1516sA nb1516sG θ' <
      (1 - nb1516sA * roundC0 nb1516sA nb1516sG θ) / roundD 3 nb1516sA nb1516sG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb1516sA * roundC0 nb1516sA nb1516sG θ') * roundD 3 nb1516sA nb1516sG θ <
        (1 - nb1516sA * roundC0 nb1516sA nb1516sG θ) * roundD 3 nb1516sA nb1516sG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb1516sA * roundC0 nb1516sA nb1516sG θ) * roundD 3 nb1516sA nb1516sG θ <
        (1 - nb1516sA * roundC0 nb1516sA nb1516sG θ) * roundD 3 nb1516sA nb1516sG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb1516s_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 2 <
      roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1516s_prefix_two_formula (θ := θ') (R := R) hθ',
    nb1516s_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb1516s_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb1516sA nb1516sG θ' * roundK nb1516sG θ' /
        roundD 3 nb1516sA nb1516sG θ' <
      1 - roundC0 nb1516sA nb1516sG θ * roundK nb1516sG θ / roundD 3 nb1516sA nb1516sG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb1516s_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 3 <
      suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb1516sA_pos nb1516sA_lt_one nb1516sG_pos nb1516sG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb1516sA_pos nb1516sA_lt_one nb1516sG_pos nb1516sG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb1516s_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb1516s_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 3 <
      suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb1516s_suffix_two_formula (θ := θ) (R := R) hθ,
    nb1516s_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb1516s_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb1516s_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 1 <
        roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 ∧
      suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 1 3 <
        suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 1 3) ∧
    (roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 2 <
        roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 ∧
      suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 2 3 <
        suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ' R) 2 3) := by
  exact ⟨⟨nb1516s_prefix_one_strictAnti hθ hθθ' hR,
      nb1516s_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb1516s_prefix_two_strictAnti hθ hθθ' hR,
      nb1516s_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb1516s_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb1516sA_pos nb1516sA_lt_one nb1516sG_pos nb1516sG_lt_one
    hθ hR (by norm_num)

/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate `s = √2`. -/
noncomputable abbrev nb1516sS : ℝ := Real.sqrt 2

/-- The fourth-root coordinate `q = √s = 2^(1/4)`. -/
noncomputable abbrev nb1516sQ : ℝ := Real.sqrt nb1516sS

/-- The fourth-root coordinate `u = (1/32)^(1/4)`. -/
noncomputable abbrev nb1516sU : ℝ := Real.sqrt (Real.sqrt (1 / 32))

theorem nb1516sS_pos : 0 < nb1516sS := Real.sqrt_pos.2 (by norm_num)

theorem nb1516sS_sq : nb1516sS ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem nb1516sQ_pos : 0 < nb1516sQ := Real.sqrt_pos.2 nb1516sS_pos

theorem nb1516sQ_sq : nb1516sQ ^ 2 = nb1516sS := Real.sq_sqrt nb1516sS_pos.le

theorem nb1516sQ_pow_four : nb1516sQ ^ 4 = 2 := by
  calc
    nb1516sQ ^ 4 = (nb1516sQ ^ 2) ^ 2 := by ring
    _ = nb1516sS ^ 2 := by rw [nb1516sQ_sq]
    _ = 2 := nb1516sS_sq

theorem nb1516sU_pos : 0 < nb1516sU :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))

theorem nb1516sU_sq : nb1516sU ^ 2 = Real.sqrt (1 / 32) :=
  Real.sq_sqrt (Real.sqrt_pos.2 (by norm_num)).le

theorem nb1516sU_pow_four : nb1516sU ^ 4 = 1 / 32 := by
  calc
    nb1516sU ^ 4 = (nb1516sU ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (1 / 32)) ^ 2 := by rw [nb1516sU_sq]
    _ = 1 / 32 := Real.sq_sqrt (by norm_num)

theorem nb1516sS_div_two_sq : (nb1516sS / 2) ^ 2 = 1 / 2 := by
  calc
    (nb1516sS / 2) ^ 2 = nb1516sS ^ 2 / 4 := by ring
    _ = 2 / 4 := by rw [nb1516sS_sq]
    _ = 1 / 2 := by norm_num

theorem nb1516sS_div_eight_sq : (nb1516sS / 8) ^ 2 = 1 / 32 := by
  calc
    (nb1516sS / 8) ^ 2 = nb1516sS ^ 2 / 64 := by ring
    _ = 2 / 64 := by rw [nb1516sS_sq]
    _ = 1 / 32 := by norm_num

theorem nb1516sQ_cube_div_two_pow_four : (nb1516sQ ^ 3 / 2) ^ 4 = 1 / 2 := by
  calc
    (nb1516sQ ^ 3 / 2) ^ 4 = (nb1516sQ ^ 4) ^ 3 / 16 := by ring
    _ = 2 ^ 3 / 16 := by rw [nb1516sQ_pow_four]
    _ = 1 / 2 := by norm_num

theorem nb1516s_k_one : roundK nb1516sG 1 = nb1516sS / 8 := by
  unfold roundK
  rw [show nb1516sG = 1 / 32 by norm_num [nb1516sG]]
  convert (Real.pow_rpow_inv_natCast (x := (nb1516sS / 8 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1516sS_div_eight_sq]

theorem nb1516s_c0_one : roundC0 nb1516sA nb1516sG 1 = nb1516sS / 2 := by
  unfold roundC0
  rw [nb1516s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb1516sS / 2 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1516sS_div_two_sq]

theorem nb1516s_k_three : roundK nb1516sG 3 = nb1516sU := by
  unfold roundK
  rw [show nb1516sG = 1 / 32 by norm_num [nb1516sG]]
  convert (Real.pow_rpow_inv_natCast (x := nb1516sU) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1516sU_pow_four]

theorem nb1516s_c0_three : roundC0 nb1516sA nb1516sG 3 = nb1516sQ ^ 3 / 2 := by
  unfold roundC0
  rw [nb1516s_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb1516sQ ^ 3 / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  norm_num [nb1516sQ_cube_div_two_pow_four]

/-- Scaled denominator of the exponent-one exact values. -/
noncomputable abbrev nb1516sDenOne : ℝ := 129 + 4 * nb1516sS

/-- Scaled denominator of the exponent-three exact values. -/
noncomputable abbrev nb1516sDenThree : ℝ := 32 + nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU

theorem nb1516sDenOne_pos : 0 < nb1516sDenOne := by
  unfold nb1516sDenOne
  have hS := nb1516sS_pos
  positivity

theorem nb1516sDenThree_pos : 0 < nb1516sDenThree := by
  unfold nb1516sDenThree
  have hQ := nb1516sQ_pos
  have hQ3 : 0 < nb1516sQ ^ 3 := by positivity
  have hU := nb1516sU_pos
  positivity

theorem nb1516s_D_one : roundD 3 nb1516sA nb1516sG 1 = nb1516sDenOne / 128 := by
  rw [nb1516s_roundD_three, nb1516s_c0_one, nb1516s_k_one]
  unfold nb1516sDenOne
  norm_num [nb1516sA]
  nlinarith [nb1516sS_sq]

theorem nb1516s_D_three : roundD 3 nb1516sA nb1516sG 3 = nb1516sDenThree / 32 := by
  rw [nb1516s_roundD_three, nb1516s_c0_three, nb1516s_k_three]
  unfold nb1516sDenThree
  norm_num [nb1516sA]
  ring

theorem nb1516s_prefix_one_one :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 1 =
      (128 - 60 * nb1516sS) / nb1516sDenOne := by
  rw [nb1516s_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb1516s_c0_one, nb1516s_D_one]
  unfold nb1516sDenOne
  field_simp [nb1516sA, ne_of_gt nb1516sDenOne_pos]
  ring

theorem nb1516s_prefix_one_two :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 2 =
      (113 + 4 * nb1516sS) / nb1516sDenOne := by
  rw [nb1516s_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb1516s_c0_one, nb1516s_k_one, nb1516s_D_one]
  unfold nb1516sDenOne
  field_simp [nb1516sA, ne_of_gt nb1516sDenOne_pos]
  nlinarith [nb1516sS_sq]

theorem nb1516s_suffix_one_one :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 1 3 =
      (1 + 64 * nb1516sS) / nb1516sDenOne := by
  rw [nb1516s_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb1516s_c0_one, nb1516s_k_one, nb1516s_D_one]
  unfold nb1516sDenOne
  field_simp [nb1516sA, ne_of_gt nb1516sDenOne_pos]
  nlinarith [nb1516sS_sq]

theorem nb1516s_suffix_one_two :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 2 3 =
      16 / nb1516sDenOne := by
  rw [nb1516s_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb1516s_c0_one, nb1516s_k_one, nb1516s_D_one]
  unfold nb1516sDenOne
  field_simp [nb1516sA, ne_of_gt nb1516sDenOne_pos]
  nlinarith [nb1516sS_sq]

theorem nb1516s_prefix_three_one :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 1 =
      (32 - 15 * nb1516sQ ^ 3) / nb1516sDenThree := by
  rw [nb1516s_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb1516s_c0_three, nb1516s_D_three]
  unfold nb1516sDenThree
  field_simp [nb1516sA, ne_of_gt nb1516sDenThree_pos]
  ring

theorem nb1516s_prefix_three_two :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 2 =
      (32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree := by
  rw [nb1516s_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb1516s_c0_three, nb1516s_k_three, nb1516s_D_three]
  unfold nb1516sDenThree
  field_simp [nb1516sA, ne_of_gt nb1516sDenThree_pos]
  ring

theorem nb1516s_suffix_three_one :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 1 3 =
      (16 * nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree := by
  rw [nb1516s_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb1516s_c0_three, nb1516s_k_three, nb1516s_D_three]
  unfold nb1516sDenThree
  field_simp [nb1516sA, ne_of_gt nb1516sDenThree_pos]
  ring

theorem nb1516s_suffix_three_two :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 2 3 =
      (16 * nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree := by
  rw [nb1516s_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb1516s_c0_three, nb1516s_k_three, nb1516s_D_three]
  unfold nb1516sDenThree
  field_simp [nb1516sA, ne_of_gt nb1516sDenThree_pos]
  ring

/-! ### Stock-scaled exact values -/

theorem nb1516s_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 1 =
      ((128 - 60 * nb1516sS) / nb1516sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb1516sA nb1516sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_prefix_one_one]
  ring

theorem nb1516s_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 2 =
      ((113 + 4 * nb1516sS) / nb1516sDenOne) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb1516sA nb1516sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_prefix_one_two]
  ring

theorem nb1516s_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 R) 1 =
      ((32 - 15 * nb1516sQ ^ 3) / nb1516sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb1516sA nb1516sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_prefix_three_one]
  ring

theorem nb1516s_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 R) 2 =
      ((32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb1516sA nb1516sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_prefix_three_two]
  ring

theorem nb1516s_suffix_one_one_mul (R : ℝ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 1 3 =
      ((1 + 64 * nb1516sS) / nb1516sDenOne) * R := by
  have h := suffixUse_scale 3 1 nb1516sA nb1516sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_suffix_one_one]
  ring

theorem nb1516s_suffix_one_two_mul (R : ℝ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 2 3 =
      (16 / nb1516sDenOne) * R := by
  have h := suffixUse_scale 3 2 nb1516sA nb1516sG 1 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_suffix_one_two]
  ring

theorem nb1516s_suffix_three_one_mul (R : ℝ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 R) 1 3 =
      ((16 * nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree) * R := by
  have h := suffixUse_scale 3 1 nb1516sA nb1516sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_suffix_three_one]
  ring

theorem nb1516s_suffix_three_two_mul (R : ℝ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 R) 2 3 =
      ((16 * nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree) * R := by
  have h := suffixUse_scale 3 2 nb1516sA nb1516sG 3 1 R
  simp only [mul_one] at h
  rw [h, nb1516s_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb1516s_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 S) 1 <
      roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 1 ↔
    (32 - 15 * nb1516sQ ^ 3) * nb1516sDenOne * S <
      (128 - 60 * nb1516sS) * nb1516sDenThree * R := by
  rw [nb1516s_prefix_three_one_mul, nb1516s_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1516sDenThree_pos nb1516sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1516s_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 S) 2 <
      roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 2 ↔
    (32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU) * nb1516sDenOne * S <
      (113 + 4 * nb1516sS) * nb1516sDenThree * R := by
  rw [nb1516s_prefix_three_two_mul, nb1516s_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1516sDenThree_pos nb1516sDenOne_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1516s_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 1 3 <
      suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 S) 1 3 ↔
    (1 + 64 * nb1516sS) * nb1516sDenThree * R <
      (16 * nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU) * nb1516sDenOne * S := by
  rw [nb1516s_suffix_one_one_mul, nb1516s_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1516sDenOne_pos nb1516sDenThree_pos]
  constructor <;> intro h <;> nlinarith

theorem nb1516s_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 R) 2 3 <
      suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 S) 2 3 ↔
    16 * nb1516sDenThree * R <
      (16 * nb1516sQ ^ 3 * nb1516sU) * nb1516sDenOne * S := by
  rw [nb1516s_suffix_one_two_mul, nb1516s_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb1516sDenOne_pos nb1516sDenThree_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Sharp algebraic boundaries -/

theorem nb1516sS_lt_two : nb1516sS < 2 := by
  nlinarith [nb1516sS_pos, nb1516sS_sq]

theorem nb1516sQ_gt_one : 1 < nb1516sQ := by
  have hs : 1 < nb1516sS := by nlinarith [nb1516sS_pos, nb1516sS_sq]
  nlinarith [nb1516sQ_pos, nb1516sQ_sq]

theorem nb1516sQ_cube_lt_two : nb1516sQ ^ 3 < 2 := by
  have hprod : 0 < nb1516sQ ^ 3 * (nb1516sQ - 1) :=
    mul_pos (pow_pos nb1516sQ_pos 3) (by linarith [nb1516sQ_gt_one])
  nlinarith [nb1516sQ_pow_four]

theorem nb1516sU_lt_one : nb1516sU < 1 := by
  have hV_sq : (Real.sqrt (1 / 32)) ^ 2 = 1 / 32 := Real.sq_sqrt (by norm_num)
  have hV : Real.sqrt (1 / 32) < 1 := by
    nlinarith [Real.sqrt_nonneg (1 / 32), hV_sq]
  have hUsq : nb1516sU ^ 2 < 1 := by
    rw [nb1516sU_sq]
    exact hV
  nlinarith [nb1516sU_pos, hUsq, sq_nonneg (nb1516sU - 1)]

theorem nb1516s_prefix_three_one_numerator_pos :
    0 < 32 - 15 * nb1516sQ ^ 3 := by
  linarith [nb1516sQ_cube_lt_two]

theorem nb1516s_prefix_one_one_numerator_pos :
    0 < 128 - 60 * nb1516sS := by
  linarith [nb1516sS_lt_two]

theorem nb1516s_prefix_three_two_numerator_pos :
    0 < 32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU := by
  have hQ3pos : 0 < nb1516sQ ^ 3 := pow_pos nb1516sQ_pos 3
  have hQU : nb1516sQ ^ 3 * nb1516sU < nb1516sQ ^ 3 := by
    simpa using mul_lt_mul_of_pos_left nb1516sU_lt_one hQ3pos
  linarith [nb1516sQ_cube_lt_two, hQU]

theorem nb1516s_prefix_one_two_numerator_pos :
    0 < 113 + 4 * nb1516sS := by
  linarith [nb1516sS_pos]

theorem nb1516s_suffix_one_one_numerator_pos :
    0 < 1 + 64 * nb1516sS := by
  have hS := nb1516sS_pos
  positivity

theorem nb1516s_suffix_three_one_numerator_pos :
    0 < 16 * nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU := by
  have hQ := nb1516sQ_pos
  have hU := nb1516sU_pos
  positivity

theorem nb1516s_suffix_one_two_numerator_pos : (0 : ℝ) < 16 := by
  norm_num

theorem nb1516s_suffix_three_two_numerator_pos :
    0 < 16 * nb1516sQ ^ 3 * nb1516sU := by
  have hQ := nb1516sQ_pos
  have hU := nb1516sU_pos
  positivity

/-- The exponent-one stock matching the first prefix at exponent three and unit stock. -/
noncomputable abbrev nb1516sPrefixOneBoundary : ℝ :=
  (32 - 15 * nb1516sQ ^ 3) * nb1516sDenOne /
    ((128 - 60 * nb1516sS) * nb1516sDenThree)

/-- The exponent-one stock matching the second prefix at exponent three and unit stock. -/
noncomputable abbrev nb1516sPrefixTwoBoundary : ℝ :=
  (32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU) * nb1516sDenOne /
    ((113 + 4 * nb1516sS) * nb1516sDenThree)

/-- The exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb1516sSuffixOneBoundary : ℝ :=
  (1 + 64 * nb1516sS) * nb1516sDenThree /
    ((16 * nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU) * nb1516sDenOne)

/-- The exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb1516sSuffixTwoBoundary : ℝ :=
  16 * nb1516sDenThree /
    ((16 * nb1516sQ ^ 3 * nb1516sU) * nb1516sDenOne)

theorem nb1516sPrefixOneBoundary_pos : 0 < nb1516sPrefixOneBoundary := by
  unfold nb1516sPrefixOneBoundary
  exact div_pos
    (mul_pos nb1516s_prefix_three_one_numerator_pos nb1516sDenOne_pos)
    (mul_pos nb1516s_prefix_one_one_numerator_pos nb1516sDenThree_pos)

theorem nb1516sPrefixTwoBoundary_pos : 0 < nb1516sPrefixTwoBoundary := by
  unfold nb1516sPrefixTwoBoundary
  exact div_pos
    (mul_pos nb1516s_prefix_three_two_numerator_pos nb1516sDenOne_pos)
    (mul_pos nb1516s_prefix_one_two_numerator_pos nb1516sDenThree_pos)

theorem nb1516sSuffixOneBoundary_pos : 0 < nb1516sSuffixOneBoundary := by
  unfold nb1516sSuffixOneBoundary
  exact div_pos
    (mul_pos nb1516s_suffix_one_one_numerator_pos nb1516sDenThree_pos)
    (mul_pos nb1516s_suffix_three_one_numerator_pos nb1516sDenOne_pos)

theorem nb1516sSuffixTwoBoundary_pos : 0 < nb1516sSuffixTwoBoundary := by
  unfold nb1516sSuffixTwoBoundary
  exact div_pos
    (mul_pos nb1516s_suffix_one_two_numerator_pos nb1516sDenThree_pos)
    (mul_pos nb1516s_suffix_three_two_numerator_pos nb1516sDenOne_pos)


theorem nb1516s_prefix_one_boundary :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 1 =
      roundPrefixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 1 nb1516sPrefixOneBoundary) 1 := by
  rw [nb1516s_prefix_three_one_mul, nb1516s_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb1516sPrefixOneBoundary
  let A3 : ℝ := 32 - 15 * nb1516sQ ^ 3
  let A1 : ℝ := 128 - 60 * nb1516sS
  let D1 : ℝ := nb1516sDenOne
  let D3 : ℝ := nb1516sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb1516s_prefix_one_one_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb1516sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb1516sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb1516s_prefix_two_boundary :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 2 =
      roundPrefixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 1 nb1516sPrefixTwoBoundary) 2 := by
  rw [nb1516s_prefix_three_two_mul, nb1516s_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb1516sPrefixTwoBoundary
  let A3 : ℝ := 32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU
  let A1 : ℝ := 113 + 4 * nb1516sS
  let D1 : ℝ := nb1516sDenOne
  let D3 : ℝ := nb1516sDenThree
  change A3 / D3 = A1 / D1 * (A3 * D1 / (A1 * D3))
  have hA : A1 ≠ 0 := by
    dsimp [A1]
    exact ne_of_gt nb1516s_prefix_one_two_numerator_pos
  have hDOne : D1 ≠ 0 := by
    dsimp [D1]
    exact ne_of_gt nb1516sDenOne_pos
  have hDThree : D3 ≠ 0 := by
    dsimp [D3]
    exact ne_of_gt nb1516sDenThree_pos
  field_simp [hA, hDOne, hDThree]

theorem nb1516s_suffix_one_boundary :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 1 3 =
      suffixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 3 nb1516sSuffixOneBoundary) 1 3 := by
  rw [nb1516s_suffix_one_one_mul, nb1516s_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb1516sSuffixOneBoundary
  field_simp [ne_of_gt nb1516sDenOne_pos, ne_of_gt nb1516sDenThree_pos,
    ne_of_gt nb1516s_suffix_three_one_numerator_pos]

theorem nb1516s_suffix_two_boundary :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 2 3 =
      suffixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 3 nb1516sSuffixTwoBoundary) 2 3 := by
  rw [nb1516s_suffix_one_two_mul, nb1516s_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb1516sSuffixTwoBoundary
  field_simp [ne_of_gt nb1516sDenOne_pos, ne_of_gt nb1516sDenThree_pos,
    ne_of_gt nb1516s_suffix_three_two_numerator_pos]

/-! ### Boundary and reversal witnesses -/

theorem nb1516s_prefix_one_boundary_and_reversal :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 1 =
      roundPrefixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 1 nb1516sPrefixOneBoundary) 1 ∧
    (roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 1 <
        roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 1 ∧
      roundPrefixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 1 (nb1516sPrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 1) := by
  refine ⟨nb1516s_prefix_one_boundary, ?_⟩
  constructor
  · exact nb1516s_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1516s_prefix_one_boundary
    rw [nb1516s_prefix_three_one_mul, nb1516s_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb1516s_prefix_one_one_mul, nb1516s_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (32 - 15 * nb1516sQ ^ 3) / nb1516sDenThree :=
      div_pos nb1516s_prefix_three_one_numerator_pos nb1516sDenThree_pos
    calc
      ((128 - 60 * nb1516sS) / nb1516sDenOne) * (nb1516sPrefixOneBoundary / 2) =
          (((128 - 60 * nb1516sS) / nb1516sDenOne) * nb1516sPrefixOneBoundary) / 2 := by ring
      _ = ((32 - 15 * nb1516sQ ^ 3) / nb1516sDenThree) / 2 := by rw [← hb]
      _ < (32 - 15 * nb1516sQ ^ 3) / nb1516sDenThree := by linarith

theorem nb1516s_prefix_two_boundary_and_reversal :
    roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 2 =
      roundPrefixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 1 nb1516sPrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 2 <
        roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 2 ∧
      roundPrefixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 1 (nb1516sPrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 2) := by
  refine ⟨nb1516s_prefix_two_boundary, ?_⟩
  constructor
  · exact nb1516s_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1516s_prefix_two_boundary
    rw [nb1516s_prefix_three_two_mul, nb1516s_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb1516s_prefix_one_two_mul, nb1516s_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU) /
        nb1516sDenThree :=
      div_pos nb1516s_prefix_three_two_numerator_pos nb1516sDenThree_pos
    calc
      ((113 + 4 * nb1516sS) / nb1516sDenOne) *
          (nb1516sPrefixTwoBoundary / 2) =
          (((113 + 4 * nb1516sS) / nb1516sDenOne) *
            nb1516sPrefixTwoBoundary) / 2 := by ring
      _ = ((32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU) /
          nb1516sDenThree) / 2 := by rw [← hb]
      _ < (32 + nb1516sQ ^ 3 - 15 * nb1516sQ ^ 3 * nb1516sU) /
          nb1516sDenThree := by linarith

theorem nb1516s_suffix_one_boundary_and_reversal :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 1 3 =
      suffixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 3 nb1516sSuffixOneBoundary) 1 3 ∧
    (suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 1 3 <
        suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 1 3 ∧
      suffixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 3 (nb1516sSuffixOneBoundary / 2)) 1 3 <
        suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 1 3) := by
  refine ⟨nb1516s_suffix_one_boundary, ?_⟩
  constructor
  · exact nb1516s_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1516s_suffix_one_boundary
    rw [nb1516s_suffix_one_one_mul, nb1516s_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb1516s_suffix_three_one_mul, nb1516s_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < (1 + 64 * nb1516sS) / nb1516sDenOne :=
      div_pos nb1516s_suffix_one_one_numerator_pos nb1516sDenOne_pos
    calc
      ((16 * nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree) *
          (nb1516sSuffixOneBoundary / 2) =
        (((16 * nb1516sQ ^ 3 + nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree) *
          nb1516sSuffixOneBoundary) / 2 := by ring
      _ = ((1 + 64 * nb1516sS) / nb1516sDenOne) / 2 := by rw [← hb]
      _ < (1 + 64 * nb1516sS) / nb1516sDenOne := by linarith

theorem nb1516s_suffix_two_boundary_and_reversal :
    suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 2 3 =
      suffixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 3 nb1516sSuffixTwoBoundary) 2 3 ∧
    (suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 2 3 <
        suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 3 1) 2 3 ∧
      suffixUse nb1516sA
        (roundOptimalPlan 3 nb1516sA nb1516sG 3 (nb1516sSuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb1516sA (roundOptimalPlan 3 nb1516sA nb1516sG 1 1) 2 3) := by
  refine ⟨nb1516s_suffix_two_boundary, ?_⟩
  constructor
  · exact nb1516s_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb1516s_suffix_two_boundary
    rw [nb1516s_suffix_one_two_mul, nb1516s_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb1516s_suffix_three_two_mul, nb1516s_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < 16 / nb1516sDenOne :=
      div_pos nb1516s_suffix_one_two_numerator_pos nb1516sDenOne_pos
    calc
      ((16 * nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree) *
          (nb1516sSuffixTwoBoundary / 2) =
        (((16 * nb1516sQ ^ 3 * nb1516sU) / nb1516sDenThree) *
          nb1516sSuffixTwoBoundary) / 2 := by ring
      _ = (16 / nb1516sDenOne) / 2 := by rw [← hb]
      _ < 16 / nb1516sDenOne := by linarith

end SafeAgents.TwoRates.CrossThetaFifteenSixteenthsThirtySecondGeneral
