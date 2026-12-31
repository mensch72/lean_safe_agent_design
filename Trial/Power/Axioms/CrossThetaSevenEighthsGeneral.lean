import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons on a non-balanced three-round slice

This file leaves the balanced family `a + g = 1` and works on the fresh
non-balanced slice `a = 7/8`, `g = 1/64`, horizon `K = 3`, keeping the
exponent `θ > 0` arbitrary.  On this slice the first interior ratio is
`c0 = (1/8)^(1/(θ+1))` and the geometric ratio is `k = (1/64)^(1/(θ+1))`,
so both strictly increase with `θ`.  The normalisation
`D = 1 + (1 - a) c0 (1 + k)` also strictly increases.

We prove general strict comparative statics in the exponent: both proper
prefixes strictly decrease and both proper suffixes strictly increase between
arbitrary `0 < θ < θ'` at every positive stock.  At `θ = 1` and `θ = 3` all
quantities are exact in `s = √2` and `t = √s`, giving explicit algebraic
cross-theta-stock iff thresholds for prefixes and suffixes, together with
positive boundary and reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaSevenEighthsGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb7A : ℝ := 7 / 8

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nb7G : ℝ := 1 / 64

theorem nb7A_pos : 0 < nb7A := by norm_num [nb7A]

theorem nb7A_lt_one : nb7A < 1 := by norm_num [nb7A]

theorem nb7G_pos : 0 < nb7G := by norm_num [nb7G]

theorem nb7G_lt_one : nb7G < 1 := by norm_num [nb7G]

theorem nb7A_add_nbG_lt_one : nb7A + nb7G < 1 := by norm_num [nb7A, nb7G]


/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb7_threshold {θ : ℝ} (hθ : 0 < θ) :
    nb7A + nb7G * nb7A ^ (θ + 1) < 1 := by
  have hpow : nb7A ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nb7A_pos.le nb7A_lt_one (by linarith)
  have hmul : nb7G * nb7A ^ (θ + 1) < nb7G := by
    simpa using mul_lt_mul_of_pos_left hpow nb7G_pos
  linarith [nb7A_add_nbG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb7_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nb7A nb7G θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb7_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb7_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nb7A nb7G θ R = roundCandV 3 nb7A nb7G θ R := by
  unfold roundOptimalPlan
  rw [nb7_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nb7A nb7G θ R nb7A_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb7_roundD_three (θ : ℝ) :
    roundD 3 nb7A nb7G θ =
      1 + (1 - nb7A) * roundC0 nb7A nb7G θ * (1 + roundK nb7G θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nb7A]

/-- The base of the first-interior ratio is `1/8`. -/
theorem nb7_roundC0_base : nb7G / (1 - nb7A) = 1 / 8 := by
  norm_num [nb7A, nb7G]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb7_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nb7G θ < roundK nb7G θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nb7G_pos nb7G_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb7_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb7A nb7G θ < roundC0 nb7A nb7G θ' := by
  unfold roundC0
  rw [nb7_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb7_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nb7A nb7G θ < 1 := by
  unfold roundC0
  rw [nb7_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb7_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nb7A nb7G θ < roundD 3 nb7A nb7G θ' := by
  rw [nb7_roundD_three, nb7_roundD_three]
  have hc := nb7_roundC0_strictMono hθ hθθ'
  have hk := nb7_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nb7A nb7G θ' :=
    roundC0_pos (a := nb7A) (g := nb7G) (θ := θ') nb7A_lt_one nb7G_pos
  have hkpos : 0 < roundK nb7G θ := roundK_pos (g := nb7G) (θ := θ) nb7G_pos
  have hx : 0 < 1 - nb7A := by linarith [nb7A_lt_one]
  have ha : roundC0 nb7A nb7G θ * (1 + roundK nb7G θ) <
      roundC0 nb7A nb7G θ' * (1 + roundK nb7G θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nb7A nb7G θ' * (1 + roundK nb7G θ) <
      roundC0 nb7A nb7G θ' * (1 + roundK nb7G θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nb7G θ < 1 + roundK nb7G θ') hc'pos
  have h1 : roundC0 nb7A nb7G θ * (1 + roundK nb7G θ) <
      roundC0 nb7A nb7G θ' * (1 + roundK nb7G θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb7_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb7A nb7G θ * roundK nb7G θ <
      roundC0 nb7A nb7G θ' * roundK nb7G θ' := by
  have hc := nb7_roundC0_strictMono hθ hθθ'
  have hk := nb7_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nb7G θ := roundK_pos (g := nb7G) (θ := θ) nb7G_pos
  have hc'pos : 0 < roundC0 nb7A nb7G θ' :=
    roundC0_pos (a := nb7A) (g := nb7G) (θ := θ') nb7A_lt_one nb7G_pos
  have h1 : roundC0 nb7A nb7G θ * roundK nb7G θ <
      roundC0 nb7A nb7G θ' * roundK nb7G θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nb7A nb7G θ' * roundK nb7G θ <
      roundC0 nb7A nb7G θ' * roundK nb7G θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb7_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nb7A nb7G θ * roundK nb7G θ / roundD 3 nb7A nb7G θ <
      roundC0 nb7A nb7G θ' * roundK nb7G θ' / roundD 3 nb7A nb7G θ' := by
  set c0 := roundC0 nb7A nb7G θ
  set c0' := roundC0 nb7A nb7G θ'
  set k := roundK nb7G θ
  set k' := roundK nb7G θ'
  set D := roundD 3 nb7A nb7G θ
  set D' := roundD 3 nb7A nb7G θ'
  have hDpos : 0 < D := roundD_pos nb7A_pos nb7A_lt_one nb7G_pos
  have hD'pos : 0 < D' := roundD_pos nb7A_pos nb7A_lt_one nb7G_pos
  have hD : D = 1 + (1 - nb7A) * c0 * (1 + k) := nb7_roundD_three θ
  have hD' : D' = 1 + (1 - nb7A) * c0' * (1 + k') := nb7_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb7_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nb7A_lt_one nb7G_pos
  have hc'pos : 0 < c0' := roundC0_pos nb7A_lt_one nb7G_pos
  have hk : k < k' := nb7_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nb7A) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nb7A := by linarith [nb7A_lt_one]
  have hprodpos : 0 < (1 - nb7A) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt


/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb7_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 0 =
      (R / roundD 3 nb7A nb7G θ) * (1 - nb7A * roundC0 nb7A nb7G θ) := by
  rw [nb7_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nb7A) (g := nb7G) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb7A) (g := nb7G) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb7_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 =
      (R / roundD 3 nb7A nb7G θ) * roundC0 nb7A nb7G θ *
        (1 - nb7A * roundK nb7G θ) := by
  rw [nb7_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb7A) (g := nb7G) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nb7A) (g := nb7G) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb7_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 =
      (R / roundD 3 nb7A nb7G θ) * roundC0 nb7A nb7G θ * roundK nb7G θ := by
  rw [nb7_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nb7A) (g := nb7G) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nb7A nb7G θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb7_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 =
      R * ((1 - nb7A * roundC0 nb7A nb7G θ) / roundD 3 nb7A nb7G θ) := by
  have h := nb7_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 =
      roundUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb7_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 =
      R * (1 - roundC0 nb7A nb7G θ * roundK nb7G θ / roundD 3 nb7A nb7G θ) := by
  have h0 := nb7_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb7_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 =
      roundUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 0 +
        roundUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nb7A nb7G θ
  set k := roundK nb7G θ
  set D := roundD 3 nb7A nb7G θ
  have hDpos : 0 < D := roundD_pos nb7A_pos nb7A_lt_one nb7G_pos
  have hD : D = 1 + (1 - nb7A) * c0 * (1 + k) := nb7_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb7A_lt_one nb7G_pos
  have hkpos : 0 < k := roundK_pos (g := nb7G) (θ := θ) nb7G_pos
  have hden : (8 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb7_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ 1) 1 3 =
      roundC0 nb7A nb7G θ * (1 + (1 - nb7A) * roundK nb7G θ) /
        roundD 3 nb7A nb7G θ := by
  rw [suffixUse_eq_stock_sub_prefix nb7A_pos nb7A_lt_one nb7G_pos nb7G_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb7_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nb7A nb7G θ
  set k := roundK nb7G θ
  set D := roundD 3 nb7A nb7G θ
  have hDpos : 0 < D := roundD_pos nb7A_pos nb7A_lt_one nb7G_pos
  have hD : D = 1 + (1 - nb7A) * c0 * (1 + k) := nb7_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nb7A_lt_one nb7G_pos
  have hkpos : 0 < k := roundK_pos (g := nb7G) (θ := θ) nb7G_pos
  have hden : (8 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb7_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ 1) 2 3 =
      roundC0 nb7A nb7G θ * roundK nb7G θ / roundD 3 nb7A nb7G θ := by
  rw [suffixUse_eq_stock_sub_prefix nb7A_pos nb7A_lt_one nb7G_pos nb7G_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb7_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb7_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 3 =
      R * (roundC0 nb7A nb7G θ * (1 + (1 - nb7A) * roundK nb7G θ) /
        roundD 3 nb7A nb7G θ) := by
  have hunit := nb7_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nb7A nb7G θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb7_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 3 =
      R * (roundC0 nb7A nb7G θ * roundK nb7G θ / roundD 3 nb7A nb7G θ) := by
  have hunit := nb7_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nb7A nb7G θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb7_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 1 <
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb7_prefix_one_formula (θ := θ') (R := R) hθ',
    nb7_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb7_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nb7A * roundC0 nb7A nb7G θ' <
      1 - nb7A * roundC0 nb7A nb7G θ := by
    have hmul : nb7A * roundC0 nb7A nb7G θ < nb7A * roundC0 nb7A nb7G θ' :=
      mul_lt_mul_of_pos_left hc nb7A_pos
    linarith
  have hApos : 0 < 1 - nb7A * roundC0 nb7A nb7G θ := by
    have hmul : nb7A * roundC0 nb7A nb7G θ < nb7A := by
      simpa using mul_lt_mul_of_pos_left (nb7_roundC0_lt_one hθ) nb7A_pos
    linarith [nb7A_lt_one]
  have hDpos : 0 < roundD 3 nb7A nb7G θ :=
    roundD_pos nb7A_pos nb7A_lt_one nb7G_pos
  have hD'pos : 0 < roundD 3 nb7A nb7G θ' :=
    roundD_pos nb7A_pos nb7A_lt_one nb7G_pos
  have hDlt := nb7_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nb7A * roundC0 nb7A nb7G θ') / roundD 3 nb7A nb7G θ' <
      (1 - nb7A * roundC0 nb7A nb7G θ) / roundD 3 nb7A nb7G θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nb7A * roundC0 nb7A nb7G θ') * roundD 3 nb7A nb7G θ <
        (1 - nb7A * roundC0 nb7A nb7G θ) * roundD 3 nb7A nb7G θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nb7A * roundC0 nb7A nb7G θ) * roundD 3 nb7A nb7G θ <
        (1 - nb7A * roundC0 nb7A nb7G θ) * roundD 3 nb7A nb7G θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb7_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 2 <
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb7_prefix_two_formula (θ := θ') (R := R) hθ',
    nb7_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb7_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nb7A nb7G θ' * roundK nb7G θ' /
        roundD 3 nb7A nb7G θ' <
      1 - roundC0 nb7A nb7G θ * roundK nb7G θ / roundD 3 nb7A nb7G θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb7_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 3 <
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nb7A_pos nb7A_lt_one nb7G_pos nb7G_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nb7A_pos nb7A_lt_one nb7G_pos nb7G_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb7_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb7_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 3 <
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb7_suffix_two_formula (θ := θ) (R := R) hθ,
    nb7_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb7_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb7_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 1 <
        roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 ∧
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 1 3 <
        suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 1 3) ∧
    (roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 2 <
        roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 ∧
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 2 3 <
        suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ' R) 2 3) := by
  exact ⟨⟨nb7_prefix_one_strictAnti hθ hθθ' hR,
      nb7_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb7_prefix_two_strictAnti hθ hθθ' hR,
      nb7_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb7_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nb7A_pos nb7A_lt_one nb7G_pos nb7G_lt_one
    hθ hR (by norm_num)

/-! ### Exact radical values at the exponents one and three -/

/-- The square-root coordinate used at the two exact checkpoints. -/
noncomputable abbrev nb7S : ℝ := Real.sqrt 2

/-- The fourth-root coordinate used at exponent three. -/
noncomputable abbrev nb7T : ℝ := Real.sqrt nb7S

theorem nb7S_pos : 0 < nb7S := by
  exact Real.sqrt_pos.2 (by norm_num)

theorem nb7S_sq : nb7S ^ 2 = 2 := by
  exact Real.sq_sqrt (by norm_num)

theorem nb7T_pos : 0 < nb7T := by
  exact Real.sqrt_pos.2 nb7S_pos

theorem nb7T_sq : nb7T ^ 2 = nb7S := by
  exact Real.sq_sqrt nb7S_pos.le

theorem nb7S_div_four_sq : (nb7S / 4) ^ 2 = 1 / 8 := by
  have h := nb7S_sq
  nlinarith

theorem nb7S_div_four_pow_four : (nb7S / 4) ^ 4 = 1 / 64 := by
  have h := nb7S_div_four_sq
  nlinarith [sq_nonneg (nb7S / 4)]

theorem nb7T_div_two_pow_four : (nb7T / 2) ^ 4 = 1 / 8 := by
  have hT := nb7T_sq
  have hS := nb7S_sq
  nlinarith [sq_nonneg (nb7T ^ 2), sq_nonneg nb7T]

theorem nb7_k_one : roundK nb7G 1 = 1 / 8 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 8 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num [nb7G]

theorem nb7_c0_one : roundC0 nb7A nb7G 1 = nb7S / 4 := by
  unfold roundC0
  rw [nb7_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb7S / 4 : ℝ)) (n := 2)
    (by positivity) (by norm_num)) using 1
  rw [← nb7S_div_four_sq]
  norm_num

theorem nb7_k_three : roundK nb7G 3 = nb7S / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (nb7S / 4 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [show nb7G = 1 / 64 by norm_num [nb7G], ← nb7S_div_four_pow_four]
  norm_num

theorem nb7_c0_three : roundC0 nb7A nb7G 3 = nb7T / 2 := by
  unfold roundC0
  rw [nb7_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (nb7T / 2 : ℝ)) (n := 4)
    (by positivity) (by norm_num)) using 1
  rw [← nb7T_div_two_pow_four]
  norm_num

theorem nb7_D_one : roundD 3 nb7A nb7G 1 = (256 + 9 * nb7S) / 256 := by
  rw [nb7_roundD_three, nb7_c0_one, nb7_k_one]
  norm_num [nb7A]
  ring

theorem nb7_D_three :
    roundD 3 nb7A nb7G 3 = (64 + 4 * nb7T + nb7S * nb7T) / 64 := by
  rw [nb7_roundD_three, nb7_c0_three, nb7_k_three]
  norm_num [nb7A]
  ring

theorem nb7_den_one_pos : 0 < 256 + 9 * nb7S := by positivity

theorem nb7_den_three_pos : 0 < 64 + 4 * nb7T + nb7S * nb7T := by positivity

theorem nb7_prefix_one_one :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 1 =
      (256 - 56 * nb7S) / (256 + 9 * nb7S) := by
  rw [nb7_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb7_c0_one, nb7_D_one]
  field_simp [nb7A, ne_of_gt nb7_den_one_pos] ; ring

theorem nb7_prefix_one_two :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 2 =
      (256 + nb7S) / (256 + 9 * nb7S) := by
  rw [nb7_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb7_c0_one, nb7_k_one, nb7_D_one]
  field_simp [ne_of_gt nb7_den_one_pos] ; ring

theorem nb7_suffix_one_one :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 1 3 =
      65 * nb7S / (256 + 9 * nb7S) := by
  rw [nb7_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb7_c0_one, nb7_k_one, nb7_D_one]
  field_simp [nb7A, ne_of_gt nb7_den_one_pos] ; ring

theorem nb7_suffix_one_two :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 2 3 =
      8 * nb7S / (256 + 9 * nb7S) := by
  rw [nb7_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb7_c0_one, nb7_k_one, nb7_D_one]
  field_simp [ne_of_gt nb7_den_one_pos] ; ring

theorem nb7_prefix_three_one :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 1 =
      (64 - 28 * nb7T) / (64 + 4 * nb7T + nb7S * nb7T) := by
  rw [nb7_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb7_c0_three, nb7_D_three]
  field_simp [nb7A, ne_of_gt nb7_den_three_pos] ; ring

theorem nb7_prefix_three_two :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 2 =
      (64 + 4 * nb7T - 7 * nb7S * nb7T) /
        (64 + 4 * nb7T + nb7S * nb7T) := by
  rw [nb7_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb7_c0_three, nb7_k_three, nb7_D_three]
  field_simp [ne_of_gt nb7_den_three_pos] ; ring

theorem nb7_suffix_three_one :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 1 3 =
      (nb7T * (32 + nb7S)) / (64 + 4 * nb7T + nb7S * nb7T) := by
  rw [nb7_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb7_c0_three, nb7_k_three, nb7_D_three]
  field_simp [nb7A, ne_of_gt nb7_den_three_pos] ; ring

theorem nb7_suffix_three_two :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 2 3 =
      8 * nb7S * nb7T / (64 + 4 * nb7T + nb7S * nb7T) := by
  rw [nb7_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb7_c0_three, nb7_k_three, nb7_D_three]
  field_simp [ne_of_gt nb7_den_three_pos] ; ring

/-! ### Stock-scaled exact values -/

theorem nb7_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 1 =
      ((256 - 56 * nb7S) / (256 + 9 * nb7S)) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb7A nb7G 1 1 R
  simp only [mul_one] at h
  rw [h, nb7_prefix_one_one]
  ring

theorem nb7_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 2 =
      ((256 + nb7S) / (256 + 9 * nb7S)) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb7A nb7G 1 1 R
  simp only [mul_one] at h
  rw [h, nb7_prefix_one_two]
  ring

theorem nb7_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 R) 1 =
      ((64 - 28 * nb7T) / (64 + 4 * nb7T + nb7S * nb7T)) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nb7A nb7G 3 1 R
  simp only [mul_one] at h
  rw [h, nb7_prefix_three_one]
  ring

theorem nb7_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 R) 2 =
      ((64 + 4 * nb7T - 7 * nb7S * nb7T) /
        (64 + 4 * nb7T + nb7S * nb7T)) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nb7A nb7G 3 1 R
  simp only [mul_one] at h
  rw [h, nb7_prefix_three_two]
  ring

theorem nb7_suffix_one_one_mul (R : ℝ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 1 3 =
      (65 * nb7S / (256 + 9 * nb7S)) * R := by
  have h := suffixUse_scale 3 1 nb7A nb7G 1 1 R
  simp only [mul_one] at h
  rw [h, nb7_suffix_one_one]
  ring

theorem nb7_suffix_one_two_mul (R : ℝ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 2 3 =
      (8 * nb7S / (256 + 9 * nb7S)) * R := by
  have h := suffixUse_scale 3 2 nb7A nb7G 1 1 R
  simp only [mul_one] at h
  rw [h, nb7_suffix_one_two]
  ring

theorem nb7_suffix_three_one_mul (R : ℝ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 R) 1 3 =
      (nb7T * (32 + nb7S) / (64 + 4 * nb7T + nb7S * nb7T)) * R := by
  have h := suffixUse_scale 3 1 nb7A nb7G 3 1 R
  simp only [mul_one] at h
  rw [h, nb7_suffix_three_one]
  ring

theorem nb7_suffix_three_two_mul (R : ℝ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 R) 2 3 =
      (8 * nb7S * nb7T / (64 + 4 * nb7T + nb7S * nb7T)) * R := by
  have h := suffixUse_scale 3 2 nb7A nb7G 3 1 R
  simp only [mul_one] at h
  rw [h, nb7_suffix_three_two]
  ring

/-! ### Sharp cross-theta-stock thresholds -/

theorem nb7_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 S) 1 <
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 1 ↔
    (64 - 28 * nb7T) * (256 + 9 * nb7S) * S <
      (256 - 56 * nb7S) * (64 + 4 * nb7T + nb7S * nb7T) * R := by
  rw [nb7_prefix_three_one_mul, nb7_prefix_one_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb7_den_three_pos nb7_den_one_pos]
  constructor <;> intro h <;> nlinarith

theorem nb7_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 S) 2 <
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 2 ↔
    (64 + 4 * nb7T - 7 * nb7S * nb7T) * (256 + 9 * nb7S) * S <
      (256 + nb7S) * (64 + 4 * nb7T + nb7S * nb7T) * R := by
  rw [nb7_prefix_three_two_mul, nb7_prefix_one_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb7_den_three_pos nb7_den_one_pos]
  constructor <;> intro h <;> nlinarith

theorem nb7_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 1 3 <
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 S) 1 3 ↔
    65 * nb7S * (64 + 4 * nb7T + nb7S * nb7T) * R <
      nb7T * (32 + nb7S) * (256 + 9 * nb7S) * S := by
  rw [nb7_suffix_one_one_mul, nb7_suffix_three_one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb7_den_one_pos nb7_den_three_pos]
  constructor <;> intro h <;> nlinarith

theorem nb7_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 R) 2 3 <
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 S) 2 3 ↔
    8 * nb7S * (64 + 4 * nb7T + nb7S * nb7T) * R <
      8 * nb7S * nb7T * (256 + 9 * nb7S) * S := by
  rw [nb7_suffix_one_two_mul, nb7_suffix_three_two_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ nb7_den_one_pos nb7_den_three_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Positive boundary stocks -/

theorem nb7S_lt_two : nb7S < 2 := by
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num)

theorem nb7T_lt_two : nb7T < 2 := by
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by
    nlinarith [nb7S_lt_two])

theorem nb7_prefix_one_one_numerator_pos : 0 < 256 - 56 * nb7S := by
  nlinarith [nb7S_lt_two]

theorem nb7_prefix_three_one_numerator_pos : 0 < 64 - 28 * nb7T := by
  nlinarith [nb7T_lt_two]

theorem nb7ST_lt_four : nb7S * nb7T < 4 := by
  calc
    nb7S * nb7T < 2 * nb7T := mul_lt_mul_of_pos_right nb7S_lt_two nb7T_pos
    _ < 2 * 2 := mul_lt_mul_of_pos_left nb7T_lt_two (by norm_num)
    _ = 4 := by norm_num

theorem nb7_prefix_three_two_numerator_pos :
    0 < 64 + 4 * nb7T - 7 * nb7S * nb7T := by
  nlinarith [nb7ST_lt_four, nb7T_pos]

/-- The exact stock at which the first-prefix uses at exponents one and three agree. -/
noncomputable abbrev nb7PrefixOneBoundary : ℝ :=
  (64 - 28 * nb7T) * (256 + 9 * nb7S) /
    ((256 - 56 * nb7S) * (64 + 4 * nb7T + nb7S * nb7T))

/-- The exact stock at which the second-prefix uses at exponents one and three agree. -/
noncomputable abbrev nb7PrefixTwoBoundary : ℝ :=
  (64 + 4 * nb7T - 7 * nb7S * nb7T) * (256 + 9 * nb7S) /
    ((256 + nb7S) * (64 + 4 * nb7T + nb7S * nb7T))

/-- The exact exponent-three stock matching the first suffix at exponent one and unit stock. -/
noncomputable abbrev nb7SuffixOneBoundary : ℝ :=
  65 * nb7S * (64 + 4 * nb7T + nb7S * nb7T) /
    (nb7T * (32 + nb7S) * (256 + 9 * nb7S))

/-- The exact exponent-three stock matching the second suffix at exponent one and unit stock. -/
noncomputable abbrev nb7SuffixTwoBoundary : ℝ :=
  8 * nb7S * (64 + 4 * nb7T + nb7S * nb7T) /
    (8 * nb7S * nb7T * (256 + 9 * nb7S))

theorem nb7PrefixOneBoundary_pos : 0 < nb7PrefixOneBoundary := by
  unfold nb7PrefixOneBoundary
  exact div_pos
    (mul_pos nb7_prefix_three_one_numerator_pos nb7_den_one_pos)
    (mul_pos nb7_prefix_one_one_numerator_pos nb7_den_three_pos)

theorem nb7PrefixTwoBoundary_pos : 0 < nb7PrefixTwoBoundary := by
  unfold nb7PrefixTwoBoundary
  exact div_pos
    (mul_pos nb7_prefix_three_two_numerator_pos nb7_den_one_pos)
    (mul_pos (by positivity) nb7_den_three_pos)

theorem nb7SuffixOneBoundary_pos : 0 < nb7SuffixOneBoundary := by
  unfold nb7SuffixOneBoundary
  positivity

theorem nb7SuffixTwoBoundary_pos : 0 < nb7SuffixTwoBoundary := by
  unfold nb7SuffixTwoBoundary
  positivity

/-! ### Exact boundaries and reversal witnesses -/

theorem nb7_prefix_one_boundary :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 1 =
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 nb7PrefixOneBoundary) 1 := by
  rw [nb7_prefix_three_one_mul, nb7_prefix_one_one_mul]
  simp only [mul_one]
  unfold nb7PrefixOneBoundary
  have hnum : 256 - nb7S * 56 ≠ 0 := by
    nlinarith [nb7S_lt_two]
  field_simp [hnum, ne_of_gt nb7_den_one_pos, ne_of_gt nb7_den_three_pos,
    ne_of_gt nb7_prefix_one_one_numerator_pos]

theorem nb7_prefix_two_boundary :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 2 =
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 nb7PrefixTwoBoundary) 2 := by
  rw [nb7_prefix_three_two_mul, nb7_prefix_one_two_mul]
  simp only [mul_one]
  unfold nb7PrefixTwoBoundary
  field_simp [ne_of_gt nb7_den_one_pos, ne_of_gt nb7_den_three_pos]

theorem nb7_suffix_one_boundary :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 1 3 =
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 nb7SuffixOneBoundary) 1 3 := by
  rw [nb7_suffix_one_one_mul, nb7_suffix_three_one_mul]
  simp only [mul_one]
  unfold nb7SuffixOneBoundary
  field_simp [ne_of_gt nb7_den_one_pos, ne_of_gt nb7_den_three_pos,
    nb7S_pos.ne', nb7T_pos.ne']

theorem nb7_suffix_two_boundary :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 2 3 =
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 nb7SuffixTwoBoundary) 2 3 := by
  rw [nb7_suffix_one_two_mul, nb7_suffix_three_two_mul]
  simp only [mul_one]
  unfold nb7SuffixTwoBoundary
  field_simp [ne_of_gt nb7_den_one_pos, ne_of_gt nb7_den_three_pos,
    nb7S_pos.ne', nb7T_pos.ne']

theorem nb7_prefix_one_boundary_and_reversal :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 1 =
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 nb7PrefixOneBoundary) 1 ∧
    (roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 1 <
        roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 1 ∧
      roundPrefixUse nb7A
        (roundOptimalPlan 3 nb7A nb7G 1 (nb7PrefixOneBoundary / 2)) 1 <
        roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 1) := by
  refine ⟨nb7_prefix_one_boundary, ?_⟩
  constructor
  · exact nb7_prefix_one_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb7_prefix_one_boundary
    rw [nb7_prefix_three_one_mul, nb7_prefix_one_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb7_prefix_one_one_mul, nb7_prefix_three_one_mul]
    simp only [mul_one]
    have hc : 0 < (64 - 28 * nb7T) / (64 + 4 * nb7T + nb7S * nb7T) :=
      div_pos nb7_prefix_three_one_numerator_pos nb7_den_three_pos
    calc
      ((256 - 56 * nb7S) / (256 + 9 * nb7S)) * (nb7PrefixOneBoundary / 2) =
          (((256 - 56 * nb7S) / (256 + 9 * nb7S)) * nb7PrefixOneBoundary) / 2 := by ring
      _ = ((64 - 28 * nb7T) / (64 + 4 * nb7T + nb7S * nb7T)) / 2 := by rw [← hb]
      _ < (64 - 28 * nb7T) / (64 + 4 * nb7T + nb7S * nb7T) := by linarith

theorem nb7_prefix_two_boundary_and_reversal :
    roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 2 =
      roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 nb7PrefixTwoBoundary) 2 ∧
    (roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 2 <
        roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 2 ∧
      roundPrefixUse nb7A
        (roundOptimalPlan 3 nb7A nb7G 1 (nb7PrefixTwoBoundary / 2)) 2 <
        roundPrefixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 2) := by
  refine ⟨nb7_prefix_two_boundary, ?_⟩
  constructor
  · exact nb7_prefix_two_strictAnti (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb7_prefix_two_boundary
    rw [nb7_prefix_three_two_mul, nb7_prefix_one_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb7_prefix_one_two_mul, nb7_prefix_three_two_mul]
    simp only [mul_one]
    have hc : 0 < (64 + 4 * nb7T - 7 * nb7S * nb7T) /
        (64 + 4 * nb7T + nb7S * nb7T) :=
      div_pos nb7_prefix_three_two_numerator_pos nb7_den_three_pos
    calc
      ((256 + nb7S) / (256 + 9 * nb7S)) * (nb7PrefixTwoBoundary / 2) =
          (((256 + nb7S) / (256 + 9 * nb7S)) * nb7PrefixTwoBoundary) / 2 := by ring
      _ = ((64 + 4 * nb7T - 7 * nb7S * nb7T) /
        (64 + 4 * nb7T + nb7S * nb7T)) / 2 := by rw [← hb]
      _ < (64 + 4 * nb7T - 7 * nb7S * nb7T) /
        (64 + 4 * nb7T + nb7S * nb7T) := by linarith

theorem nb7_suffix_one_boundary_and_reversal :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 1 3 =
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 nb7SuffixOneBoundary) 1 3 ∧
    (suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 1 3 <
        suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 1 3 ∧
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 (nb7SuffixOneBoundary / 2)) 1 3 <
        suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 1 3) := by
  refine ⟨nb7_suffix_one_boundary, ?_⟩
  constructor
  · exact nb7_suffix_one_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb7_suffix_one_boundary
    rw [nb7_suffix_one_one_mul, nb7_suffix_three_one_mul] at hb
    simp only [mul_one] at hb
    rw [nb7_suffix_three_one_mul, nb7_suffix_one_one_mul]
    simp only [mul_one]
    have hc : 0 < 65 * nb7S / (256 + 9 * nb7S) :=
      div_pos (by positivity) nb7_den_one_pos
    calc
      (nb7T * (32 + nb7S) / (64 + 4 * nb7T + nb7S * nb7T)) *
          (nb7SuffixOneBoundary / 2) =
          ((nb7T * (32 + nb7S) / (64 + 4 * nb7T + nb7S * nb7T)) *
            nb7SuffixOneBoundary) / 2 := by ring
      _ = (65 * nb7S / (256 + 9 * nb7S)) / 2 := by rw [← hb]
      _ < 65 * nb7S / (256 + 9 * nb7S) := by linarith

theorem nb7_suffix_two_boundary_and_reversal :
    suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 2 3 =
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 nb7SuffixTwoBoundary) 2 3 ∧
    (suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 2 3 <
        suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 1) 2 3 ∧
      suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 3 (nb7SuffixTwoBoundary / 2)) 2 3 <
        suffixUse nb7A (roundOptimalPlan 3 nb7A nb7G 1 1) 2 3) := by
  refine ⟨nb7_suffix_two_boundary, ?_⟩
  constructor
  · exact nb7_suffix_two_strictMono (θ := 1) (θ' := 3) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · have hb := nb7_suffix_two_boundary
    rw [nb7_suffix_one_two_mul, nb7_suffix_three_two_mul] at hb
    simp only [mul_one] at hb
    rw [nb7_suffix_three_two_mul, nb7_suffix_one_two_mul]
    simp only [mul_one]
    have hc : 0 < 8 * nb7S / (256 + 9 * nb7S) :=
      div_pos (by positivity) nb7_den_one_pos
    calc
      (8 * nb7S * nb7T / (64 + 4 * nb7T + nb7S * nb7T)) *
          (nb7SuffixTwoBoundary / 2) =
          ((8 * nb7S * nb7T / (64 + 4 * nb7T + nb7S * nb7T)) *
            nb7SuffixTwoBoundary) / 2 := by ring
      _ = (8 * nb7S / (256 + 9 * nb7S)) / 2 := by rw [← hb]
      _ < 8 * nb7S / (256 + 9 * nb7S) := by linarith

end SafeAgents.TwoRates.CrossThetaSevenEighthsGeneral
