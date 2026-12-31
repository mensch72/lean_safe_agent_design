import Trial.Power.Axioms.CrossThetaBalancedGeneral

/-!
# General-exponent cross-discount comparisons on a non-balanced three-round slice

This file leaves the balanced family `a + g = 1` and works on the fresh
non-balanced slice `a = 15/16`, `g = 1/256`, horizon `K = 3`, keeping the
exponent `θ > 0` arbitrary.  On this slice the first interior ratio is
`c0 = (1/16)^(1/(θ+1))` and the geometric ratio is `k = (1/256)^(1/(θ+1))`,
so both strictly increase with `θ`.  The normalisation
`D = 1 + (1 - a) c0 (1 + k)` also strictly increases.

We prove general strict comparative statics in the exponent: both proper
prefixes strictly decrease and both proper suffixes strictly increase between
arbitrary `0 < θ < θ'` at every positive stock.  At the two rational exponents
`θ = 1` and `θ = 3` all quantities are exact rationals, giving exact
cross-theta-stock iff thresholds for prefixes and suffixes, together with
boundary and reversal witnesses.
-/

namespace SafeAgents.TwoRates.CrossThetaNonBalancedGeneral

open Finset
open SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaSuffixUse
open SafeAgents.TwoRates.CrossThetaBalancedGeneral

/-- The gain coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nbA : ℝ := 15 / 16

/-- The discount coordinate of the non-balanced fresh slice. -/
noncomputable abbrev nbG : ℝ := 1 / 256

theorem nbA_pos : 0 < nbA := by norm_num [nbA]

theorem nbA_lt_one : nbA < 1 := by norm_num [nbA]

theorem nbG_pos : 0 < nbG := by norm_num [nbG]

theorem nbG_lt_one : nbG < 1 := by norm_num [nbG]

theorem nbA_add_nbG_lt_one : nbA + nbG < 1 := by norm_num [nbA, nbG]


/-- The no-ban threshold is strict on this slice for every positive exponent. -/
theorem nb_threshold {θ : ℝ} (hθ : 0 < θ) :
    nbA + nbG * nbA ^ (θ + 1) < 1 := by
  have hpow : nbA ^ (θ + 1) < 1 :=
    Real.rpow_lt_one nbA_pos.le nbA_lt_one (by linarith)
  have hmul : nbG * nbA ^ (θ + 1) < nbG := by
    simpa using mul_lt_mul_of_pos_left hpow nbG_pos
  linarith [nbA_add_nbG_lt_one]

/-- The initial ban vanishes for every positive exponent. -/
theorem nb_ban_eq_zero {θ : ℝ} (hθ : 0 < θ) :
    roundOptimalBan 3 nbA nbG θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (nb_threshold hθ)

/-- The canonical plan is the no-ban candidate for every positive exponent. -/
theorem nb_plan_eq_cand {θ R : ℝ} (hθ : 0 < θ) :
    roundOptimalPlan 3 nbA nbG θ R = roundCandV 3 nbA nbG θ R := by
  unfold roundOptimalPlan
  rw [nb_ban_eq_zero hθ]
  exact roundBanCandV_zero 3 nbA nbG θ R nbA_lt_one

/-- Closed form of the three-round normalisation on the slice. -/
theorem nb_roundD_three (θ : ℝ) :
    roundD 3 nbA nbG θ =
      1 + (1 - nbA) * roundC0 nbA nbG θ * (1 + roundK nbG θ) := by
  unfold roundD
  rw [show (3 : ℕ) - 1 = 2 by norm_num]
  norm_num [geomSum, Finset.sum_range_succ, nbA]

/-- The base of the first-interior ratio is `1/16`. -/
theorem nb_roundC0_base : nbG / (1 - nbA) = 1 / 16 := by
  norm_num [nbA, nbG]

/-- The geometric ratio `k` strictly increases with the exponent. -/
theorem nb_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK nbG θ < roundK nbG θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt nbG_pos nbG_lt_one
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- The first interior ratio `c0` strictly increases with the exponent. -/
theorem nb_roundC0_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nbA nbG θ < roundC0 nbA nbG θ' := by
  unfold roundC0
  rw [nb_roundC0_base]
  apply Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On this slice the first interior ratio is below one for every positive exponent. -/
theorem nb_roundC0_lt_one {θ : ℝ} (hθ : 0 < θ) :
    roundC0 nbA nbG θ < 1 := by
  unfold roundC0
  rw [nb_roundC0_base]
  exact Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1) (by positivity)

/-- The three-round normalisation strictly increases with the exponent. -/
theorem nb_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundD 3 nbA nbG θ < roundD 3 nbA nbG θ' := by
  rw [nb_roundD_three, nb_roundD_three]
  have hc := nb_roundC0_strictMono hθ hθθ'
  have hk := nb_roundK_strictMono hθ hθθ'
  have hc'pos : 0 < roundC0 nbA nbG θ' :=
    roundC0_pos (a := nbA) (g := nbG) (θ := θ') nbA_lt_one nbG_pos
  have hkpos : 0 < roundK nbG θ := roundK_pos (g := nbG) (θ := θ) nbG_pos
  have hx : 0 < 1 - nbA := by linarith [nbA_lt_one]
  have ha : roundC0 nbA nbG θ * (1 + roundK nbG θ) <
      roundC0 nbA nbG θ' * (1 + roundK nbG θ) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  have hb : roundC0 nbA nbG θ' * (1 + roundK nbG θ) <
      roundC0 nbA nbG θ' * (1 + roundK nbG θ') :=
    mul_lt_mul_of_pos_left (by linarith : 1 + roundK nbG θ < 1 + roundK nbG θ') hc'pos
  have h1 : roundC0 nbA nbG θ * (1 + roundK nbG θ) <
      roundC0 nbA nbG θ' * (1 + roundK nbG θ') := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hx
  linarith

/-- The product `c0 * k` strictly increases with the exponent. -/
theorem nb_c0_mul_roundK_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nbA nbG θ * roundK nbG θ <
      roundC0 nbA nbG θ' * roundK nbG θ' := by
  have hc := nb_roundC0_strictMono hθ hθθ'
  have hk := nb_roundK_strictMono hθ hθθ'
  have hkpos : 0 < roundK nbG θ := roundK_pos (g := nbG) (θ := θ) nbG_pos
  have hc'pos : 0 < roundC0 nbA nbG θ' :=
    roundC0_pos (a := nbA) (g := nbG) (θ := θ') nbA_lt_one nbG_pos
  have h1 : roundC0 nbA nbG θ * roundK nbG θ <
      roundC0 nbA nbG θ' * roundK nbG θ :=
    mul_lt_mul_of_pos_right hc hkpos
  have h2 : roundC0 nbA nbG θ' * roundK nbG θ <
      roundC0 nbA nbG θ' * roundK nbG θ' :=
    mul_lt_mul_of_pos_left hk hc'pos
  linarith

/-- The ratio `c0 * k / D` strictly increases with the exponent. -/
theorem nb_c0k_div_roundD_strictMono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundC0 nbA nbG θ * roundK nbG θ / roundD 3 nbA nbG θ <
      roundC0 nbA nbG θ' * roundK nbG θ' / roundD 3 nbA nbG θ' := by
  set c0 := roundC0 nbA nbG θ
  set c0' := roundC0 nbA nbG θ'
  set k := roundK nbG θ
  set k' := roundK nbG θ'
  set D := roundD 3 nbA nbG θ
  set D' := roundD 3 nbA nbG θ'
  have hDpos : 0 < D := roundD_pos nbA_pos nbA_lt_one nbG_pos
  have hD'pos : 0 < D' := roundD_pos nbA_pos nbA_lt_one nbG_pos
  have hD : D = 1 + (1 - nbA) * c0 * (1 + k) := nb_roundD_three θ
  have hD' : D' = 1 + (1 - nbA) * c0' * (1 + k') := nb_roundD_three θ'
  have hpk : c0 * k < c0' * k' := nb_c0_mul_roundK_strictMono hθ hθθ'
  have hcpos : 0 < c0 := roundC0_pos nbA_lt_one nbG_pos
  have hc'pos : 0 < c0' := roundC0_pos nbA_lt_one nbG_pos
  have hk : k < k' := nb_roundK_strictMono hθ hθθ'
  have hdiff : c0' * k' * D - c0 * k * D' =
      (c0' * k' - c0 * k) + (1 - nbA) * c0 * c0' * (k' - k) := by
    rw [hD, hD']
    ring
  have hxpos : 0 < 1 - nbA := by linarith [nbA_lt_one]
  have hprodpos : 0 < (1 - nbA) * c0 * c0' * (k' - k) := by positivity
  have hDlt : c0 * k * D' < c0' * k' * D := by linarith
  rw [div_lt_div_iff₀ hDpos hD'pos]
  exact hDlt


/-! ### General-exponent dated-use and prefix/suffix closed forms -/

/-- First dated use on the slice is `(R/D) (1 - a c0)`. -/
theorem nb_use_zero_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nbA (roundOptimalPlan 3 nbA nbG θ R) 0 =
      (R / roundD 3 nbA nbG θ) * (1 - nbA * roundC0 nbA nbG θ) := by
  rw [nb_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_zero_date (K := 3) (a := nbA) (g := nbG) (θ := θ) (R := R) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nbA) (g := nbG) (θ := θ) (R := R)
      (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Second dated use on the slice is `(R/D) c0 (1 - a k)`. -/
theorem nb_use_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 =
      (R / roundD 3 nbA nbG θ) * roundC0 nbA nbG θ *
        (1 - nbA * roundK nbG θ) := by
  rw [nb_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nbA) (g := nbG) (θ := θ) (R := R)
      (t := 1) (by norm_num) (by norm_num),
    roundCandV_of_pos (K := 3) (a := nbA) (g := nbG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num, pow_zero, pow_one, mul_one]
  ring

/-- Third dated use on the slice is `(R/D) c0 k`. -/
theorem nb_use_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 =
      (R / roundD 3 nbA nbG θ) * roundC0 nbA nbG θ * roundK nbG θ := by
  rw [nb_plan_eq_cand hθ]
  unfold roundUse
  rw [roundCandV_of_pos (K := 3) (a := nbA) (g := nbG) (θ := θ) (R := R)
      (t := 2) (by norm_num) (by norm_num),
    roundCandV_eq_zero 3 nbA nbG θ R]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_zero, sub_zero]
  ring

/-- General first-prefix closed form on the slice. -/
theorem nb_prefix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 =
      R * ((1 - nbA * roundC0 nbA nbG θ) / roundD 3 nbA nbG θ) := by
  have h := nb_use_zero_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 =
      roundUse nbA (roundOptimalPlan 3 nbA nbG θ R) 0 := by
    simp [roundPrefixUse]
  rw [hsum, h]
  ring

/-- General second-prefix closed form on the slice. -/
theorem nb_prefix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 =
      R * (1 - roundC0 nbA nbG θ * roundK nbG θ / roundD 3 nbA nbG θ) := by
  have h0 := nb_use_zero_formula (θ := θ) (R := R) hθ
  have h1 := nb_use_one_formula (θ := θ) (R := R) hθ
  have hsum : roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 =
      roundUse nbA (roundOptimalPlan 3 nbA nbG θ R) 0 +
        roundUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 := by
    simp [roundPrefixUse, Finset.sum_range_succ]
  rw [hsum, h0, h1]
  set c0 := roundC0 nbA nbG θ
  set k := roundK nbG θ
  set D := roundD 3 nbA nbG θ
  have hDpos : 0 < D := roundD_pos nbA_pos nbA_lt_one nbG_pos
  have hD : D = 1 + (1 - nbA) * c0 * (1 + k) := nb_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nbA_lt_one nbG_pos
  have hkpos : 0 < k := roundK_pos (g := nbG) (θ := θ) nbG_pos
  have hden : (16 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock first-suffix closed form on the slice. -/
theorem nb_suffix_one_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG θ 1) 1 3 =
      roundC0 nbA nbG θ * (1 + (1 - nbA) * roundK nbG θ) /
        roundD 3 nbA nbG θ := by
  rw [suffixUse_eq_stock_sub_prefix nbA_pos nbA_lt_one nbG_pos nbG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb_prefix_one_formula (θ := θ) (R := 1) hθ]
  set c0 := roundC0 nbA nbG θ
  set k := roundK nbG θ
  set D := roundD 3 nbA nbG θ
  have hDpos : 0 < D := roundD_pos nbA_pos nbA_lt_one nbG_pos
  have hD : D = 1 + (1 - nbA) * c0 * (1 + k) := nb_roundD_three θ
  have hc0pos : 0 < c0 := roundC0_pos nbA_lt_one nbG_pos
  have hkpos : 0 < k := roundK_pos (g := nbG) (θ := θ) nbG_pos
  have hden : (16 + c0 + c0 * k : ℝ) ≠ 0 := by positivity
  rw [hD]
  field_simp [hden]
  ring

/-- Unit-stock second-suffix closed form on the slice. -/
theorem nb_suffix_two_unit_formula {θ : ℝ} (hθ : 0 < θ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG θ 1) 2 3 =
      roundC0 nbA nbG θ * roundK nbG θ / roundD 3 nbA nbG θ := by
  rw [suffixUse_eq_stock_sub_prefix nbA_pos nbA_lt_one nbG_pos nbG_lt_one
      hθ (by norm_num) (by norm_num) (by norm_num)]
  rw [nb_prefix_two_formula (θ := θ) (R := 1) hθ]
  ring_nf

/-- General first-suffix closed form at arbitrary stock on the slice. -/
theorem nb_suffix_one_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 3 =
      R * (roundC0 nbA nbG θ * (1 + (1 - nbA) * roundK nbG θ) /
        roundD 3 nbA nbG θ) := by
  have hunit := nb_suffix_one_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 1 nbA nbG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-- General second-suffix closed form at arbitrary stock on the slice. -/
theorem nb_suffix_two_formula {θ R : ℝ} (hθ : 0 < θ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 3 =
      R * (roundC0 nbA nbG θ * roundK nbG θ / roundD 3 nbA nbG θ) := by
  have hunit := nb_suffix_two_unit_formula (θ := θ) hθ
  have hscale := suffixUse_scale 3 2 nbA nbG θ 1 R
  simp only [mul_one] at hscale
  rw [hscale, hunit]

/-! ### General-exponent strict comparative statics -/

/-- Between arbitrary positive exponents, first-prefix use strictly decreases. -/
theorem nb_prefix_one_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 1 <
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb_prefix_one_formula (θ := θ') (R := R) hθ',
    nb_prefix_one_formula (θ := θ) (R := R) hθ]
  have hc := nb_roundC0_strictMono hθ hθθ'
  have hA'lt : 1 - nbA * roundC0 nbA nbG θ' <
      1 - nbA * roundC0 nbA nbG θ := by
    have hmul : nbA * roundC0 nbA nbG θ < nbA * roundC0 nbA nbG θ' :=
      mul_lt_mul_of_pos_left hc nbA_pos
    linarith
  have hApos : 0 < 1 - nbA * roundC0 nbA nbG θ := by
    have hmul : nbA * roundC0 nbA nbG θ < nbA := by
      simpa using mul_lt_mul_of_pos_left (nb_roundC0_lt_one hθ) nbA_pos
    linarith [nbA_lt_one]
  have hDpos : 0 < roundD 3 nbA nbG θ :=
    roundD_pos nbA_pos nbA_lt_one nbG_pos
  have hD'pos : 0 < roundD 3 nbA nbG θ' :=
    roundD_pos nbA_pos nbA_lt_one nbG_pos
  have hDlt := nb_roundD_strictMono hθ hθθ'
  have hcoef : (1 - nbA * roundC0 nbA nbG θ') / roundD 3 nbA nbG θ' <
      (1 - nbA * roundC0 nbA nbG θ) / roundD 3 nbA nbG θ := by
    rw [div_lt_div_iff₀ hD'pos hDpos]
    have h1 : (1 - nbA * roundC0 nbA nbG θ') * roundD 3 nbA nbG θ <
        (1 - nbA * roundC0 nbA nbG θ) * roundD 3 nbA nbG θ :=
      mul_lt_mul_of_pos_right hA'lt hDpos
    have h2 : (1 - nbA * roundC0 nbA nbG θ) * roundD 3 nbA nbG θ <
        (1 - nbA * roundC0 nbA nbG θ) * roundD 3 nbA nbG θ' :=
      mul_lt_mul_of_pos_left hDlt hApos
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, second-prefix use strictly decreases. -/
theorem nb_prefix_two_strictAnti {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 2 <
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb_prefix_two_formula (θ := θ') (R := R) hθ',
    nb_prefix_two_formula (θ := θ) (R := R) hθ]
  have hratio := nb_c0k_div_roundD_strictMono hθ hθθ'
  have hcoef : 1 - roundC0 nbA nbG θ' * roundK nbG θ' /
        roundD 3 nbA nbG θ' <
      1 - roundC0 nbA nbG θ * roundK nbG θ / roundD 3 nbA nbG θ := by
    linarith
  exact mul_lt_mul_of_pos_left hcoef hR

/-- Between arbitrary positive exponents, first-suffix use strictly increases. -/
theorem nb_suffix_one_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 3 <
      suffixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 1 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix nbA_pos nbA_lt_one nbG_pos nbG_lt_one
      hθ hR (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix nbA_pos nbA_lt_one nbG_pos nbG_lt_one
      hθ' hR (by norm_num) (by norm_num)]
  have hp := nb_prefix_one_strictAnti hθ hθθ' hR
  linarith

/-- Between arbitrary positive exponents, second-suffix use strictly increases. -/
theorem nb_suffix_two_strictMono {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 3 <
      suffixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 2 3 := by
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [nb_suffix_two_formula (θ := θ) (R := R) hθ,
    nb_suffix_two_formula (θ := θ') (R := R) hθ']
  have hratio := nb_c0k_div_roundD_strictMono hθ hθθ'
  exact mul_lt_mul_of_pos_left hratio hR

/-- Combined strict prefix-decrease and suffix-increase law between arbitrary
positive exponents at positive stock. -/
theorem nb_prefix_suffix_strict_of_exponent_lt {θ θ' R : ℝ}
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    (roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 1 <
        roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 ∧
      suffixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 1 3 <
        suffixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 1 3) ∧
    (roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 2 <
        roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 ∧
      suffixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 2 3 <
        suffixUse nbA (roundOptimalPlan 3 nbA nbG θ' R) 2 3) := by
  exact ⟨⟨nb_prefix_one_strictAnti hθ hθθ' hR,
      nb_suffix_one_strictMono hθ hθθ' hR⟩,
    ⟨nb_prefix_two_strictAnti hθ hθθ' hR,
      nb_suffix_two_strictMono hθ hθθ' hR⟩⟩

/-- The whole horizon uses the whole stock at every positive exponent. -/
theorem nb_prefix_full {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG θ R) 3 = R :=
  roundPrefixUse_roundOptimalPlan_self nbA_pos nbA_lt_one nbG_pos nbG_lt_one
    hθ hR (by norm_num)


/-! ### Exact rational values at the exponents one and three -/

theorem nb_k_one : roundK nbG 1 = 1 / 16 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 16 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num [nbG]

theorem nb_k_three : roundK nbG 3 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)) using 1
  norm_num [nbG]

theorem nb_c0_one : roundC0 nbA nbG 1 = 1 / 4 := by
  unfold roundC0
  rw [nb_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem nb_c0_three : roundC0 nbA nbG 3 = 1 / 2 := by
  unfold roundC0
  rw [nb_roundC0_base]
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem nb_D_one : roundD 3 nbA nbG 1 = 1041 / 1024 := by
  rw [nb_roundD_three, nb_c0_one, nb_k_one]
  norm_num [nbA]

theorem nb_D_three : roundD 3 nbA nbG 3 = 133 / 128 := by
  rw [nb_roundD_three, nb_c0_three, nb_k_three]
  norm_num [nbA]

theorem nb_prefix_one_one :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 1 = 784 / 1041 := by
  rw [nb_prefix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb_c0_one, nb_D_one]
  norm_num [nbA]

theorem nb_prefix_one_two :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 2 = 1025 / 1041 := by
  rw [nb_prefix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb_c0_one, nb_k_one, nb_D_one]
  norm_num

theorem nb_suffix_one_one :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 1 3 = 257 / 1041 := by
  rw [nb_suffix_one_formula (θ := 1) (R := 1) (by norm_num),
    nb_c0_one, nb_k_one, nb_D_one]
  norm_num [nbA]

theorem nb_suffix_one_two :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 2 3 = 16 / 1041 := by
  rw [nb_suffix_two_formula (θ := 1) (R := 1) (by norm_num),
    nb_c0_one, nb_k_one, nb_D_one]
  norm_num

theorem nb_prefix_three_one :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 1 = 68 / 133 := by
  rw [nb_prefix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb_c0_three, nb_D_three]
  norm_num [nbA]

theorem nb_prefix_three_two :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 2 = 117 / 133 := by
  rw [nb_prefix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb_c0_three, nb_k_three, nb_D_three]
  norm_num

theorem nb_suffix_three_one :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 1 3 = 65 / 133 := by
  rw [nb_suffix_one_formula (θ := 3) (R := 1) (by norm_num),
    nb_c0_three, nb_k_three, nb_D_three]
  norm_num [nbA]

theorem nb_suffix_three_two :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 2 3 = 16 / 133 := by
  rw [nb_suffix_two_formula (θ := 3) (R := 1) (by norm_num),
    nb_c0_three, nb_k_three, nb_D_three]
  norm_num


/-! ### Stock-scaled exact values at the exponents one and three -/

theorem nb_prefix_one_one_mul (R : ℝ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 1 = (784 / 1041) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nbA nbG 1 1 R
  simp only [mul_one] at h
  rw [h, nb_prefix_one_one]
  ring

theorem nb_prefix_one_two_mul (R : ℝ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 2 = (1025 / 1041) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nbA nbG 1 1 R
  simp only [mul_one] at h
  rw [h, nb_prefix_one_two]
  ring

theorem nb_prefix_three_one_mul (R : ℝ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 R) 1 = (68 / 133) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1 nbA nbG 3 1 R
  simp only [mul_one] at h
  rw [h, nb_prefix_three_one]
  ring

theorem nb_prefix_three_two_mul (R : ℝ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 R) 2 = (117 / 133) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2 nbA nbG 3 1 R
  simp only [mul_one] at h
  rw [h, nb_prefix_three_two]
  ring

theorem nb_suffix_one_one_mul (R : ℝ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 1 3 = (257 / 1041) * R := by
  have h := suffixUse_scale 3 1 nbA nbG 1 1 R
  simp only [mul_one] at h
  rw [h, nb_suffix_one_one]
  ring

theorem nb_suffix_one_two_mul (R : ℝ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 2 3 = (16 / 1041) * R := by
  have h := suffixUse_scale 3 2 nbA nbG 1 1 R
  simp only [mul_one] at h
  rw [h, nb_suffix_one_two]
  ring

theorem nb_suffix_three_one_mul (R : ℝ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 R) 1 3 = (65 / 133) * R := by
  have h := suffixUse_scale 3 1 nbA nbG 3 1 R
  simp only [mul_one] at h
  rw [h, nb_suffix_three_one]
  ring

theorem nb_suffix_three_two_mul (R : ℝ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 R) 2 3 = (16 / 133) * R := by
  have h := suffixUse_scale 3 2 nbA nbG 3 1 R
  simp only [mul_one] at h
  rw [h, nb_suffix_three_two]
  ring

/-! ### Exact cross-theta-stock iff thresholds -/

/-- First-prefix comparison: exponent three at stock `S` has smaller prefix
use than exponent one at stock `R` exactly when `17697 S < 26068 R`. -/
theorem nb_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 S) 1 <
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 1 ↔
      17697 * S < 26068 * R := by
  rw [nb_prefix_three_one_mul, nb_prefix_one_one_mul]
  constructor <;> intro h <;> nlinarith

/-- Second-prefix comparison: exponent three at stock `S` has smaller prefix
use than exponent one at stock `R` exactly when `121797 S < 136325 R`. -/
theorem nb_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 S) 2 <
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 2 ↔
      121797 * S < 136325 * R := by
  rw [nb_prefix_three_two_mul, nb_prefix_one_two_mul]
  constructor <;> intro h <;> nlinarith

/-- First-suffix comparison: exponent one at stock `R` has smaller suffix use
than exponent three at stock `S` exactly when `34181 R < 67665 S`. -/
theorem nb_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 1 3 <
      suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 S) 1 3 ↔
      34181 * R < 67665 * S := by
  rw [nb_suffix_one_one_mul, nb_suffix_three_one_mul]
  constructor <;> intro h <;> nlinarith

/-- Second-suffix comparison: exponent one at stock `R` has smaller suffix use
than exponent three at stock `S` exactly when `133 R < 1041 S`. -/
theorem nb_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 R) 2 3 <
      suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 S) 2 3 ↔
      133 * R < 1041 * S := by
  rw [nb_suffix_one_two_mul, nb_suffix_three_two_mul]
  constructor <;> intro h <;> nlinarith

/-! ### Sharp rational boundaries and reversals -/

/-- The first-prefix threshold is sharp, with equality at its rational
boundary and reversed strict orders at stocks `1/2` and `1`. -/
theorem nb_prefix_one_boundary_and_reversal :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 1 =
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 (17697 / 26068)) 1 ∧
    (roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 1 <
        roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 1 ∧
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 (1 / 2)) 1 <
        roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 1) := by
  simp only [nb_prefix_three_one_mul, nb_prefix_one_one_mul]
  constructor
  · norm_num
  · constructor <;> norm_num

/-- The second-prefix threshold is sharp, with equality at its rational
boundary and reversed strict orders at stocks `1/2` and `1`. -/
theorem nb_prefix_two_boundary_and_reversal :
    roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 2 =
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 (121797 / 136325)) 2 ∧
    (roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 2 <
        roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 2 ∧
      roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 1 (1 / 2)) 2 <
        roundPrefixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 2) := by
  simp only [nb_prefix_three_two_mul, nb_prefix_one_two_mul]
  constructor
  · norm_num
  · constructor <;> norm_num

/-- The first-suffix threshold is sharp, with equality at its rational
boundary and reversed strict orders at stocks `1` and `1/2`. -/
theorem nb_suffix_one_boundary_and_reversal :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 1 3 =
      suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 (34181 / 67665)) 1 3 ∧
    (suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 1 3 <
        suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 1 3 ∧
      suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 (1 / 2)) 1 3 <
        suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 1 3) := by
  simp only [nb_suffix_one_one_mul, nb_suffix_three_one_mul]
  constructor
  · norm_num
  · constructor <;> norm_num

/-- The second-suffix threshold is sharp, with equality at its rational
boundary and reversed strict orders at stocks `1` and `1/10`. -/
theorem nb_suffix_two_boundary_and_reversal :
    suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 2 3 =
      suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 (133 / 1041)) 2 3 ∧
    (suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 2 3 <
        suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 1) 2 3 ∧
      suffixUse nbA (roundOptimalPlan 3 nbA nbG 3 (1 / 10)) 2 3 <
        suffixUse nbA (roundOptimalPlan 3 nbA nbG 1 1) 2 3) := by
  simp only [nb_suffix_one_two_mul, nb_suffix_three_two_mul]
  constructor
  · norm_num
  · constructor <;> norm_num

end SafeAgents.TwoRates.CrossThetaNonBalancedGeneral
