import Trial.Rules.RoughCapFourFourSixScalarRebalanceM11

/-!
# Four-action exponent six: fourth-ratio threshold `3 / 2` and a sharper positive cap

This file strictly strengthens the cap `709749 / 500000` of
`RoughCapFourFourSixScalarRebalanceM11` to `7093 / 5000 = 1.4186`.

Two independent estimates are improved.

* In the two-negative sign case, the fourth (nonnegative) coefficient's
  minimum-scaled ratio is bounded by `3 / 2`, a strict improvement on the
  bootstrapped `1521 / 1000`.  If `r > 3 / 2`, the sign conditions force all
  three non-minimum ratios `x, y, r` above `3 / 2`, and the exact identity
  `9 D - 8 N = 1 + sum_i z_i^-6 (9 - 8 z_i)` together with
  `(8 z - 9) / z^6 <= 64 / 243` for `z >= 3 / 2` yields `N / D < 9 / 8`,
  contradicting `N / D > 5 / 4`.  With `L = (2 / 3)^6` the scalar two-negative
  ratio bound follows with `B = 1043 / 5000`, giving the branch cap
  `1 + 2 B = 3543 / 2500`.

* The equalized three-ratio positive scalar is certified below
  `positiveCapRatioHalfM12 = 12093 / 10000` by an exact square-plus-linear
  rational identity (shift `303 / 509`, all coefficients positive).  The
  one-nonnegative sign case therefore has cap `2 * (12093 / 10000) - 1 =
  7093 / 5000`, which is the final bound.

All packaged bounds are explicit upper bounds, not claims of optimality.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixRatioHalfM12

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8
open SafeAgents.Rough.Cap4.FourFourSixTightenM6
open SafeAgents.Rough.Cap4.FourFourSixRatio3807BootstrapM9

set_option maxHeartbeats 4000000

/-- The sharpened rational positive-coefficient cap. -/
noncomputable def positiveCapRatioHalfM12 : ℝ := 12093 / 10000

/-- The rebalanced two-negative scalar cap using the `3 / 2` fourth-ratio bound. -/
noncomputable def newTwoNegCapRatioHalfM12 : ℝ := 1043 / 5000

/-- The resulting four-action absolute-coefficient cap. -/
noncomputable def newAbsCapRatioHalfM12 : ℝ := 7093 / 5000

/-- Exact square-plus-nonnegative-linear certificate for the sharpened
positive-scalar polynomial, with all coefficients strictly positive. -/
lemma positive_keyPoly_nonneg_M12 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ positiveCapRatioHalfM12 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
      (1 + 18 * t ^ 5 - 15 * t ^ 6) := by
  have hcert :
      positiveCapRatioHalfM12 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
        (1 + 18 * t ^ 5 - 15 * t ^ 6) =
        ((108837 / 10000) * t ^ 9 +
          (32977611 / 2545000) * t ^ 8 +
          (29976648399 / 2590810000) * t ^ 7 +
          (3027641488299 / 329680572500) * t ^ 6 +
          (917375370954597 / 134245929122000) * t ^ 5 +
          (8032120170563843517 / 341655889615490000) * t ^ 4 +
          (486749781782539805619 / 43475711953571102500) * t ^ 3 +
          (442460550301580579368203 / 88516549537470764690000) * t ^ 2 +
          (44689525310032521520415967 / 22527461857286309613605000) * t +
          13541844013121604671528802777 / 22932956170717463186649890000) *
          (t - 303 / 509) ^ 2 +
        ((34763348383805900669715891 / 729554668180949297625299625625) * t +
          36421682092420965800283683693 / 742686652208206384982555018886250) := by
    dsimp [positiveCapRatioHalfM12]
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most `12093 / 10000`. -/
lemma orderedNormSix_le_positiveCap_M12 {t : ℝ} (ht : 0 ≤ t) :
    orderedNormSixM8 t ≤ positiveCapRatioHalfM12 := by
  have h₆ : 0 < 1 + 3 * t ^ 6 := by positivity
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have hg : orderedNormSixM8 t =
      (1 + 18 * t ^ 5 - 15 * t ^ 6) / ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) := by
    unfold orderedNormSixM8
    field_simp [h₆.ne', h₅.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have hnonneg := positive_keyPoly_nonneg_M12 ht
  linarith

variable {A : Type} [DecidableEq A]

/-- Propagate the sharpened equal-ratio scalar bound through the three-term
power mean. -/
lemma ratio_pos_six_le_of_power_mean_three_M12 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 3 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ positiveCapRatioHalfM12 := by
  let t : ℝ := (X / 3) ^ ((5 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 5 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 5 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 5) ^ 6 ≤ 3 * Y ^ 5 := by rwa [htX]
  have hfifth : (3 * t ^ 6) ^ 5 ≤ Y ^ 5 := by
    have hid : (3 * t ^ 6) ^ 5 = (3 * t ^ 5) ^ 6 / 3 := by ring
    rw [hid]
    linarith
  have htY : 3 * t ^ 6 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 6) hY
      (by norm_num : 5 ≠ 0)).mp hfifth
  have hcompare : 6 / (1 + Y) ≤ 6 / (1 + 3 * t ^ 6) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    6 / (1 + Y) - 5 / (1 + X) ≤ 6 / (1 + 3 * t ^ 6) - 5 / (1 + X) := by
      linarith
    _ = 6 / (1 + 3 * t ^ 6) - 5 / (1 + 3 * t ^ 5) := by rw [htX]
    _ = orderedNormSixM8 t := rfl
    _ ≤ positiveCapRatioHalfM12 := orderedNormSix_le_positiveCap_M12 ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap_M12 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ positiveCapRatioHalfM12 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 6 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 6
  have hpow : (∑ a ∈ s, f a ^ 5) ^ 6 ≤ 3 * (∑ a ∈ s, f a ^ 6) ^ 5 := by
    have h := SafeAgents.Rough.Cap4.FourFourSixCap.M7.sum_fifth_sixth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY5 : 0 ≤ (∑ a ∈ s, f a ^ 6) ^ 5 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY5)
  exact ratio_pos_six_le_of_power_mean_three_M12 hX hY hpow

/-- Every exponent-six coefficient on at most four actions is at most
`12093 / 10000`. -/
lemma menuCoeff_six_le_positiveCap_M12 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 6 q a ≤ positiveCapRatioHalfM12 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap_M12 hcardErase hratio


/-- Pointwise minimum of the separable sixth-degree polynomial. -/
lemma phi_lower_bound_RatioHalfM12 {t : ℝ} (ht : 0 ≤ t) :
    -(5 / 6) * (25 / (6 * (6 + (1043 / 5000 : ℝ)))) ^ 5 ≤
      -5 * t ^ 5 + (6 + (1043 / 5000 : ℝ)) * t ^ 6 := by
  let B : ℝ := 1043 / 5000
  let t0 : ℝ := 25 / (6 * (6 + B))
  have ht0pos : 0 < t0 := by
    dsimp [t0, B]
    norm_num
  let rho : ℝ := t / t0
  have hrho : 0 ≤ rho := div_nonneg ht ht0pos.le
  have hfac :
      -5 * t ^ 5 + (6 + B) * t ^ 6 + (5 / 6) * t0 ^ 5 =
        (5 / 6) * t0 ^ 5 * (rho - 1) ^ 2 *
          (5 * rho ^ 4 + 4 * rho ^ 3 + 3 * rho ^ 2 + 2 * rho + 1) := by
    dsimp [rho, t0, B]
    field_simp
    ring
  have hpoly : 0 ≤ 5 * rho ^ 4 + 4 * rho ^ 3 + 3 * rho ^ 2 + 2 * rho + 1 := by
    positivity
  have hsq : 0 ≤ (rho - 1) ^ 2 := sq_nonneg _
  have hcoef : 0 ≤ (5 / 6) * t0 ^ 5 := by positivity
  have hprod : 0 ≤ (5 / 6) * t0 ^ 5 * (rho - 1) ^ 2 *
      (5 * rho ^ 4 + 4 * rho ^ 3 + 3 * rho ^ 2 + 2 * rho + 1) :=
    mul_nonneg (mul_nonneg hcoef hsq) hpoly
  linarith

/-- Direct two-negative ratio bound with the fourth-entry denominator term. -/
lemma two_neg_ratio_le_RatioHalfM12 {x y r : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hr0 : 0 < r) (hr : r ≤ 3 / 2) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) ≤
      newTwoNegCapRatioHalfM12 := by
  let B : ℝ := 1043 / 5000
  let L : ℝ := (2 / 3 : ℝ) ^ 6
  let t0 : ℝ := 25 / (6 * (6 + B))
  let u : ℝ := 1 / x
  let v : ℝ := 1 / y
  have hEpos : 0 < 1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6 := by positivity
  have hrinv : L ≤ 1 / r ^ 6 := by
    dsimp [L]
    have hr6le : r ^ 6 ≤ (3 / 2 : ℝ) ^ 6 := by gcongr
    have hbase : (2 / 3 : ℝ) ^ 6 = 1 / (3 / 2 : ℝ) ^ 6 := by norm_num
    rw [hbase]
    exact one_div_le_one_div_of_le (by positivity) hr6le
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hu := phi_lower_bound_RatioHalfM12 (t := u) hu0
  have hv := phi_lower_bound_RatioHalfM12 (t := v) hv0
  have hPstar : 0 < B * (1 + L) - (5 / 3) * t0 ^ 5 := by
    dsimp [B, L, t0]
    norm_num
  have hux : (5 * x - 6) / x ^ 6 = 5 * u ^ 5 - 6 * u ^ 6 := by
    dsimp [u]
    field_simp [hx.ne']
  have hvy : (5 * y - 6) / y ^ 6 = 5 * v ^ 5 - 6 * v ^ 6 := by
    dsimp [v]
    field_simp [hy.ne']
  have hNbound : (5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6 ≤
      B * (1 + L + u ^ 6 + v ^ 6) := by
    rw [hux, hvy]
    have hsum := add_le_add hu hv
    have hsum' : -(5 / 3) * t0 ^ 5 ≤
        -5 * u ^ 5 + (6 + B) * u ^ 6 + (-5 * v ^ 5 + (6 + B) * v ^ 6) := by
      dsimp [B, t0] at hsum ⊢
      linarith
    let rest : ℝ :=
      -5 * u ^ 5 + (6 + B) * u ^ 6 + (-5 * v ^ 5 + (6 + B) * v ^ 6)
    have hrest' := add_le_add_left hsum' ((5 / 3) * t0 ^ 5)
    have hrest : 0 ≤ rest + (5 / 3) * t0 ^ 5 := by
      have hleft : -(5 / 3) * t0 ^ 5 + (5 / 3) * t0 ^ 5 = 0 := by ring
      rw [hleft] at hrest'
      simpa [rest] using hrest'
    have hcomb : 0 ≤ B * (1 + L) + rest := by
      have hsumpos := add_nonneg hPstar.le hrest
      have heq : (B * (1 + L) - (5 / 3) * t0 ^ 5) +
          (rest + (5 / 3) * t0 ^ 5) = B * (1 + L) + rest := by ring
      rwa [heq] at hsumpos
    have hid : B * (1 + L + u ^ 6 + v ^ 6) -
        (5 * u ^ 5 - 6 * u ^ 6 + (5 * v ^ 5 - 6 * v ^ 6)) =
        B * (1 + L) + rest := by
      dsimp [rest]
      ring
    have hnonneg : 0 ≤ B * (1 + L + u ^ 6 + v ^ 6) -
        (5 * u ^ 5 - 6 * u ^ 6 + (5 * v ^ 5 - 6 * v ^ 6)) := by
      rw [hid]
      exact hcomb
    linarith
  have hEge : 1 + L + u ^ 6 + v ^ 6 ≤
      1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6 := by
    have hu6 : u ^ 6 = 1 / x ^ 6 := by
      dsimp [u]
      rw [one_div_pow]
    have hv6 : v ^ 6 = 1 / y ^ 6 := by
      dsimp [v]
      rw [one_div_pow]
    rw [hu6, hv6]
    linarith
  have hBE : (5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6 ≤
      B * (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) := by
    have hBnonneg : 0 ≤ B := by dsimp [B]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hEge hBnonneg
    linarith
  have hgoal : ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
      (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) ≤ B := by
    rw [div_le_iff₀ hEpos]
    exact hBE
  simpa [B, newTwoNegCapRatioHalfM12] using hgoal


/-- Exact degree-six term bound: for `z ≥ 3 / 2`, the weighted deviation is at
least `-64 / 243`. -/
lemma term_ge_neg_M12 {z : ℝ} (hz : 3 / 2 ≤ z) :
    -(64 / 243 : ℝ) ≤ z ^ (-6 : ℝ) * (9 - 8 * z) := by
  have hzpos : 0 < z := by linarith
  have hz6 : 0 < z ^ 6 := by positivity
  have hshift : z ^ (-6 : ℝ) = 1 / z ^ 6 := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hzpos.le,
      Real.rpow_natCast, one_div]
  rw [hshift]
  have hEq1 : (1 / z ^ 6) * (9 - 8 * z) = (9 - 8 * z) / z ^ 6 := by ring
  rw [hEq1]
  have hgoal : -(64 / 243 : ℝ) ≤ (9 - 8 * z) / z ^ 6 := by
    rw [le_div_iff₀ hz6]
    have hs : 1 ≤ 2 * z / 3 := by linarith
    have hfac : ((2 * z / 3) ^ 6 - 4 * (2 * z / 3) + 3) =
        ((2 * z / 3) - 1) * ((2 * z / 3) ^ 5 + (2 * z / 3) ^ 4 +
          (2 * z / 3) ^ 3 + (2 * z / 3) ^ 2 + (2 * z / 3) - 3) := by ring
    have hpoly : 0 ≤ (2 * z / 3) ^ 6 - 4 * (2 * z / 3) + 3 := by
      rw [hfac]
      apply mul_nonneg (by linarith)
      have h1 : 1 ≤ (2 * z / 3) ^ 5 := one_le_pow₀ hs
      have h2 : 1 ≤ (2 * z / 3) ^ 4 := one_le_pow₀ hs
      have h3 : 1 ≤ (2 * z / 3) ^ 3 := one_le_pow₀ hs
      have h4 : 1 ≤ (2 * z / 3) ^ 2 := one_le_pow₀ hs
      linarith
    have hid : 9 - 8 * z + (64 / 243) * z ^ 6 =
        3 * ((2 * z / 3) ^ 6 - 4 * (2 * z / 3) + 3) := by ring
    nlinarith
  exact hgoal

lemma fourth_ratio_le_three_halves_M12 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a₀ a b c : A} (ha₀ : a₀ ∈ t) (hmin : ∀ d ∈ t, q a₀ ≤ q d)
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (ha0a : a ≠ a₀) (ha0b : b ≠ a₀) (ha0c : c ≠ a₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfa : menuCoeff t 6 q a < 0) (hfb : menuCoeff t 6 q b < 0)
    (hfc : 0 ≤ menuCoeff t 6 q c) :
    q c / q a₀ ≤ 3 / 2 := by
  classical
  let Z₅ : ℝ := ∑ d ∈ t, q d ^ (-5 : ℝ)
  let Z₆ : ℝ := ∑ d ∈ t, q d ^ (-6 : ℝ)
  let μ : ℝ := Z₅ / Z₆
  have hZ₅ : 0 < Z₅ := by
    dsimp [Z₅]
    exact sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  have hμ : 0 < μ := div_pos hZ₅ hZ₆
  have hq0 : 0 < q a₀ := hq a₀ ha₀
  have hcoeff_c : menuCoeff t 6 q c =
      (q c ^ (-6 : ℝ) / Z₆) * (6 - 5 * q c / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_ratio ht hq hc
  have hweight_c : 0 < q c ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq c hc) _) hZ₆
  have hbracket_c : 0 ≤ 6 - 5 * q c / μ := by
    by_contra! h
    have hneg : menuCoeff t 6 q c < 0 := by
      rw [hcoeff_c]
      exact mul_neg_of_pos_of_neg hweight_c h
    linarith
  have hc_le : q c ≤ (6 / 5 : ℝ) * μ := by
    have hdiv : 5 * q c / μ ≤ 6 := by linarith
    have hmul := (div_le_iff₀ hμ).1 hdiv
    linarith
  have hcoeff_a : menuCoeff t 6 q a =
      (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_ratio ht hq ha
  have hweight_a : 0 < q a ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₆
  have hbracket_a : 6 - 5 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) :=
      mul_nonneg hweight_a.le h
    linarith
  have ha_gt_mu : (6 / 5 : ℝ) * μ < q a := by
    have h1 : 6 < 5 * q a / μ := by linarith
    have h2 : 6 * μ < 5 * q a := (lt_div_iff₀ hμ).mp h1
    linarith
  have hcoeff_b : menuCoeff t 6 q b =
      (q b ^ (-6 : ℝ) / Z₆) * (6 - 5 * q b / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_ratio ht hq hb
  have hweight_b : 0 < q b ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq b hb) _) hZ₆
  have hbracket_b : 6 - 5 * q b / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q b ^ (-6 : ℝ) / Z₆) * (6 - 5 * q b / μ) :=
      mul_nonneg hweight_b.le h
    linarith
  have hb_gt_mu : (6 / 5 : ℝ) * μ < q b := by
    have h1 : 6 < 5 * q b / μ := by linarith
    have h2 : 6 * μ < 5 * q b := (lt_div_iff₀ hμ).mp h1
    linarith
  by_contra hgt
  have hgt' : (3 / 2 : ℝ) < q c / q a₀ := not_le.mp hgt
  let x : ℝ := q a / q a₀
  let y : ℝ := q b / q a₀
  let r : ℝ := q c / q a₀
  have hxpos : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hq0
  have hypos : 0 < y := by dsimp [y]; exact div_pos (hq b hb) hq0
  have hrpos : 0 < r := by dsimp [r]; exact div_pos (hq c hc) hq0
  have hsubset : ({a₀, a, b, c} : Finset A) ⊆ t := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ha₀
    · exact ha
    · exact hb
    · exact hc
  have hsetcard : ({a₀, a, b, c} : Finset A).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp_all [Ne.symm]
  have hseteq : ({a₀, a, b, c} : Finset A) = t :=
    Finset.eq_of_subset_of_card_le hsubset (by rw [hsetcard]; exact hcard)
  have hZ5sum : Z₅ = q a₀ ^ (-5 : ℝ) + q a ^ (-5 : ℝ) +
      q b ^ (-5 : ℝ) + q c ^ (-5 : ℝ) := by
    dsimp [Z₅]
    rw [← hseteq]
    rw [Finset.sum_insert (by simp [Ne.symm ha0a, Ne.symm ha0b, Ne.symm ha0c]),
      Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    ring
  have hZ6sum : Z₆ = q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) +
      q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ) := by
    dsimp [Z₆]
    rw [← hseteq]
    rw [Finset.sum_insert (by simp [Ne.symm ha0a, Ne.symm ha0b, Ne.symm ha0c]),
      Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    ring
  have hqa5 : q a ^ (-5 : ℝ) = q a₀ ^ (-5 : ℝ) * x ^ (-5 : ℝ) := by
    have hqd : q a = q a₀ * x := by dsimp [x]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hxpos.le]
  have hqb5 : q b ^ (-5 : ℝ) = q a₀ ^ (-5 : ℝ) * y ^ (-5 : ℝ) := by
    have hqd : q b = q a₀ * y := by dsimp [y]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hypos.le]
  have hqc5 : q c ^ (-5 : ℝ) = q a₀ ^ (-5 : ℝ) * r ^ (-5 : ℝ) := by
    have hqd : q c = q a₀ * r := by dsimp [r]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hrpos.le]
  have hqa6 : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    have hqd : q a = q a₀ * x := by dsimp [x]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hxpos.le]
  have hqb6 : q b ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * y ^ (-6 : ℝ) := by
    have hqd : q b = q a₀ * y := by dsimp [y]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hypos.le]
  have hqc6 : q c ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * r ^ (-6 : ℝ) := by
    have hqd : q c = q a₀ * r := by dsimp [r]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hrpos.le]
  have hZ5form : Z₅ = q a₀ ^ (-5 : ℝ) *
      (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) := by
    rw [hZ5sum, hqa5, hqb5, hqc5]
    ring
  have hZ6form : Z₆ = q a₀ ^ (-6 : ℝ) *
      (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    rw [hZ6sum, hqa6, hqb6, hqc6]
    ring
  have hm_eq : μ / q a₀ =
      (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) /
        (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    have hpow : q a₀ ^ (-6 : ℝ) * q a₀ = q a₀ ^ (-5 : ℝ) := by
      calc
        q a₀ ^ (-6 : ℝ) * q a₀ = q a₀ ^ (-6 : ℝ) * q a₀ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = q a₀ ^ (-6 + 1 : ℝ) := (Real.rpow_add hq0 (-6) 1).symm
        _ = q a₀ ^ (-5 : ℝ) := by norm_num
    have hq5 : q a₀ ^ (-5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    dsimp [μ]
    rw [hZ5form, hZ6form]
    calc
      (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ))) /
          (q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) /
            q a₀
          = (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ))) /
              ((q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) * q a₀) := by
            rw [div_div]
      _ = (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ))) /
              (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) := by
            rw [show (q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) * q a₀ =
                (q a₀ ^ (-6 : ℝ) * q a₀) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) by ring,
              hpow]
      _ = (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) /
              (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
            exact mul_div_mul_left _ _ hq5
  have hDpos : 0 < 1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ) := by
    have h1 : 0 < x ^ (-6 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have h2 : 0 < y ^ (-6 : ℝ) := Real.rpow_pos_of_pos hypos _
    have h3 : 0 < r ^ (-6 : ℝ) := Real.rpow_pos_of_pos hrpos _
    positivity
  have hshift_x : x ^ (-5 : ℝ) = x * x ^ (-6 : ℝ) := by
    have h := Real.rpow_add hxpos (-6) 1
    rw [show (-6 : ℝ) + 1 = (-5 : ℝ) by norm_num, Real.rpow_one] at h
    rw [h]
    ring
  have hshift_y : y ^ (-5 : ℝ) = y * y ^ (-6 : ℝ) := by
    have h := Real.rpow_add hypos (-6) 1
    rw [show (-6 : ℝ) + 1 = (-5 : ℝ) by norm_num, Real.rpow_one] at h
    rw [h]
    ring
  have hshift_r : r ^ (-5 : ℝ) = r * r ^ (-6 : ℝ) := by
    have h := Real.rpow_add hrpos (-6) 1
    rw [show (-6 : ℝ) + 1 = (-5 : ℝ) by norm_num, Real.rpow_one] at h
    rw [h]
    ring
  have hx_gt_m : (6 / 5) * (μ / q a₀) < x := by
    have h := div_lt_div_of_pos_right ha_gt_mu hq0
    have hEq : ((6 / 5 : ℝ) * μ) / q a₀ = (6 / 5) * (μ / q a₀) := by ring
    rw [hEq] at h
    exact h
  have hy_gt_m : (6 / 5) * (μ / q a₀) < y := by
    have h := div_lt_div_of_pos_right hb_gt_mu hq0
    have hEq : ((6 / 5 : ℝ) * μ) / q a₀ = (6 / 5) * (μ / q a₀) := by ring
    rw [hEq] at h
    exact h
  have hr_le_m0 : r ≤ (6 / 5) * (μ / q a₀) := by
    have h := div_le_div_of_nonneg_right hc_le hq0.le
    have hEq : ((6 / 5 : ℝ) * μ) / q a₀ = (6 / 5) * (μ / q a₀) := by ring
    rw [hEq] at h
    exact h
  have hm_gt0 : (5 / 4 : ℝ) < μ / q a₀ := by
    have hr32' : (3 / 2 : ℝ) < r := hgt'
    linarith
  have hx32 : (3 / 2 : ℝ) < x := by linarith
  have hy32 : (3 / 2 : ℝ) < y := by linarith
  have hr32 : (3 / 2 : ℝ) < r := by simpa [r] using hgt'
  have hterm_x : -(64 / 243 : ℝ) ≤ x ^ (-6 : ℝ) * (9 - 8 * x) :=
    term_ge_neg_M12 (le_of_lt hx32)
  have hterm_y : -(64 / 243 : ℝ) ≤ y ^ (-6 : ℝ) * (9 - 8 * y) :=
    term_ge_neg_M12 (le_of_lt hy32)
  have hterm_r : -(64 / 243 : ℝ) ≤ r ^ (-6 : ℝ) * (9 - 8 * r) :=
    term_ge_neg_M12 (le_of_lt hr32)
  have hD_eq : x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ) =
      (x ^ (-6 : ℝ) + y ^ (-6 : ℝ)) + r ^ (-6 : ℝ) := by ring
  have h8 : 8 * (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) <
      9 * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    rw [hshift_x, hshift_y, hshift_r]
    nlinarith [hterm_x, hterm_y, hterm_r]
  have hm_lt : μ / q a₀ < 9 / 8 := by
    rw [hm_eq, div_lt_iff₀ hDpos]
    nlinarith
  linarith


lemma neg_sum_two_menuCoeff_six_le_RatioHalfM12 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a₀ : A} (ha₀ : a₀ ∈ t) (hmin : ∀ b ∈ t, q a₀ ≤ q b)
    {a b c : A} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hab : a ≠ b) (hc0 : c ≠ a₀)
    (hfa : menuCoeff t 6 q a < 0) (hfb : menuCoeff t 6 q b < 0)
    (hfc : 0 ≤ menuCoeff t 6 q c) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ newTwoNegCapRatioHalfM12 := by
  classical
  let x : ℝ := q a / q a₀
  let y : ℝ := q b / q a₀
  let r : ℝ := q c / q a₀
  obtain ⟨hxa, hbounda⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin ha hfa
  obtain ⟨hyb, hboundb⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin hb hfb
  have hq0 : 0 < q a₀ := hq a₀ ha₀
  have hxpos : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hq0
  have hypos : 0 < y := by dsimp [y]; exact div_pos (hq b hb) hq0
  have hrpos : 0 < r := by dsimp [r]; exact div_pos (hq c hc) hq0
  have ha_ne : a ≠ a₀ := by
    intro h
    subst a
    rw [div_self hq0.ne'] at hxa
    norm_num at hxa
  have hb_ne : b ≠ a₀ := by
    intro h
    subst b
    rw [div_self hq0.ne'] at hyb
    norm_num at hyb
  have ha0_ne : a₀ ≠ a := Ne.symm ha_ne
  have hb0_ne : a₀ ≠ b := Ne.symm hb_ne
  have hc0_ne : a₀ ≠ c := Ne.symm hc0
  have hne_of_neg_nonneg {u v : A} (hu : menuCoeff t 6 q u < 0)
      (hv : 0 ≤ menuCoeff t 6 q v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hca : c ≠ a := hne_of_neg_nonneg hfa hfc
  have hcb : c ≠ b := hne_of_neg_nonneg hfb hfc
  have hr32 : r ≤ 3 / 2 := fourth_ratio_le_three_halves_M12 ht hcard hq ha₀ hmin
    ha hb hc ha_ne hb_ne hc0 hab (Ne.symm hca) (Ne.symm hcb) hfa hfb hfc
  let Z₆ : ℝ := ∑ d ∈ t, q d ^ (-6 : ℝ)
  have hZ₆pos : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  let M : ℝ := q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) +
    q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ)
  have hMpos : 0 < M := by
    dsimp [M]
    have h1 : 0 < q a₀ ^ (-6 : ℝ) := Real.rpow_pos_of_pos hq0 _
    have h2 : 0 < q a ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq a ha) _
    have h3 : 0 < q b ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq b hb) _
    have h4 : 0 < q c ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq c hc) _
    positivity
  have hMle : M ≤ Z₆ := by
    have hsubset : ({a₀, a, b, c} : Finset A) ⊆ t := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ha₀
      · exact ha
      · exact hb
      · exact hc
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun d hd _ => (Real.rpow_pos_of_pos (hq d hd) (-6 : ℝ)).le)
    have hval : (∑ d ∈ ({a₀, a, b, c} : Finset A), q d ^ (-6 : ℝ)) =
        q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) + q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ) := by
      rw [Finset.sum_insert (by simp [ha0_ne, hb0_ne, hc0_ne]),
        Finset.sum_insert (by simp [hab, Ne.symm hca]),
        Finset.sum_insert (by simp [Ne.symm hcb]), Finset.sum_singleton]
      ring
    rw [hval] at h
    exact h
  have hwa : q a ^ (-6 : ℝ) / Z₆ ≤ q a ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq a ha).le (-6 : ℝ)) hMpos hMle
  have hwb : q b ^ (-6 : ℝ) / Z₆ ≤ q b ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq b hb).le (-6 : ℝ)) hMpos hMle
  have hstep1 : -menuCoeff t 6 q a - menuCoeff t 6 q b ≤
      (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) := by
    have hadd := add_le_add hbounda hboundb
    dsimp [x, y]
    linarith
  have hstep2 : (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) ≤
      (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hwa (by linarith)
    · exact mul_le_mul_of_nonneg_right hwb (by linarith)
  have hqd_a : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hq0.ne']
  have hqd_b : q b = q a₀ * y := by
    dsimp [y]
    field_simp [hq0.ne']
  have hqd_c : q c = q a₀ * r := by
    dsimp [r]
    field_simp [hq0.ne']
  have hqa : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd_a, Real.mul_rpow hq0.le hxpos.le]
  have hqb : q b ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * y ^ (-6 : ℝ) := by
    rw [hqd_b, Real.mul_rpow hq0.le hypos.le]
  have hqc : q c ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * r ^ (-6 : ℝ) := by
    rw [hqd_c, Real.mul_rpow hq0.le hrpos.le]
  have hMform : M = q a₀ ^ (-6 : ℝ) *
      (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    dsimp [M]
    rw [hqa, hqb, hqc]
    ring
  have hxneg : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
      Real.rpow_natCast]
  have hyneg : y ^ (-6 : ℝ) = (y ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hypos.le,
      Real.rpow_natCast]
  have hrneg : r ^ (-6 : ℝ) = (r ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le,
      Real.rpow_natCast]
  have hfinal : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ newTwoNegCapRatioHalfM12 := by
    have hExpr : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
          (q b ^ (-6 : ℝ) / M) * (5 * y - 6) =
        ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
          (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) := by
      rw [hMform, hqa, hqb, hxneg, hyneg, hrneg]
      have hq0pow : q a₀ ^ (-6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      have hx6 : (x ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hxpos.ne'
      have hy6 : (y ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hypos.ne'
      have hr6 : (r ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hrpos.ne'
      field_simp [hq0pow, hx6, hy6, hr6]
    rw [hExpr]
    exact two_neg_ratio_le_RatioHalfM12 hxpos hypos hrpos hr32
  linarith


lemma sum_abs_menuCoeff_six_le_newAbsCap_RatioHalfM12 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ newAbsCapRatioHalfM12 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  have hf : ∀ a ∈ t, f a = menuCoeff t 6 q a := by
    intro a _
    rfl
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
  change (∑ a ∈ t, |f a|) ≤ newAbsCapRatioHalfM12
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hp1 : p.card = 1
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
    have hap : a ∈ p := by rw [ha_eq]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
    have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
    have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
      calc
        (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
          simpa only [n, p] using
            (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
        _ = 1 := hsum
    rw [hsum_p] at hsum_split
    have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [habs, hneg_sum]
    have hfa : f a ≤ positiveCapRatioHalfM12 := by
      dsimp [f]
      exact menuCoeff_six_le_positiveCap_M12 ht hcard hq hat
    have hcap : 2 * positiveCapRatioHalfM12 - 1 ≤ newAbsCapRatioHalfM12 := by
      norm_num [positiveCapRatioHalfM12, newAbsCapRatioHalfM12]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    obtain ⟨am, ham, hmin⟩ := Finset.exists_min_image t q ht
    by_cases hn2 : n.card = 2
    · obtain ⟨a, b, hab, hn_eq⟩ := Finset.card_eq_two.mp hn2
      have ha_n : a ∈ n := by rw [hn_eq]; simp
      have hb_n : b ∈ n := by rw [hn_eq]; simp
      have ha_f : f a < 0 := (Finset.mem_filter.1 ha_n).2
      have hb_f : f b < 0 := (Finset.mem_filter.1 hb_n).2
      have ha_t : a ∈ t := (Finset.mem_filter.1 ha_n).1
      have hb_t : b ∈ t := (Finset.mem_filter.1 hb_n).1
      have hsum_n : (∑ c ∈ n, -f c) = -f a - f b := by
        rw [hn_eq, Finset.sum_pair hab]
        ring
      have hp2card : p.card = 2 := by omega
      have hamp : am ∈ p := by
        by_contra hnot
        have hamneg : f am < 0 := by
          by_contra! hnonneg
          exact hnot (Finset.mem_filter.2 ⟨ham, not_lt_of_ge hnonneg⟩)
        have hamneg' : menuCoeff t 6 q am < 0 := by
          simpa only [hf am ham] using hamneg
        obtain ⟨hamratio, _⟩ :=
          neg_menuCoeff_six_le_ratio_bound_m6 ht hq ham hmin ham hamneg'
        rw [div_self (hq am ham).ne'] at hamratio
        norm_num at hamratio
      obtain ⟨c, d, hcd, hp_eq⟩ := Finset.card_eq_two.1 hp2card
      have hamcd : am = c ∨ am = d := by
        rw [hp_eq] at hamp
        simpa using hamp
      have hneg_two : (∑ c ∈ n, -f c) ≤ newTwoNegCapRatioHalfM12 := by
        rw [hsum_n, hf a ha_t, hf b hb_t]
        have ha_f' : menuCoeff t 6 q a < 0 := by
          simpa only [hf a ha_t] using ha_f
        have hb_f' : menuCoeff t 6 q b < 0 := by
          simpa only [hf b hb_t] using hb_f
        rcases hamcd with hamc | hamd
        · subst c
          have hd_p : d ∈ p := by rw [hp_eq]; simp
          have hd_t : d ∈ t := (hp_mem d hd_p).1
          have hd_f : 0 ≤ menuCoeff t 6 q d := by
            simpa only [hf d hd_t] using (hp_mem d hd_p).2
          exact neg_sum_two_menuCoeff_six_le_RatioHalfM12 ht hcard hq ham hmin
            ha_t hb_t hd_t hab (Ne.symm hcd) ha_f' hb_f' hd_f
        · subst d
          have hc_p : c ∈ p := by rw [hp_eq]; simp
          have hc_t : c ∈ t := (hp_mem c hc_p).1
          have hc_f : 0 ≤ menuCoeff t 6 q c := by
            simpa only [hf c hc_t] using (hp_mem c hc_p).2
          exact neg_sum_two_menuCoeff_six_le_RatioHalfM12 ht hcard hq ham hmin
            ha_t hb_t hc_t hab hcd ha_f' hb_f' hc_f
      rw [habs]
      have hcap : 1 + 2 * newTwoNegCapRatioHalfM12 ≤ newAbsCapRatioHalfM12 := by
        norm_num [newTwoNegCapRatioHalfM12, newAbsCapRatioHalfM12]
      linarith
    · have hn_le1 : n.card ≤ 1 := by omega
      have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * negativeCapTightM6 := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, negativeCapTightM6 := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact neg_menuCoeff_six_le_negativeCap_m6 ht hq ham hmin hb'.1
          _ = (n.card : ℝ) * negativeCapTightM6 := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 1 := by exact_mod_cast hn_le1
      have hB : 0 ≤ negativeCapTightM6 := by norm_num [negativeCapTightM6]
      have hmul : (n.card : ℝ) * negativeCapTightM6 ≤ 1 * negativeCapTightM6 :=
        mul_le_mul_of_nonneg_right hncardR hB
      rw [habs]
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ newAbsCapRatioHalfM12 := by
        norm_num [negativeCapTightM6, newAbsCapRatioHalfM12]
      linarith







/-! The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_newAbsCap_RatioHalfM12 :
    MenuMeanBound (Fin 4) 4 6 newAbsCapRatioHalfM12 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCap_RatioHalfM12 ht hcard hq

/-- Explicit-fraction form of the tightened finite menu cap. -/
lemma menuMeanBound_fin_four_six_RatioHalfM12 :
    MenuMeanBound (Fin 4) 4 6 (7093 / 5000) := by
  change MenuMeanBound (Fin 4) 4 6 newAbsCapRatioHalfM12
  exact menuMeanBound_fin_four_six_newAbsCap_RatioHalfM12

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_newAbsCap_RatioHalfM12 :
    UniversalMenuBound 4 6 newAbsCapRatioHalfM12 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCap_RatioHalfM12 ht hcard hq

/-- Explicit-fraction form of the universal menu cap. -/
lemma universalMenuBound_four_six_RatioHalfM12 :
    UniversalMenuBound 4 6 (7093 / 5000) := by
  change UniversalMenuBound 4 6 newAbsCapRatioHalfM12
  exact universalMenuBound_four_six_newAbsCap_RatioHalfM12

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_newAbsCap_RatioHalfM12 :
    sharpMenuConstant 4 6 ≤ newAbsCapRatioHalfM12 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_four_six_newAbsCap_RatioHalfM12

/-- Explicit rational upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_six_le_RatioHalfM12 :
    sharpMenuConstant 4 6 ≤ (7093 / 5000 : ℝ) := by
  change sharpMenuConstant 4 6 ≤ newAbsCapRatioHalfM12
  exact sharpMenuConstant_four_six_le_newAbsCap_RatioHalfM12

/-- The new cap is exactly twice the positive scalar cap minus one. -/
lemma newAbsCapRatioHalfM12_eq_two_positive_sub_one :
    newAbsCapRatioHalfM12 = 2 * positiveCapRatioHalfM12 - 1 := by
  norm_num [newAbsCapRatioHalfM12, positiveCapRatioHalfM12]

/-- The two-negative scalar branch fits below the final cap. -/
lemma one_add_two_newTwoNegCap_le_newAbsCap_RatioHalfM12 :
    1 + 2 * newTwoNegCapRatioHalfM12 ≤ newAbsCapRatioHalfM12 := by
  norm_num [newTwoNegCapRatioHalfM12, newAbsCapRatioHalfM12]

/-- The single-negative branch fits below the final cap. -/
lemma one_add_two_negativeCapTight_le_newAbsCap_RatioHalfM12 :
    1 + 2 * negativeCapTightM6 ≤ newAbsCapRatioHalfM12 := by
  norm_num [negativeCapTightM6, newAbsCapRatioHalfM12]

/-- The rebalanced cap strictly improves the latest main cap `709749 / 500000`. -/
lemma newAbsCapRatioHalfM12_lt_previous :
    newAbsCapRatioHalfM12 < (709749 / 500000 : ℝ) := by
  norm_num [newAbsCapRatioHalfM12]

/-- Exact decrease from the latest main cap. -/
lemma previous_cap_sub_newAbsCap_RatioHalfM12 :
    (709749 / 500000 : ℝ) - newAbsCapRatioHalfM12 = 449 / 500000 := by
  norm_num [newAbsCapRatioHalfM12]

/-- The sharp constant is strictly below the latest main cap. -/
lemma sharpMenuConstant_four_six_lt_previous_RatioHalfM12 :
    sharpMenuConstant 4 6 < (709749 / 500000 : ℝ) :=
  sharpMenuConstant_four_six_le_RatioHalfM12.trans_lt
    newAbsCapRatioHalfM12_lt_previous

end SafeAgents.Rough.Cap4.FourFourSixRatioHalfM12
