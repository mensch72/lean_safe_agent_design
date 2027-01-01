import Trial.Rules.RoughCapFiveFiveRefined

/-!
# Tightened five-action exponent-five cap: `3771 / 2500`

This refines `SafeAgents.Rough.Cap4.FiveFiveRefined.M1` by replacing the
middle ordered negative scalar bound `17 / 200` with `421 / 5000`.
The other two bounds remain `91 / 1000` and `79 / 1000`, so their sum is
`1271 / 5000` and the resulting absolute-coefficient cap is
`1 + 2 * (1271 / 5000) = 3771 / 2500 < 151 / 100`.

The new scalar certificate is exact: its boundary polynomial and derivative
are written as a nonnegative polynomial times a square plus a nonnegative
linear polynomial.  All other menu-level arguments are ported unchanged.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveTightened.M9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-! ## Positive scalar cap `5 / 4` -/

set_option maxHeartbeats 1000000 in
/-- Exact square-plus-linear certificate for the four-ratio positive scalar
at the improved cap `5 / 4`. -/
lemma positive_keyPoly_five_four_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - 60 * t ^ 4 + 84 * t ^ 5 + 80 * t ^ 9 := by
  have hcert : 1 - 60 * t ^ 4 + 84 * t ^ 5 + 80 * t ^ 9 =
      (80 * t ^ 7 + (2046 / 25) * t ^ 6 + (3139587 / 50000) * t ^ 5 +
          (1070599167 / 25000000) * t ^ 4 +
          (4455222947841 / 40000000000) * t ^ 3 +
          (8547639226924029 / 200000000000000) * t ^ 2 +
          (11664339634667657223 / 800000000000000000) * t +
          746816778437859048447 / 200000000000000000000) *
          (t - 1023 / 2000) ^ 2 +
        ((16827335941768259051529 / 3200000000000000000000000) * t +
          18434583678205807887809537 / 800000000000000000000000000) := by
    ring
  rw [hcert]
  positivity

/-- The equalized four-ratio positive scalar is at most `5 / 4`. -/
lemma orderedNormFiveFour_le_five_quarters {t : ℝ} (ht : 0 ≤ t) :
    5 / (1 + 4 * t ^ 5) - 4 / (1 + 4 * t ^ 4) ≤ 5 / 4 := by
  have h₅ : 0 < 1 + 4 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 4 * t ^ 4 := by positivity
  have hg : 5 / (1 + 4 * t ^ 5) - 4 / (1 + 4 * t ^ 4) =
      (1 + 20 * t ^ 4 - 16 * t ^ 5) / ((1 + 4 * t ^ 5) * (1 + 4 * t ^ 4)) := by
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hpoly := positive_keyPoly_five_four_nonneg ht
  have hid : (5 / 4 : ℝ) * ((1 + 4 * t ^ 5) * (1 + 4 * t ^ 4)) -
      (1 + 20 * t ^ 4 - 16 * t ^ 5) =
      (1 - 60 * t ^ 4 + 84 * t ^ 5 + 80 * t ^ 9) / 4 := by ring
  have hnonneg : 0 ≤ (5 / 4 : ℝ) * ((1 + 4 * t ^ 5) * (1 + 4 * t ^ 4)) -
      (1 + 20 * t ^ 4 - 16 * t ^ 5) := by
    rw [hid]
    exact div_nonneg hpoly (by norm_num)
  linarith

/-- Power-mean reduction for four nonnegative reciprocal ratios at cap
`5 / 4`. -/
lemma ratio_pos_le_of_power_mean_four {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 4 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / 4 := by
  let t : ℝ := (X / 4) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 4 = X / 4 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 4 * t ^ 4 = X := by rw [htn]; ring
  have hpow' : (4 * t ^ 4) ^ 5 ≤ 4 * Y ^ 4 := by rwa [htX]
  have hfour : (4 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (4 * t ^ 5) ^ 4 = (4 * t ^ 4) ^ 5 / 4 := by ring
    rw [hid]
    linarith
  have htY : 4 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 4 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 4 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 4 * t ^ 5) - 4 / (1 + X) := by
      linarith
    _ = 5 / (1 + 4 * t ^ 5) - 4 / (1 + 4 * t ^ 4) := by rw [htX]
    _ ≤ 5 / 4 := orderedNormFiveFour_le_five_quarters ht

variable {A : Type} [DecidableEq A]

/-- The normalized positive coefficient for at most four nonnegative ratios
is at most `5 / 4`. -/
lemma normalized_pos_sum_le_five_quarters {s : Finset A} (hcard : s.card ≤ 4)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ 5 / 4 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hpow : (∑ a ∈ s, f a ^ 4) ^ 5 ≤ 4 * (∑ a ∈ s, f a ^ 5) ^ 4 := by
    have h := SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.sum_fourth_fifth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hY4 : 0 ≤ (∑ a ∈ s, f a ^ 5) ^ 4 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY4)
  exact ratio_pos_le_of_power_mean_four hX hY hpow

/-- Every exponent-five coefficient on at most five actions is at most
`5 / 4`. -/
lemma menuCoeff_five_le_five_quarters {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ 5 / 4 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_five_quarters hcardErase hratio

/-! ## Sign threshold and ordering at exponent five -/

/-- Sign threshold representation at exponent five. -/
lemma menuCoeff_five_eq_threshold {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 5 q a =
      4 * (q a) ^ (-4 : ℝ) / (∑ b ∈ t, q b ^ (-4 : ℝ)) *
        (5 * (∑ b ∈ t, q b ^ (-4 : ℝ)) /
          (4 * (∑ b ∈ t, q b ^ (-5 : ℝ)) * q a) - 1) := by
  have hZ4pos : 0 < ∑ b ∈ t, q b ^ (-4 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ5pos : 0 < ∑ b ∈ t, q b ^ (-5 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hqa : 0 < q a := hq a ha
  have hpow1 : q a ^ (-1 : ℝ) = (q a)⁻¹ := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqa.le,
      Real.rpow_natCast]
    norm_num
  have hlink : q a ^ (-5 : ℝ) = q a ^ (-4 : ℝ) * q a ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hqa, show (-4 : ℝ) + (-1 : ℝ) = -5 by norm_num]
  have hcoeff : menuCoeff t 5 q a =
      5 * (q a ^ (-5 : ℝ) / ∑ b ∈ t, q b ^ (-5 : ℝ)) -
        4 * (q a ^ (-4 : ℝ) / ∑ b ∈ t, q b ^ (-4 : ℝ)) := by
    simp only [menuCoeff, menuDenWeight, menuNumWeight]
    norm_num only [show (1 : ℝ) - 5 = -4 by norm_num,
      show (5 : ℝ) - 1 = 4 by norm_num]
  rw [hcoeff, hlink, hpow1]
  field_simp [hZ4pos.ne', hZ5pos.ne', hqa.ne']

lemma menuCoeff_five_neg_iff {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 5 q a < 0 ↔
      5 * (∑ b ∈ t, q b ^ (-4 : ℝ)) <
        4 * q a * (∑ b ∈ t, q b ^ (-5 : ℝ)) := by
  have hZ4pos : 0 < ∑ b ∈ t, q b ^ (-4 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ5pos : 0 < ∑ b ∈ t, q b ^ (-5 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hqa : 0 < q a := hq a ha
  have hfac : 0 < 4 * (q a) ^ (-4 : ℝ) /
      (∑ b ∈ t, q b ^ (-4 : ℝ)) :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hqa _)) hZ4pos
  rw [menuCoeff_five_eq_threshold ht hq ha]
  have hden : 0 < 4 * (∑ b ∈ t, q b ^ (-5 : ℝ)) * q a :=
    mul_pos (mul_pos (by norm_num) hZ5pos) hqa
  have hiff : 5 * (∑ b ∈ t, q b ^ (-4 : ℝ)) /
      (4 * (∑ b ∈ t, q b ^ (-5 : ℝ)) * q a) - 1 < 0 ↔
      5 * (∑ b ∈ t, q b ^ (-4 : ℝ)) <
        4 * q a * (∑ b ∈ t, q b ^ (-5 : ℝ)) := by
    rw [sub_lt_zero, div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h' : 5 * (∑ b ∈ t, q b ^ (-4 : ℝ)) /
        (4 * (∑ b ∈ t, q b ^ (-5 : ℝ)) * q a) - 1 < 0 := by
      by_contra hge
      have hnonneg : 0 ≤ 4 * (q a) ^ (-4 : ℝ) /
          (∑ b ∈ t, q b ^ (-4 : ℝ)) *
            (5 * (∑ b ∈ t, q b ^ (-4 : ℝ)) /
              (4 * (∑ b ∈ t, q b ^ (-5 : ℝ)) * q a) - 1) :=
        mul_nonneg hfac.le (le_of_not_gt hge)
      linarith
    exact hiff.1 h'
  · intro h
    exact mul_neg_of_pos_of_neg hfac (hiff.2 h)

/-- A negative coefficient has larger `q` than every nonnegative coefficient. -/
lemma le_of_menuCoeff_five_neg_of_nonneg {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (ha_neg : menuCoeff t 5 q a < 0) (hb_nonneg : 0 ≤ menuCoeff t 5 q b) :
    q b ≤ q a := by
  have hZ5pos : 0 < ∑ d ∈ t, q d ^ (-5 : ℝ) :=
    sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  have h1 := (menuCoeff_five_neg_iff ht hq ha).1 ha_neg
  have h2 : ¬ (5 * (∑ d ∈ t, q d ^ (-4 : ℝ)) <
      4 * q b * (∑ d ∈ t, q d ^ (-5 : ℝ))) := by
    intro h
    exact (not_lt_of_ge hb_nonneg) ((menuCoeff_five_neg_iff ht hq hb).2 h)
  have h2' : 4 * q b * (∑ d ∈ t, q d ^ (-5 : ℝ)) ≤
      5 * (∑ d ∈ t, q d ^ (-4 : ℝ)) := le_of_not_gt h2
  have hstrict : 4 * q b * (∑ d ∈ t, q d ^ (-5 : ℝ)) <
      4 * q a * (∑ d ∈ t, q d ^ (-5 : ℝ)) := lt_of_le_of_lt h2' h1
  have hpos : 0 < 4 * ∑ d ∈ t, q d ^ (-5 : ℝ) :=
    mul_pos (by norm_num) hZ5pos
  have hgt : q b < q a := by nlinarith [hstrict, hpos]
  linarith

/-! ## Ordered negative scalar bounds -/

/-! ### One smaller entry: `91 / 1000` -/

set_option maxHeartbeats 1000000 in
lemma negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (91 / 1000 : ℝ) * u ^ 9 - (3727 / 1000) * u ^ 5 +
      (5091 / 1000) * u ^ 4 - (1909 / 500) * u + 3091 / 500 := by
  have hcert :
      (91 / 1000 : ℝ) * u ^ 9 - (3727 / 1000) * u ^ 5 +
        (5091 / 1000) * u ^ 4 - (1909 / 500) * u + 3091 / 500 =
        ((91 / 1000) * u ^ 7 + (78533 / 250000) * u ^ 6 +
          (203321937 / 250000000) * u ^ 5 +
          (58488943877 / 31250000000) * u ^ 4 +
          (3888458565851 / 12500000000000) * u ^ 3 +
          (9204069226988239 / 15625000000000000) * u ^ 2 +
          (17292429983411983933 / 15625000000000000000) * u +
          2017115410392434590597 / 976562500000000000000) *
          (u - 863 / 500) ^ 2 +
        ((59401300382976965166899 / 3906250000000000000000000) * u +
          6992316667436882395662907 / 244140625000000000000000000) := by
    ring
  rw [hcert]
  positivity

lemma negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (91 / 500 : ℝ) * u ^ 5 - (3727 / 1000) * u + 5091 / 1000 := by
  have hcert :
      (91 / 500 : ℝ) * u ^ 5 - (3727 / 1000) * u + 5091 / 1000 =
        ((91 / 500) * u ^ 3 + (129493 / 250000) * u ^ 2 +
          (552805617 / 500000000) * u + 262214130997 / 125000000000) *
          (u - 1423 / 1000) ^ 2 +
        ((430708408731 / 100000000000000) * u +
          105410001934375787 / 125000000000000000) := by
    ring
  rw [hcert]
  positivity

lemma negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (91 / 1000 : ℝ) * u * X ^ 2 +
      (((91 / 1000 : ℝ) - 4) * u + ((91 / 1000 : ℝ) + 5)) * X +
      ((91 / 1000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := negative_boundary_poly_nonneg_k1 hu
  have hD := negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((91 / 500 : ℝ) * u ^ 5 - (3727 / 1000) * u +
      5091 / 1000) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (91 / 1000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (91 / 1000 : ℝ) * u * X ^ 2 +
      (((91 / 1000 : ℝ) - 4) * u + ((91 / 1000 : ℝ) + 5)) * X +
      ((91 / 1000 : ℝ) + 1) =
      ((91 / 1000 : ℝ) * u ^ 9 - (3727 / 1000) * u ^ 5 +
          (5091 / 1000) * u ^ 4 - (1909 / 500) * u + 3091 / 500) +
        ((91 / 500 : ℝ) * u ^ 5 - (3727 / 1000) * u + 5091 / 1000) * v +
        (91 / 1000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ 91 / 1000 := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := negative_cleared_poly_nonneg_k1 hu hX
  have hdiff : (91 / 1000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (91 / 1000 : ℝ) * u * X ^ 2 +
        (((91 / 1000 : ℝ) - 4) * u + ((91 / 1000 : ℝ) + 5)) * X +
        ((91 / 1000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (91 / 1000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

/-! ### Two smaller entries: `421 / 5000` -/

set_option maxHeartbeats 1000000 in
lemma negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (421 / 5000 : ℝ) * u ^ 9 - (3579 / 1000) * u ^ 5 +
      (25421 / 5000) * u ^ 4 - (18737 / 2500) * u + 56263 / 5000 := by
  have hcert :
      (421 / 5000 : ℝ) * u ^ 9 - (3579 / 1000) * u ^ 5 +
        (25421 / 5000) * u ^ 4 - (18737 / 2500) * u + 56263 / 5000 =
        ((421 / 5000) * u ^ 7 + (735487 / 2500000) * u ^ 6 +
          (3854687367 / 5000000000) * u ^ 5 +
          (2244712943383 / 1250000000000) * u ^ 4 +
          (342513512090101 / 1000000000000000) * u ^ 3 +
          (2000587316864219341 / 2500000000000000000) * u ^ 2 +
          (8753332562644179440363 / 5000000000000000000000) * u +
          2296565372645983068902023 / 625000000000000000000000) *
          (u - 1747 / 1000) ^ 2 +
        ((4345535017419292346507629 / 5000000000000000000000000000) * u +
          23736813596105859863405685793 / 625000000000000000000000000000) := by
    ring
  rw [hcert]
  positivity

lemma negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000) * u + 25421 / 5000 := by
  have hcert :
      (421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000) * u + 25421 / 5000 =
        ((421 / 2500) * u ^ 3 + (12209 / 25000) * u ^ 2 +
          (1062183 / 1000000) * u + 10267769 / 5000000) *
          (u - 29 / 20) ^ 2 +
        ((11445301 / 80000000) * u + 1533206271 / 2000000000) := by
    ring
  rw [hcert]
  positivity

lemma negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (421 / 5000 : ℝ) * u * X ^ 2 +
      (((421 / 5000 : ℝ) - 4) * u + ((421 / 5000 : ℝ) + 5)) * X +
      ((421 / 5000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := negative_boundary_poly_nonneg_k2 hu
  have hD := negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000) * u +
      25421 / 5000) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (421 / 5000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (421 / 5000 : ℝ) * u * X ^ 2 +
      (((421 / 5000 : ℝ) - 4) * u + ((421 / 5000 : ℝ) + 5)) * X +
      ((421 / 5000 : ℝ) + 1) =
      ((421 / 5000 : ℝ) * u ^ 9 - (3579 / 1000) * u ^ 5 +
          (25421 / 5000) * u ^ 4 - (18737 / 2500) * u + 56263 / 5000) +
        ((421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000) * u + 25421 / 5000) * v +
        (421 / 5000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ 421 / 5000 := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := negative_cleared_poly_nonneg_k2 hu hX
  have hdiff : (421 / 5000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (421 / 5000 : ℝ) * u * X ^ 2 +
        (((421 / 5000 : ℝ) - 4) * u + ((421 / 5000 : ℝ) + 5)) * X +
        ((421 / 5000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (421 / 5000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

/-! ### Three smaller entries: `79 / 1000` -/

set_option maxHeartbeats 1000000 in
lemma negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (79 / 1000 : ℝ) * u ^ 9 - (3447 / 1000) * u ^ 5 +
      (5079 / 1000) * u ^ 4 - (2763 / 250) * u + 4079 / 250 := by
  have hcert :
      (79 / 1000 : ℝ) * u ^ 9 - (3447 / 1000) * u ^ 5 +
        (5079 / 1000) * u ^ 4 - (2763 / 250) * u + 4079 / 250 =
        ((79 / 1000) * u ^ 7 + (69599 / 250000) * u ^ 6 +
          (183950157 / 250000000) * u ^ 5 +
          (54020029439 / 31250000000) * u ^ 4 +
          (4504145935759 / 12500000000000) * u ^ 3 +
          (15343657708211037 / 15625000000000000) * u ^ 2 +
          (36591337695512488393 / 15625000000000000000) * u +
          5081954949820928896319 / 976562500000000000000) *
          (u - 881 / 500) ^ 2 +
        ((62592715589145218913351 / 3906250000000000000000000) * u +
          38983201692038006904148641 / 244140625000000000000000000) := by
    ring
  rw [hcert]
  positivity

lemma negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (79 / 500 : ℝ) * u ^ 5 - (3447 / 1000) * u + 5079 / 1000 := by
  have hcert :
      (79 / 500 : ℝ) * u ^ 5 - (3447 / 1000) * u + 5079 / 1000 =
        ((79 / 500) * u ^ 3 + (228389 / 500000) * u ^ 2 +
          (1980817797 / 2000000000) * u + 1908848083709 / 1000000000000) *
          (u - 2891 / 2000) ^ 2 +
        ((3279810002719 / 1600000000000000) * u +
          4362074869282139371 / 4000000000000000000) := by
    ring
  rw [hcert]
  positivity

lemma negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (79 / 1000 : ℝ) * u * X ^ 2 +
      (((79 / 1000 : ℝ) - 4) * u + ((79 / 1000 : ℝ) + 5)) * X +
      ((79 / 1000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := negative_boundary_poly_nonneg_k3 hu
  have hD := negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((79 / 500 : ℝ) * u ^ 5 - (3447 / 1000) * u +
      5079 / 1000) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (79 / 1000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (79 / 1000 : ℝ) * u * X ^ 2 +
      (((79 / 1000 : ℝ) - 4) * u + ((79 / 1000 : ℝ) + 5)) * X +
      ((79 / 1000 : ℝ) + 1) =
      ((79 / 1000 : ℝ) * u ^ 9 - (3447 / 1000) * u ^ 5 +
          (5079 / 1000) * u ^ 4 - (2763 / 250) * u + 4079 / 250) +
        ((79 / 500 : ℝ) * u ^ 5 - (3447 / 1000) * u + 5079 / 1000) * v +
        (79 / 1000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ 79 / 1000 := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := negative_cleared_poly_nonneg_k3 hu hX
  have hdiff : (79 / 1000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (79 / 1000 : ℝ) * u * X ^ 2 +
        (((79 / 1000 : ℝ) - 4) * u + ((79 / 1000 : ℝ) + 5)) * X +
        ((79 / 1000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (79 / 1000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

/-! ## Menu-level ordered negative bounds -/

/-- A menu-level negative bound from a finset of `k + 1` smaller entries at
exponent five. -/
lemma neg_menuCoeff_five_le_of_smaller_card {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t)
    {r : Finset A} {k : ℕ} {C : ℝ} (hr : r ⊆ t.erase a)
    (hcard : k + 1 ≤ r.card) (hsmall : ∀ b ∈ r, q b ≤ q a)
    (hscalar : ∀ {u X Y : ℝ}, 0 ≤ u → 0 ≤ Y →
      u ^ 4 + (k : ℝ) ≤ X → Y ≤ u * X →
      4 / (1 + X) - 5 / (1 + Y) ≤ C) :
    -menuCoeff t 5 q a ≤ C := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  let s : Finset A := t.erase a
  let f : A → ℝ := fun b => q a / q b
  have hr_s : r ⊆ s := by simpa [s] using hr
  have hf : ∀ b ∈ s, 0 ≤ f b := by
    intro b hb
    exact (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  have hf1 : ∀ b ∈ r, 1 ≤ f b := by
    intro b hb
    have hb' : b ∈ t.erase a := hr hb
    have hb_t : b ∈ t := (Finset.mem_erase.1 hb').2
    dsimp [f]
    rw [le_div_iff₀ (hq b hb_t)]
    simpa using hsmall b hb
  have hr_nonempty : r.Nonempty := Finset.card_pos.1 (by omega)
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := hr_nonempty
    exact ⟨b, hr_s hb⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
  let u : ℝ := f m
  let X : ℝ := ∑ b ∈ s, f b ^ 4
  let Y : ℝ := ∑ b ∈ s, f b ^ 5
  have hu : 0 ≤ u := hf m hm
  have hY0 : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b hb => pow_nonneg (hf b hb) 5
  have hY : Y ≤ u * X := by
    calc
      Y = ∑ b ∈ s, f b * f b ^ 4 := by
        dsimp [Y]
        apply sum_congr rfl
        intro b _
        ring
      _ ≤ ∑ b ∈ s, u * f b ^ 4 := by
        apply sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_right (hmax b hb) (pow_nonneg (hf b hb) 4)
      _ = u * X := by dsimp [X]; rw [Finset.mul_sum]
  have hremcard : k ≤ (r.erase m).card := by
    by_cases hm_r : m ∈ r
    · rw [Finset.card_erase_of_mem hm_r]
      omega
    · rw [Finset.erase_eq_of_notMem hm_r]
      omega
  have hR : (k : ℝ) ≤ ∑ b ∈ s.erase m, f b ^ 4 := by
    calc
      (k : ℝ) ≤ ((r.erase m).card : ℝ) := by exact_mod_cast hremcard
      _ = ∑ _b ∈ r.erase m, (1 : ℝ) := by simp
      _ ≤ ∑ b ∈ r.erase m, f b ^ 4 := by
        apply sum_le_sum
        intro b hb
        have hbr : b ∈ r := (Finset.mem_erase.1 hb).2
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (hf1 b hbr) 4
        norm_num at hpow
        exact hpow
      _ ≤ ∑ b ∈ s.erase m, f b ^ 4 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase m hr_s)
        intro b hb _
        exact pow_nonneg (hf b (Finset.mem_erase.1 hb).2) 4
  have hX : u ^ 4 + (k : ℝ) ≤ X := by
    have hsum : X = u ^ 4 + ∑ b ∈ s.erase m, f b ^ 4 := by
      dsimp [X, u]
      exact (Finset.add_sum_erase s (fun b => f b ^ 4) hm).symm
    rw [hsum]
    linarith
  have h : 4 / (1 + X) - 5 / (1 + Y) ≤ C := hscalar hu hY0 hX hY
  dsimp [X, Y, s, f] at h
  linarith

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries: `91/1000 + 421/5000 + 79/1000 = 1271/5000`. -/
lemma sum_neg_menuCoeff_five_le_1271_5000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 1271 / 5000 := by
  classical
  have hx' := hn_mem x hx
  have hy' := hn_mem y hy
  have hz' := hn_mem z hz
  have hb' := hp_mem b hb
  have hc' := hp_mem c hc
  have hx_t : x ∈ t := hx'.1
  have hy_t : y ∈ t := hy'.1
  have hz_t : z ∈ t := hz'.1
  have hb_t : b ∈ t := hb'.1
  have hc_t : c ∈ t := hc'.1
  have hx_neg : f x < 0 := hx'.2
  have hy_neg : f y < 0 := hy'.2
  have hz_neg : f z < 0 := hz'.2
  have hb0 : 0 ≤ f b := hb'.2
  have hc0 : 0 ≤ f c := hc'.2
  have hne_of_neg_nonneg {u v : A} (hu : f u < 0) (hv : 0 ≤ f v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hbx : b ≠ x := hne_of_neg_nonneg hx_neg hb0
  have hcx : c ≠ x := hne_of_neg_nonneg hx_neg hc0
  have hby : b ≠ y := hne_of_neg_nonneg hy_neg hb0
  have hcy : c ≠ y := hne_of_neg_nonneg hy_neg hc0
  have hbz : b ≠ z := hne_of_neg_nonneg hz_neg hb0
  have hcz : c ≠ z := hne_of_neg_nonneg hz_neg hc0
  have hbq : ∀ u ∈ n, q b ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    exact le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hb_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf b hb_t]; exact hb0)
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    exact le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hc_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf c hc_t]; exact hc0)
  have hx_bound_menu : -menuCoeff t 5 q x ≤ 91 / 1000 := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 91 / 1000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbx, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcx, hc_t⟩
    · rw [Finset.card_pair hbc]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hbq x hx
      · exact hcq x hx
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_five_k1_le hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ 421 / 5000 := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 421 / 5000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hby, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcy, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxy, hx_t⟩
    · rw [hcard_bcx]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hbq y hy
      · exact hcq y hy
      · exact hxyq
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_five_k2_le hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ 79 / 1000 := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 79 / 1000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbz, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcz, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxz, hx_t⟩
      · exact Finset.mem_erase.2 ⟨hyz, hy_t⟩
    · rw [hcard_bcxy]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hbq z hz
      · exact hcq z hz
      · exact hxzq
      · exact hyzq
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_five_k3_le hu hY0 hX hY
  have hx_bound : -f x ≤ 91 / 1000 := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ 421 / 5000 := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ 79 / 1000 := by rw [hf z hz_t]; exact hz_bound_menu
  have hsub : ({x, y, z} : Finset A) ⊆ n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  have hcard_xyz : ({x, y, z} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hxy, hxz, hyz⟩
  have hn_eq : n = {x, y, z} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum : (∑ a ∈ ({x, y, z} : Finset A), -f a) = -f x + -f y + -f z := by
    rw [Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ring
  rw [hn_eq, hsum]
  have hconst : (91 / 1000 : ℝ) + 421 / 5000 + 79 / 1000 = 1271 / 5000 := by norm_num
  linarith

/-! ## The improved absolute-coefficient cap `3771 / 2500` -/

/-- The five-action exponent-five absolute-coefficient cap `3771 / 2500`. -/
lemma sum_abs_menuCoeff_five_le_3771_2500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (3771 / 2500 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (3771 / 2500 : ℝ)
  have hf : ∀ a ∈ t, f a = menuCoeff t 5 q a := by
    intro a _
    rfl
  have hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0 := by
    intro a ha
    exact Finset.mem_filter.1 ha
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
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
    have hfa : f a ≤ 5 / 4 := by
      dsimp [f]
      exact menuCoeff_five_le_five_quarters ht hcard hq hat
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ 3771 / 2500 := by norm_num
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    by_cases hn2 : n.card ≤ 2
    · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.neg_menuCoeff_five_le_one_tenth_any
              ht hq hb'.1
          _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
      have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 2 * (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hncardR (by norm_num)
      rw [habs]
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ 3771 / 2500 := by norm_num
      linarith
    · have hn3 : 3 ≤ n.card := by omega
      have hn3card : n.card = 3 := by
        have hle : n.card + p.card ≤ 5 := by omega
        omega
      have hp2card : p.card = 2 := by
        have hle : n.card + p.card ≤ 5 := by omega
        omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hnxyz⟩ := Finset.card_eq_three.1 hn3card
      obtain ⟨b, c, hbc, hpbc⟩ := Finset.card_eq_two.1 hp2card
      have hx : x ∈ n := by rw [hnxyz]; simp
      have hy : y ∈ n := by rw [hnxyz]; simp
      have hz : z ∈ n := by rw [hnxyz]; simp
      have hb : b ∈ p := by rw [hpbc]; simp
      have hc : c ∈ p := by rw [hpbc]; simp
      have hordered (u v w : A) (hu : u ∈ n) (hv : v ∈ n) (hw : w ∈ n)
          (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
          (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
          (∑ a ∈ n, -f a) ≤ 1271 / 5000 := by
        exact sum_neg_menuCoeff_five_le_1271_5000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 1271 / 5000 := by
        rcases le_total (q x) (q y) with hxyq | hyxq
        · rcases le_total (q y) (q z) with hyzq | hzyq
          · exact hordered x y z hx hy hz hxy hxz hyz hxyq hyzq
          · rcases le_total (q x) (q z) with hxzq | hzxq
            · exact hordered x z y hx hz hy hxz hxy (Ne.symm hyz) hxzq hzyq
            · exact hordered z x y hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy hzxq hxyq
        · rcases le_total (q x) (q z) with hxzq | hzxq
          · exact hordered y x z hy hx hz (Ne.symm hxy) hyz hxz hyxq hxzq
          · rcases le_total (q y) (q z) with hyzq | hzyq
            · exact hordered y z x hy hz hx hyz (Ne.symm hxy) (Ne.symm hxz) hyzq hzxq
            · exact hordered z y x hz hy hx (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hzyq hyxq
      rw [habs]
      have hcap : 1 + 2 * (1271 / 5000 : ℝ) = 3771 / 2500 := by norm_num
      linarith

/-- The canonical finite five-action menu bound with the sharpened cap
`3771 / 2500`. -/
lemma menuMeanBound_fin_five_five_3771_2500 :
    MenuMeanBound (Fin 5) 5 5 (3771 / 2500 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_3771_2500 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_five_five_3771_2500 :
    UniversalMenuBound 5 5 (3771 / 2500 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_3771_2500 ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_3771_2500 :
    sharpMenuConstant 5 5 ≤ (3771 / 2500 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_3771_2500

/-- The tightened cap strictly improves the audited `151 / 100` cap. -/
lemma sharpMenuConstant_five_five_lt_151_100 :
    sharpMenuConstant 5 5 < (151 / 100 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_3771_2500
  norm_num

/-- The new cap strictly improves the previous `8 / 5` cap. -/
lemma sharpMenuConstant_five_five_lt_eight_fifths :
    sharpMenuConstant 5 5 < 8 / 5 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_3771_2500
  norm_num

/-- Exact rational bracket using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_3771_2500 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (3771 / 2500 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_3771_2500⟩

/-- The exact bracket has width below `1 / 5`. -/
lemma sharpMenuConstant_five_five_bracket_3771_2500_width :
    0 < (3771 / 2500 : ℝ) - 646771187982277 / 488804488366149 ∧
      (3771 / 2500 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.FiveFiveTightened.M9
