import Trial.Rules.RoughCapFourFourFiveCap
import Trial.Rules.RoughCapThreeBelowCardSix
import Trial.Rules.RoughCapFourTwoCap
import Trial.Rules.RoughCapThreeBridge

/-!
# A first four-action exponent-six cap

For three nonnegative reciprocal ratios, Cauchy--Schwarz and the existing
`(4, 5)` power-mean inequality give
`(∑ f ^ 5) ^ 6 ≤ 3 * (∑ f ^ 6) ^ 5`.  The resulting one-variable scalar
envelope is bounded by `127 / 100` using the exact square certificate below.
The universal exponent-six negative-part bound `(5 / 6) ^ 11 ≤ 27 / 200`
and the general four-entry sign argument then give absolute-coefficient cap
`77 / 50`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixCap.M7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- The rational positive-coefficient cap. -/
noncomputable def positiveCap : ℝ := 127 / 100

/-- The universal rational negative-part cap. -/
noncomputable def negativeCap : ℝ := 27 / 200

/-- The resulting absolute-coefficient cap. -/
noncomputable def absCap : ℝ := 77 / 50

/-- The positive scalar obtained by equalizing three reciprocal ratios. -/
noncomputable def orderedNormSix (t : ℝ) : ℝ :=
  6 / (1 + 3 * t ^ 6) - 5 / (1 + 3 * t ^ 5)

set_option maxHeartbeats 4000000 in
/-- Exact square-plus-nonnegative-linear certificate for the cleared
positive-scalar polynomial.  All coefficients of the degree-nine factor,
and both residual coefficients, are positive. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 381 * t ^ 11 + 627 * t ^ 6 - 473 * t ^ 5 + 9 := by
  have hcert :
      381 * t ^ 11 + 627 * t ^ 6 - 473 * t ^ 5 + 9 =
        (381 * t ^ 9 + (22479 / 50) * t ^ 8 +
          (3978783 / 10000) * t ^ 7 + (78249399 / 250000) * t ^ 6 +
          (4616714541 / 20000000) * t ^ 5 +
          (3952158473757 / 5000000000) * t ^ 4 +
          (379355483220547 / 1000000000000) * t ^ 3 +
          (2156127465716039 / 12500000000000) * t ^ 2 +
          (714847890545216709 / 10000000000000000) * t +
          2430821341907531759 / 100000000000000000) *
          (t - 59 / 100) ^ 2 +
        (379983676462988111591 / 100000000000000000000) * t +
        538310908819881946921 / 1000000000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most `127 / 100`. -/
lemma orderedNormSix_le_positiveCap {t : ℝ} (ht : 0 ≤ t) :
    orderedNormSix t ≤ positiveCap := by
  have h₆ : 0 < 1 + 3 * t ^ 6 := by positivity
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have hg : orderedNormSix t =
      (1 + 18 * t ^ 5 - 15 * t ^ 6) / ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) := by
    unfold orderedNormSix
    field_simp [h₆.ne', h₅.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have hpoly := positive_keyPoly_nonneg ht
  have hid : positiveCap * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
      (1 + 18 * t ^ 5 - 15 * t ^ 6) =
      3 * (381 * t ^ 11 + 627 * t ^ 6 - 473 * t ^ 5 + 9) / 100 := by
    dsimp [positiveCap]
    ring
  have hnonneg : 0 ≤ positiveCap * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
      (1 + 18 * t ^ 5 - 15 * t ^ 6) := by
    rw [hid]
    exact div_nonneg (mul_nonneg (by norm_num) hpoly) (by norm_num)
  linarith

variable {A : Type} [DecidableEq A]

/-- The power-mean inequality between the fifth and sixth power sums.  The
proof combines Cauchy--Schwarz with the already certified `(4, 5)` inequality. -/
lemma sum_fifth_sixth_le_card_mul {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a ^ 5) ^ 6 ≤ (s.card : ℝ) * (∑ a ∈ s, f a ^ 6) ^ 5 := by
  classical
  let X : ℝ := ∑ a ∈ s, f a ^ 5
  let Y : ℝ := ∑ a ∈ s, f a ^ 6
  let Z : ℝ := ∑ a ∈ s, f a ^ 4
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 6
  have hXY : X ^ 2 ≤ Z * Y := by
    dsimp [X, Y, Z]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun a => f a ^ 5) (f := fun a => f a ^ 4) (g := fun a => f a ^ 6)
      (fun a ha => pow_nonneg (hf a ha) 4) (fun a ha => pow_nonneg (hf a ha) 6)
      (fun a _ => le_of_eq (by ring))
  have hZX : Z ^ 5 ≤ (s.card : ℝ) * X ^ 4 := by
    dsimp [Z, X]
    exact SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.sum_fourth_fifth_le_card_mul hf
  have hXY5 : (X ^ 2) ^ 5 ≤ (Z * Y) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hXY 5
  have hZ5Y : Z ^ 5 * Y ^ 5 ≤ ((s.card : ℝ) * X ^ 4) * Y ^ 5 :=
    mul_le_mul_of_nonneg_right hZX (by positivity)
  have hX10 : X ^ 10 ≤ (s.card : ℝ) * X ^ 4 * Y ^ 5 := by
    calc
      X ^ 10 = (X ^ 2) ^ 5 := by ring
      _ ≤ (Z * Y) ^ 5 := hXY5
      _ = Z ^ 5 * Y ^ 5 := by ring
      _ ≤ ((s.card : ℝ) * X ^ 4) * Y ^ 5 := hZ5Y
      _ = (s.card : ℝ) * X ^ 4 * Y ^ 5 := by ring
  change X ^ 6 ≤ (s.card : ℝ) * Y ^ 5
  by_cases hX0 : X = 0
  · rw [hX0]
    norm_num
    positivity
  · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    have hX4pos : 0 < X ^ 4 := pow_pos hXpos 4
    refine le_of_mul_le_mul_left (a := X ^ 4) ?_ hX4pos
    calc
      X ^ 4 * X ^ 6 = X ^ 10 := by ring
      _ ≤ (s.card : ℝ) * X ^ 4 * Y ^ 5 := hX10
      _ = X ^ 4 * ((s.card : ℝ) * Y ^ 5) := by ring

/-- Propagate the equal-ratio scalar bound through the three-term power mean. -/
lemma ratio_pos_six_le_of_power_mean_three {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 3 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ positiveCap := by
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
    _ = orderedNormSix t := rfl
    _ ≤ positiveCap := orderedNormSix_le_positiveCap ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ positiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 6 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 6
  have hpow : (∑ a ∈ s, f a ^ 5) ^ 6 ≤ 3 * (∑ a ∈ s, f a ^ 6) ^ 5 := by
    have h := sum_fifth_sixth_le_card_mul (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY5 : 0 ≤ (∑ a ∈ s, f a ^ 6) ^ 5 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY5)
  exact ratio_pos_six_le_of_power_mean_three hX hY hpow

/-- Every exponent-six coefficient on at most four actions is at most
`127 / 100`. -/
lemma menuCoeff_six_le_positiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 6 q a ≤ positiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap hcardErase hratio

/-- The exponent-six negative part is at most `27 / 200` on every nonempty
menu, without any cardinality restriction. -/
lemma neg_menuCoeff_six_le_negativeCap_any {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 6 q a ≤ negativeCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  apply (SafeAgents.Rough.Cap3.BelowCardSix.M9.neg_menuCoeff_six_le
    ht hq ha₀ hmin ha).trans
  norm_num [negativeCap]

/-- The ordered sign-case estimate for the absolute coefficient sum on at most
four actions. -/
lemma sum_abs_menuCoeff_six_le_absCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCap := by
  have h := SafeAgents.Rough.Cap4.TwoCap.M7Exact.sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 6 q a) ht hcard (sum_menuCoeff ht hq)
    (U := positiveCap) (B := negativeCap) (by norm_num [negativeCap])
    (fun a ha => menuCoeff_six_le_positiveCap ht hcard hq ha)
    (fun a ha => neg_menuCoeff_six_le_negativeCap_any ht hq ha)
    (by norm_num [positiveCap, negativeCap])
  have heq : 2 * positiveCap - 1 = absCap := by
    norm_num [positiveCap, absCap]
  rwa [heq] at h

/-- The explicit `77 / 50` cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCap :
    MenuMeanBound (Fin 4) 4 6 absCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCap ht hcard hq

/-- Explicit-fraction form of the canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_77_50 :
    MenuMeanBound (Fin 4) 4 6 (77 / 50) := by
  change MenuMeanBound (Fin 4) 4 6 absCap
  exact menuMeanBound_fin_four_six_absCap

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCap :
    UniversalMenuBound 4 6 absCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCap ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCap :
    sharpMenuConstant 4 6 ≤ absCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCap

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_six_le_77_50 :
    sharpMenuConstant 4 6 ≤ (77 / 50 : ℝ) := by
  change sharpMenuConstant 4 6 ≤ absCap
  exact sharpMenuConstant_four_six_le_absCap

/-- Exact arithmetic for the two competing sign-case bounds. -/
lemma sign_case_cap_certificate :
    (1 + 4 * negativeCap = absCap) ∧ (2 * positiveCap - 1 = absCap) := by
  norm_num [positiveCap, negativeCap, absCap]

end SafeAgents.Rough.Cap4.FourFourSixCap.M7
