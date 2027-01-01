import Trial.Rules.RoughCapThreeUpper
import Trial.Rules.RoughCapThreeBridge

/-!
# A sharper negative-coefficient bound at exponent two
-/

namespace SafeAgents.Rough.Cap3.NegativeBoundM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough

/-- The one-variable rational estimate behind the exponent-two negative-part bound. -/
lemma sub_le_one_tenth_of_sum_sq_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X ^ 2) :
    1 / (1 + X) - 2 / (1 + Y) ≤ 1 / 10 := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hXXden : 0 < 1 + X ^ 2 := by positivity
  have hfrac : 2 / (1 + X ^ 2) ≤ 2 / (1 + Y) := by
    apply (div_le_div_iff₀ hXXden hYden).2
    nlinarith
  have hcompare : 1 / (1 + X) - 2 / (1 + Y) ≤
      1 / (1 + X) - 2 / (1 + X ^ 2) := by linarith
  refine hcompare.trans ?_
  have hsquare : X * (9 - X) ≤ 81 / 4 := by
    nlinarith [sq_nonneg (X - 9 / 2)]
  have hmul := mul_le_mul_of_nonneg_left hsquare hX
  have hP : 0 < X ^ 3 - 9 * X ^ 2 + 21 * X + 11 := by
    nlinarith
  have hden : 0 < (1 + X) * (1 + X ^ 2) := mul_pos hXden hXXden
  have hg : 1 / (1 + X) - 2 / (1 + X ^ 2) =
      (X ^ 2 - 2 * X - 1) / ((1 + X) * (1 + X ^ 2)) := by
    field_simp [hXden.ne', hXXden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  nlinarith

/-- A sharper rational estimate, with a positive square-factor certificate. -/
lemma sub_le_one_eleventh_of_sum_sq_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X ^ 2) :
    1 / (1 + X) - 2 / (1 + Y) ≤ 1 / 11 := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hXXden : 0 < 1 + X ^ 2 := by positivity
  have hfrac : 2 / (1 + X ^ 2) ≤ 2 / (1 + Y) := by
    apply (div_le_div_iff₀ hXXden hYden).2
    nlinarith
  have hcompare : 1 / (1 + X) - 2 / (1 + Y) ≤
      1 / (1 + X) - 2 / (1 + X ^ 2) := by linarith
  refine hcompare.trans ?_
  have hP : 0 < X ^ 3 - 10 * X ^ 2 + 23 * X + 12 := by
    rw [show X ^ 3 - 10 * X ^ 2 + 23 * X + 12 =
      (X + 2 / 5) * (X - 26 / 5) ^ 2 + (3 / 25) * X + 148 / 125 by ring]
    have hfac : 0 ≤ (X + 2 / 5) * (X - 26 / 5) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hlin : 0 ≤ (3 / 25 : ℝ) * X := mul_nonneg (by norm_num) hX
    linarith
  have hden : 0 < (1 + X) * (1 + X ^ 2) := mul_pos hXden hXXden
  have hg : 1 / (1 + X) - 2 / (1 + X ^ 2) =
      (X ^ 2 - 2 * X - 1) / ((1 + X) * (1 + X ^ 2)) := by
    field_simp [hXden.ne', hXXden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  nlinarith

/-- The near-optimal rational estimate `9/100`, certified by two squares. -/
lemma sub_le_nine_hundredths_of_sum_sq_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X ^ 2) :
    1 / (1 + X) - 2 / (1 + Y) ≤ 9 / 100 := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hXXden : 0 < 1 + X ^ 2 := by positivity
  have hfrac : 2 / (1 + X ^ 2) ≤ 2 / (1 + Y) := by
    apply (div_le_div_iff₀ hXXden hYden).2
    nlinarith
  have hcompare : 1 / (1 + X) - 2 / (1 + Y) ≤
      1 / (1 + X) - 2 / (1 + X ^ 2) := by linarith
  refine hcompare.trans ?_
  have hP : 0 < 9 * X ^ 3 - 91 * X ^ 2 + 209 * X + 109 := by
    rw [show 9 * X ^ 3 - 91 * X ^ 2 + 209 * X + 109 =
      X * (3 * X - 95 / 6) ^ 2 + (2 * X - 1501 / 144) ^ 2 + 7223 / 20736 by ring]
    have hfirst : 0 ≤ X * (3 * X - 95 / 6) ^ 2 :=
      mul_nonneg hX (sq_nonneg _)
    have hsecond : 0 ≤ (2 * X - 1501 / 144) ^ 2 := sq_nonneg _
    linarith
  have hden : 0 < (1 + X) * (1 + X ^ 2) := mul_pos hXden hXXden
  have hg : 1 / (1 + X) - 2 / (1 + X ^ 2) =
      (X ^ 2 - 2 * X - 1) / ((1 + X) * (1 + X ^ 2)) := by
    field_simp [hXden.ne', hXXden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  nlinarith

variable {A : Type} [DecidableEq A]

/-- Scale the selected entry to one in the exponent-two coefficient formula. -/
lemma menuCoeff_two_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 2 q a =
      2 / (∑ b ∈ t, (q a / q b) ^ 2) - 1 / (∑ b ∈ t, q a / q b) := by
  have hZ1pos : 0 < ∑ b ∈ t, q b ^ (-1 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ2pos : 0 < ∑ b ∈ t, q b ^ (-2 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN1pos : 0 < ∑ b ∈ t, q a / q b :=
    sum_pos (fun b hb => div_pos (hq a ha) (hq b hb)) ht
  have hN2pos : 0 < ∑ b ∈ t, (q a / q b) ^ 2 :=
    sum_pos (fun b hb => sq_pos_of_pos (div_pos (hq a ha) (hq b hb))) ht
  have hpow (b : A) (hb : b ∈ t) : q b ^ (-2 : ℝ) = ((q b) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hZ1 : (∑ b ∈ t, q a / q b) = q a * ∑ b ∈ t, q b ^ (-1 : ℝ) := by
    calc
      (∑ b ∈ t, q a / q b) = ∑ b ∈ t, q a * (q b)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_eq_mul_inv]
      _ = q a * ∑ b ∈ t, (q b)⁻¹ := by rw [Finset.mul_sum]
      _ = q a * ∑ b ∈ t, q b ^ (-1 : ℝ) := by simp only [Real.rpow_neg_one]
  have hZ2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      q a ^ 2 * ∑ b ∈ t, q b ^ (-2 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) = ∑ b ∈ t, q a ^ 2 * ((q b) ^ 2)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 2 * ∑ b ∈ t, ((q b) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 2 * ∑ b ∈ t, q b ^ (-2 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hZ1, hZ2]
  field_simp [hZ1pos.ne', hZ2pos.ne', hN1pos.ne', hN2pos.ne']
  rw [hpow a ha, Real.rpow_neg_one]
  field_simp [(hq a ha).ne']

/-- The negative coefficient as a rational function of the other entries' 
reciprocal ratios. -/
lemma neg_menuCoeff_two_eq_sub {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 2 q a =
      1 / (1 + ∑ b ∈ t.erase a, q a / q b) -
        2 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2) := by
  classical
  have hsum1 : (∑ b ∈ t, q a / q b) = 1 + ∑ b ∈ t.erase a, q a / q b := by
    calc
      (∑ b ∈ t, q a / q b) = q a / q a + ∑ b ∈ t.erase a, q a / q b :=
        (add_sum_erase t (fun b => q a / q b) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, q a / q b := by rw [div_self (hq a ha).ne']
  have hsum2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) =
          (q a / q a) ^ 2 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 2) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_two_eq_normalized ht hq ha
  rw [hsum1, hsum2] at hcoeff
  rw [hcoeff]
  ring

/-- Every exponent-two coefficient has negative part at most `1/10`, on any
nonempty finite menu. -/
lemma neg_menuCoeff_two_le_one_tenth {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 2 q a ≤ 1 / 10 := by
  classical
  rw [neg_menuCoeff_two_eq_sub ht hq ha]
  apply sub_le_one_tenth_of_sum_sq_le
  · exact sum_nonneg (fun b hb => (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  · exact sum_nonneg (fun b hb => sq_nonneg _)
  · exact sum_sq_le_sq_sum_of_nonneg
      (fun b hb => (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)

/-- The sharper `1/11` negative-part bound, again on any nonempty finite menu. -/
lemma neg_menuCoeff_two_le_one_eleventh {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 2 q a ≤ 1 / 11 := by
  classical
  rw [neg_menuCoeff_two_eq_sub ht hq ha]
  apply sub_le_one_eleventh_of_sum_sq_le
  · exact sum_nonneg (fun b hb => (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  · exact sum_nonneg (fun b hb => sq_nonneg _)
  · exact sum_sq_le_sq_sum_of_nonneg
      (fun b hb => (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)

/-- The sharper scalar bound gives coefficient sum at most `7/5` on menus of
cardinality at most three. -/
lemma sum_abs_menuCoeff_two_le_seven_fifths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 7 / 5 := by
  have h := SafeAgents.Rough.Cap3.UpperM7.sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (fun a ha => neg_menuCoeff_two_le_one_tenth ht hq ha)
  norm_num at h ⊢
  exact h

/-- The new coefficient cap is strictly below the previous `3/2` cap. -/
lemma seven_fifths_lt_three_halves : (7 / 5 : ℝ) < 3 / 2 := by norm_num

/-- The coefficient-sum bound packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_seven_fifths :
    MenuMeanBound (Fin 3) 3 2 (7 / 5) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seven_fifths ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_two_seven_fifths :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (7 / 5) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seven_fifths ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most `7/5`. -/
lemma sharpMenuConstant_three_two_le_seven_fifths :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 7 / 5 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_seven_fifths

/-- The `1/11` scalar bound gives coefficient sum at most `15/11`. -/
lemma sum_abs_menuCoeff_two_le_fifteen_elevenths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 15 / 11 := by
  have h := SafeAgents.Rough.Cap3.UpperM7.sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 11)
    (fun a ha => neg_menuCoeff_two_le_one_eleventh ht hq ha)
  norm_num at h ⊢
  exact h

/-- The strongest cap here strictly improves both earlier caps. -/
lemma fifteen_elevenths_lt_seven_fifths : (15 / 11 : ℝ) < 7 / 5 := by norm_num

lemma fifteen_elevenths_lt_three_halves : (15 / 11 : ℝ) < 3 / 2 := by norm_num

/-- The `15/11` coefficient cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_fifteen_elevenths :
    MenuMeanBound (Fin 3) 3 2 (15 / 11) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fifteen_elevenths ht hcard hq

/-- The `15/11` bound is universal over action types. -/
lemma universalMenuBound_three_two_fifteen_elevenths :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (15 / 11) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fifteen_elevenths ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most `15/11`. -/
lemma sharpMenuConstant_three_two_le_fifteen_elevenths :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 15 / 11 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_fifteen_elevenths

/-- An exact rational negative-coefficient witness, with value `7/78 ≈ 0.08974`. -/
lemma witness_neg_menuCoeff_two :
    -menuCoeff (Finset.univ : Finset (Fin 2)) 2
      (fun i => if i = 0 then 1 else 1 / 5) 0 = 7 / 78 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_two,
    Real.rpow_neg, Real.rpow_natCast]

/-- The exact witness is just below the `1/11` scalar cap. -/
lemma witness_neg_menuCoeff_two_le_one_eleventh :
    -menuCoeff (Finset.univ : Finset (Fin 2)) 2
      (fun i => if i = 0 then 1 else 1 / 5) 0 ≤ 1 / 11 := by
  rw [witness_neg_menuCoeff_two]
  norm_num

/-- The exact coefficient sum at the same rational witness. -/
lemma witness_coeffSum_two :
    (∑ a : Fin 2, |menuCoeff (Finset.univ : Finset (Fin 2)) 2
      (fun i => if i = 0 then 1 else 1 / 5) a|) = 46 / 39 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_two,
    Real.rpow_neg, Real.rpow_natCast]

end SafeAgents.Rough.Cap3.NegativeBoundM9
