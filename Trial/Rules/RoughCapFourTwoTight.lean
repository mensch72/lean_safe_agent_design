import Trial.Rules.RoughCapFourTwoCap
import Trial.Rules.RoughCapFourSymmetric

/-!
# A tighter four-entry exponent-two cap

The previous cap used the positive-coefficient bound `237 / 200`.  The
one-variable function behind that bound has maximum approximately
`1.1847094873`, so there is room to lower it.  The exact certificate below
proves the bound `118471 / 100000 = 1.18471`.  The same sign-case argument then
gives the absolute-coefficient cap `68471 / 50000 = 1.36942`, exactly
`29 / 50000` below `137 / 100`.
-/

namespace SafeAgents.Rough.Cap4.TwoTightCloser.M8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.TwoCap.M7Exact

/-- An exact square-plus-nonnegative-linear certificate for the sharpened
one-variable positive-coefficient bound. -/
lemma normalized_le_118471_100000 {X : ℝ} (hX : 0 ≤ X) :
    6 / (3 + X ^ 2) - 1 / (1 + X) ≤ 118471 / 100000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hden : 0 < (1 + X) * (3 + X ^ 2) := mul_pos hXden hXsqden
  have hg : 6 / (3 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 6 * X + 3) / ((1 + X) * (3 + X ^ 2)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ 118471 / 100000 * X + 317463116651 / 100000000000 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 118471 / 100000) hX
    linarith
  have hprod : 0 ≤ (118471 / 100000 * X + 317463116651 / 100000000000) *
      (X - 835581 / 2000000) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (662074077693 / 400000000000000000 : ℝ) * X +
      646391646439401789 / 400000000000000000000000 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 662074077693 / 400000000000000000) hX
    linarith
  have hid : 118471 / 100000 * ((1 + X) * (3 + X ^ 2)) - (-X ^ 2 + 6 * X + 3) =
      (118471 / 100000 * X + 317463116651 / 100000000000) * (X - 835581 / 2000000) ^ 2 +
        (662074077693 / 400000000000000000 : ℝ) * X +
          646391646439401789 / 400000000000000000000000 := by
    ring
  nlinarith

/-- Cauchy's inequality in the form needed for the normalized coefficient. -/
lemma normalized_le_118471_100000_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 3 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 118471 / 100000 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 6 / (3 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_118471_100000 hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most `118471 / 100000`. -/
lemma menuCoeff_two_le_118471_100000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 118471 / 100000 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 3 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 3 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_le_118471_100000_of_sq_sum_le hX hXY

/-- The sharpened exact four-entry exponent-two coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_68471_50000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 68471 / 50000 := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_118471_100000 ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by norm_num : 1 + 4 * (4499 / 50000 : ℝ) ≤ 2 * (118471 / 100000) - 1)
  norm_num at h ⊢
  exact h

/-- The sharpened cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_68471_50000 :
    MenuMeanBound (Fin 4) 4 2 (68471 / 50000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_68471_50000 ht hcard hq

/-- The sharpened coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_two_68471_50000 :
    UniversalMenuBound 4 2 (68471 / 50000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_68471_50000 ht hcard hq

/-- The sharp budget-four exponent-two constant is at most `68471 / 50000`. -/
lemma sharpMenuConstant_four_two_le_68471_50000 :
    sharpMenuConstant 4 2 ≤ 68471 / 50000 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_68471_50000

/-- Exact arithmetic certificates for the improvement and the remaining gap
above the symmetric lower witness. -/
lemma cap_68471_50000_certificates :
    (68471 / 50000 : ℝ) = 137 / 100 - 29 / 50000 ∧
      (10639 / 7769 : ℝ) < 68471 / 50000 ∧
      (1 + 4 * (4499 / 50000 : ℝ)) < 68471 / 50000 := by
  norm_num

/-- The exact remaining gap above the symmetric lower witness. -/
lemma cap_68471_50000_gap_above_symmetric :
    (68471 / 50000 : ℝ) - 10639 / 7769 = 1199 / 388450000 := by
  norm_num

/-- A tight exact rational bracket against the symmetric four-entry witness. -/
lemma sharpMenuConstant_four_two_bracket_68471_50000 :
    (10639 / 7769 : ℝ) ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ 68471 / 50000 :=
  ⟨SafeAgents.Rough.Cap4.Symmetric.symmetric_36_5_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_four_two_le_68471_50000⟩

end SafeAgents.Rough.Cap4.TwoTightCloser.M8
