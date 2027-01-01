import Trial.Rules.RoughCapThreeNegativeBound
import Mathlib.Algebra.Order.Chebyshev

/-!
# A sign-region improvement of the exponent-two three-action coefficient cap

On a menu with at most three entries, every exponent-two coefficient is at
most `7 / 6`.  If two coefficients are negative, the absolute-coefficient sum
is twice the remaining coefficient minus one; otherwise the existing `1 / 11`
negative-part bound suffices.  This gives the uniform cap `4 / 3`.
-/

namespace SafeAgents.Rough.Cap3.SignUpperM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.NegativeBoundM9

/-- The one-variable rational certificate behind the coefficient upper bound. -/
lemma normalized_le_seven_sixths {X : ℝ} (hX : 0 ≤ X) :
    2 / (1 + X ^ 2 / 2) - 1 / (1 + X) ≤ 7 / 6 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hden : 0 < (2 + X ^ 2) * (1 + X) :=
    mul_pos (by positivity) hXden
  have hP : 0 ≤ 7 * X ^ 3 + 13 * X ^ 2 - 10 * X + 2 := by
    have hsquare := sq_nonneg (X - 5 / 13)
    have hcubic := pow_nonneg hX 3
    nlinarith
  have hg : 2 / (1 + X ^ 2 / 2) - 1 / (1 + X) =
      (2 + 4 * X - X ^ 2) / ((2 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  nlinarith

/-- Cauchy's inequality for the at most two ratios other than the selected
entry reduces the normalized coefficient formula to the scalar certificate. -/
lemma normalized_le_seven_sixths_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 2 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 7 / 6 := by
  have hYlower : 1 + X ^ 2 / 2 ≤ 1 + Y := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 2 / (1 + X ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hXsqden hYlower
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_seven_sixths hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most three is
at most `7 / 6`. -/
lemma menuCoeff_two_le_seven_sixths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 7 / 6 := by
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
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 2 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 2 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_le_seven_sixths_of_sq_sum_le hX hXY

/-- The eight sign cases for three numbers summing to one.  With at most one
negative number the `1 / 11` bound applies; with two negative numbers the
remaining number is bounded above by `7 / 6`. -/
lemma abs_sum_three_le_four_thirds {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 7 / 6) (hy : y ≤ 7 / 6) (hz : z ≤ 7 / 6)
    (hxneg : -x ≤ 1 / 11) (hyneg : -y ≤ 1 / 11) (hzneg : -z ≤ 1 / 11) :
    |x| + |y| + |z| ≤ 4 / 3 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The sign-region coefficient cap at exponent two. -/
lemma sum_abs_menuCoeff_two_le_four_thirds {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 4 / 3 := by
  classical
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 2 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_four_thirds hsum
      (menuCoeff_two_le_seven_sixths (t := ({a} : Finset A)) (by simp) (by simp) hq (by simp))
      (by norm_num : (0 : ℝ) ≤ 7 / 6) (by norm_num : (0 : ℝ) ≤ 7 / 6)
      (neg_menuCoeff_two_le_one_eleventh (t := ({a} : Finset A)) (by simp) hq (by simp))
      (by norm_num : -(0 : ℝ) ≤ 1 / 11) (by norm_num : -(0 : ℝ) ≤ 1 / 11)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 2 q a +
        menuCoeff ({a, b} : Finset A) 2 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_four_thirds hsum
      (menuCoeff_two_le_seven_sixths (t := ({a, b} : Finset A)) (a := a) (by simp) (by simp [hab]) hq (by simp))
      (menuCoeff_two_le_seven_sixths (t := ({a, b} : Finset A)) (a := b) (by simp) (by simp [hab]) hq (by simp))
      (by norm_num : (0 : ℝ) ≤ 7 / 6)
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b} : Finset A)) (by simp) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b} : Finset A)) (by simp) hq (by simp))
      (by norm_num : -(0 : ℝ) ≤ 1 / 11)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 2 q a +
        menuCoeff ({a, b, c} : Finset A) 2 q b + menuCoeff ({a, b, c} : Finset A) 2 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_four_thirds hsum
      (menuCoeff_two_le_seven_sixths (t := ({a, b, c} : Finset A)) (a := a) (by simp) (by simp [hab, hac, hbc]) hq (by simp))
      (menuCoeff_two_le_seven_sixths (t := ({a, b, c} : Finset A)) (a := b) (by simp) (by simp [hab, hac, hbc]) hq (by simp))
      (menuCoeff_two_le_seven_sixths (t := ({a, b, c} : Finset A)) (a := c) (by simp) (by simp [hab, hac, hbc]) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b, c} : Finset A)) (by simp) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b, c} : Finset A)) (by simp) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b, c} : Finset A)) (by simp) hq (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The new cap is strictly smaller than the previous `15 / 11` cap. -/
lemma four_thirds_lt_fifteen_elevenths : (4 / 3 : ℝ) < 15 / 11 := by norm_num

/-- The sign-region coefficient cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_four_thirds :
    MenuMeanBound (Fin 3) 3 2 (4 / 3) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_four_thirds ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_two_four_thirds :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (4 / 3) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_four_thirds ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most `4 / 3`. -/
lemma sharpMenuConstant_three_two_le_four_thirds :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 4 / 3 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_four_thirds

/-- An exact rational coefficient-sum certificate at `q = (1, 6, 6)`. -/
lemma witness_coeffSum_two :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (fun i => if i = 0 then 1 else 6) a|) = 49 / 38 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The exact rational witness is compatible with the new cap. -/
lemma witness_coeffSum_two_lt_four_thirds :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (fun i => if i = 0 then 1 else 6) a|) < 4 / 3 := by
  rw [witness_coeffSum_two]
  norm_num

end SafeAgents.Rough.Cap3.SignUpperM7
