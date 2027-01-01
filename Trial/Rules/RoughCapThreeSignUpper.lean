import Trial.Rules.RoughCapThreeNegativeBound
import Mathlib.Algebra.Order.Chebyshev

/-!
# A sign-region improvement of the exponent-two three-action coefficient cap

On a menu with at most three entries, every exponent-two coefficient is at
most `23 / 20`.  If two coefficients are negative, the absolute-coefficient sum
is twice the remaining coefficient minus one; otherwise the existing `1 / 11`
negative-part bound suffices.  This gives the uniform cap `13 / 10`.
-/

namespace SafeAgents.Rough.Cap3.SignUpperM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.NegativeBoundM9

/-- The one-variable rational certificate behind the coefficient upper bound. -/
lemma normalized_le_twentythree_twentieths {X : ℝ} (hX : 0 ≤ X) :
    2 / (1 + X ^ 2 / 2) - 1 / (1 + X) ≤ 23 / 20 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hden : 0 < (2 + X ^ 2) * (1 + X) :=
    mul_pos (by positivity) hXden
  have hP : 0 ≤ 23 * X ^ 3 + 43 * X ^ 2 - 34 * X + 6 := by
    have hfactor : 23 * X ^ 3 + 43 * X ^ 2 - 34 * X + 6 =
        (23 * X + 1443 / 25) * (X - 8 / 25) ^ 2 +
          (366 / 625) * X + 1398 / 15625 := by ring
    rw [hfactor]
    have hprod : 0 ≤ (23 * X + 1443 / 25) * (X - 8 / 25) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hlin : 0 ≤ (366 / 625 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hg : 2 / (1 + X ^ 2 / 2) - 1 / (1 + X) =
      (2 + 4 * X - X ^ 2) / ((2 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  nlinarith

/-- Cauchy's inequality for the at most two ratios other than the selected
entry reduces the normalized coefficient formula to the scalar certificate. -/
lemma normalized_le_twentythree_twentieths_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 2 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 23 / 20 := by
  have hYlower : 1 + X ^ 2 / 2 ≤ 1 + Y := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 2 / (1 + X ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hXsqden hYlower
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_twentythree_twentieths hX)

variable {A : Type} [DecidableEq A]

/-- The exact negative-sign region in the normalized reciprocal ratios. -/
lemma menuCoeff_two_neg_iff_sum_sq {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 2 q a < 0 ↔
      1 + 2 * (∑ b ∈ t.erase a, q a / q b) <
        ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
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
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  have hcombine : menuCoeff t 2 q a =
      (1 + 2 * X - Y) / ((1 + Y) * (1 + X)) := by
    rw [hcoeff]
    field_simp [hXden.ne', hYden.ne']
    ring
  rw [hcombine, div_lt_iff₀ (mul_pos hYden hXden)]
  simp only [zero_mul]
  dsimp [X, Y]
  constructor <;> intro h <;> linarith

/-- The same sign region using the ratio of the two negative-power sums. -/
lemma menuCoeff_two_neg_iff_two_mul_ratio_lt {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 2 q a < 0 ↔
      2 * ((∑ b ∈ t, q b ^ (-1 : ℝ)) / (∑ b ∈ t, q b ^ (-2 : ℝ))) < q a := by
  let Z₁ : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
  let Z₂ : ℝ := ∑ b ∈ t, q b ^ (-2 : ℝ)
  let μ : ℝ := Z₁ / Z₂
  have hZ₁ : 0 < Z₁ := by
    dsimp [Z₁]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₂ : 0 < Z₂ := by
    dsimp [Z₂]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₁ hZ₂
  have hw : 0 < q a ^ (-2 : ℝ) / Z₂ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₂
  have hcoeff : menuCoeff t 2 q a =
      (q a ^ (-2 : ℝ) / Z₂) * (2 - q a / μ) := by
    dsimp [μ, Z₁, Z₂]
    exact SafeAgents.Rough.Cap3.UpperM7.menuCoeff_two_eq_ratio ht hq ha
  change menuCoeff t 2 q a < 0 ↔ 2 * μ < q a
  rw [hcoeff]
  constructor
  · intro h
    have hb : 2 - q a / μ < 0 := by
      by_contra! hn
      have hnonneg : 0 ≤ (q a ^ (-2 : ℝ) / Z₂) * (2 - q a / μ) :=
        mul_nonneg hw.le hn
      linarith
    exact (lt_div_iff₀ hμ).1 (by linarith)
  · intro h
    have hqdiv : 2 < q a / μ := (lt_div_iff₀ hμ).2 h
    exact mul_neg_of_pos_of_neg hw (by linarith)

/-- Negative entries lie strictly above every nonnegative entry; hence the
negative coefficients are precisely a suffix of the sorted menu. -/
lemma le_of_menuCoeff_two_neg_of_nonneg {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (ha_neg : menuCoeff t 2 q a < 0) (hb_nonneg : 0 ≤ menuCoeff t 2 q b) :
    q b ≤ q a := by
  have ha' := (menuCoeff_two_neg_iff_two_mul_ratio_lt ht hq ha).1 ha_neg
  have hb' : ¬ 2 * ((∑ b ∈ t, q b ^ (-1 : ℝ)) /
      (∑ b ∈ t, q b ^ (-2 : ℝ))) < q b := by
    intro h
    exact (not_lt_of_ge hb_nonneg)
      ((menuCoeff_two_neg_iff_two_mul_ratio_lt ht hq hb).2 h)
  have hb_le : q b ≤ 2 * ((∑ b ∈ t, q b ^ (-1 : ℝ)) /
      (∑ b ∈ t, q b ^ (-2 : ℝ))) := le_of_not_gt hb'
  linarith

/-- Every exponent-two coefficient on a menu of cardinality at most three is
at most `23 / 20`. -/
lemma menuCoeff_two_le_twentythree_twentieths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 23 / 20 := by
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
  exact normalized_le_twentythree_twentieths_of_sq_sum_le hX hXY

/-- The eight sign cases for three numbers summing to one.  With at most one
negative number the `1 / 11` bound applies; with two negative numbers the
remaining number is bounded above by `23 / 20`. -/
lemma abs_sum_three_le_thirteen_tenths {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 23 / 20) (hy : y ≤ 23 / 20) (hz : z ≤ 23 / 20)
    (hxneg : -x ≤ 1 / 11) (hyneg : -y ≤ 1 / 11) (hzneg : -z ≤ 1 / 11) :
    |x| + |y| + |z| ≤ 13 / 10 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The sign-region coefficient cap at exponent two. -/
lemma sum_abs_menuCoeff_two_le_thirteen_tenths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 13 / 10 := by
  classical
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 2 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_thirteen_tenths hsum
      (menuCoeff_two_le_twentythree_twentieths (t := ({a} : Finset A)) (by simp) (by simp) hq (by simp))
      (by norm_num : (0 : ℝ) ≤ 23 / 20) (by norm_num : (0 : ℝ) ≤ 23 / 20)
      (neg_menuCoeff_two_le_one_eleventh (t := ({a} : Finset A)) (by simp) hq (by simp))
      (by norm_num : -(0 : ℝ) ≤ 1 / 11) (by norm_num : -(0 : ℝ) ≤ 1 / 11)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 2 q a +
        menuCoeff ({a, b} : Finset A) 2 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_thirteen_tenths hsum
      (menuCoeff_two_le_twentythree_twentieths (t := ({a, b} : Finset A)) (a := a) (by simp) (by simp [hab]) hq (by simp))
      (menuCoeff_two_le_twentythree_twentieths (t := ({a, b} : Finset A)) (a := b) (by simp) (by simp [hab]) hq (by simp))
      (by norm_num : (0 : ℝ) ≤ 23 / 20)
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b} : Finset A)) (by simp) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b} : Finset A)) (by simp) hq (by simp))
      (by norm_num : -(0 : ℝ) ≤ 1 / 11)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 2 q a +
        menuCoeff ({a, b, c} : Finset A) 2 q b + menuCoeff ({a, b, c} : Finset A) 2 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_thirteen_tenths hsum
      (menuCoeff_two_le_twentythree_twentieths (t := ({a, b, c} : Finset A)) (a := a) (by simp) (by simp [hab, hac, hbc]) hq (by simp))
      (menuCoeff_two_le_twentythree_twentieths (t := ({a, b, c} : Finset A)) (a := b) (by simp) (by simp [hab, hac, hbc]) hq (by simp))
      (menuCoeff_two_le_twentythree_twentieths (t := ({a, b, c} : Finset A)) (a := c) (by simp) (by simp [hab, hac, hbc]) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b, c} : Finset A)) (by simp) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b, c} : Finset A)) (by simp) hq (by simp))
      (neg_menuCoeff_two_le_one_eleventh (t := ({a, b, c} : Finset A)) (by simp) hq (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The new cap is strictly smaller than the previous `15 / 11` cap. -/
lemma thirteen_tenths_lt_fifteen_elevenths : (13 / 10 : ℝ) < 15 / 11 := by norm_num

/-- The sign-region coefficient cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_thirteen_tenths :
    MenuMeanBound (Fin 3) 3 2 (13 / 10) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirteen_tenths ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_two_thirteen_tenths :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (13 / 10) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirteen_tenths ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most `13 / 10`. -/
lemma sharpMenuConstant_three_two_le_thirteen_tenths :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 13 / 10 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_thirteen_tenths

/-- An exact rational coefficient-sum certificate at `q = (1, 6, 6)`. -/
lemma witness_coeffSum_two :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (fun i => if i = 0 then 1 else 6) a|) = 49 / 38 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The exact rational witness is compatible with the new cap. -/
lemma witness_coeffSum_two_lt_thirteen_tenths :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (fun i => if i = 0 then 1 else 6) a|) < 13 / 10 := by
  rw [witness_coeffSum_two]
  norm_num

end SafeAgents.Rough.Cap3.SignUpperM7
