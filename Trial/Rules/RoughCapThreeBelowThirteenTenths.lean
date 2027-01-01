import Trial.Rules.RoughCapThreeSignUpper
import Trial.Rules.RoughCapThreeSingleNegativeSharp
import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeSharpBudget
import Trial.Rules.RoughCapThreeBetterLowerTwo

/-!
# A sharper exponent-two coefficient-sum cap below `13 / 10`

On a menu with at most three entries every exponent-two coefficient satisfies
`menuCoeff t 2 q a ≤ 22901 / 20000`, improving the previous `23 / 20` bound.
The improvement comes from the exact one-variable rational certificate

`2 / (1 + X^2 / 2) - 1 / (1 + X) ≤ 22901 / 20000  (X ≥ 0)`,

certified by

`(22901/20000) * (2 + X^2) * (1 + X) - (2 + 4X - X^2) =
  ((22901/20000) X + 245907/85600) (X - 34/107)^2
  + (17721/114490000) X + 493593/12250430000`.

Combining this positive-part bound with the sharp single-negative bound
`4499 / 50000` and the sign cases for three numbers summing to one gives

`∑ a ∈ t, |menuCoeff t 2 q a| ≤ 12901 / 10000`,

which is strictly below `13 / 10` and is packaged into `MenuMeanBound`,
`UniversalMenuBound` and `sharpMenuConstant 3 2 ≤ 12901 / 10000`.
-/

namespace SafeAgents.Rough.Cap3.BelowThirteenTenths

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough

/-- The one-variable rational certificate behind the improved coefficient
upper bound. -/
lemma normalized_le_22901_20000 {X : ℝ} (hX : 0 ≤ X) :
    2 / (1 + X ^ 2 / 2) - 1 / (1 + X) ≤ 22901 / 20000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hden : 0 < (2 + X ^ 2) * (1 + X) :=
    mul_pos (by positivity) hXden
  have hg : 2 / (1 + X ^ 2 / 2) - 1 / (1 + X) =
      (2 + 4 * X - X ^ 2) / ((2 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfirst : 0 ≤ (22901 / 20000 : ℝ) * X + 245907 / 85600 := by
    have h1 : 0 ≤ (22901 / 20000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hfac : 0 ≤ ((22901 / 20000 : ℝ) * X + 245907 / 85600) *
      (X - 34 / 107) ^ 2 :=
    mul_nonneg hfirst (sq_nonneg _)
  have hlin : 0 ≤ (17721 / 114490000 : ℝ) * X + 493593 / 12250430000 := by
    have h1 : 0 ≤ (17721 / 114490000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hid : (22901 / 20000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
      (2 + 4 * X - X ^ 2) =
      ((22901 / 20000 : ℝ) * X + 245907 / 85600) * (X - 34 / 107) ^ 2 +
        (17721 / 114490000 : ℝ) * X + 493593 / 12250430000 := by
    ring
  have hnonneg : 0 ≤ (22901 / 20000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
      (2 + 4 * X - X ^ 2) := by
    rw [hid]
    linarith
  linarith

/-- Cauchy's inequality for the at most two ratios other than the selected
entry reduces the normalized coefficient formula to the scalar certificate. -/
lemma normalized_le_22901_20000_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 2 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 22901 / 20000 := by
  have hYlower : 1 + X ^ 2 / 2 ≤ 1 + Y := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 2 / (1 + X ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hXsqden hYlower
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_22901_20000 hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most three is
at most `22901 / 20000`, improving `23 / 20`. -/
lemma menuCoeff_two_le_22901_20000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 22901 / 20000 := by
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
  have hneg := SafeAgents.Rough.Cap3.NegativeBoundM9.neg_menuCoeff_two_eq_sub
    ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_le_22901_20000_of_sq_sum_le hX hXY

/-- The sign cases for three numbers summing to one: with the improved
positive-part bound `22901 / 20000` and the sharp negative-part bound
`4499 / 50000`, the absolute-value sum is at most `12901 / 10000`. -/
lemma abs_sum_three_le_12901_10000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 22901 / 20000) (hy : y ≤ 22901 / 20000)
    (hz : z ≤ 22901 / 20000)
    (hxneg : -x ≤ 4499 / 50000) (hyneg : -y ≤ 4499 / 50000)
    (hzneg : -z ≤ 4499 / 50000) :
    |x| + |y| + |z| ≤ 12901 / 10000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> linarith

/-- The sharpened sign-region coefficient cap at exponent two. -/
lemma sum_abs_menuCoeff_two_le_12901_10000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 12901 / 10000 := by
  classical
  have hneg (a : A) (ha : a ∈ t) :
      -menuCoeff t 2 q a ≤ 4499 / 50000 :=
    SafeAgents.Rough.Cap3.NegativeSharpM6.neg_menuCoeff_two_le_4499_50000
      ht hq ha
  have hpos (a : A) (ha : a ∈ t) :
      menuCoeff t 2 q a ≤ 22901 / 20000 :=
    menuCoeff_two_le_22901_20000 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 2 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_12901_10000 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 22901 / 20000)
      (by norm_num : (0 : ℝ) ≤ 22901 / 20000)
      (hneg a (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 2 q a +
        menuCoeff ({a, b} : Finset A) 2 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_12901_10000 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 22901 / 20000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 2 q a +
        menuCoeff ({a, b, c} : Finset A) 2 q b +
        menuCoeff ({a, b, c} : Finset A) 2 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_12901_10000 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The new cap is strictly below the previous `13 / 10` cap. -/
lemma cap_12901_10000_lt_thirteen_tenths : (12901 / 10000 : ℝ) < 13 / 10 := by
  norm_num

/-- The new cap is strictly below `1295 / 1000` as well. -/
lemma cap_12901_10000_lt_1295_1000 : (12901 / 10000 : ℝ) < 1295 / 1000 := by
  norm_num

/-- The certified three-distinct rational witness is strictly below the new
upper cap. -/
lemma lower_witness_lt_cap :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) < 12901 / 10000 := by
  norm_num

/-- The sharpened coefficient cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_12901_10000 :
    MenuMeanBound (Fin 3) 3 2 (12901 / 10000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_12901_10000 ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_two_12901_10000 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (12901 / 10000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_12901_10000 ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most
`12901 / 10000`. -/
lemma sharpMenuConstant_three_two_le_12901_10000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 12901 / 10000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_12901_10000

/-- The sharpened bound in the `Fin 3` menu-mean form is compatible with the
sharp constant characterization. -/
lemma sharpMenuConstant_three_two_lt_thirteen_tenths :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 < 13 / 10 :=
  (sharpMenuConstant_three_two_le_12901_10000).trans_lt
    cap_12901_10000_lt_thirteen_tenths

end SafeAgents.Rough.Cap3.BelowThirteenTenths
