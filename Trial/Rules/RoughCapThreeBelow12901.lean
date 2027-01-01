import Trial.Rules.RoughCapThreeBelowThirteenTenths
import Trial.Rules.RoughCapThreeBetterLowerTwo

/-!
# A sharper exponent-two coefficient-sum cap below `12901 / 10000`

We refine the one-variable rational certificate of
`RoughCapThreeBelowThirteenTenths` from `22901 / 20000` to
`572509 / 500000`, using the exact identity

`(572509/500000) * (2 + X^2) * (1 + X) - (2 + 4 X - X^2) =
  ((572509/500000) X + 4362152203/1518500000) (X - 965/3037)^2
  + (4583907/4611684500000) X + 7909136079/14005685826500000`.

The resulting pointwise bound gives the sign-region cap
`1290036 / 1000000 = 322509 / 250000`, which is strictly below
`12901 / 10000` and lies within `10⁻⁶` of the certified
three-distinct lower witness.
-/

namespace SafeAgents.Rough.Cap3.Below12901M1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough

/-- The exact rational polynomial certificate behind the refined pointwise
bound: the difference is a positive-coefficient square plus a positive linear
remainder. -/
lemma certificate_572509_500000 (X : ℝ) :
    (572509 / 500000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
        (2 + 4 * X - X ^ 2) =
      ((572509 / 500000 : ℝ) * X + 4362152203 / 1518500000) *
        (X - 965 / 3037) ^ 2 +
        (4583907 / 4611684500000 : ℝ) * X +
        7909136079 / 14005685826500000 := by
  ring

/-- The refined one-variable rational certificate. -/
lemma normalized_le_572509_500000 {X : ℝ} (hX : 0 ≤ X) :
    2 / (1 + X ^ 2 / 2) - 1 / (1 + X) ≤ 572509 / 500000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hden : 0 < (2 + X ^ 2) * (1 + X) :=
    mul_pos (by positivity) hXden
  have hg : 2 / (1 + X ^ 2 / 2) - 1 / (1 + X) =
      (2 + 4 * X - X ^ 2) / ((2 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfirst : 0 ≤ (572509 / 500000 : ℝ) * X + 4362152203 / 1518500000 := by
    have h1 : 0 ≤ (572509 / 500000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hfac : 0 ≤ ((572509 / 500000 : ℝ) * X + 4362152203 / 1518500000) *
      (X - 965 / 3037) ^ 2 :=
    mul_nonneg hfirst (sq_nonneg _)
  have hlin : 0 ≤ (4583907 / 4611684500000 : ℝ) * X +
      7909136079 / 14005685826500000 := by
    have h1 : 0 ≤ (4583907 / 4611684500000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hnonneg : 0 ≤ (572509 / 500000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
      (2 + 4 * X - X ^ 2) := by
    rw [certificate_572509_500000]
    linarith
  linarith

/-- Cauchy's inequality reduces the normalized coefficient formula to the
refined scalar certificate. -/
lemma normalized_le_572509_500000_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 2 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 572509 / 500000 := by
  have hYlower : 1 + X ^ 2 / 2 ≤ 1 + Y := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 2 / (1 + X ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hXsqden hYlower
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_572509_500000 hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most three is
at most `572509 / 500000`. -/
lemma menuCoeff_two_le_572509_500000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 572509 / 500000 := by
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
  exact normalized_le_572509_500000_of_sq_sum_le hX hXY

/-- The sign cases for three numbers summing to one: with the refined
positive-part bound `572509 / 500000` and the sharp negative-part bound
`4499 / 50000`, the absolute-value sum is at most `322509 / 250000`. -/
lemma abs_sum_three_le_322509_250000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 572509 / 500000) (hy : y ≤ 572509 / 500000)
    (hz : z ≤ 572509 / 500000)
    (hxneg : -x ≤ 4499 / 50000) (hyneg : -y ≤ 4499 / 50000)
    (hzneg : -z ≤ 4499 / 50000) :
    |x| + |y| + |z| ≤ 322509 / 250000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> linarith

/-- The refined sign-region coefficient cap at exponent two. -/
lemma sum_abs_menuCoeff_two_le_322509_250000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 322509 / 250000 := by
  classical
  have hneg (a : A) (ha : a ∈ t) :
      -menuCoeff t 2 q a ≤ 4499 / 50000 :=
    SafeAgents.Rough.Cap3.NegativeSharpM6.neg_menuCoeff_two_le_4499_50000
      ht hq ha
  have hpos (a : A) (ha : a ∈ t) :
      menuCoeff t 2 q a ≤ 572509 / 500000 :=
    menuCoeff_two_le_572509_500000 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 2 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_322509_250000 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 572509 / 500000)
      (by norm_num : (0 : ℝ) ≤ 572509 / 500000)
      (hneg a (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 2 q a +
        menuCoeff ({a, b} : Finset A) 2 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_322509_250000 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 572509 / 500000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 2 q a +
        menuCoeff ({a, b, c} : Finset A) 2 q b +
        menuCoeff ({a, b, c} : Finset A) 2 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_322509_250000 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The refined cap is strictly below the previous `12901 / 10000` cap. -/
lemma cap_322509_250000_lt_12901_10000 :
    (322509 / 250000 : ℝ) < 12901 / 10000 := by norm_num

/-- The refined cap also beats the target `129005 / 100000`. -/
lemma cap_322509_250000_lt_129005_100000 :
    (322509 / 250000 : ℝ) < 129005 / 100000 := by norm_num

/-- The certified three-distinct rational witness is strictly below the
refined upper cap. -/
lemma lower_witness_lt_cap :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) < 322509 / 250000 := by
  norm_num

/-- The refined coefficient cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_322509_250000 :
    MenuMeanBound (Fin 3) 3 2 (322509 / 250000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_322509_250000 ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_two_322509_250000 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (322509 / 250000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_322509_250000 ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most
`322509 / 250000`. -/
lemma sharpMenuConstant_three_two_le_322509_250000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 322509 / 250000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_322509_250000

/-- The refined upper bound strictly improves `12901 / 10000`. -/
lemma sharpMenuConstant_three_two_lt_12901_10000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 < 12901 / 10000 :=
  (sharpMenuConstant_three_two_le_322509_250000).trans_lt
    cap_322509_250000_lt_12901_10000

/-- The refined cap in decimal form. -/
lemma cap_322509_250000_eq_1290036_1000000 :
    (322509 / 250000 : ℝ) = 1290036 / 1000000 := by norm_num

/-- The certified lower witness and the refined upper cap bracket the sharp
exponent-two constant. -/
lemma sharpMenuConstant_three_two_bracket :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤
        322509 / 250000 :=
  ⟨SafeAgents.Rough.Cap3.BetterLowerTwo.threeDistinct_witness_le_sharpMenuConstant
      (by norm_num : 3 ≤ 3),
    sharpMenuConstant_three_two_le_322509_250000⟩

/-- The certified lower witness and the refined upper cap differ by less than
`10⁻⁶`. -/
lemma lower_witness_close_to_cap :
    (322509 / 250000 : ℝ) -
        825545763871411145353738875849 /
          639940413245443375092182211751 < 1 / 1000000 := by
  norm_num

end SafeAgents.Rough.Cap3.Below12901M1
