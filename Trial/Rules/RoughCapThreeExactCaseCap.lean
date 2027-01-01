import Trial.Rules.RoughCapThreeBelowThirteenTenths
import Trial.Rules.RoughCapThreeMaxValueBounds

/-!
# The exact exponent-two sign-case cap on two-level menus

For `X ≥ 0`, put
`scalarTwo X = 2 / (1 + X^2 / 2) - 1 / (1 + X)`.
On the two-level menu `(1, r, r)`, the positive coefficient is
`scalarTwo (2 / r)`, and in the sign regime `r ≥ 3` the absolute coefficient
sum is exactly `2 * scalarTwo (2 / r) - 1`.  Thus the one-positive/two-negative
sign case has no additional slack on these menus.

We certify the scalar bound `scalarTwo X ≤ 572509 / 500000` by an exact
square-factor decomposition.  The resulting general three-action cap is
`322509 / 250000 = 2 * (572509 / 500000) - 1`, strictly below the previous
`12901 / 10000`.  It lies within `10⁻⁶` of the sharp two-level value interval.
-/

namespace SafeAgents.Rough.Cap3.ExactCaseCap.M8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough

/-- The scalar positive-coefficient function after Cauchy's inequality. -/
noncomputable def scalarTwo (X : ℝ) : ℝ :=
  2 / (1 + X ^ 2 / 2) - 1 / (1 + X)

/-- The exact one-positive/two-negative sign-case value on `(1, r, r)`. -/
noncomputable def caseCap (r : ℝ) : ℝ := 2 * scalarTwo (2 / r) - 1

/-- The numerator of the derivative of `scalarTwo`, up to a positive factor. -/
noncomputable def scalarCrit (X : ℝ) : ℝ :=
  X ^ 4 - 8 * X ^ 3 - 12 * X ^ 2 - 8 * X + 4

/-- An exact rational square-factor certificate for the improved scalar bound. -/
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
  have hfirst : 0 ≤ (572509 / 500000 : ℝ) * X +
      179542022433 / 62500000000 := by
    have h1 : 0 ≤ (572509 / 500000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hfac : 0 ≤ ((572509 / 500000 : ℝ) * X +
      179542022433 / 62500000000) * (X - 79437 / 250000) ^ 2 :=
    mul_nonneg hfirst (sq_nonneg _)
  have hlin : 0 ≤ (76087155663 / 31250000000000000 : ℝ) * X +
      417554256074423 / 3906250000000000000000 := by
    have h1 : 0 ≤ (76087155663 / 31250000000000000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hid : (572509 / 500000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
      (2 + 4 * X - X ^ 2) =
      ((572509 / 500000 : ℝ) * X + 179542022433 / 62500000000) *
        (X - 79437 / 250000) ^ 2 +
      (76087155663 / 31250000000000000 : ℝ) * X +
      417554256074423 / 3906250000000000000000 := by
    ring
  have hnonneg : 0 ≤ (572509 / 500000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
      (2 + 4 * X - X ^ 2) := by
    rw [hid]
    linarith
  linarith

/-- The scalar bound after the Cauchy comparison `X² ≤ 2Y`. -/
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

/-- Every exponent-two coefficient on at most three actions satisfies the
improved pointwise bound. -/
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

/-- The exact sign-case arithmetic for three coefficients summing to one. -/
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

/-- The improved exponent-two coefficient-sum cap. -/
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

/-- The improved cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_322509_250000 :
    MenuMeanBound (Fin 3) 3 2 (322509 / 250000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_322509_250000 ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_three_two_322509_250000 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2
      (322509 / 250000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_322509_250000 ht hcard hq

/-- The sharp universal exponent-two constant is at most the new cap. -/
lemma sharpMenuConstant_three_two_le_322509_250000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤
      322509 / 250000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_322509_250000

/-- The new cap strictly improves the preceding rational cap. -/
lemma cap_322509_250000_lt_12901_10000 :
    (322509 / 250000 : ℝ) < 12901 / 10000 := by
  norm_num

/-! ## Exact two-level identities

The scalar critical polynomial at `X = 2/r` is exactly `4 * critTwo r / r^4`.
Hence the certified two-level maximizer is also the scalar maximizer, and the
sign-case expression is exactly the two-level absolute coefficient sum. -/

/-- The exact sign-case cap is the already classified two-level function. -/
lemma caseCap_eq_fTwo {r : ℝ} (hr : 0 < r) :
    caseCap r = SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r := by
  unfold caseCap scalarTwo SafeAgents.Rough.Cap3.TwoLevelClass.fTwo
  field_simp [hr.ne']
  ring

/-- The positive coefficient on `(1, r, r)` is exactly `scalarTwo (2/r)`. -/
lemma twoLevel_positive_eq_scalarTwo {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ r) 0 =
        scalarTwo (2 / r) := by
  rw [SafeAgents.Rough.Cap3.TwoLevelOptM9.menuCoeff_twoLevel_two_apply hr]
  simp only [ite_true]
  unfold scalarTwo
  field_simp [hr.ne']
  ring

/-- In the two-level sign regime, the sign-case expression has zero slack. -/
lemma twoLevel_signCase_eq_sum_abs {r : ℝ} (hr : 3 ≤ r) :
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ r) 0 - 1 =
    ∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ r) a| := by
  calc
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 2
        (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ r) 0 - 1 =
        caseCap r := by
      rw [twoLevel_positive_eq_scalarTwo (by linarith : 0 < r)]
      rfl
    _ = _ := by
      rw [caseCap_eq_fTwo (by linarith : 0 < r)]
      exact SafeAgents.Rough.Cap3.TwoLevelMaxTwoM8.fTwo_eq_sum_abs hr

/-- The scalar and two-level critical polynomials agree after `X = 2/r`. -/
lemma scalarCrit_two_div {r : ℝ} (hr : 0 < r) :
    scalarCrit (2 / r) =
      4 * SafeAgents.Rough.Cap3.TwoLevelClass.critTwo r / r ^ 4 := by
  unfold scalarCrit SafeAgents.Rough.Cap3.TwoLevelClass.critTwo
  field_simp [hr.ne']
  ring

/-- At the certified two-level maximizer, the exact case cap and the scalar
critical equation both hold with no sign-case slack. -/
theorem exists_exact_case_maximizer :
    ∃ r₀ ∈ Ioo SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoLower
      SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoUpper,
      SafeAgents.Rough.Cap3.TwoLevelClass.critTwo r₀ = 0 ∧
      IsMaxOn SafeAgents.Rough.Cap3.TwoLevelClass.fTwo (Set.Ici 3) r₀ ∧
      caseCap r₀ = SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r₀ ∧
      scalarCrit (2 / r₀) = 0 ∧
      2 * menuCoeff (Finset.univ : Finset (Fin 3)) 2
        (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ r₀) 0 - 1 =
          SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hlower, hupper⟩ :=
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.exists_fTwo_sharp_maximizer_value_bounds
  have hr3 : 3 ≤ r₀ := by
    have h3 : (3 : ℝ) ≤ SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoLower := by
      norm_num [SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoLower]
    exact h3.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  refine ⟨r₀, hr₀, hroot, hmax, caseCap_eq_fTwo hrpos, ?_, ?_⟩
  · rw [scalarCrit_two_div hrpos, hroot]
    norm_num
  · rw [twoLevel_signCase_eq_sum_abs hr3]
    exact (SafeAgents.Rough.Cap3.TwoLevelMaxTwoM8.fTwo_eq_sum_abs hr3).symm

/-! ## Comparison with the sharp two-level value interval -/

/-- The new cap is above the rigorous upper endpoint of the two-level value
interval. -/
lemma twoMaxUpper_lt_cap_322509_250000 :
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper < 322509 / 250000 := by
  norm_num [SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper]

/-- The new cap is less than `10⁻⁶` above the lower endpoint of the two-level
value interval. -/
lemma cap_sub_twoWitnessValue_lt :
    (322509 / 250000 : ℝ) -
      SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue < 1 / 1000000 := by
  norm_num [SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue]

/-- The new cap is less than `10⁻⁶` above the upper endpoint as well. -/
lemma cap_sub_twoMaxUpper_lt :
    (322509 / 250000 : ℝ) -
      SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper < 1 / 1000000 := by
  norm_num [SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper]

/-- At the unique two-level maximizer, the exact case value and the new
rational upper cap differ by less than `10⁻⁶`. -/
theorem exists_fTwo_maximizer_cap_within :
    ∃ r₀ ∈ Ioo SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoLower
      SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoUpper,
      SafeAgents.Rough.Cap3.TwoLevelClass.critTwo r₀ = 0 ∧
      IsMaxOn SafeAgents.Rough.Cap3.TwoLevelClass.fTwo (Set.Ici 3) r₀ ∧
      |322509 / 250000 - SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r₀| <
        1 / 1000000 := by
  obtain ⟨r₀, hr₀, hroot, hmax, hlower, hupper⟩ :=
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.exists_fTwo_sharp_maximizer_value_bounds
  have hle : SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r₀ ≤ 322509 / 250000 :=
    hupper.trans twoMaxUpper_lt_cap_322509_250000.le
  refine ⟨r₀, hr₀, hroot, hmax, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have h := cap_sub_twoWitnessValue_lt
  change (322509 / 250000 : ℝ) -
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue < 1 / 1000000 at h
  change SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue <
    SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r₀ at hlower
  linarith

/-- The new rational cap brackets the sharp constant together with the exact
two-level lower witness. -/
lemma sharpMenuConstant_three_two_bracket :
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ∧
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤
      322509 / 250000 :=
  ⟨SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_three_two_le_322509_250000⟩

/-- The rational upper cap is within `10⁻⁶` of the sharp constant itself,
using the exact two-level lower certificate. -/
lemma cap_sub_sharpMenuConstant_three_two_lt :
    (322509 / 250000 : ℝ) -
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 < 1 / 1000000 := by
  have hlower :=
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue_le_sharpMenuConstant
      (K := 3) (by norm_num)
  have hcap := cap_sub_twoWitnessValue_lt
  change (322509 / 250000 : ℝ) -
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue < 1 / 1000000 at hcap
  linarith

end SafeAgents.Rough.Cap3.ExactCaseCap.M8
