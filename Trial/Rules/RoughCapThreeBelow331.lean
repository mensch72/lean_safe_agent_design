import Trial.Rules.RoughCapThreePowerMeanPropagation

/-!
# An exponent-five cap below `331 / 250`

The exact rational Gram/LDL certificate below proves the scalar positive
bound `726 / 625 = 1.1616`, improving `581 / 500 = 1.162`.  The two-ratio
power-mean propagation and the existing negative bound `3 / 20` give the
absolute-coefficient cap `2 * (726 / 625) - 1 = 827 / 625 = 1.3232`.
Against the exact `47 / 26` two-level witness this leaves a rational bracket
of width less than `1 / 10000`.
-/

namespace SafeAgents.Rough.Cap3.Below331.M7SOS

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Exact rational weighted-SOS certificate for the refined degree-nine
positive-coefficient polynomial.  It has the form `SOS₀ + t * SOS₁`; all
LDL pivots are positive rational numbers. -/
lemma keyPoly_five_pos_726_625_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2904 * t ^ 9 + 6452 * t ^ 5 - 4798 * t ^ 4 + 101 := by
  have hcert : 2904 * t ^ 9 + 6452 * t ^ 5 - 4798 * t ^ 4 + 101 =
      (101 : ℝ) * (1 + (-3926 / 2525 : ℝ) * t + (-2783 / 20200 : ℝ) * t ^ 2 + (1001 / 2525 : ℝ) * t ^ 3 + (-17819 / 10100 : ℝ) * t ^ 4) ^ 2 +
      (120906121 / 252500 : ℝ) * (t + (-120509604 / 120906121 : ℝ) * t ^ 2 + (-208707346 / 120906121 : ℝ) * t ^ 3 + (56598131 / 120906121 : ℝ) * t ^ 4) ^ 2 +
      (9425329445571 / 193449793600 : ℝ) * (t ^ 2 + (-10184472354968 / 9425329445571 : ℝ) * t ^ 3 + (-4126847773742 / 3141776481857 : ℝ) * t ^ 4) ^ 2 +
      (1282738833682571 / 942532944557100 : ℝ) * (t ^ 3 + (-4033133109601053 / 2565477667365142 : ℝ) * t ^ 4) ^ 2 +
      (353956419681329041 / 513095533473028400 : ℝ) * (t ^ 4) ^ 2 +
      t * (
        (7852 / 25 : ℝ) * (1 + (-34759 / 31408 : ℝ) * t + (-1907 / 3926 : ℝ) * t ^ 2 + (-47147 / 31408 : ℝ) * t ^ 3 + (4857 / 31408 : ℝ) * t ^ 4) ^ 2 +
        (2360702959 / 3140800 : ℝ) * (t + (-4059568856 / 2360702959 : ℝ) * t ^ 2 + (285208691 / 2360702959 : ℝ) * t ^ 3 + (-1199402241 / 2360702959 : ℝ) * t ^ 4) ^ 2 +
        (7061090850409 / 23607029590 : ℝ) * (t ^ 2 + (-14733519838336 / 35305454252045 : ℝ) * t ^ 3 + (-17752768059359 / 7061090850409 : ℝ) * t ^ 4) ^ 2 +
        (876062506919503427 / 3530545425204500 : ℝ) * (t ^ 3 + (-1583416471452186560 / 876062506919503427 : ℝ) * t ^ 4) ^ 2 +
        (51307055365020032749 / 43803125345975171350 : ℝ) * (t ^ 4) ^ 2) := by
    ring
  rw [hcert]
  positivity

/-- The refined one-variable positive-coefficient inequality at exponent five. -/
lemma normalized_pos_five_le_726_625 {t : ℝ} (ht : 0 ≤ t) :
    5 / (1 + 2 * t ^ 5) - 4 / (1 + 2 * t ^ 4) ≤ 726 / 625 := by
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 2 * t ^ 4 := by positivity
  have hg : 5 / (1 + 2 * t ^ 5) - 4 / (1 + 2 * t ^ 4) =
      (1 + 10 * t ^ 4 - 8 * t ^ 5) /
        ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) := by
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have h := keyPoly_five_pos_726_625_nonneg ht
  have hid : (726 / 625 : ℝ) *
      ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) -
      (1 + 10 * t ^ 4 - 8 * t ^ 5) =
      (2904 * t ^ 9 + 6452 * t ^ 5 - 4798 * t ^ 4 + 101) / 625 := by
    ring
  have hnonneg : 0 ≤ (726 / 625 : ℝ) *
      ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) -
      (1 + 10 * t ^ 4 - 8 * t ^ 5) := by
    rw [hid]
    exact div_nonneg h (by norm_num)
  linarith

variable {A : Type} [DecidableEq A]

/-- The refined positive bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_five_sum_le_726_625 {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤
      726 / 625 := by
  simpa using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general (A := A) (s := s) (f := f)
        (n := 4) (c := 726 / 625) (by norm_num) hcard hf
        (fun u v hu hv =>
          SafeAgents.Rough.Cap3.BelowCardFive.M8.power_mean_five_two hu hv)
        (fun t ht => normalized_pos_five_le_726_625 ht))

/-- Every exponent-five coefficient on a menu of cardinality at most three
has positive part at most `726 / 625`. -/
lemma menuCoeff_five_le_726_625 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 5 q a ≤ 726 / 625 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_five_sum_le_726_625 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- Exact sign-case arithmetic for three coefficients summing to one. -/
lemma abs_sum_three_le_827_625 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 726 / 625) (hy : y ≤ 726 / 625) (hz : z ≤ 726 / 625)
    (hxneg : -x ≤ 3 / 20) (hyneg : -y ≤ 3 / 20) (hzneg : -z ≤ 3 / 20) :
    |x| + |y| + |z| ≤ 827 / 625 := by
  have h := SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.abs_sum_three_le_two_mul_sub_one (P := 726 / 625) (N := 3 / 20)
    hsum hx hy hz hxneg hyneg hzneg (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The refined joint exponent-five absolute-coefficient cap `827 / 625`. -/
lemma sum_abs_menuCoeff_five_le_827_625 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ 827 / 625 := by
  classical
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 5 q a ≤ 3 / 20 :=
    SafeAgents.Rough.Cap3.BelowCardFive.M8.neg_menuCoeff_five_le_three_twentieth
      ht hcard hq ha
  have hpos (a : A) (ha : a ∈ t) : menuCoeff t 5 q a ≤ 726 / 625 :=
    menuCoeff_five_le_726_625 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 5 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_827_625 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 726 / 625)
      (by norm_num : (0 : ℝ) ≤ 726 / 625)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 3 / 20)
      (by norm_num : -(0 : ℝ) ≤ 3 / 20)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 5 q a +
        menuCoeff ({a, b} : Finset A) 5 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_827_625 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 726 / 625)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 3 / 20)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 5 q a +
        menuCoeff ({a, b, c} : Finset A) 5 q b +
        menuCoeff ({a, b, c} : Finset A) 5 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_827_625 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The refined exponent-five cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_five_827_625 :
    MenuMeanBound (Fin 3) 3 5 (827 / 625) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_827_625 ht hcard hq

/-- The refined cap uniformly over all action types. -/
lemma universalMenuBound_three_five_827_625 :
    UniversalMenuBound 3 5 (827 / 625) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_827_625 ht hcard hq

/-- The sharp universal exponent-five constant is at most `827 / 625`. -/
lemma sharpMenuConstant_three_five_le_827_625 :
    sharpMenuConstant 3 5 ≤ 827 / 625 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_five_827_625

/-- The refined cap is strictly below the previous `331 / 250` cap. -/
lemma sharpMenuConstant_three_five_lt_331_250 :
    sharpMenuConstant 3 5 < 331 / 250 :=
  sharpMenuConstant_three_five_le_827_625.trans_lt (by norm_num)

/-- A tight exact-rational bracket using the `47 / 26` two-level witness. -/
lemma sharpMenuConstant_three_five_bracket_827_625 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 ≤ 827 / 625 := by
  constructor
  · exact SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26
      (by norm_num)
  · exact sharpMenuConstant_three_five_le_827_625

/-- The exact rational bracket has width below `1 / 10000`. -/
lemma exponent_five_bracket_width_lt_one_10000 :
    (827 / 625 : ℝ) - 646771187982277 / 488804488366149 < 1 / 10000 := by
  norm_num

/-- The bracket is nonvacuous. -/
lemma lowerWitness_five_lt_827_625 :
    (646771187982277 / 488804488366149 : ℝ) < 827 / 625 := by
  norm_num

end SafeAgents.Rough.Cap3.Below331.M7SOS
