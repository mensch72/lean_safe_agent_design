import Trial.Rules.RoughCapThreeThreeTwoNegative
import Trial.Rules.RoughCapThreeMaxValueBounds

/-!
# A tighter exponent-three cap

The one-variable normalized coefficient is bounded by `1157 / 1000`,
rather than `29 / 25`.  The polynomial certificate below is an exact
nonnegative combination of squares weighted by nonnegative powers of `t`.
It yields negative mass at most `157 / 1000` and the menu cap `657 / 500`.
-/

namespace SafeAgents.Rough.Cap3.Below33_25.M9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.M9MinScale
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.NegativeMassThreeM10
open SafeAgents.Rough.Cap3.ThreeTwoNegative
open SafeAgents.Rough.Cap3.MaxValueBoundsM10

lemma keyPoly_1157_1000_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 4628 * t ^ 5 + 6314 * t ^ 3 - 3686 * t ^ 2 + 157 := by
  have hcert : 4628 * t ^ 5 + 6314 * t ^ 3 - 3686 * t ^ 2 + 157 =
      (1567008 / 12259 : ℝ) * t ^ 3 * (t - 1 / 4) ^ 2 +
        (112685800 / 36777 : ℝ) * t ^ 2 * (t - 1 / 3) ^ 2 +
        (55167644 / 12259 : ℝ) * t ^ 3 * (t - 1 / 3) ^ 2 +
        (215660024 / 183885 : ℝ) * (t - 41 / 120) ^ 2 +
        (288650816 / 36777 : ℝ) * t * (t - 41 / 120) ^ 2 +
        (6620546 / 40365 : ℝ) * (t - 7 / 20) ^ 2 := by
    ring
  have hRHS : 0 ≤
      (1567008 / 12259 : ℝ) * t ^ 3 * (t - 1 / 4) ^ 2 +
        (112685800 / 36777 : ℝ) * t ^ 2 * (t - 1 / 3) ^ 2 +
        (55167644 / 12259 : ℝ) * t ^ 3 * (t - 1 / 3) ^ 2 +
        (215660024 / 183885 : ℝ) * (t - 41 / 120) ^ 2 +
        (288650816 / 36777 : ℝ) * t * (t - 41 / 120) ^ 2 +
        (6620546 / 40365 : ℝ) * (t - 7 / 20) ^ 2 := by
    positivity
  nlinarith

lemma normalized_le_1157_1000 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) ≤ 1157 / 1000 := by
  have h₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 2 * t ^ 2 := by positivity
  have hg : 3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) =
      (1 + 6 * t ^ 2 - 4 * t ^ 3) / ((1 + 2 * t ^ 3) * (1 + 2 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [keyPoly_1157_1000_nonneg ht]

lemma ratio_le_of_power_mean_1157_1000 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 2 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 1157 / 1000 := by
  let t : ℝ := Real.sqrt (X / 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 2 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 2 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 2 * t ^ 3 := by positivity
  have hsq : (2 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (2 * t ^ 3) ^ 2 = X ^ 3 / 2 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 2 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 2 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 2 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 2 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) := by rw [htX]
    _ ≤ 1157 / 1000 := normalized_le_1157_1000 ht

lemma two_ratio_le_1157_1000 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 / (1 + (u ^ 3 + v ^ 3)) - 2 / (1 + (u ^ 2 + v ^ 2)) ≤ 1157 / 1000 := by
  apply ratio_le_of_power_mean_1157_1000 (by positivity) (by positivity)
  exact power_mean_two hu hv

lemma one_ratio_le_1157_1000 {u : ℝ} (hu : 0 ≤ u) :
    3 / (1 + u ^ 3) - 2 / (1 + u ^ 2) ≤ 1157 / 1000 := by
  have h := two_ratio_le_1157_1000 hu (show 0 ≤ (0 : ℝ) by norm_num)
  norm_num at h ⊢
  exact h

variable {A : Type} [DecidableEq A]

lemma menuCoeff_three_le_1157_1000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 3 q a ≤ 1157 / 1000 := by
  classical
  have hsum2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) =
          (q a / q a) ^ 2 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 2) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ b ∈ t, (q a / q b) ^ 3) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) =
          (q a / q a) ^ 3 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 3) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  rw [menuCoeff_three_eq_normalized ht hq ha, hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  have hcases : (t.erase a).card = 0 ∨ (t.erase a).card = 1 ∨
      (t.erase a).card = 2 := by omega
  rcases hcases with hc | hc | hc
  · have he : t.erase a = ∅ := Finset.card_eq_zero.1 hc
    rw [he]
    norm_num
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc
    rw [hu]
    simpa only [Finset.sum_singleton] using
      (one_ratio_le_1157_1000 (u := q a / q u) (hratio u (by rw [hu]; simp)))
  · obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 hc
    rw [he]
    simpa only [Finset.sum_pair huv] using
      (two_ratio_le_1157_1000 (u := q a / q u) (v := q a / q v)
        (hratio u (by rw [he]; simp))
        (hratio v (by rw [he]; simp)))

/-- In the two-negative case the improved pointwise bound gives negative
mass at most `157 / 1000`. -/
lemma two_negative_mass_le_157_1000 {x y z : ℝ}
    (hsum : x + y + z = 1) (_hx : x < 0) (_hy : y < 0) (_hz : 0 ≤ z)
    (hz_le : z ≤ 1157 / 1000) : -x + -y ≤ 157 / 1000 := by
  nlinarith

lemma abs_sum_three_of_two_negative_le_657_500 {x y z : ℝ}
    (hsum : x + y + z = 1) (hx : x < 0) (hy : y < 0) (hz : 0 ≤ z)
    (hz_le : z ≤ 1157 / 1000) : |x| + |y| + |z| ≤ 657 / 500 := by
  rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonneg hz]
  nlinarith

/-- All eight sign cases, with the old one-negative estimate and the new
two-negative estimate. -/
lemma abs_sum_three_le_657_500 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 1157 / 1000) (hy : y ≤ 1157 / 1000) (hz : z ≤ 1157 / 1000)
    (hxneg : -x ≤ 32 / 243) (hyneg : -y ≤ 32 / 243)
    (hzneg : -z ≤ 32 / 243) : |x| + |y| + |z| ≤ 657 / 500 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The improved joint negative-mass argument on every nonempty menu with
at most three entries. -/
lemma sum_abs_menuCoeff_three_le_657_500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ 657 / 500 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hupper (a : A) (ha : a ∈ t) : menuCoeff t 3 q a ≤ 1157 / 1000 :=
    menuCoeff_three_le_1157_1000 ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 3 q a ≤ 32 / 243 :=
    neg_menuCoeff_three_le ht hq ha₀ hmin ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 3 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_657_500 hsum
      (hupper a (by simp)) (by norm_num : (0 : ℝ) ≤ 1157 / 1000)
      (by norm_num : (0 : ℝ) ≤ 1157 / 1000)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 32 / 243)
      (by norm_num : -(0 : ℝ) ≤ 32 / 243)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 3 q a +
        menuCoeff ({a, b} : Finset A) 3 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_657_500 hsum
      (hupper a (by simp)) (hupper b (by simp))
      (by norm_num : (0 : ℝ) ≤ 1157 / 1000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 32 / 243)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 3 q a +
        menuCoeff ({a, b, c} : Finset A) 3 q b +
        menuCoeff ({a, b, c} : Finset A) 3 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_657_500 hsum
      (hupper a (by simp)) (hupper b (by simp)) (hupper c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

lemma menuMeanBound_fin_three_three_657_500 :
    MenuMeanBound (Fin 3) 3 3 (657 / 500) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_657_500 ht hcard hq

lemma universalMenuBound_three_three_657_500 :
    UniversalMenuBound 3 3 (657 / 500) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_657_500 ht hcard hq

lemma sharpMenuConstant_three_three_le_657_500 :
    sharpMenuConstant 3 3 ≤ 657 / 500 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_three_657_500

/-- Exact rational certificates for each strict improvement. -/
lemma normalized_cap_1157_1000_lt_29_25 : (1157 / 1000 : ℝ) < 29 / 25 := by
  norm_num

lemma negative_mass_157_1000_lt_4_25 : (157 / 1000 : ℝ) < 4 / 25 := by
  norm_num

lemma menu_cap_657_500_lt_33_25 : (657 / 500 : ℝ) < 33 / 25 := by
  norm_num

lemma sharpMenuConstant_three_three_lt_33_25 :
    sharpMenuConstant 3 3 < 33 / 25 :=
  sharpMenuConstant_three_three_le_657_500.trans_lt menu_cap_657_500_lt_33_25

/-- The new upper cap is consistent with, and close to, the exact rational
two-level lower witness already proved in `RoughCapThreeMaxValueBounds`. -/
lemma threeWitnessValue_lt_657_500 : threeWitnessValue < 657 / 500 := by
  norm_num [threeWitnessValue]

lemma menu_cap_sub_threeWitnessValue_lt_one_5000 :
    657 / 500 - threeWitnessValue < 1 / 5000 := by
  norm_num [threeWitnessValue]

lemma sharpMenuConstant_three_three_bracket :
    threeWitnessValue ≤ sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 ≤ 657 / 500 := by
  constructor
  · exact threeWitnessValue_le_sharpMenuConstant (K := 3) (by norm_num)
  · exact sharpMenuConstant_three_three_le_657_500

end SafeAgents.Rough.Cap3.Below33_25.M9
