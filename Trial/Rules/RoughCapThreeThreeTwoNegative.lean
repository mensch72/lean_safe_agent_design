import Trial.Rules.RoughCapThreeNegativeMassLemmas

/-!
# The exponent-three two-negative cap

If two of three coefficients summing to one are negative, their total
negative mass is the remaining coefficient minus one.  The normalized
upper bound `29 / 25` therefore bounds that mass by `4 / 25`.  With at
most one negative coefficient, the older `32 / 243` bound is stronger.
-/

namespace SafeAgents.Rough.Cap3.ThreeTwoNegative

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.M9MinScale
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.NegativeMassThreeM10

variable {A : Type} [DecidableEq A]

/-- Every exponent-three coefficient on a menu with at most three entries
is at most `29 / 25`.  After removing the selected entry there are at most
two ratios, so the one- and two-ratio certificates suffice. -/
lemma menuCoeff_three_le_29_25 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 3 q a ≤ 29 / 25 := by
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
      (one_ratio_le_29_25 (u := q a / q u) (hratio u (by rw [hu]; simp)))
  · obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 hc
    rw [he]
    simpa only [Finset.sum_pair huv] using
      (two_ratio_le_29_25 (u := q a / q u) (v := q a / q v)
        (hratio u (by rw [he]; simp))
        (hratio v (by rw [he]; simp)))

/-- In the two-negative sign case, the total negative mass is at most
`4 / 25`.  This is the exact rational certificate behind the joint cap. -/
lemma two_negative_mass_le_four_twentyfifths {x y z : ℝ}
    (hsum : x + y + z = 1) (_hx : x < 0) (_hy : y < 0) (_hz : 0 ≤ z)
    (hz_le : z ≤ 29 / 25) : -x + -y ≤ 4 / 25 := by
  nlinarith

/-- In the two-negative sign case, the absolute sum is at most `33 / 25`. -/
lemma abs_sum_three_of_two_negative {x y z : ℝ}
    (hsum : x + y + z = 1) (hx : x < 0) (hy : y < 0) (hz : 0 ≤ z)
    (hz_le : z ≤ 29 / 25) : |x| + |y| + |z| ≤ 33 / 25 := by
  rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonneg hz]
  nlinarith

/-- In the one-negative sign case, the older pointwise negative bound gives
the stronger absolute-sum cap `307 / 243`. -/
lemma abs_sum_three_of_one_negative {x y z : ℝ}
    (hsum : x + y + z = 1) (hx : x < 0) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx_le : -x ≤ 32 / 243) : |x| + |y| + |z| ≤ 307 / 243 := by
  rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonneg hz]
  nlinarith

/-- All eight sign cases for three numbers summing to one. -/
lemma abs_sum_three_le_33_25 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 29 / 25) (hy : y ≤ 29 / 25) (hz : z ≤ 29 / 25)
    (hxneg : -x ≤ 32 / 243) (hyneg : -y ≤ 32 / 243)
    (hzneg : -z ≤ 32 / 243) : |x| + |y| + |z| ≤ 33 / 25 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The joint negative-mass argument gives the exponent-three coefficient
cap `33 / 25` on every nonempty menu with at most three entries. -/
lemma sum_abs_menuCoeff_three_le_33_25 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ 33 / 25 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hupper (a : A) (ha : a ∈ t) : menuCoeff t 3 q a ≤ 29 / 25 :=
    menuCoeff_three_le_29_25 ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 3 q a ≤ 32 / 243 :=
    neg_menuCoeff_three_le ht hq ha₀ hmin ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 3 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_33_25 hsum
      (hupper a (by simp)) (by norm_num : (0 : ℝ) ≤ 29 / 25)
      (by norm_num : (0 : ℝ) ≤ 29 / 25)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 32 / 243)
      (by norm_num : -(0 : ℝ) ≤ 32 / 243)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 3 q a +
        menuCoeff ({a, b} : Finset A) 3 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_33_25 hsum
      (hupper a (by simp)) (hupper b (by simp))
      (by norm_num : (0 : ℝ) ≤ 29 / 25)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 32 / 243)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 3 q a +
        menuCoeff ({a, b, c} : Finset A) 3 q b +
        menuCoeff ({a, b, c} : Finset A) 3 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_33_25 hsum
      (hupper a (by simp)) (hupper b (by simp)) (hupper c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The new cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_three_33_25 :
    MenuMeanBound (Fin 3) 3 3 (33 / 25) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_33_25 ht hcard hq

/-- The same cap is universal over action types. -/
lemma universalMenuBound_three_three_33_25 : UniversalMenuBound 3 3 (33 / 25) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_33_25 ht hcard hq

/-- Consequently the sharp universal constant at exponent three is at most
`33 / 25`. -/
lemma sharpMenuConstant_three_three_le_33_25 :
    sharpMenuConstant 3 3 ≤ 33 / 25 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_three_33_25

/-- The new sharp-constant upper bound is strictly below the old one. -/
lemma sharpMenuConstant_three_three_lt_371_243 :
    sharpMenuConstant 3 3 < 371 / 243 :=
  sharpMenuConstant_three_three_le_33_25.trans_lt (by norm_num)

/-- The exact rational `q = (1, 3, 3)` witness is compatible with the new cap. -/
lemma bridge_witness_coeffSum_lt_33_25 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      SafeAgents.Rough.Cap3.Bridge.bridgeQ a|) < 33 / 25 := by
  rw [SafeAgents.Rough.Cap3.Bridge.bridge_coeffSum]
  norm_num

/-- The new rational cap is strictly below the previous `371 / 243` cap. -/
lemma thirtyThree_twentyfifths_lt_371_243 : (33 / 25 : ℝ) < 371 / 243 := by
  norm_num

end SafeAgents.Rough.Cap3.ThreeTwoNegative
