import Trial.Rules.RoughCapThreeGlobalFourCap
import Trial.Rules.RoughCapThreeBelowTenSevenths
import Trial.Rules.RoughCapThreeLowerWitness24

/-!
# A sharper exponent-four positive certificate and cap

The two-ratio power-mean reduction leaves the scalar function
`4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3)`.  The exact weighted
sum-of-squares identity below bounds it by `4641 / 4000 = 1.16025`.
Combined with the proved negative-part bound `107 / 1000`, the sign-case
argument gives the absolute-coefficient cap `2641 / 2000 = 1.3205`, strictly
below `661 / 500`.
-/

namespace SafeAgents.Rough.Cap3.Below661.M10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- The exact rational weighted-SOS certificate for the refined scalar
positive-coefficient bound.  Every outer coefficient is positive, and every
factor multiplied by `t` is nonnegative on `t ≥ 0`. -/
lemma keyPoly_four_pos_nonneg_4641_4000 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (4641 / 4000 : ℝ) * ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) - (4 * (1 + 2 * t ^ 3) - 3 * (1 + 2 * t ^ 4)) := by
  have hcert : (4641 / 4000 : ℝ) * ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) - (4 * (1 + 2 * t ^ 3) - 3 * (1 + 2 * t ^ 4)) =
      (641 / 4000 : ℝ) * (1 + (-5957 / 3205 : ℝ) * t + (13 / 3205 : ℝ) * t ^ 2 + (-4271 / 3205 : ℝ) * t ^ 3) ^ 2 +
      (63247381 / 64100000 : ℝ) * (t + (-141192549 / 63247381 : ℝ) * t ^ 2 + (11767703 / 63247381 : ℝ) * t ^ 3) ^ 2 +
      (17886321677 / 79059226250 : ℝ) * (t ^ 2 + (-613948150539 / 286181146832 : ℝ) * t ^ 3) ^ 2 +
      (5307663815403 / 5723622936640000 : ℝ) * (t ^ 3) ^ 2 +
      t * ((5957 / 10000 : ℝ) * (1 + (-7708 / 5957 : ℝ) * t + (-10642 / 5957 : ℝ) * t ^ 2 + (-545 / 5957 : ℝ) * t ^ 3) ^ 2) +
      t * ((8531351 / 29785000 : ℝ) * (t + (-18735411 / 17062702 : ℝ) * t ^ 2 + (-19179149 / 8531351 : ℝ) * t ^ 3) ^ 2) +
      t * ((118141404521 / 170627020000 : ℝ) * (t ^ 2 + (-253356852753 / 118141404521 : ℝ) * t ^ 3) ^ 2) +
      t * ((9738009322199 / 2362828090420000 : ℝ) * (t ^ 3) ^ 2) := by
    ring
  rw [hcert]
  positivity

/-- The refined scalar positive-coefficient bound after the two-ratio
power-mean reduction. -/
lemma normalized_pos_four_le_4641_4000 {t : ℝ} (ht : 0 ≤ t) :
    4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) ≤ 4641 / 4000 := by
  have h₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have h₄ : 0 < 1 + 2 * t ^ 4 := by positivity
  have hg : 4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) =
      (4 * (1 + 2 * t ^ 3) - 3 * (1 + 2 * t ^ 4)) /
        ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) := by
    field_simp [h₃.ne', h₄.ne']
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  have h := keyPoly_four_pos_nonneg_4641_4000 ht
  linarith

/-- The positive-coefficient estimate from the aggregate power-mean
inequality, using the refined scalar certificate. -/
lemma ratio_pos_four_le_of_power_mean_4641_4000 {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hpow : X ^ 4 ≤ 2 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ 4641 / 4000 := by
  let t : ℝ := (X / 2) ^ ((3 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht3 : t ^ 3 = X / 2 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 2 * t ^ 3 = X := by rw [ht3]; ring
  have hpow' : (2 * t ^ 3) ^ 4 ≤ 2 * Y ^ 3 := by rwa [htX]
  have hcube : (2 * t ^ 4) ^ 3 ≤ Y ^ 3 := by
    nlinarith
  have htY : 2 * t ^ 4 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2 * t ^ 4) hY
      (by norm_num : 3 ≠ 0)).mp hcube
  have hcompare : 4 / (1 + Y) ≤ 4 / (1 + 2 * t ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    4 / (1 + Y) - 3 / (1 + X) ≤ 4 / (1 + 2 * t ^ 4) - 3 / (1 + X) :=
      sub_le_sub_right hcompare _
    _ = 4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) := by rw [htX]
    _ ≤ 4641 / 4000 := normalized_pos_four_le_4641_4000 ht

/-- The joint refined positive-coefficient bound for two nonnegative ratios. -/
lemma two_ratio_pos_four_le_4641_4000 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 / (1 + (u ^ 4 + v ^ 4)) - 3 / (1 + (u ^ 3 + v ^ 3)) ≤
      4641 / 4000 := by
  exact ratio_pos_four_le_of_power_mean_4641_4000 (by positivity) (by positivity)
    (SafeAgents.Rough.Cap3.GlobalFourCap.M8.power_mean_four_two hu hv)

/-- The refined joint bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_four_sum_le_4641_4000 {A : Type} [DecidableEq A]
    {s : Finset A} (hcard : s.card ≤ 2) {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      4641 / 4000 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_four_le_4641_4000
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_four_le_4641_4000
        (hf x (by simp)) (hf y (by simp)))

variable {A : Type} [DecidableEq A]

/-- Every exponent-four coefficient on a menu of cardinality at most three
has positive part at most `4641 / 4000`. -/
lemma menuCoeff_four_le_4641_4000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 4 q a ≤ 4641 / 4000 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_four_sum_le_4641_4000 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- Exact sign-case arithmetic for three coefficients summing to one.  The
positive bound gives `2 * (4641 / 4000) - 1 = 2641 / 2000` in the
two-negative case; the negative bound controls the other sign cases. -/
lemma abs_sum_three_le_2641_2000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 4641 / 4000) (hy : y ≤ 4641 / 4000) (hz : z ≤ 4641 / 4000)
    (hxneg : -x ≤ 107 / 1000) (hyneg : -y ≤ 107 / 1000)
    (hzneg : -z ≤ 107 / 1000) :
    |x| + |y| + |z| ≤ 2641 / 2000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The refined global exponent-four absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_four_le_2641_2000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 2641 / 2000 := by
  classical
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 4 q a ≤ 107 / 1000 :=
    SafeAgents.Rough.Cap3.BelowTenSevenths.M9.neg_menuCoeff_four_le_107_1000
      ht hcard hq ha
  have hpos (a : A) (ha : a ∈ t) : menuCoeff t 4 q a ≤ 4641 / 4000 :=
    menuCoeff_four_le_4641_4000 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 4 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_2641_2000 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 4641 / 4000)
      (by norm_num : (0 : ℝ) ≤ 4641 / 4000)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 107 / 1000)
      (by norm_num : -(0 : ℝ) ≤ 107 / 1000)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 4 q a +
        menuCoeff ({a, b} : Finset A) 4 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_2641_2000 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 4641 / 4000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 107 / 1000)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 4 q a +
        menuCoeff ({a, b, c} : Finset A) 4 q b +
        menuCoeff ({a, b, c} : Finset A) 4 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_2641_2000 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The refined cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_four_2641_2000 :
    MenuMeanBound (Fin 3) 3 4 (2641 / 2000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_2641_2000 ht hcard hq

/-- The refined cap uniformly over all action types. -/
lemma universalMenuBound_three_four_2641_2000 :
    UniversalMenuBound 3 4 (2641 / 2000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_2641_2000 ht hcard hq

/-- The sharp universal exponent-four constant is at most `2641 / 2000`. -/
lemma sharpMenuConstant_three_four_le_2641_2000 :
    sharpMenuConstant 3 4 ≤ 2641 / 2000 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_four_2641_2000

lemma cap_2641_2000_lt_661_500 : (2641 / 2000 : ℝ) < 661 / 500 := by
  norm_num

lemma sharpMenuConstant_three_four_lt_661_500 :
    sharpMenuConstant 3 4 < 661 / 500 :=
  sharpMenuConstant_three_four_le_2641_2000.trans_lt cap_2641_2000_lt_661_500

/-- The exact improved lower witness lies strictly below the new cap. -/
lemma witnessValue4_lt_2641_2000 :
    SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 < 2641 / 2000 := by
  norm_num [SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4]

/-- A tight exact rational bracket for the budget-three exponent-four constant. -/
theorem sharpMenuConstant_three_four_bracket_2641_2000 :
    SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 ≤ sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 ≤ 2641 / 2000 := by
  constructor
  · exact SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4_le_sharpMenuConstant
      (by norm_num)
  · exact sharpMenuConstant_three_four_le_2641_2000

lemma bracket_2641_2000_width_lt : 
    (2641 / 2000 : ℝ) - SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 <
      1 / 20000 := by
  norm_num [SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4]

end SafeAgents.Rough.Cap3.Below661.M10
