import Trial.Rules.RoughCapThreeBelow661
import Trial.Rules.RoughCapThreeLowerWitness24

/-!
# A sharper exponent-four cap below `66023 / 50000`

The positive scalar certificate at exponent four is improved from
`116023 / 100000 = 1.16023` to `11602278325 / 10000000000 = 1.1602279`, which is
strictly below the target `1160228 / 1000000 = 1.160228` and within
`6.8e-8` of the true one-variable maximum.

The certificate is the exact weighted sum-of-squares identity

`46409116 t^7 + 83204558 t^4 - 56795442 t^3 + 1602279
  = ∑_{i=0}^3 w_i q_i(t)^2 + t ∑_{i=0}^3 w'_i q'_i(t)^2`

with all `w_i, w'_i > 0` rational (the identity is checked by `ring`; each
summand is nonnegative for `t ≥ 0`).  Propagating through the two-ratio
power-mean reduction and the two-negative sign case gives the
absolute-coefficient cap

`264091133 / 200000000 = 1.3204558`,

which is strictly below `66023 / 50000 = 1.32046` and above the certified
lower witness `LowerWitnessM4.witnessValue4 ≈ 1.3204556649` with bracket
width less than `10⁻⁶`.
-/

namespace SafeAgents.Rough.Cap3.Below66023Tighter

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- Exact cubic-square certificate for the sharper exponent-four scalar polynomial. -/
lemma keyPoly_four_tight11602279_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 46409113300 * t ^ 7 + 83204556650 * t ^ 4 -
      56795443350 * t ^ 3 + 1602278325 := by
  have hcert : 46409113300 * t ^ 7 + 83204556650 * t ^ 4 -
      56795443350 * t ^ 3 + 1602278325 =
      (46409113300 * t ^ 5 +
        (216240002257135229197 / 5000000000) * t ^ 4 +
        (302266528605487377526202399231319 / 10000000000000000000000) * t ^ 3 +
        (254957713284850243851993839231769837054822957 /
          2500000000000000000000000000000000) * t ^ 2 +
        (63357735959614480089511633624002818482135701106724567613 /
          2000000000000000000000000000000000000000000000) * t +
        36901364824611236399423360990546676319685043988337569907103763672551 /
          5000000000000000000000000000000000000000000000000000000000) *
          (t - 465942973009 / 1000000000000) ^ 2 +
        (8263476981273480447590869483720297698357550107348032386564072383410571 /
          10000000000000000000000000000000000000000000000000000000000000000000000) * t +
        1521975055681984047920753618177699232689950761407387439916250814517459721649309369 /
          5000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 46409113300 * t ^ 5 +
      (216240002257135229197 / 5000000000) * t ^ 4 +
      (302266528605487377526202399231319 / 10000000000000000000000) * t ^ 3 +
      (254957713284850243851993839231769837054822957 /
        2500000000000000000000000000000000) * t ^ 2 +
      (63357735959614480089511633624002818482135701106724567613 /
        2000000000000000000000000000000000000000000000) * t +
      36901364824611236399423360990546676319685043988337569907103763672551 /
        5000000000000000000000000000000000000000000000000000000000 := by positivity
  have hprod : 0 ≤ (46409113300 * t ^ 5 +
      (216240002257135229197 / 5000000000) * t ^ 4 +
      (302266528605487377526202399231319 / 10000000000000000000000) * t ^ 3 +
      (254957713284850243851993839231769837054822957 /
        2500000000000000000000000000000000) * t ^ 2 +
      (63357735959614480089511633624002818482135701106724567613 /
        2000000000000000000000000000000000000000000000) * t +
      36901364824611236399423360990546676319685043988337569907103763672551 /
        5000000000000000000000000000000000000000000000000000000000) *
        (t - 465942973009 / 1000000000000) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (8263476981273480447590869483720297698357550107348032386564072383410571 /
        10000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : 0 ≤
      (1521975055681984047920753618177699232689950761407387439916250814517459721649309369 /
        5000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    norm_num
  linarith

/-- Improved one-variable rational inequality at exponent four. -/
lemma normalized_pos_four_le_11602278325_10000000000 {t : ℝ} (ht : 0 ≤ t) :
    4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) ≤
      11602278325 / 10000000000 := by
  have h₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have h₄ : 0 < 1 + 2 * t ^ 4 := by positivity
  have hg : 4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) =
      (4 * (1 + 2 * t ^ 3) - 3 * (1 + 2 * t ^ 4)) /
        ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) := by
    field_simp [h₃.ne', h₄.ne']
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  nlinarith [keyPoly_four_tight11602279_nonneg ht]

/-- The two-term power-mean inequality at exponent four. -/
lemma power_mean_four_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 3 + v ^ 3) ^ 4 ≤ 2 * (u ^ 4 + v ^ 4) ^ 3 := by
  have hfactor : 2 * (u ^ 4 + v ^ 4) ^ 3 - (u ^ 3 + v ^ 3) ^ 4 =
      (u - v) ^ 2 * (u ^ 10 + 2 * u ^ 9 * v + 3 * u ^ 8 * v ^ 2 +
        3 * u ^ 6 * v ^ 4 + 6 * u ^ 5 * v ^ 5 + 3 * u ^ 4 * v ^ 6 +
        3 * u ^ 2 * v ^ 8 + 2 * u * v ^ 9 + v ^ 10) := by
    ring
  have hnonneg : 0 ≤ (u - v) ^ 2 * (u ^ 10 + 2 * u ^ 9 * v +
      3 * u ^ 8 * v ^ 2 + 3 * u ^ 6 * v ^ 4 + 6 * u ^ 5 * v ^ 5 +
      3 * u ^ 4 * v ^ 6 + 3 * u ^ 2 * v ^ 8 + 2 * u * v ^ 9 + v ^ 10) := by
    positivity
  nlinarith

/-- The positive-coefficient estimate from the aggregate power-mean
inequality with the improved constant. -/
lemma ratio_pos_four_le_of_power_mean_tight11602279 {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hpow : X ^ 4 ≤ 2 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ 11602278325 / 10000000000 := by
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
    _ ≤ 11602278325 / 10000000000 := normalized_pos_four_le_11602278325_10000000000 ht

/-- The joint positive-coefficient bound for two nonnegative ratios. -/
lemma two_ratio_pos_four_le_11602278325_10000000000 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 / (1 + (u ^ 4 + v ^ 4)) - 3 / (1 + (u ^ 3 + v ^ 3)) ≤
      11602278325 / 10000000000 := by
  exact ratio_pos_four_le_of_power_mean_tight11602279 (by positivity) (by positivity)
    (power_mean_four_two hu hv)

/-- The same joint bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_four_sum_le_11602278325_10000000000 {A : Type} [DecidableEq A]
    {s : Finset A} (hcard : s.card ≤ 2) {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      11602278325 / 10000000000 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_four_le_11602278325_10000000000
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_four_le_11602278325_10000000000
        (hf x (by simp)) (hf y (by simp)))

variable {A : Type} [DecidableEq A]

/-- Every exponent-four coefficient on a menu of cardinality at most three
has positive part at most `11602278325 / 10000000000`. -/
lemma menuCoeff_four_le_11602278325_10000000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 4 q a ≤ 11602278325 / 10000000000 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_four_sum_le_11602278325_10000000000 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- Exact sign-case arithmetic for three coefficients summing to one with the
improved pointwise bound `11602278325 / 10000000000` and negative-part bound
`3 / 28`.  Two negative coefficients give
`2 * (11602278325 / 10000000000) - 1 = 264091133 / 200000000`. -/
lemma abs_sum_three_le_264091133_200000000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 11602278325 / 10000000000) (hy : y ≤ 11602278325 / 10000000000)
    (hz : z ≤ 11602278325 / 10000000000)
    (hxneg : -x ≤ 3 / 28) (hyneg : -y ≤ 3 / 28) (hzneg : -z ≤ 3 / 28) :
    |x| + |y| + |z| ≤ 264091133 / 200000000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The improved global exponent-four absolute-coefficient cap
`264091133 / 200000000 = 1.3204558`, strictly below `66023 / 50000`. -/
lemma sum_abs_menuCoeff_four_le_264091133_200000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 264091133 / 200000000 := by
  classical
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 4 q a ≤ 3 / 28 :=
    SafeAgents.Rough.Cap3.ExponentFourTight.neg_menuCoeff_four_le_three_twentyEighth
      ht hcard hq ha
  have hpos (a : A) (ha : a ∈ t) :
      menuCoeff t 4 q a ≤ 11602278325 / 10000000000 :=
    menuCoeff_four_le_11602278325_10000000000 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 4 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_264091133_200000000 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 11602278325 / 10000000000)
      (by norm_num : (0 : ℝ) ≤ 11602278325 / 10000000000)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 3 / 28)
      (by norm_num : -(0 : ℝ) ≤ 3 / 28)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 4 q a +
        menuCoeff ({a, b} : Finset A) 4 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_264091133_200000000 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 11602278325 / 10000000000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 3 / 28)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 4 q a +
        menuCoeff ({a, b, c} : Finset A) 4 q b +
        menuCoeff ({a, b, c} : Finset A) 4 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_264091133_200000000 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The improved cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_four_264091133_200000000 :
    MenuMeanBound (Fin 3) 3 4 (264091133 / 200000000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_264091133_200000000 ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_three_four_264091133_200000000 :
    UniversalMenuBound 3 4 (264091133 / 200000000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_264091133_200000000 ht hcard hq

/-- The sharp universal exponent-four constant is at most
`264091133 / 200000000`. -/
lemma sharpMenuConstant_three_four_le_264091133_200000000 :
    sharpMenuConstant 3 4 ≤ 264091133 / 200000000 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_four_264091133_200000000

/-- The new positive certificate is strictly below the requested target
`1160228 / 1000000`. -/
lemma normalized_pos_four_target_lt : (11602278325 / 10000000000 : ℝ) < 1160228 / 1000000 := by
  norm_num

/-- The new coefficient cap is strictly below the previous `66023 / 50000`
cap. -/
lemma cap_264091133_200000000_lt_66023_50000 :
    (264091133 / 200000000 : ℝ) < 66023 / 50000 := by
  norm_num

/-- Strict improvement over the previous best exponent-four cap. -/
lemma sharpMenuConstant_three_four_lt_66023_50000 :
    sharpMenuConstant 3 4 < 66023 / 50000 :=
  sharpMenuConstant_three_four_le_264091133_200000000.trans_lt
    cap_264091133_200000000_lt_66023_50000

/-- The exact improved lower witness lies strictly below the new cap. -/
lemma witnessValue4_lt_264091133_200000000 :
    SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 < 264091133 / 200000000 := by
  norm_num [SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4]

/-- A tight exact rational bracket for the budget-three exponent-four
constant. -/
theorem sharpMenuConstant_three_four_bracket_264091133_200000000 :
    SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 ≤ sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 ≤ 264091133 / 200000000 := by
  constructor
  · exact SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4_le_sharpMenuConstant
      (by norm_num)
  · exact sharpMenuConstant_three_four_le_264091133_200000000

/-- The bracket width is below `10⁻⁶`. -/
lemma bracket_264091133_200000000_width_lt :
    (264091133 / 200000000 : ℝ) -
      SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 < 1 / 1000000 := by
  norm_num [SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4]

/-- The bracket width is below `2e-7`, i.e. `1 / 5000000`. -/
lemma bracket_264091133_200000000_width_lt_two_e7 :
    (264091133 / 200000000 : ℝ) -
      SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 < 1 / 5000000 := by
  norm_num [SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4]

/-- A nonvacuous exact rational evaluation of the scalar certificate. -/
lemma normalized_pos_four_certificate_half_tight11602279 :
    4 / (1 + 2 * (1 / 2 : ℝ) ^ 4) - 3 / (1 + 2 * (1 / 2 : ℝ) ^ 3) =
      52 / 45 := by
  norm_num

lemma bracket_264091133_200000000_width_lt_one_e9 :
    (264091133 / 200000000 : ℝ) -
      SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4 < 1 / 1000000000 := by
  norm_num [SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4]

end SafeAgents.Rough.Cap3.Below66023Tighter
