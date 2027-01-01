import Trial.Rules.RoughCapThreeBelowCardSix
import Trial.Rules.RoughCapThreeBelowCardFive
import Trial.Rules.RoughCapThreeBelow661
import Trial.Rules.RoughCapThreeBelow258007
import Trial.Rules.RoughCapThreeBelow328467
import Trial.Rules.RoughCapThreeHigherExponentWitness
import Trial.Rules.RoughCapThreeExponentBounds

/-!
# Tight global brackets for the three-action tilt at exponents four, five and six

This file records sharpened rational brackets and the strict exponent ordering
chain for `sharpMenuConstant 3 s` at `s = 2,3,4,5,6`.

The main new certificate is an exact rational nonnegative certificate for
`28 t^11 + 74 t^6 - 58 t^5 + 1` on `t ≥ 0`, proving the exponent-six positive
coefficient bound `7 / 6`.  Combined with the existing negative-part bound
`(5 / 6)^11 ≤ 1 / 6`, sign-case arithmetic gives the exponent-six cap `4 / 3`.
This makes the exponent-six bracket narrow enough (`< 1 / 100`) to meet the
global bracket targets, while the exponent-four and exponent-five brackets have
widths `< 1 / 100000` and `< 1 / 1000` respectively.
-/

namespace SafeAgents.Rough.Cap3.Brackets456M1

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.BelowCardSix.M9

/-! ## A sharper exponent-six positive certificate -/

/-- Exact rational certificate for the exponent-six positive scalar polynomial
`28 t^11 + 74 t^6 - 58 t^5 + 1` on `t ≥ 0`.  Each summand is a nonnegative
rational weight times a square plus a positive residual, multiplied by `t^k`. -/
lemma keyPoly_six_seven_sixths_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 28 * t ^ 11 + 74 * t ^ 6 - 58 * t ^ 5 + 1 := by
  have hcert : 28 * t ^ 11 + 74 * t ^ 6 - 58 * t ^ 5 + 1 =
      ((129 / 50 : ℝ) * (t - 107 / 172) ^ 2 + 53 / 34400) +
      t * ((819 / 100 : ℝ) * (t - 512 / 819) ^ 2 + 151 / 16380) +
      t ^ 2 * ((1961 / 100 : ℝ) * (t - 1225 / 1961) ^ 2 + 1501 / 196100) +
      t ^ 3 * ((224 / 5 : ℝ) * (t - 5403 / 8960) ^ 2 + 35111 / 1792000) +
      t ^ 4 * ((4429 / 50 : ℝ) * (t - 11043 / 17716) ^ 2 + 1819 / 708640) +
      t ^ 5 * ((1967 / 100 : ℝ) * (t - 349 / 562) ^ 2 + 1001 / 22480) +
      t ^ 6 * ((2533 / 100 : ℝ) * (t - 1575 / 2533) ^ 2 + 719 / 12665) +
      t ^ 7 * ((307 / 10 : ℝ) * (t - 3797 / 6140) ^ 2 + 110031 / 1228000) +
      t ^ 8 * ((667 / 20 : ℝ) * (t - 2042 / 3335) ^ 2 + 11419 / 83375) +
      t ^ 9 * ((28 : ℝ) * (t - 667 / 1120) ^ 2 + 9383 / 44800) := by
    ring
  rw [hcert]
  positivity

/-- The refined exponent-six positive scalar inequality
`6 / (1 + 2 t^6) - 5 / (1 + 2 t^5) ≤ 7 / 6` for `t ≥ 0`. -/
lemma normalized_pos_six_le_seven_sixths {t : ℝ} (ht : 0 ≤ t) :
    6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) ≤ 7 / 6 := by
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have h₆ : 0 < 1 + 2 * t ^ 6 := by positivity
  have hg : 6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) =
      (1 + 12 * t ^ 5 - 10 * t ^ 6) /
        ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) := by
    field_simp [h₅.ne', h₆.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have h := keyPoly_six_seven_sixths_nonneg ht
  have hid : (7 / 6 : ℝ) * ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
      (1 + 12 * t ^ 5 - 10 * t ^ 6) =
      (28 * t ^ 11 + 74 * t ^ 6 - 58 * t ^ 5 + 1) / 6 := by
    ring
  have hnonneg : 0 ≤ (7 / 6 : ℝ) * ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
      (1 + 12 * t ^ 5 - 10 * t ^ 6) := by
    rw [hid]
    exact div_nonneg h (by norm_num)
  linarith

/-- The positive-coefficient estimate from the aggregate power-mean inequality
with constant `7 / 6`. -/
lemma ratio_pos_six_le_of_power_mean_seven_sixths {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 2 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ 7 / 6 := by
  let t : ℝ := (X / 2) ^ ((5 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht5 : t ^ 5 = X / 2 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 2 * t ^ 5 = X := by rw [ht5]; ring
  have hpow' : (2 * t ^ 5) ^ 6 ≤ 2 * Y ^ 5 := by rwa [htX]
  have hfifth : (2 * t ^ 6) ^ 5 ≤ Y ^ 5 := by
    calc
      (2 * t ^ 6) ^ 5 = (2 * t ^ 5) ^ 6 / 2 := by ring
      _ ≤ Y ^ 5 := by linarith
  have htY : 2 * t ^ 6 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2 * t ^ 6) hY
      (by norm_num : 5 ≠ 0)).mp hfifth
  have hcompare : 6 / (1 + Y) ≤ 6 / (1 + 2 * t ^ 6) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    6 / (1 + Y) - 5 / (1 + X) ≤ 6 / (1 + 2 * t ^ 6) - 5 / (1 + X) :=
      sub_le_sub_right hcompare _
    _ = 6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) := by rw [htX]
    _ ≤ 7 / 6 := normalized_pos_six_le_seven_sixths ht

/-- The joint positive-coefficient bound for two nonnegative ratios at exponent
six with constant `7 / 6`. -/
lemma two_ratio_pos_six_le_seven_sixths {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    6 / (1 + (u ^ 6 + v ^ 6)) - 5 / (1 + (u ^ 5 + v ^ 5)) ≤ 7 / 6 := by
  exact ratio_pos_six_le_of_power_mean_seven_sixths (by positivity) (by positivity)
    (SafeAgents.Rough.Cap3.BelowCardSix.M9.power_mean_six_two hu hv)

variable {A : Type} [DecidableEq A]

/-- The same joint bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_six_sum_le_seven_sixths {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ 7 / 6 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_six_le_seven_sixths
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_six_le_seven_sixths
        (hf x (by simp)) (hf y (by simp)))

/-- Every exponent-six coefficient on a menu of cardinality at most three has
positive part at most `7 / 6`. -/
lemma menuCoeff_six_le_seven_sixths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 6 q a ≤ 7 / 6 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_six_sum_le_seven_sixths hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- Every exponent-six coefficient on a menu of cardinality at most three has
negative part at most `1 / 6`. -/
lemma neg_menuCoeff_six_le_one_sixth {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 6 q a ≤ 1 / 6 := by
  have h0 := SafeAgents.Rough.Cap3.BelowCardSix.M9.neg_menuCoeff_six_le
    ht hq ha₀ hmin ha
  have h1 : (5 / 6 : ℝ) ^ 11 ≤ 1 / 6 := by norm_num
  exact h0.trans h1

/-- Exact sign-case arithmetic for three coefficients summing to one with
positive bound `7 / 6` and negative-part bound `1 / 6`, yielding `4 / 3`. -/
lemma abs_sum_three_le_four_thirds {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 7 / 6) (hy : y ≤ 7 / 6) (hz : z ≤ 7 / 6)
    (hxneg : -x ≤ 1 / 6) (hyneg : -y ≤ 1 / 6) (hzneg : -z ≤ 1 / 6) :
    |x| + |y| + |z| ≤ 4 / 3 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The refined exponent-six absolute-coefficient cap `4 / 3`. -/
lemma sum_abs_menuCoeff_six_le_four_thirds {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ 4 / 3 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hupper (a : A) (ha : a ∈ t) : menuCoeff t 6 q a ≤ 7 / 6 :=
    menuCoeff_six_le_seven_sixths ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 6 q a ≤ 1 / 6 :=
    neg_menuCoeff_six_le_one_sixth ht hq ha₀ hmin ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 6 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_four_thirds hsum
      (hupper a (by simp)) (by norm_num : (0 : ℝ) ≤ 7 / 6)
      (by norm_num : (0 : ℝ) ≤ 7 / 6)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 1 / 6)
      (by norm_num : -(0 : ℝ) ≤ 1 / 6)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 6 q a +
        menuCoeff ({a, b} : Finset A) 6 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_four_thirds hsum
      (hupper a (by simp)) (hupper b (by simp))
      (by norm_num : (0 : ℝ) ≤ 7 / 6)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 1 / 6)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 6 q a +
        menuCoeff ({a, b, c} : Finset A) 6 q b +
        menuCoeff ({a, b, c} : Finset A) 6 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_four_thirds hsum
      (hupper a (by simp)) (hupper b (by simp)) (hupper c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The refined exponent-six cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_six_four_thirds :
    MenuMeanBound (Fin 3) 3 6 (4 / 3) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_four_thirds ht hcard hq

/-- The refined exponent-six cap is universal over action types. -/
lemma universalMenuBound_three_six_four_thirds :
    UniversalMenuBound 3 6 (4 / 3) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_four_thirds ht hcard hq

/-- The sharp universal exponent-six constant is at most `4 / 3`. -/
lemma sharpMenuConstant_three_six_le_four_thirds :
    sharpMenuConstant 3 6 ≤ 4 / 3 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_six_four_thirds

/-! ## Rational brackets at exponents four, five and six -/

/-- Exact rational lower endpoint at exponent four. -/
lemma lower_four_le_sharpMenuConstant :
    (17748327501991 / 13441062878553 : ℝ) ≤ sharpMenuConstant 3 4 :=
  SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_four_88_41 (by norm_num)

/-- Exact rational upper endpoint at exponent four. -/
lemma sharpMenuConstant_le_upper_four :
    sharpMenuConstant 3 4 ≤ 66023 / 50000 :=
  SafeAgents.Rough.Cap3.Below661.sharpMenuConstant_three_four_le_66023_50000

/-- Exact rational lower endpoint at exponent five. -/
lemma lower_five_le_sharpMenuConstant :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 3 5 :=
  SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num)

/-- Exact rational upper endpoint at exponent five. -/
lemma sharpMenuConstant_le_upper_five :
    sharpMenuConstant 3 5 ≤ 331 / 250 :=
  SafeAgents.Rough.Cap3.BelowCardFive.M8.sharpMenuConstant_three_five_le_331_250

/-- Exact rational lower endpoint at exponent six. -/
lemma lower_six_le_sharpMenuConstant :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤ sharpMenuConstant 3 6 :=
  SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_six_86_53 (by norm_num)

/-- Exact rational upper endpoint at exponent six. -/
lemma sharpMenuConstant_le_upper_six :
    sharpMenuConstant 3 6 ≤ 4 / 3 :=
  sharpMenuConstant_three_six_le_four_thirds

/-- Width of the exponent-four bracket is below `10⁻⁵`. -/
lemma width_four_lt_one_100000 :
    (66023 / 50000 : ℝ) -
        17748327501991 / 13441062878553 < 1 / 100000 := by
  norm_num

/-- Width of the exponent-five bracket is below `10⁻³`. -/
lemma width_five_lt_one_1000 :
    (331 / 250 : ℝ) -
        646771187982277 / 488804488366149 < 1 / 1000 := by
  norm_num

/-- Width of the exponent-six bracket is below `10⁻²`. -/
lemma width_six_lt_one_100 :
    (4 / 3 : ℝ) -
        274531713646811042593 / 207265033075978544319 < 1 / 100 := by
  norm_num

/-- Tight rational bracket at exponent four, with its width certificate and
the packaged finite menu-mean bound. -/
theorem tight_bracket_exponent_four :
    (17748327501991 / 13441062878553 : ℝ) ≤ sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 ≤ 66023 / 50000 ∧
      (66023 / 50000 : ℝ) - 17748327501991 / 13441062878553 < 1 / 100000 ∧
      MenuMeanBound (Fin 3) 3 4 (66023 / 50000) := by
  refine ⟨lower_four_le_sharpMenuConstant, sharpMenuConstant_le_upper_four,
    width_four_lt_one_100000, ?_⟩
  exact SafeAgents.Rough.Cap3.Below661.menuMeanBound_fin_three_four_66023_50000

/-- Tight rational bracket at exponent five, with its width certificate and
the packaged finite menu-mean bound. -/
theorem tight_bracket_exponent_five :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 ≤ 331 / 250 ∧
      (331 / 250 : ℝ) - 646771187982277 / 488804488366149 < 1 / 1000 ∧
      MenuMeanBound (Fin 3) 3 5 (331 / 250) := by
  refine ⟨lower_five_le_sharpMenuConstant, sharpMenuConstant_le_upper_five,
    width_five_lt_one_1000, ?_⟩
  exact SafeAgents.Rough.Cap3.BelowCardFive.M8.menuMeanBound_fin_three_five_331_250

/-- Tight rational bracket at exponent six, with its width certificate and
the packaged finite menu-mean bound. -/
theorem tight_bracket_exponent_six :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤ sharpMenuConstant 3 6 ∧
      sharpMenuConstant 3 6 ≤ 4 / 3 ∧
      (4 / 3 : ℝ) - 274531713646811042593 / 207265033075978544319 < 1 / 100 ∧
      MenuMeanBound (Fin 3) 3 6 (4 / 3) := by
  refine ⟨lower_six_le_sharpMenuConstant, sharpMenuConstant_le_upper_six,
    width_six_lt_one_100, ?_⟩
  exact menuMeanBound_fin_three_six_four_thirds

/-- The three brackets packaged together. -/
theorem tight_brackets_four_five_six :
    ((17748327501991 / 13441062878553 : ℝ) ≤ sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 ≤ 66023 / 50000 ∧
      (66023 / 50000 : ℝ) - 17748327501991 / 13441062878553 < 1 / 100000) ∧
    ((646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 ≤ 331 / 250 ∧
      (331 / 250 : ℝ) - 646771187982277 / 488804488366149 < 1 / 1000) ∧
    ((274531713646811042593 / 207265033075978544319 : ℝ) ≤ sharpMenuConstant 3 6 ∧
      sharpMenuConstant 3 6 ≤ 4 / 3 ∧
      (4 / 3 : ℝ) - 274531713646811042593 / 207265033075978544319 < 1 / 100) := by
  refine ⟨⟨lower_four_le_sharpMenuConstant, sharpMenuConstant_le_upper_four,
      width_four_lt_one_100000⟩,
    ⟨lower_five_le_sharpMenuConstant, sharpMenuConstant_le_upper_five,
      width_five_lt_one_1000⟩,
    ⟨lower_six_le_sharpMenuConstant, sharpMenuConstant_le_upper_six,
      width_six_lt_one_100⟩⟩

/-! ## Strict ordering chain across exponents two through six -/

/-- The exponent-two sharp constant is strictly below the exponent-three sharp
constant. -/
theorem sharpMenuConstant_three_two_lt_three :
    sharpMenuConstant 3 2 < sharpMenuConstant 3 3 := by
  have hU : sharpMenuConstant 3 2 ≤ 12900353639 / 10000000000 :=
    SafeAgents.Rough.Cap3.Below258007.sharpMenuConstant_three_two_le_12900353639_10000000000
  have hL : (419 / 319 : ℝ) ≤ sharpMenuConstant 3 3 :=
    SafeAgents.Rough.Cap3.ExponentBounds.lowerBound_three (by norm_num)
  have hgap : (12900353639 / 10000000000 : ℝ) < 419 / 319 := by norm_num
  exact lt_of_le_of_lt hU (hgap.trans_le hL)

/-- The exponent-three sharp constant is strictly below the exponent-four sharp
constant. -/
theorem sharpMenuConstant_three_three_lt_four :
    sharpMenuConstant 3 3 < sharpMenuConstant 3 4 := by
  have hU : sharpMenuConstant 3 3 ≤ 3284668193 / 2500000000 :=
    SafeAgents.Rough.Cap3.Below328467.sharpMenuConstant_three_three_le_3284668193_2500000000
  have hL : (17748327501991 / 13441062878553 : ℝ) ≤ sharpMenuConstant 3 4 :=
    lower_four_le_sharpMenuConstant
  have hgap : (3284668193 / 2500000000 : ℝ) <
      17748327501991 / 13441062878553 := by norm_num
  exact lt_of_le_of_lt hU (hgap.trans_le hL)

/-- The exponent-four sharp constant is strictly below the exponent-five sharp
constant. -/
theorem sharpMenuConstant_three_four_lt_five :
    sharpMenuConstant 3 4 < sharpMenuConstant 3 5 := by
  have hU : sharpMenuConstant 3 4 ≤ 66023 / 50000 := sharpMenuConstant_le_upper_four
  have hL : (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 3 5 :=
    lower_five_le_sharpMenuConstant
  have hgap : (66023 / 50000 : ℝ) < 646771187982277 / 488804488366149 := by
    norm_num
  exact lt_of_le_of_lt hU (hgap.trans_le hL)

/-- The exponent-five sharp constant is strictly below the exponent-six sharp
constant. -/
theorem sharpMenuConstant_three_five_lt_six :
    sharpMenuConstant 3 5 < sharpMenuConstant 3 6 := by
  have hU : sharpMenuConstant 3 5 ≤ 331 / 250 := sharpMenuConstant_le_upper_five
  have hL : (274531713646811042593 / 207265033075978544319 : ℝ) ≤
      sharpMenuConstant 3 6 := lower_six_le_sharpMenuConstant
  have hgap : (331 / 250 : ℝ) <
      274531713646811042593 / 207265033075978544319 := by norm_num
  exact lt_of_le_of_lt hU (hgap.trans_le hL)

/-- The complete strict ordering chain of the budget-three sharp constants at
exponents two through six. -/
theorem sharpMenuConstant_three_strict_chain :
    sharpMenuConstant 3 2 < sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 < sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 < sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 < sharpMenuConstant 3 6 := by
  exact ⟨sharpMenuConstant_three_two_lt_three,
    sharpMenuConstant_three_three_lt_four,
    sharpMenuConstant_three_four_lt_five,
    sharpMenuConstant_three_five_lt_six⟩

/-- An exact rational evaluation certifying usefulness of the new exponent-six
scalar certificate at `t = 1 / 2`. -/
lemma normalized_pos_six_certificate_half :
    6 / (1 + 2 * (1 / 2 : ℝ) ^ 6) - 5 / (1 + 2 * (1 / 2 : ℝ) ^ 5) =
      208 / 187 := by
  norm_num

end SafeAgents.Rough.Cap3.Brackets456M1
