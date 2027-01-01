import Trial.Rules.RoughCapThreeBelowCardSix

/-!
# A sharper exponent-six positive certificate

The exact rational Gram/SOS certificate below proves the scalar bound
`11623 / 10000`, improving the previous positive bound `6 / 5`.
-/

namespace SafeAgents.Rough.Cap3.BelowSevenFifths.PositiveSOS.M10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.BelowCardSix.M9

/-- Exact rational sum-of-squares certificate for the improved degree-eleven
positive-coefficient polynomial. -/
lemma keyPoly_six_pos_11623_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 46492 * t ^ 11 + 123246 * t ^ 6 - 96754 * t ^ 5 + 1623 := by
  have hcert : 46492 * t ^ 11 + 123246 * t ^ 6 - 96754 * t ^ 5 + 1623 =
            (14336 : ℝ) * (t + (-55 / 256 : ℝ) * 1 + (1835 / 3584 : ℝ) * t ^ 5 + (-1389 / 3584 : ℝ) * t ^ 3 + (-13017 / 14336 : ℝ) * t ^ 4 + (-2125 / 3584 : ℝ) * t ^ 2) ^ 2 +
      (30761 / 32 : ℝ) * (1 + (-49507 / 61522 : ℝ) * t ^ 5 + (22613 / 61522 : ℝ) * t ^ 3 + (-314399 / 246088 : ℝ) * t ^ 4 + (-134411 / 61522 : ℝ) * t ^ 2) ^ 2 +
      (9909744839 / 861308 : ℝ) * (t ^ 5 + (-2154144954 / 9909744839 : ℝ) * t ^ 3 + (-1068107209 / 9909744839 : ℝ) * t ^ 4 + (-587873458 / 9909744839 : ℝ) * t ^ 2) ^ 2 +
      (1599560015559033 / 39638979356 : ℝ) * (t ^ 3 + (-395965631614259 / 2132746687412044 : ℝ) * t ^ 4 + (-873114052587001 / 1599560015559033 : ℝ) * t ^ 2) ^ 2 +
      (22826765812948215021 / 2132746687412044 : ℝ) * (t ^ 4 + (-8672035697152371179 / 22826765812948215021 : ℝ) * t ^ 2) ^ 2 +
      (223879684897046995181 / 91307063251792860084 : ℝ) * (t ^ 2) ^ 2 +
      t * (
      (6160 : ℝ) * (1 + (-223 / 1540 : ℝ) * t ^ 3 + (-1549 / 1540 : ℝ) * t ^ 4 + (-3447 / 3080 : ℝ) * t + (-351 / 770 : ℝ) * t ^ 2 + (2901 / 6160 : ℝ) * t ^ 5) ^ 2 +
      (10846156 / 385 : ℝ) * (t ^ 3 + (-19661 / 117893 : ℝ) * t ^ 4 + (-11731941 / 21692312 : ℝ) * t + (944346 / 2711539 : ℝ) * t ^ 2 + (-4371937 / 43384624 : ℝ) * t ^ 5) ^ 2 +
      (1572134898 / 117893 : ℝ) * (t ^ 4 + (-23533988 / 786067449 : ℝ) * t + (-184512370 / 786067449 : ℝ) * t ^ 2 + (-216077923 / 524044966 : ℝ) * t ^ 5) ^ 2 +
      (1028157721637383 / 289272821232 : ℝ) * (t + (-1350895725275872 / 1028157721637383 : ℝ) * t ^ 2 + (-2712414246764517 / 2056315443274766 : ℝ) * t ^ 5) ^ 2 +
      (2049501855670825867 / 1028157721637383 : ℝ) * (t ^ 2 + (-8756342502420718023 / 2049501855670825867 : ℝ) * t ^ 5) ^ 2 +
      (4226289842126265996 / 2049501855670825867 : ℝ) * (t ^ 5) ^ 2
      ) := by
    ring
  rw [hcert]
  positivity

/-- The improved one-variable positive-coefficient inequality at exponent six. -/
lemma normalized_pos_six_le_11623_10000 {t : ℝ} (ht : 0 ≤ t) :
    6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) ≤ 11623 / 10000 := by
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have h₆ : 0 < 1 + 2 * t ^ 6 := by positivity
  have hg : 6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) =
      (1 + 12 * t ^ 5 - 10 * t ^ 6) /
        ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) := by
    field_simp [h₅.ne', h₆.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have h := keyPoly_six_pos_11623_nonneg ht
  have hid : (11623 / 10000 : ℝ) *
      ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
      (1 + 12 * t ^ 5 - 10 * t ^ 6) =
      (46492 * t ^ 11 + 123246 * t ^ 6 - 96754 * t ^ 5 + 1623) / 10000 := by
    ring
  have hnonneg : 0 ≤ (11623 / 10000 : ℝ) *
      ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
      (1 + 12 * t ^ 5 - 10 * t ^ 6) := by
    rw [hid]
    exact div_nonneg h (by norm_num)
  linarith

/-- The improved positive estimate from the aggregate power-mean inequality. -/
lemma ratio_pos_six_le_of_power_mean_11623 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 2 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ 11623 / 10000 := by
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
    _ ≤ 11623 / 10000 := normalized_pos_six_le_11623_10000 ht

/-- The improved joint positive-coefficient bound for two nonnegative ratios. -/
lemma two_ratio_pos_six_le_11623_10000 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    6 / (1 + (u ^ 6 + v ^ 6)) - 5 / (1 + (u ^ 5 + v ^ 5)) ≤
      11623 / 10000 := by
  exact ratio_pos_six_le_of_power_mean_11623 (by positivity) (by positivity)
    (power_mean_six_two hu hv)

variable {A : Type} [DecidableEq A]

/-- The improved positive bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_six_sum_le_11623_10000 {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤
      11623 / 10000 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_six_le_11623_10000
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_six_le_11623_10000
        (hf x (by simp)) (hf y (by simp)))

/-- Every exponent-six coefficient on a menu of cardinality at most three has
positive part at most `11623 / 10000`. -/
lemma menuCoeff_six_le_11623_10000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 6 q a ≤ 11623 / 10000 := by
  classical
  rw [menuCoeff_six_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_six_sum_le_11623_10000 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- The exact negative constant is below `27 / 200`. -/
lemma neg_six_constant_le_27_200 : (5 / 6 : ℝ) ^ 11 ≤ 27 / 200 := by
  norm_num

/-- Exact sign-case arithmetic for three coefficients summing to one.  Two
negative coefficients give `2 * (11623 / 10000) - 1 = 6623 / 5000`; one
negative coefficient gives the smaller bound `1 + 2 * (27 / 200)`. -/
lemma abs_sum_three_le_6623_5000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 11623 / 10000) (hy : y ≤ 11623 / 10000) (hz : z ≤ 11623 / 10000)
    (hxneg : -x ≤ 27 / 200) (hyneg : -y ≤ 27 / 200) (hzneg : -z ≤ 27 / 200) :
    |x| + |y| + |z| ≤ 6623 / 5000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The improved joint exponent-six absolute-coefficient cap `6623 / 5000`. -/
lemma sum_abs_menuCoeff_six_le_6623_5000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ 6623 / 5000 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hpos (a : A) (ha : a ∈ t) : menuCoeff t 6 q a ≤ 11623 / 10000 :=
    menuCoeff_six_le_11623_10000 ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 6 q a ≤ 27 / 200 :=
    (neg_menuCoeff_six_le ht hq ha₀ hmin ha).trans neg_six_constant_le_27_200
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 6 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_6623_5000 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 11623 / 10000)
      (by norm_num : (0 : ℝ) ≤ 11623 / 10000)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 27 / 200)
      (by norm_num : -(0 : ℝ) ≤ 27 / 200)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 6 q a +
        menuCoeff ({a, b} : Finset A) 6 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_6623_5000 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 11623 / 10000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 27 / 200)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 6 q a +
        menuCoeff ({a, b, c} : Finset A) 6 q b +
        menuCoeff ({a, b, c} : Finset A) 6 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_6623_5000 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The improved exponent-six cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_six_6623_5000 :
    MenuMeanBound (Fin 3) 3 6 (6623 / 5000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_6623_5000 ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_three_six_6623_5000 :
    UniversalMenuBound 3 6 (6623 / 5000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_6623_5000 ht hcard hq

/-- The sharp universal exponent-six constant is at most `6623 / 5000`. -/
lemma sharpMenuConstant_three_six_le_6623_5000 :
    sharpMenuConstant 3 6 ≤ 6623 / 5000 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_six_6623_5000

/-- The new cap is strictly below the previous `7 / 5` cap. -/
lemma sharpMenuConstant_three_six_lt_seven_fifths :
    sharpMenuConstant 3 6 < 7 / 5 :=
  sharpMenuConstant_three_six_le_6623_5000.trans_lt (by norm_num)

/-- An exact rational lower/upper bracket at exponent six. -/
lemma sharpMenuConstant_three_six_bracket_6623_5000 :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤
        sharpMenuConstant 3 6 ∧ sharpMenuConstant 3 6 ≤ 6623 / 5000 :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_six_86_53 (by norm_num),
    sharpMenuConstant_three_six_le_6623_5000⟩

/-- The exact rational bracket has width below `1 / 10000`. -/
lemma exponent_six_bracket_width_lt_one_10000 :
    (6623 / 5000 : ℝ) - 274531713646811042593 / 207265033075978544319 <
      1 / 10000 := by
  norm_num

/-- The bracket is nonvacuous. -/
lemma lowerWitness_six_le_6623_5000 :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤ 6623 / 5000 := by
  norm_num


end SafeAgents.Rough.Cap3.BelowSevenFifths.PositiveSOS.M10
