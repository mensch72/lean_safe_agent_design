import Trial.Rules.RoughCapThreeExponentSixPositiveSOS

/-!
# A sharper exponent-six three-action cap

The exact rational Gram/SOS certificate below proves the scalar positive bound
`464909 / 400000`, improving `11623 / 10000`.  Combined with the negative-part
bound `27 / 200`, the sign cases give the coefficient-sum cap
`264909 / 200000 = 1.324545`, strictly below `6623 / 5000 = 1.3246` and close to
the rational lower witness `86 / 53`.
-/

namespace SafeAgents.Rough.Cap3.Below6623.M1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.BelowCardSix.M9

lemma keyPoly_six_pos_464909_400000_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1859636 * t ^ 11 + 4929818 * t ^ 6 - 3870182 * t ^ 5 + 64909 := by
  have hcert : 1859636 * t ^ 11 + 4929818 * t ^ 6 - 3870182 * t ^ 5 + 64909 =
      (400000 : ℝ) * ((64909/400000) * ( - (2350228/1622725) * t ^ 5 + (1568056/1622725) * t ^ 4 + (1546294/1622725) * t ^ 3 - (274413/1622725) * t ^ 2 - (615881/324545) * t + (1)) ^ 2 + (551196159699/649090000000) * ((934626506507/2755980798495) * t ^ 5 - (3259108478234/2755980798495) * t ^ 4 - (851155031816/2755980798495) * t ^ 3 - (975861784006/918660266165) * t ^ 2 + (1) * t) ^ 2 + (12503592275297012927/9186602661650000000) * ( - (627142795790771671/12503592275297012927) * t ^ 5 + (88187966029845216/12503592275297012927) * t ^ 4 - (20101112724764214451/12503592275297012927) * t ^ 3 + (1) * t ^ 2) ^ 2 + (214686605773319312564207689/375107768258910387810000000) * ( - (134937336131793499477042894/214686605773319312564207689) * t ^ 5 - (265123157892219367442828864/214686605773319312564207689) * t ^ 4 + (1) * t ^ 3) ^ 2 + (75108232917182877980335650344829/214686605773319312564207689000000) * ( - (243712037959117747953945216113245/150216465834365755960671300689658) * t ^ 5 + (1) * t ^ 4) ^ 2 + (182618514091702839811453197772321583/7510823291718287798033565034482900000000) * ((1) * t ^ 5) ^ 2 + t * ((615881/1000000) * ((290177/615881) * t ^ 5 - (176957/175966) * t ^ 4 - (178187/1231762) * t ^ 3 - (1403692/3079405) * t ^ 2 - (6893357/6158810) * t + (1)) ^ 2 + (72713018904291/61588100000000) * ( - (18400655788850/72713018904291) * t ^ 5 + (13194136914665/72713018904291) * t ^ 4 - (93837290519545/72713018904291) * t ^ 3 - (60861577121098/72713018904291) * t ^ 2 + (1) * t) ^ 2 + (145732393693855458521/363565094521455000000) * ( - (165626655499405231487/145732393693855458521) * t ^ 5 - (108106494591194711341/145732393693855458521) * t ^ 4 - (213928548342459863501/291464787387710917042) * t ^ 3 + (1) * t ^ 2) ^ 2 + (370107219989332079265916781/582929574775421834084000000) * ( - (2925947579949886512377083522/1850536099946660396329583905) * t ^ 5 - (239961210618762052975002188/370107219989332079265916781) * t ^ 4 + (1) * t ^ 3) ^ 2 + (327782453509269247756388091242381/370107219989332079265916781000000) * ( - (5318539932504212582335984392231317/3277824535092692477563880912423810) * t ^ 5 + (1) * t ^ 4) ^ 2 + (1739099916095689385218517238756647147/32778245350926924775638809124238100000000) * ((1) * t ^ 5) ^ 2)) := by
    ring
  rw [hcert]
  positivity

/-- The improved one-variable positive-coefficient inequality at exponent six. -/
lemma normalized_pos_six_le_464909_400000 {t : ℝ} (ht : 0 ≤ t) :
    6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) ≤ 464909 / 400000 := by
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have h₆ : 0 < 1 + 2 * t ^ 6 := by positivity
  have hg : 6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) =
      (1 + 12 * t ^ 5 - 10 * t ^ 6) /
        ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) := by
    field_simp [h₅.ne', h₆.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have h := keyPoly_six_pos_464909_400000_nonneg ht
  have hid : (464909 / 400000 : ℝ) *
      ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
      (1 + 12 * t ^ 5 - 10 * t ^ 6) =
      (1859636 * t ^ 11 + 4929818 * t ^ 6 - 3870182 * t ^ 5 + 64909) / 400000 := by
    ring
  have hnonneg : 0 ≤ (464909 / 400000 : ℝ) *
      ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
      (1 + 12 * t ^ 5 - 10 * t ^ 6) := by
    rw [hid]
    exact div_nonneg h (by norm_num)
  linarith

/-- The improved positive estimate from the aggregate power-mean inequality. -/
lemma ratio_pos_six_le_of_power_mean_464909 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 2 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ 464909 / 400000 := by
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
    _ ≤ 464909 / 400000 := normalized_pos_six_le_464909_400000 ht

/-- The improved joint positive-coefficient bound for two nonnegative ratios. -/
lemma two_ratio_pos_six_le_464909_400000 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    6 / (1 + (u ^ 6 + v ^ 6)) - 5 / (1 + (u ^ 5 + v ^ 5)) ≤
      464909 / 400000 := by
  exact ratio_pos_six_le_of_power_mean_464909 (by positivity) (by positivity)
    (power_mean_six_two hu hv)

variable {A : Type} [DecidableEq A]

/-- The improved positive bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_six_sum_le_464909_400000 {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤
      464909 / 400000 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_six_le_464909_400000
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_six_le_464909_400000
        (hf x (by simp)) (hf y (by simp)))

/-- Every exponent-six coefficient on a menu of cardinality at most three has
positive part at most `464909 / 400000`. -/
lemma menuCoeff_six_le_464909_400000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 6 q a ≤ 464909 / 400000 := by
  classical
  rw [menuCoeff_six_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_six_sum_le_464909_400000 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- The exact negative constant is at most `27 / 200`. -/
lemma neg_six_constant_le_27_200' : (5 / 6 : ℝ) ^ 11 ≤ 27 / 200 := by
  norm_num

/-- Sign-case arithmetic: positive bound `464909 / 400000` and negative bound
`27 / 200` give `max (2 * 464909 / 400000 - 1) (1 + 2 * 27 / 200)
= 264909 / 200000`. -/
lemma abs_sum_three_le_264909_200000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 464909 / 400000) (hy : y ≤ 464909 / 400000) (hz : z ≤ 464909 / 400000)
    (hxneg : -x ≤ 27 / 200) (hyneg : -y ≤ 27 / 200) (hzneg : -z ≤ 27 / 200) :
    |x| + |y| + |z| ≤ 264909 / 200000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The improved joint exponent-six absolute-coefficient cap `264909 / 200000`. -/
lemma sum_abs_menuCoeff_six_le_264909_200000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ 264909 / 200000 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hpos (a : A) (ha : a ∈ t) : menuCoeff t 6 q a ≤ 464909 / 400000 :=
    menuCoeff_six_le_464909_400000 ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 6 q a ≤ 27 / 200 :=
    (neg_menuCoeff_six_le ht hq ha₀ hmin ha).trans neg_six_constant_le_27_200'
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 6 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_264909_200000 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 464909 / 400000)
      (by norm_num : (0 : ℝ) ≤ 464909 / 400000)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 27 / 200)
      (by norm_num : -(0 : ℝ) ≤ 27 / 200)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 6 q a +
        menuCoeff ({a, b} : Finset A) 6 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_264909_200000 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 464909 / 400000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 27 / 200)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 6 q a +
        menuCoeff ({a, b, c} : Finset A) 6 q b +
        menuCoeff ({a, b, c} : Finset A) 6 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_264909_200000 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The improved exponent-six cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_six_264909_200000 :
    MenuMeanBound (Fin 3) 3 6 (264909 / 200000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_264909_200000 ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_three_six_264909_200000 :
    UniversalMenuBound 3 6 (264909 / 200000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_264909_200000 ht hcard hq

/-- The sharp universal exponent-six constant is at most `264909 / 200000`. -/
lemma sharpMenuConstant_three_six_le_264909_200000 :
    sharpMenuConstant 3 6 ≤ 264909 / 200000 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_six_264909_200000

/-- The new cap is strictly below `6623 / 5000`. -/
lemma sharpMenuConstant_three_six_lt_6623_5000 :
    sharpMenuConstant 3 6 < 6623 / 5000 :=
  sharpMenuConstant_three_six_le_264909_200000.trans_lt (by norm_num)

/-- An exact rational lower/upper bracket at exponent six. -/
lemma sharpMenuConstant_three_six_bracket_264909_200000 :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤
        sharpMenuConstant 3 6 ∧ sharpMenuConstant 3 6 ≤ 264909 / 200000 :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_six_86_53 (by norm_num),
    sharpMenuConstant_three_six_le_264909_200000⟩

/-- The new bracket has width below `1 / 1000000`. -/
lemma exponent_six_bracket_width_lt_one_1000000 :
    (264909 / 200000 : ℝ) - 274531713646811042593 / 207265033075978544319 <
      1 / 100000 := by
  norm_num

/-- The bracket is nonvacuous. -/
lemma lowerWitness_six_le_264909_200000 :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤ 264909 / 200000 := by
  norm_num

end SafeAgents.Rough.Cap3.Below6623.M1
