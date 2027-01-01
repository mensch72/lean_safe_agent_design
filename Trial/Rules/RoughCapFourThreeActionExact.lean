import Trial.Rules.RoughCapThreeMaxValueBounds
import Trial.Rules.RoughCapThreePowerMeanPropagation
import Trial.Rules.RoughCapThreeSingleNegativeSharp
import Trial.Rules.RoughCapThreeBelow328467

/-!
# Near-exact three-action caps from the classified two-level maxima

The two-level classifications on main localize both maxima to intervals of
width `10⁻¹⁴`. On the symmetric region, their rational upper endpoints bound
the normalized positive coefficient directly. Outside that region, elementary
rational bounds `10 / 9` and `11 / 10` suffice. A finite sign-case argument
then gives universal three-action caps equal to the classified maximum upper
endpoints, rather than the slightly looser polynomial-certificate caps.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionExactM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The sharp rational upper endpoint for the classified exponent-two maximum. -/
noncomputable def twoCap : ℝ :=
  SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper

/-- The sharp rational upper endpoint for the classified exponent-three maximum. -/
noncomputable def threeCap : ℝ :=
  SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeMaxUpper

/-- Positive-coefficient bound corresponding to `twoCap`. -/
noncomputable def twoPos : ℝ := (twoCap + 1) / 2

/-- Positive-coefficient bound corresponding to `threeCap`. -/
noncomputable def threePos : ℝ := (threeCap + 1) / 2

/-- Normalized exponent-two positive coefficient after Cauchy's inequality. -/
noncomputable def capNormTwo (X : ℝ) : ℝ :=
  4 / (2 + X ^ 2) - 1 / (1 + X)

/-- Normalized exponent-three positive coefficient after the power-mean reduction. -/
noncomputable def capNormThree (t : ℝ) : ℝ :=
  3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2)

/-- The exponent-two two-level value is twice the normalized coefficient minus one. -/
lemma fTwo_two_div_eq_capNormTwo {X : ℝ} (hX : 0 < X) :
    SafeAgents.Rough.Cap3.TwoLevelClass.fTwo (2 / X) =
      2 * capNormTwo X - 1 := by
  unfold SafeAgents.Rough.Cap3.TwoLevelClass.fTwo capNormTwo
  field_simp [hX.ne']
  ring

/-- The exponent-three two-level value is twice the normalized coefficient minus one. -/
lemma twoLevelThreeF_inv_eq_capNormThree {t : ℝ} (ht : 0 < t) :
    SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeF (1 / t) =
      2 * capNormThree t - 1 := by
  unfold SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeF
    SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeNum
    SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeDen capNormThree
  field_simp [ht.ne']
  ring

/-- Outside the exponent-two symmetric region, the normalized coefficient is at
most `10 / 9`. After clearing denominators, the difference is
`(10X³ + 19X² - 16X + 2) / 9`; the shifted polynomial has nonnegative coefficients. -/
lemma capNormTwo_le_ten_ninths {X : ℝ} (hX : 1 / 2 ≤ X) :
    capNormTwo X ≤ 10 / 9 := by
  have hX0 : 0 ≤ X := by linarith
  have hden₁ : 0 < 2 + X ^ 2 := by positivity
  have hden₂ : 0 < 1 + X := by linarith
  have hg : capNormTwo X =
      (2 + 4 * X - X ^ 2) / ((2 + X ^ 2) * (1 + X)) := by
    unfold capNormTwo
    field_simp [hden₁.ne', hden₂.ne']
    ring
  have hpoly : 0 ≤ 10 * X ^ 3 + 19 * X ^ 2 - 16 * X + 2 := by
    have hu : 0 ≤ X - 1 / 2 := by linarith
    rw [show 10 * X ^ 3 + 19 * X ^ 2 - 16 * X + 2 =
      10 * (X - 1 / 2) ^ 3 + 34 * (X - 1 / 2) ^ 2 +
        (21 / 2 : ℝ) * (X - 1 / 2) by ring]
    positivity
  rw [hg, div_le_iff₀ (mul_pos hden₁ hden₂)]
  nlinarith

/-- Outside the exponent-three symmetric region, the normalized coefficient is at
most `11 / 10`. The cleared numerator is
`44t⁵ + 62t³ - 38t² + 1`, whose shift by `1 / 2` has positive coefficients. -/
lemma capNormThree_le_eleven_tenths {t : ℝ} (ht : 1 / 2 ≤ t) :
    capNormThree t ≤ 11 / 10 := by
  have ht0 : 0 ≤ t := by linarith
  have hden₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have hden₂ : 0 < 1 + 2 * t ^ 2 := by positivity
  have hg : capNormThree t =
      (1 + 6 * t ^ 2 - 4 * t ^ 3) / ((1 + 2 * t ^ 3) * (1 + 2 * t ^ 2)) := by
    unfold capNormThree
    field_simp [hden₃.ne', hden₂.ne']
    ring
  have hpoly : 0 ≤ 44 * t ^ 5 + 62 * t ^ 3 - 38 * t ^ 2 + 1 := by
    have hu : 0 ≤ t - 1 / 2 := by linarith
    rw [show 44 * t ^ 5 + 62 * t ^ 3 - 38 * t ^ 2 + 1 =
      44 * (t - 1 / 2) ^ 5 + 110 * (t - 1 / 2) ^ 4 +
        172 * (t - 1 / 2) ^ 3 + 110 * (t - 1 / 2) ^ 2 +
        (89 / 4 : ℝ) * (t - 1 / 2) + 5 / 8 by ring]
    positivity
  rw [hg, div_le_iff₀ (mul_pos hden₃ hden₂)]
  nlinarith

lemma one_le_twoPos : 1 ≤ twoPos := by
  norm_num [twoPos, twoCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper]

lemma ten_ninths_le_twoPos : 10 / 9 ≤ twoPos := by
  norm_num [twoPos, twoCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper]

lemma one_add_negTwo_le_twoPos : 1 + 4499 / 50000 ≤ twoPos := by
  norm_num [twoPos, twoCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper]

lemma one_le_threePos : 1 ≤ threePos := by
  norm_num [threePos, threeCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeMaxUpper]

lemma eleven_tenths_le_threePos : 11 / 10 ≤ threePos := by
  norm_num [threePos, threeCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeMaxUpper]

lemma one_add_negThree_le_threePos : 1 + 32 / 243 ≤ threePos := by
  norm_num [threePos, threeCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeMaxUpper]

/-- The classified exponent-two maximum bounds the normalized coefficient on
`X ≤ 1 / 2`; the elementary estimate handles the complementary region. -/
lemma capNormTwo_le_twoPos {X : ℝ} (hX : 0 ≤ X) :
    capNormTwo X ≤ twoPos := by
  by_cases hsmall : X ≤ 1 / 2
  · by_cases hzero : X = 0
    · subst X
      have h0 : capNormTwo 0 = 1 := by norm_num [capNormTwo]
      rw [h0]
      exact one_le_twoPos
    · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
        SafeAgents.Rough.Cap3.MaxValueBoundsM10.exists_fTwo_sharp_maximizer_value_bounds
      have hmem : 2 / X ∈ Set.Ici (3 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ hXpos]
        nlinarith
      have hle : SafeAgents.Rough.Cap3.TwoLevelClass.fTwo (2 / X) ≤
          SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r₀ := hmax hmem
      rw [fTwo_two_div_eq_capNormTwo hXpos] at hle
      have hup' : SafeAgents.Rough.Cap3.TwoLevelClass.fTwo r₀ ≤ twoCap := hup
      dsimp [twoPos]
      linarith
  · have hlarge : 1 / 2 ≤ X := le_of_not_ge hsmall
    exact (capNormTwo_le_ten_ninths hlarge).trans ten_ninths_le_twoPos

/-- The classified exponent-three maximum bounds the normalized coefficient on
`t ≤ 1 / 2`; the elementary estimate handles the complementary region. -/
lemma capNormThree_le_threePos {t : ℝ} (ht : 0 ≤ t) :
    capNormThree t ≤ threePos := by
  by_cases hsmall : t ≤ 1 / 2
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThree 0 = 1 := by norm_num [capNormThree]
      rw [h0]
      exact one_le_threePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, hmax, _hwit, hup⟩ :=
        SafeAgents.Rough.Cap3.MaxValueBoundsM10.exists_twoLevelThree_sharp_maximizer_value_bounds
      have hmem : 1 / t ∈ Set.Ici (2 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeF (1 / t) ≤
          SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeF r₀ := hmax hmem
      rw [twoLevelThreeF_inv_eq_capNormThree htpos] at hle
      have hup' : SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeF r₀ ≤ threeCap := hup
      dsimp [threePos]
      linarith
  · have hlarge : 1 / 2 ≤ t := le_of_not_ge hsmall
    exact (capNormThree_le_eleven_tenths hlarge).trans eleven_tenths_le_threePos

/-- Cauchy reduction for the exponent-two normalized coefficient. -/
lemma normalized_two_le_twoPos {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 2 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ twoPos := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXden : 0 < 2 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 4 / (2 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXden).2
    nlinarith
  have h1 : 2 / (1 + Y) - 1 / (1 + X) ≤ capNormTwo X := by
    dsimp [capNormTwo]
    exact sub_le_sub_right hcompare (1 / (1 + X))
  exact h1.trans (capNormTwo_le_twoPos hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on at most three actions is at most `twoPos`. -/
lemma menuCoeff_two_le_twoPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ twoPos := by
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
  have hneg := SafeAgents.Rough.Cap3.NegativeBoundM9.neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_two_le_twoPos hX hXY

/-- Every exponent-three coefficient on at most three actions is at most `threePos`. -/
lemma menuCoeff_three_le_threePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 3 q a ≤ threePos := by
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
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThree] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 2) (c := threePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => SafeAgents.Rough.Cap3.NegativeMassThreeM10.power_mean_two hu hv)
      (fun t ht => by simpa [capNormThree] using capNormThree_le_threePos ht))

/-- Finite sign-case arithmetic for at most three numbers summing to one.  Padding
smaller menus with zeros reduces all cases to the repository's three-number lemma. -/
lemma sum_abs_le_two_mul_sub_one_of_card_le_three {t : Finset A} (f : A → ℝ)
    (ht : t.Nonempty) (hcard : t.card ≤ 3) {P N : ℝ}
    (hsum : ∑ a ∈ t, f a = 1) (hN : 0 ≤ N)
    (hpos : ∀ a ∈ t, f a ≤ P) (hneg : ∀ a ∈ t, -f a ≤ N)
    (hP : 1 ≤ P) (hPN : 1 + N ≤ P) :
    (∑ a ∈ t, |f a|) ≤ 2 * P - 1 := by
  classical
  have hP0 : 0 ≤ P := by linarith
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum' : f a + 0 + 0 = 1 := by simpa using hsum
    have h := SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.abs_sum_three_le_two_mul_sub_one
      hsum' (hpos a (by simp)) (by linarith) (by linarith)
      (hneg a (by simp)) (by simpa using hN) (by simpa using hN) hP hPN
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum' : f a + f b + 0 = 1 := by
      simpa [hab, hab.symm] using hsum
    have h := SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.abs_sum_three_le_two_mul_sub_one
      hsum' (hpos a (by simp)) (hpos b (by simp)) (by linarith)
      (hneg a (by simp)) (hneg b (by simp)) (by simpa using hN) hP hPN
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum' : f a + f b + f c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using hsum
    have h := SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.abs_sum_three_le_two_mul_sub_one
      hsum' (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp)) hP hPN
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The classified exponent-two maximum is a universal three-action coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ twoCap := by
  have heq : 2 * twoPos - 1 = twoCap := by
    dsimp [twoPos]
    ring
  rw [← heq]
  exact sum_abs_le_two_mul_sub_one_of_card_le_three (fun a => menuCoeff t 2 q a)
    ht hcard (sum_menuCoeff ht hq) (P := twoPos) (N := 4499 / 50000) (by norm_num)
    (fun a ha => menuCoeff_two_le_twoPos ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap3.NegativeSharpM6.neg_menuCoeff_two_le_4499_50000 ht hq ha)
    one_le_twoPos one_add_negTwo_le_twoPos

/-- The classified exponent-three maximum is a universal three-action coefficient cap. -/
lemma sum_abs_menuCoeff_three_le_threeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ threeCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * threePos - 1 = threeCap := by
    dsimp [threePos]
    ring
  rw [← heq]
  exact sum_abs_le_two_mul_sub_one_of_card_le_three (fun a => menuCoeff t 3 q a)
    ht hcard (sum_menuCoeff ht hq) (P := threePos) (N := 32 / 243) (by norm_num)
    (fun a ha => menuCoeff_three_le_threePos ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap3.M9MinScale.neg_menuCoeff_three_le ht hq ha₀ hmin ha)
    one_le_threePos one_add_negThree_le_threePos

/-- The exponent-two cap as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_twoCap :
    MenuMeanBound (Fin 3) 3 2 twoCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twoCap ht hcard hq

/-- The exponent-three cap as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_three_threeCap :
    MenuMeanBound (Fin 3) 3 3 threeCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_threeCap ht hcard hq

/-- The exponent-two cap uniformly over all action types. -/
lemma universalMenuBound_three_two_twoCap :
    UniversalMenuBound 3 2 twoCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twoCap ht hcard hq

/-- The exponent-three cap uniformly over all action types. -/
lemma universalMenuBound_three_three_threeCap :
    UniversalMenuBound 3 3 threeCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_threeCap ht hcard hq

/-- Upper bound for the sharp three-action exponent-two constant. -/
lemma sharpMenuConstant_three_two_le_twoCap :
    sharpMenuConstant 3 2 ≤ twoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_two_twoCap

/-- Upper bound for the sharp three-action exponent-three constant. -/
lemma sharpMenuConstant_three_three_le_threeCap :
    sharpMenuConstant 3 3 ≤ threeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_three_threeCap

/-- Exact rational form of the exponent-two cap. -/
lemma twoCap_eq_explicit :
    twoCap = 1883862723039061130201036272683 /
      1460318667042525930201036272683 := by
  rfl

/-- Exact rational form of the exponent-three cap. -/
lemma threeCap_eq_explicit :
    threeCap = 1619104975844395441408387165995536257829297 /
      1232320040281471441408387165995536257829297 := by
  rfl

/-- Exact rational form of the exponent-two positive-coefficient bound. -/
lemma twoPos_eq_explicit :
    twoPos = 1672090695040793530201036272683 /
      1460318667042525930201036272683 := by
  norm_num [twoPos, twoCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper]

/-- Exact rational form of the exponent-three positive-coefficient bound. -/
lemma threePos_eq_explicit :
    threePos = 1425712508062933441408387165995536257829297 /
      1232320040281471441408387165995536257829297 := by
  norm_num [threePos, threeCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeMaxUpper]

/-- Near-exact rational bracket for the three-action exponent-two sharp constant. -/
theorem sharpMenuConstant_three_two_bracket_twoCap :
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue ≤
        sharpMenuConstant 3 2 ∧
      sharpMenuConstant 3 2 ≤ twoCap :=
  ⟨SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_three_two_le_twoCap⟩

/-- Near-exact rational bracket for the three-action exponent-three sharp constant. -/
theorem sharpMenuConstant_three_three_bracket_threeCap :
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue ≤
        sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 ≤ threeCap :=
  ⟨SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_three_three_le_threeCap⟩

/-- The exponent-two bracket has width below `10⁻¹⁶`. -/
lemma twoCap_bracket_width_lt :
    twoCap - SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue <
      1 / 10000000000000000 := by
  norm_num [twoCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper,
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue]

/-- The exponent-three bracket has width below `2 * 10⁻¹⁶`. -/
lemma threeCap_bracket_width_lt :
    threeCap - SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue <
      2 / 10000000000000000 := by
  norm_num [threeCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeMaxUpper,
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue]

/-- The new exponent-two cap strictly improves the previous polynomial cap. -/
lemma twoCap_lt_previous_cap :
    twoCap < 258007073 / 200000000 := by
  norm_num [twoCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoMaxUpper]

/-- The new exponent-three cap strictly improves the previous polynomial cap. -/
lemma threeCap_lt_previous_cap :
    threeCap < 3284668193 / 2500000000 := by
  norm_num [threeCap, SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeMaxUpper]

/-- The sharp exponent-two constant is strictly below the previous cap. -/
lemma sharpMenuConstant_three_two_lt_previous_cap :
    sharpMenuConstant 3 2 < 258007073 / 200000000 :=
  sharpMenuConstant_three_two_le_twoCap.trans_lt twoCap_lt_previous_cap

/-- The sharp exponent-three constant is strictly below the previous cap. -/
lemma sharpMenuConstant_three_three_lt_previous_cap :
    sharpMenuConstant 3 3 < 3284668193 / 2500000000 :=
  sharpMenuConstant_three_three_le_threeCap.trans_lt threeCap_lt_previous_cap

end SafeAgents.Rough.Cap4.ThreeActionExactM10
