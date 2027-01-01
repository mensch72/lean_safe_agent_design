import Trial.Rules.RoughCapFourThreeNearOptimal
import Trial.Rules.RoughCapFourSymmetricThreeMax

/-!
# An ultra-sharp four-entry exponent-three cap, second refinement

The positive scalar bound is sharpened further to the continued-fraction
upper convergent `6801102457499959 / 5660055617696637`, which exceeds the
true scalar maximum by about `1.96e-32`.  With an explicit rational square
certificate at `a = 6350308448447659 / 20125823529317304`, the resulting
four-entry cap is `2 * (6801102457499959 / 5660055617696637) - 1 =
7942149297303281 / 5660055617696637`, and the bracket against the tighter
symmetric lower witness has width about `3.92e-32`.
-/

namespace SafeAgents.Rough.Cap4.FourThreeUltra2

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- Exact rational square certificate for the second ultra-sharp positive
one-variable bound. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 61209922117499631 * t ^ 5 + 54363641078679699 * t ^ 3 -
      30537193186769856 * t ^ 2 + 1141046839803322 := by
  have hcert : 61209922117499631 * t ^ 5 + 54363641078679699 * t ^ 3 -
      30537193186769856 * t ^ 2 + 1141046839803322 =
      (61209922117499631 * t ^ 3 +
        (129567295183860375967126818437943 / 3354303921552884 : ℝ) * t ^ 2 +
        (3269450744829534260243967149257547849700831628413 /
          45005419192580224717688034869824 : ℝ) * t +
        2595252585834310347964042450796474991051454210745826378773229109 /
          226442781133204917093708927572174398876307658624) *
        (t - 6350308448447659 / 20125823529317304) ^ 2 +
        (3573957549273982834593840389466841119094240522595 /
          18229389810298816015391007541691706320602340248155387557632118784 : ℝ) * t +
        8786216482134393053319600551975586758805338336060133014151738419 /
          91720370592302254046941355308635754947086385500285450681401759210684242638659584 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 61209922117499631 * t ^ 3 +
      (129567295183860375967126818437943 / 3354303921552884 : ℝ) * t ^ 2 +
      (3269450744829534260243967149257547849700831628413 /
        45005419192580224717688034869824 : ℝ) * t +
      2595252585834310347964042450796474991051454210745826378773229109 /
        226442781133204917093708927572174398876307658624 := by
    positivity
  have hprod : 0 ≤
      (61209922117499631 * t ^ 3 +
        (129567295183860375967126818437943 / 3354303921552884 : ℝ) * t ^ 2 +
        (3269450744829534260243967149257547849700831628413 /
          45005419192580224717688034869824 : ℝ) * t +
        2595252585834310347964042450796474991051454210745826378773229109 /
          226442781133204917093708927572174398876307658624) *
        (t - 6350308448447659 / 20125823529317304) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (3573957549273982834593840389466841119094240522595 /
        18229389810298816015391007541691706320602340248155387557632118784 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : 0 ≤
      (8786216482134393053319600551975586758805338336060133014151738419 /
        91720370592302254046941355308635754947086385500285450681401759210684242638659584 : ℝ) := by
    norm_num
  linarith

/-- The second ultra-sharp scalar positive-coefficient estimate. -/
lemma normalized_le_ultra2 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) ≤
      6801102457499959 / 5660055617696637 := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 3 * t ^ 2 := by positivity
  have hg : 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) =
      (1 + 9 * t ^ 2 - 6 * t ^ 3) / ((1 + 3 * t ^ 3) * (1 + 3 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_nonneg ht]

/-- Power-mean relaxation for the second ultra-sharp positive estimate. -/
lemma ratio_le_of_power_mean_three_ultra2 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 3 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 6801102457499959 / 5660055617696637 := by
  let t : ℝ := Real.sqrt (X / 3)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 3 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 3 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 3 * t ^ 3 := by positivity
  have hsq : (3 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (3 * t ^ 3) ^ 2 = X ^ 3 / 3 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 3 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 3 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 3 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 3 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) := by rw [htX]
    _ ≤ 6801102457499959 / 5660055617696637 := normalized_le_ultra2 ht

/-- The second ultra-sharp positive estimate for at most three normalized ratios. -/
lemma normalized_pos_sum_le_ultra2 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤
      6801102457499959 / 5660055617696637 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  exact ratio_le_of_power_mean_three_ultra2 hX hY
    (SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_three_mul_sum_cube_sq
      hcard hf)

/-- Every exponent-three coefficient on a menu of cardinality at most four is
at most `6801102457499959 / 5660055617696637`. -/
lemma menuCoeff_three_le_ultra2 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤
      6801102457499959 / 5660055617696637 := by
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
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_ultra2 hcardErase hratio

/-- The second ultra-sharp absolute-coefficient cap on menus with at most
four entries: `7942149297303281 / 5660055617696637`. -/
lemma sum_abs_menuCoeff_three_le_ultra2 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 4) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤
      7942149297303281 / 5660055617696637 := by
  have h := SafeAgents.Rough.Cap4.TwoCap.M7Exact.sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => SafeAgents.Rough.menuCoeff t 3 q a) ht hcard
    (SafeAgents.Rough.sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (fun a ha => menuCoeff_three_le_ultra2 ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth ht hq ha)
    (by norm_num : (1 : ℝ) + 4 * (1 / 10) ≤
      2 * (6801102457499959 / 5660055617696637) - 1)
  norm_num at h ⊢
  exact h

/-- Exact arithmetic for the two sign cases and the improvement over the
previous ultra cap. -/
lemma sign_case_cap_certificate :
    (1 + 4 * (1 / 10 : ℝ) = 7 / 5) ∧
      (2 * (6801102457499959 / 5660055617696637 : ℝ) - 1 =
        7942149297303281 / 5660055617696637) ∧
      (7 / 5 : ℝ) ≤ 7942149297303281 / 5660055617696637 ∧
      (7942149297303281 / 5660055617696637 : ℝ) < 728897467 / 519456390 ∧
      (728897467 / 519456390 : ℝ) - 7942149297303281 / 5660055617696637 =
        100963 / 980050686122638390386810 := by
  norm_num

/-- The second ultra-sharp cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_three_ultra2 :
    SafeAgents.Rough.MenuMeanBound (Fin 4) 4 3
      (7942149297303281 / 5660055617696637) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra2 ht hcard hq

/-- The second ultra-sharp coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_three_ultra2 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 4 3
      (7942149297303281 / 5660055617696637) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra2 ht hcard hq

/-- The sharp universal exponent-three constant at budget four is at most
`7942149297303281 / 5660055617696637`. -/
lemma sharpMenuConstant_four_three_le_ultra2 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤
      7942149297303281 / 5660055617696637 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_four_three_ultra2

/-- A rational bracket of width about `3.92e-32`, using the tighter symmetric
four-entry lower witness. -/
lemma sharpMenuConstant_four_three_bracket_ultra2 :
    (SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤
        7942149297303281 / 5660055617696637 :=
  ⟨SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue_le_sharpMenuConstant
      (by norm_num : 4 ≤ 4),
    sharpMenuConstant_four_three_le_ultra2⟩

/-- Exact bracket width certificate below `10⁻³¹`. -/
lemma bracket_gap_certificate :
    (0 : ℝ) < 7942149297303281 / 5660055617696637 -
        SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue ∧
      (7942149297303281 / 5660055617696637 : ℝ) -
        SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue =
          5932627753528416832303867676 /
            151319350499932951548432047994984909632679868327514569945407 ∧
      (7942149297303281 / 5660055617696637 : ℝ) -
        SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue <
          1 / 10000000000000000000000000000000 := by
  constructor
  · norm_num [SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]
  constructor
  · norm_num [SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]
  · norm_num [SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]

/-- The new sharp-constant upper bound is strictly below the previous ultra cap. -/
lemma sharpMenuConstant_four_three_lt_ultra :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 <
      728897467 / 519456390 :=
  sharpMenuConstant_four_three_le_ultra2.trans_lt (by norm_num)

end SafeAgents.Rough.Cap4.FourThreeUltra2
