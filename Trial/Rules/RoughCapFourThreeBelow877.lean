import Trial.Rules.RoughCapFourThreeBelow27
import Trial.Rules.RoughCapThreeFourEntryBetter

/-!
# A four-entry exponent-three cap below `351 / 250`

The positive coefficient bound is sharpened from `601 / 500` to `751 / 625`,
using an exact rational square certificate for the scalar key polynomial.  The
negative-part bound `1 / 10` from the previous file is retained.  The four-entry
sign argument then gives

`2 * (751 / 625) - 1 = 877 / 625`,

while the competing one/two-negative bound is `1 + 4 * (1 / 10) = 7 / 5`.
This improves the universal four-entry exponent-three bound from `351 / 250`
to `877 / 625`, a gap of exactly `1 / 1250`, and yields an explicit bracket of
width below `10⁻⁵` against the optimized symmetric four-entry witness.
-/

namespace SafeAgents.Rough.Cap4.ThreeBelow351

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- Exact square certificate for the sharpened positive one-variable bound
at `751 / 625`. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 6759 * t ^ 5 + 6003 * t ^ 3 - 3372 * t ^ 2 + 126 := by
  have hcert : 6759 * t ^ 5 + 6003 * t ^ 3 - 3372 * t ^ 2 + 126 =
      (6759 * t ^ 3 + (1876749 / 440) * t ^ 2 +
        (6212055117 / 774400) * t + 646835687087 / 511104000) *
        (t - 833 / 2640) ^ 2 +
        (7261133551 / 1079451648000) * t +
        3827161288657 / 3562190438400000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 6759 * t ^ 3 + (1876749 / 440) * t ^ 2 +
      (6212055117 / 774400) * t + 646835687087 / 511104000 := by
    positivity
  have hprod : 0 ≤
      (6759 * t ^ 3 + (1876749 / 440) * t ^ 2 +
        (6212055117 / 774400) * t + 646835687087 / 511104000) *
        (t - 833 / 2640) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (7261133551 / 1079451648000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : 0 ≤ (3827161288657 / 3562190438400000 : ℝ) := by norm_num
  linarith

/-- The sharpened scalar positive-coefficient estimate. -/
lemma normalized_le_751_625 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) ≤ 751 / 625 := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 3 * t ^ 2 := by positivity
  have hg : 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) =
      (1 + 9 * t ^ 2 - 6 * t ^ 3) / ((1 + 3 * t ^ 3) * (1 + 3 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_nonneg ht]

/-- Power-mean relaxation for the sharpened positive estimate. -/
lemma ratio_le_of_power_mean_three_751_625 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 3 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 751 / 625 := by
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
    _ ≤ 751 / 625 := normalized_le_751_625 ht

/-- The sharpened positive estimate for at most three normalized ratios. -/
lemma normalized_pos_sum_le_751_625 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤ 751 / 625 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  exact ratio_le_of_power_mean_three_751_625 hX hY
    (SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_three_mul_sum_cube_sq
      hcard hf)

/-- Every exponent-three coefficient on a menu of cardinality at most four is
at most `751 / 625`. -/
lemma menuCoeff_three_le_751_625 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 751 / 625 := by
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
  exact normalized_pos_sum_le_751_625 hcardErase hratio

/-- The sharpened absolute-coefficient cap on menus with at most four entries. -/
lemma sum_abs_menuCoeff_three_le_877_625 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ 877 / 625 := by
  have h := SafeAgents.Rough.Cap4.TwoCap.M7Exact.sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => SafeAgents.Rough.menuCoeff t 3 q a) ht hcard
    (SafeAgents.Rough.sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (fun a ha => menuCoeff_three_le_751_625 ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth ht hq ha)
    (by norm_num : (1 : ℝ) + 4 * (1 / 10) ≤ 2 * (751 / 625) - 1)
  norm_num at h ⊢
  exact h

/-- Exact rational arithmetic for the two sign cases and the improvement over
`351 / 250`. -/
lemma sign_case_cap_certificate :
    (1 + 4 * (1 / 10 : ℝ) = 7 / 5) ∧
      (2 * (751 / 625 : ℝ) - 1 = 877 / 625) ∧
      (7 / 5 : ℝ) ≤ 877 / 625 ∧
      (877 / 625 : ℝ) < 351 / 250 ∧
      (877 / 625 : ℝ) < 27 / 19 ∧
      (351 / 250 : ℝ) - 877 / 625 = 1 / 1250 ∧
      (601 / 500 : ℝ) - 751 / 625 = 1 / 2500 := by
  norm_num

/-- The sharpened cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_three_877_625 :
    SafeAgents.Rough.MenuMeanBound (Fin 4) 4 3 (877 / 625) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_877_625 ht hcard hq

/-- The sharpened coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_three_877_625 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 4 3 (877 / 625) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_877_625 ht hcard hq

/-- The sharp universal exponent-three constant at budget four is at most
`877 / 625`. -/
lemma sharpMenuConstant_four_three_le_877_625 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤ 877 / 625 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_four_three_877_625

/-- An explicit rational bracket of width below `10⁻⁵` using the optimized
symmetric four-entry witness. -/
lemma sharpMenuConstant_four_three_bracket_877_625 :
    (1454343605843099 / 1036453154955281 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤ 877 / 625 :=
  ⟨SafeAgents.Rough.Cap3.FourEntryBetter.fourEntryBetter_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_four_three_le_877_625⟩

/-- Exact bracket width certificate. -/
lemma bracket_gap_certificate :
    (0 : ℝ) < 877 / 625 - 1454343605843099 / 1036453154955281 ∧
      (877 / 625 : ℝ) - 1454343605843099 / 1036453154955281 < 1 / 100000 := by
  constructor <;> norm_num

/-- The new sharp-constant upper bound is strictly below the previous
`351 / 250` cap (by exactly `1 / 1250`). -/
lemma sharpMenuConstant_four_three_lt_351_250 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 < 351 / 250 :=
  sharpMenuConstant_four_three_le_877_625.trans_lt (by norm_num)

end SafeAgents.Rough.Cap4.ThreeBelow351
