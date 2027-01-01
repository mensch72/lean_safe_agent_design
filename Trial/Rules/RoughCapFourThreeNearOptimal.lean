import Trial.Rules.RoughCapFourThreeBelow877

/-!
# A near-optimal four-entry exponent-three cap

The positive scalar bound is sharpened from `751 / 625` to
`60079820031 / 50000000000 = 1.20159640062`.  The exact square certificate
below is valid for all nonnegative real `t`; numerically, the true scalar
maximum is approximately `1.201596400614111225`.

The resulting four-entry absolute-coefficient cap is
`35079820031 / 25000000000 = 1.40319280124`.  Against the existing optimized
symmetric lower witness, the bracket width is exactly
`315938333033711 / 25911328873882025000000000`, approximately `1.2193e-11`.
-/

namespace SafeAgents.Rough.Cap4.FourThreeNearOptimal

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- Exact square certificate for the near-optimal positive one-variable bound.
All coefficients of the cubic factor, and both remaining coefficients, are
nonnegative. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 540718380279 * t ^ 5 + 480239460093 * t ^ 3 -
      269760539907 * t ^ 2 + 10079820031 := by
  have hcert : 540718380279 * t ^ 5 + 480239460093 * t ^ 3 -
      269760539907 * t ^ 2 + 10079820031 =
      (540718380279 * t ^ 3 +
        (853065340038074209467819321 / 2500000000000000) * t ^ 2 +
        (16043506776735419290931484524114972391063237 /
          25000000000000000000000000000000) * t +
        3163883470412365955486154419701625258253967273553783098521 /
          31250000000000000000000000000000000000000000000) *
        (t - 1577651826072399 / 5000000000000000) ^ 2 +
        (119076500567537567343057221868303507938696391227613891895821879 /
          125000000000000000000000000000000000000000000000000000000000000) * t +
        92062167275085654685067398001666549917086085416390881799101992665533337782279 /
          781250000000000000000000000000000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 540718380279 * t ^ 3 +
      (853065340038074209467819321 / 2500000000000000) * t ^ 2 +
      (16043506776735419290931484524114972391063237 /
        25000000000000000000000000000000) * t +
      3163883470412365955486154419701625258253967273553783098521 /
        31250000000000000000000000000000000000000000000 := by
    positivity
  have hprod : 0 ≤
      (540718380279 * t ^ 3 +
        (853065340038074209467819321 / 2500000000000000) * t ^ 2 +
        (16043506776735419290931484524114972391063237 /
          25000000000000000000000000000000) * t +
        3163883470412365955486154419701625258253967273553783098521 /
          31250000000000000000000000000000000000000000000) *
        (t - 1577651826072399 / 5000000000000000) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (119076500567537567343057221868303507938696391227613891895821879 /
        125000000000000000000000000000000000000000000000000000000000000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : 0 ≤
      (92062167275085654685067398001666549917086085416390881799101992665533337782279 /
        781250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    norm_num
  linarith

/-- The near-optimal scalar positive-coefficient estimate. -/
lemma normalized_le_60079820031_50000000000 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) ≤
      60079820031 / 50000000000 := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 3 * t ^ 2 := by positivity
  have hg : 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) =
      (1 + 9 * t ^ 2 - 6 * t ^ 3) / ((1 + 3 * t ^ 3) * (1 + 3 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_nonneg ht]

/-- Power-mean relaxation for the near-optimal positive estimate. -/
lemma ratio_le_of_power_mean_three_nearOptimal {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 3 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 60079820031 / 50000000000 := by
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
    _ ≤ 60079820031 / 50000000000 := normalized_le_60079820031_50000000000 ht

/-- The near-optimal positive estimate for at most three normalized ratios. -/
lemma normalized_pos_sum_le_nearOptimal {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤
      60079820031 / 50000000000 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  exact ratio_le_of_power_mean_three_nearOptimal hX hY
    (SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_three_mul_sum_cube_sq
      hcard hf)

/-- Every exponent-three coefficient on a menu of cardinality at most four is
at most `60079820031 / 50000000000`. -/
lemma menuCoeff_three_le_nearOptimal {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤
      60079820031 / 50000000000 := by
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
  exact normalized_pos_sum_le_nearOptimal hcardErase hratio

/-- The near-optimal absolute-coefficient cap on menus with at most four entries. -/
lemma sum_abs_menuCoeff_three_le_35079820031_25000000000 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 4) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤
      35079820031 / 25000000000 := by
  have h := SafeAgents.Rough.Cap4.TwoCap.M7Exact.sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => SafeAgents.Rough.menuCoeff t 3 q a) ht hcard
    (SafeAgents.Rough.sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (fun a ha => menuCoeff_three_le_nearOptimal ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth ht hq ha)
    (by norm_num : (1 : ℝ) + 4 * (1 / 10) ≤
      2 * (60079820031 / 50000000000) - 1)
  norm_num at h ⊢
  exact h

/-- Exact arithmetic for the two sign cases and the improvement over `877 / 625`. -/
lemma sign_case_cap_certificate :
    (1 + 4 * (1 / 10 : ℝ) = 7 / 5) ∧
      (2 * (60079820031 / 50000000000 : ℝ) - 1 =
        35079820031 / 25000000000) ∧
      (7 / 5 : ℝ) ≤ 35079820031 / 25000000000 ∧
      (35079820031 / 25000000000 : ℝ) < 877 / 625 ∧
      (877 / 625 : ℝ) - 35079820031 / 25000000000 =
        179969 / 25000000000 := by
  norm_num

/-- The near-optimal cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_three_nearOptimal :
    SafeAgents.Rough.MenuMeanBound (Fin 4) 4 3
      (35079820031 / 25000000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_35079820031_25000000000 ht hcard hq

/-- The near-optimal coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_three_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 4 3
      (35079820031 / 25000000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_35079820031_25000000000 ht hcard hq

/-- The sharp universal exponent-three constant at budget four is at most
`35079820031 / 25000000000`. -/
lemma sharpMenuConstant_four_three_le_35079820031_25000000000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤
      35079820031 / 25000000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_four_three_nearOptimal

/-- An explicit rational bracket of width approximately `1.2193e-11`, using
the optimized symmetric four-entry lower witness. -/
lemma sharpMenuConstant_four_three_bracket_nearOptimal :
    (1454343605843099 / 1036453154955281 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤
        35079820031 / 25000000000 :=
  ⟨SafeAgents.Rough.Cap3.FourEntryBetter.fourEntryBetter_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_four_three_le_35079820031_25000000000⟩

/-- Exact bracket width and improvement certificates. -/
lemma bracket_gap_certificate :
    (0 : ℝ) < 35079820031 / 25000000000 -
        1454343605843099 / 1036453154955281 ∧
      (35079820031 / 25000000000 : ℝ) -
        1454343605843099 / 1036453154955281 =
          315938333033711 / 25911328873882025000000000 ∧
      (35079820031 / 25000000000 : ℝ) -
        1454343605843099 / 1036453154955281 < 1 / 10000000000 := by
  norm_num

/-- The new sharp-constant upper bound is strictly below the previous
`877 / 625` cap. -/
lemma sharpMenuConstant_four_three_lt_877_625 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 < 877 / 625 :=
  sharpMenuConstant_four_three_le_35079820031_25000000000.trans_lt (by norm_num)

end SafeAgents.Rough.Cap4.FourThreeNearOptimal
