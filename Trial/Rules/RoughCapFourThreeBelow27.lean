import Trial.Rules.RoughCapFourThreeSign
import Trial.Rules.RoughCapFourTwoCap

/-!
# A four-entry exponent-three cap below `27 / 19`

The positive coefficient bound is sharpened from `23 / 19` to `601 / 500`,
and the negative-part bound from `2 / 19` to `1 / 10`.  The four-entry sign
argument then gives `2 * (601 / 500) - 1 = 351 / 250`, while the competing
one/two-negative bound is `1 + 4 * (1 / 10) = 7 / 5`.  All polynomial
inequalities below have explicit exact rational square certificates.
-/

namespace SafeAgents.Rough.Cap4.ThreeBelow27.M10

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- Exact square certificate for the sharpened positive one-variable bound. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 5409 * t ^ 5 + 4803 * t ^ 3 - 2697 * t ^ 2 + 101 := by
  have hcert : 5409 * t ^ 5 + 4803 * t ^ 3 - 2697 * t ^ 2 + 101 =
      (5409 * t ^ 3 + (3413079 / 1000) * t ^ 2 +
        (25672958547 / 4000000) * t + 2026340947719 / 2000000000) *
        (t - 631 / 2000) ^ 2 +
        (1399651210689 / 3200000000000) * t +
        1190061915255241 / 8000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 5409 * t ^ 3 + (3413079 / 1000) * t ^ 2 +
      (25672958547 / 4000000) * t + 2026340947719 / 2000000000 := by
    positivity
  have hprod : 0 ≤
      (5409 * t ^ 3 + (3413079 / 1000) * t ^ 2 +
        (25672958547 / 4000000) * t + 2026340947719 / 2000000000) *
        (t - 631 / 2000) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (1399651210689 / 3200000000000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : 0 ≤ (1190061915255241 / 8000000000000000 : ℝ) := by norm_num
  linarith

/-- The sharpened scalar positive-coefficient estimate. -/
lemma normalized_le_601_500 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) ≤ 601 / 500 := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 3 * t ^ 2 := by positivity
  have hg : 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) =
      (1 + 9 * t ^ 2 - 6 * t ^ 3) / ((1 + 3 * t ^ 3) * (1 + 3 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_nonneg ht]

/-- Power-mean relaxation for the sharpened positive estimate. -/
lemma ratio_le_of_power_mean_three_601_500 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 3 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 601 / 500 := by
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
    _ ≤ 601 / 500 := normalized_le_601_500 ht

/-- The sharpened positive estimate for at most three normalized ratios. -/
lemma normalized_pos_sum_le_601_500 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤ 601 / 500 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  exact ratio_le_of_power_mean_three_601_500 hX hY
    (SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_three_mul_sum_cube_sq
      hcard hf)

/-- Every exponent-three coefficient on a menu of cardinality at most four is
at most `601 / 500`. -/
lemma menuCoeff_three_le_601_500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 601 / 500 := by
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
  exact normalized_pos_sum_le_601_500 hcardErase hratio

/-- Exact square certificate for the cubic factor in the negative bound. -/
lemma negative_cubic_nonneg {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ 2 * M ^ 3 - 19 * M + 31 := by
  have hcert : 2 * M ^ 3 - 19 * M + 31 =
      (2 * M + 36 / 5) * (M - 9 / 5) ^ 2 +
        (11 / 25) * M + 959 / 125 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 2 * M + 36 / 5 := by linarith
  have hprod : 0 ≤ (2 * M + 36 / 5) * (M - 9 / 5) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (11 / 25 : ℝ) * M := mul_nonneg (by norm_num) hM
  have hc : 0 ≤ (959 / 125 : ℝ) := by norm_num
  linarith

/-- Exact square certificate for the constant-in-`E` factor in the negative
bound, where `E = D - M²`. -/
lemma negative_quintic_nonneg {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ M ^ 5 - 19 * M ^ 3 + 31 * M ^ 2 + 11 := by
  have hcert : M ^ 5 - 19 * M ^ 3 + 31 * M ^ 2 + 11 =
      (M ^ 3 + (257 / 50) * M ^ 2 + (8147 / 10000) * M +
        309593 / 250000) * (M - 257 / 100) ^ 2 +
        (19684401 / 20000000) * M + 7051691943 / 2500000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ M ^ 3 + (257 / 50) * M ^ 2 + (8147 / 10000) * M +
      309593 / 250000 := by positivity
  have hprod : 0 ≤
      (M ^ 3 + (257 / 50) * M ^ 2 + (8147 / 10000) * M +
        309593 / 250000) * (M - 257 / 100) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (19684401 / 20000000 : ℝ) * M :=
    mul_nonneg (by norm_num) hM
  have hc : 0 ≤ (7051691943 / 2500000000 : ℝ) := by norm_num
  linarith

/-- Cleared two-variable polynomial for the negative estimate. -/
lemma negative_orderPoly_nonneg {M D : ℝ} (hM : 0 ≤ M) (hDM : M ^ 2 ≤ D) :
    0 ≤ M * D ^ 2 - 19 * M * D + 31 * D + 11 := by
  let E : ℝ := D - M ^ 2
  have hE : 0 ≤ E := sub_nonneg.mpr hDM
  have hD : D = M ^ 2 + E := by dsimp [E]; ring
  have hP0 := negative_quintic_nonneg hM
  have hP1 := negative_cubic_nonneg hM
  have hME : 0 ≤ M * E ^ 2 := mul_nonneg hM (sq_nonneg _)
  have hPE : 0 ≤ (2 * M ^ 3 - 19 * M + 31) * E := mul_nonneg hP1 hE
  have hidentity : M * D ^ 2 - 19 * M * D + 31 * D + 11 =
      M * E ^ 2 + (2 * M ^ 3 - 19 * M + 31) * E +
        (M ^ 5 - 19 * M ^ 3 + 31 * M ^ 2 + 11) := by
    rw [hD]
    ring
  rw [hidentity]
  exact add_nonneg (add_nonneg hME hPE) hP0

/-- The sharpened order-statistic negative-fraction estimate. -/
lemma normalized_fraction_le_one_tenth {M D : ℝ} (hM : 0 ≤ M)
    (hDM : M ^ 2 ≤ D) :
    2 / (1 + D) - 3 / (1 + M * D) ≤ 1 / 10 := by
  have hD : 0 ≤ D := (sq_nonneg M).trans hDM
  have hA : 0 < 1 + D := by linarith
  have hC : 0 < 1 + M * D := by positivity
  have hQ := negative_orderPoly_nonneg hM hDM
  have hfrac : 2 / (1 + D) - 3 / (1 + M * D) =
      (2 * (1 + M * D) - 3 * (1 + D)) / ((1 + D) * (1 + M * D)) := by
    field_simp [hA.ne', hC.ne']
  rw [hfrac, div_le_iff₀ (mul_pos hA hC)]
  nlinarith

/-- A universal negative-part estimate for normalized ratios, one of which is
one, with the sharpened constant `1 / 10`. -/
lemma normalized_ratio_sub_le_one_tenth {t : Finset A} (ht : t.Nonempty)
    {u : A → ℝ} (hu : ∀ b ∈ t, 0 < u b) {a : A} (ha : a ∈ t) (hua : u a = 1) :
    2 / (∑ b ∈ t, u b ^ 2) - 3 / (∑ b ∈ t, u b ^ 3) ≤ 1 / 10 := by
  classical
  let A2 : ℝ := ∑ b ∈ t, u b ^ 2
  let B : ℝ := ∑ b ∈ t, u b ^ 3
  change 2 / A2 - 3 / B ≤ 1 / 10
  have hA : 0 < A2 := by
    dsimp [A2]
    exact sum_pos (fun b hb => sq_pos_of_pos (hu b hb)) ht
  have hB : 0 < B := by
    dsimp [B]
    exact sum_pos (fun b hb => pow_pos (hu b hb) _) ht
  by_cases hpos : 0 < 2 / A2 - 3 / B
  · have hAB : 3 * A2 < 2 * B := by
      have hdiv : 3 / B < 2 / A2 := by linarith
      exact (div_lt_div_iff₀ hB hA).1 hdiv
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image t u ht
    let M : ℝ := u m
    have hM : 0 < M := hu m hm
    have hMA : B ≤ M * A2 := by
      dsimp [A2, B, M]
      calc
        (∑ b ∈ t, u b ^ 3) ≤ ∑ b ∈ t, u m * u b ^ 2 := by
          apply sum_le_sum
          intro b hb
          calc
            u b ^ 3 = u b ^ 2 * u b := by ring
            _ ≤ u b ^ 2 * u m :=
              mul_le_mul_of_nonneg_left (hmax b hb) (sq_nonneg _)
            _ = u m * u b ^ 2 := by ring
        _ = u m * ∑ b ∈ t, u b ^ 2 := by rw [Finset.mul_sum]
    have hthree : (3 : ℝ) * A2 < (2 * M) * A2 := by linarith
    have hM32 : 3 / 2 < M := by nlinarith [hthree, hA]
    have hma : m ≠ a := by
      intro hma
      have hMone : M = 1 := by
        dsimp [M]
        rw [hma, hua]
      rw [hMone] at hM32
      norm_num at hM32
    have hme : m ∈ t.erase a := Finset.mem_erase.2 ⟨hma, hm⟩
    have hAsplit : A2 = 1 + ∑ b ∈ t.erase a, u b ^ 2 := by
      dsimp [A2]
      calc
        (∑ b ∈ t, u b ^ 2) = u a ^ 2 + ∑ b ∈ t.erase a, u b ^ 2 :=
          (Finset.add_sum_erase t (fun b => u b ^ 2) ha).symm
        _ = 1 + ∑ b ∈ t.erase a, u b ^ 2 := by rw [hua]; norm_num
    have hBsplit : B = 1 + ∑ b ∈ t.erase a, u b ^ 3 := by
      dsimp [B]
      calc
        (∑ b ∈ t, u b ^ 3) = u a ^ 3 + ∑ b ∈ t.erase a, u b ^ 3 :=
          (Finset.add_sum_erase t (fun b => u b ^ 3) ha).symm
        _ = 1 + ∑ b ∈ t.erase a, u b ^ 3 := by rw [hua]; norm_num
    let D : ℝ := A2 - 1
    have hDeq : D = ∑ b ∈ t.erase a, u b ^ 2 := by
      dsimp [D]
      rw [hAsplit]
      ring
    have hD0 : 0 ≤ D := by
      rw [hDeq]
      positivity
    have hDM : M ^ 2 ≤ D := by
      rw [hDeq]
      simpa [M] using
        (Finset.single_le_sum (s := t.erase a) (f := fun b => u b ^ 2)
          (fun b _ => sq_nonneg (u b)) hme)
    have hBC : B ≤ 1 + M * D := by
      rw [hBsplit, hDeq]
      have hsum : (∑ b ∈ t.erase a, u b ^ 3) ≤
          M * ∑ b ∈ t.erase a, u b ^ 2 := by
        calc
          (∑ b ∈ t.erase a, u b ^ 3) ≤ ∑ b ∈ t.erase a, M * u b ^ 2 := by
            apply sum_le_sum
            intro b hb
            calc
              u b ^ 3 = u b ^ 2 * u b := by ring
              _ ≤ u b ^ 2 * M :=
                mul_le_mul_of_nonneg_left
                  (hmax b (Finset.mem_erase.1 hb).2) (sq_nonneg _)
              _ = M * u b ^ 2 := by ring
          _ = M * ∑ b ∈ t.erase a, u b ^ 2 := by rw [Finset.mul_sum]
      linarith
    have hC : 0 < 1 + M * D := by positivity
    have hdiv : 3 / (1 + M * D) ≤ 3 / B :=
      div_le_div_of_nonneg_left (by norm_num) hB hBC
    have hscalar := normalized_fraction_le_one_tenth hM.le hDM
    have hAD : 1 + D = A2 := by
      dsimp [D]
      ring
    rw [hAD] at hscalar
    linarith
  · exact (le_of_not_gt hpos).trans (by norm_num)

/-- The exponent-three negative coefficient is at most `1 / 10` on every
nonempty finite menu. -/
lemma neg_menuCoeff_three_le_one_tenth {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ b ∈ t, 0 < q b) {a : A} (ha : a ∈ t) :
    -SafeAgents.Rough.menuCoeff t 3 q a ≤ 1 / 10 := by
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha]
  have hratio : ∀ b ∈ t, 0 < q a / q b :=
    fun b hb => div_pos (hq a ha) (hq b hb)
  have hself : q a / q a = 1 := div_self (hq a ha).ne'
  have h := normalized_ratio_sub_le_one_tenth ht hratio ha hself
  convert h using 1; ring

/-- The sharpened absolute-coefficient cap on menus with at most four entries. -/
lemma sum_abs_menuCoeff_three_le_351_250 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ 351 / 250 := by
  have h := SafeAgents.Rough.Cap4.TwoCap.M7Exact.sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => SafeAgents.Rough.menuCoeff t 3 q a) ht hcard
    (SafeAgents.Rough.sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (fun a ha => menuCoeff_three_le_601_500 ht hcard hq ha)
    (fun a ha => neg_menuCoeff_three_le_one_tenth ht hq ha)
    (by norm_num : 1 + 4 * (1 / 10 : ℝ) ≤ 2 * (601 / 500) - 1)
  norm_num at h ⊢
  exact h

/-- Exact rational arithmetic for the two sign cases and the improvement over
`27 / 19`. -/
lemma sign_case_cap_certificate :
    (1 + 4 * (1 / 10 : ℝ) = 7 / 5) ∧
      (2 * (601 / 500 : ℝ) - 1 = 351 / 250) ∧
      (7 / 5 : ℝ) ≤ 351 / 250 ∧
      (351 / 250 : ℝ) < 141 / 100 ∧
      (351 / 250 : ℝ) < 27 / 19 ∧
      (27 / 19 : ℝ) - 351 / 250 = 81 / 4750 := by
  norm_num

/-- The sharpened cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_three_351_250 :
    SafeAgents.Rough.MenuMeanBound (Fin 4) 4 3 (351 / 250) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_351_250 ht hcard hq

/-- The sharpened coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_three_351_250 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 4 3 (351 / 250) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_351_250 ht hcard hq

/-- The sharp universal exponent-three constant at budget four is at most
`351 / 250`. -/
lemma sharpMenuConstant_four_three_le_351_250 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤ 351 / 250 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_four_three_351_250

/-- An exact rational sandwich using the existing optimized symmetric
four-entry witness. -/
lemma sharpMenuConstant_four_three_sandwich_351_250 :
    (1454343605843099 / 1036453154955281 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤ 351 / 250 :=
  ⟨SafeAgents.Rough.Cap3.FourEntryBetter.fourEntryBetter_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_four_three_le_351_250⟩

/-- The symmetric lower witness remains strictly below the sharpened cap. -/
lemma optimized_symmetric_witness_lt_351_250 :
    (1454343605843099 / 1036453154955281 : ℝ) < 351 / 250 := by
  norm_num

/-- The new sharp-constant upper bound is strictly below the previous `27 / 19`
bound. -/
lemma sharpMenuConstant_four_three_lt_27_19 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 < 27 / 19 :=
  sharpMenuConstant_four_three_le_351_250.trans_lt (by norm_num)

end SafeAgents.Rough.Cap4.ThreeBelow27.M10
