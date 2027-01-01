import Trial.Rules.RoughCapFourThreeCap

/-!
# An order-statistic negative-mass bound at exponent three

For normalized positive ratios `u`, with one ratio equal to one, write
`A = ∑ u²` and `B = ∑ u³`.  If `M` is the largest ratio and `D = A - 1`,
then in the nontrivial case `M > 3/2`, `M² ≤ D`, and `B ≤ 1 + M * D`.
The rational polynomial certificate below therefore bounds
`2 / A - 3 / B` by `2 / 19`.  On menus of cardinality at most four this
gives the absolute-coefficient cap `1 + 6 * (2 / 19) = 31 / 19`.
-/

namespace SafeAgents.Rough.Cap4.ThreeBelow.OrderStatisticM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeMassThreeM10

/-- The one-variable rational square certificate behind the order-statistic bound. -/
lemma cubic_certificate {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x ^ 3 - 18 * x + 59 / 2 := by
  have hid : x ^ 3 - 18 * x + 59 / 2 =
      (x - 49 / 20) ^ 2 * (x + 49 / 10) + (3 / 400) * x + 351 / 4000 := by
    ring
  rw [hid]
  have h₁ : 0 ≤ (x - 49 / 20) ^ 2 * (x + 49 / 10) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h₂ : 0 ≤ (3 / 400 : ℝ) * x := mul_nonneg (by norm_num) hx
  linarith

/-- The two-variable polynomial obtained after clearing denominators. -/
lemma order_polynomial_nonneg {M D : ℝ} (hM : 0 ≤ M) (hDM : M ^ 2 ≤ D) :
    0 ≤ M * D ^ 2 + (59 / 2 - 18 * M) * D + 21 / 2 := by
  have hS : 0 ≤ M ^ 3 - 18 * M + 59 / 2 := cubic_certificate hM
  have hP : 0 ≤ M ^ 5 - 18 * M ^ 3 + (59 / 2) * M ^ 2 + 21 / 2 := by
    have hmul := mul_nonneg (sq_nonneg M) hS
    nlinarith
  have hR : 0 ≤ 2 * M ^ 3 - 18 * M + 59 / 2 := by
    have hcube : 0 ≤ M ^ 3 := pow_nonneg hM 3
    nlinarith
  have hE : 0 ≤ D - M ^ 2 := sub_nonneg.mpr hDM
  have hER : 0 ≤ (D - M ^ 2) * (2 * M ^ 3 - 18 * M + 59 / 2) :=
    mul_nonneg hE hR
  have hME : 0 ≤ M * (D - M ^ 2) ^ 2 :=
    mul_nonneg hM (sq_nonneg _)
  nlinarith

/-- Clearing denominators in the order-statistic estimate. -/
lemma normalized_fraction_le {M D : ℝ} (hM : 0 ≤ M) (hDM : M ^ 2 ≤ D) :
    2 / (1 + D) - 3 / (1 + M * D) ≤ 2 / 19 := by
  have hD : 0 ≤ D := (sq_nonneg M).trans hDM
  have hA : 0 < 1 + D := by linarith
  have hC : 0 < 1 + M * D := by positivity
  have hQ := order_polynomial_nonneg hM hDM
  have hfrac : 2 / (1 + D) - 3 / (1 + M * D) =
      (2 * (1 + M * D) - 3 * (1 + D)) / ((1 + D) * (1 + M * D)) := by
    field_simp [hA.ne', hC.ne']
  rw [hfrac, div_le_iff₀ (mul_pos hA hC)]
  nlinarith

variable {ι : Type} [DecidableEq ι]

/-- A universal negative-part estimate for normalized ratios, one of which is one. -/
lemma normalized_ratio_sub_le {t : Finset ι} (ht : t.Nonempty)
    {u : ι → ℝ} (hu : ∀ b ∈ t, 0 < u b) {a : ι} (ha : a ∈ t) (hua : u a = 1) :
    2 / (∑ b ∈ t, u b ^ 2) - 3 / (∑ b ∈ t, u b ^ 3) ≤ 2 / 19 := by
  classical
  let A : ℝ := ∑ b ∈ t, u b ^ 2
  let B : ℝ := ∑ b ∈ t, u b ^ 3
  change 2 / A - 3 / B ≤ 2 / 19
  have hA : 0 < A := by
    dsimp [A]
    exact sum_pos (fun b hb => sq_pos_of_pos (hu b hb)) ht
  have hB : 0 < B := by
    dsimp [B]
    exact sum_pos (fun b hb => pow_pos (hu b hb) _) ht
  by_cases hpos : 0 < 2 / A - 3 / B
  · have hAB : 3 * A < 2 * B := by
      have hdiv : 3 / B < 2 / A := by linarith
      exact (div_lt_div_iff₀ hB hA).1 hdiv
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image t u ht
    let M : ℝ := u m
    have hM : 0 < M := hu m hm
    have hMA : B ≤ M * A := by
      dsimp [A, B, M]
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
    have hthree : (3 : ℝ) * A < (2 * M) * A := by linarith
    have hM32 : 3 / 2 < M := by nlinarith [hthree, hA]
    have hma : m ≠ a := by
      intro hma
      have hMone : M = 1 := by
        dsimp [M]
        rw [hma, hua]
      rw [hMone] at hM32
      norm_num at hM32
    have hme : m ∈ t.erase a := Finset.mem_erase.2 ⟨hma, hm⟩
    have hAsplit : A = 1 + ∑ b ∈ t.erase a, u b ^ 2 := by
      dsimp [A]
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
    let D : ℝ := A - 1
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
    have hscalar := normalized_fraction_le hM.le hDM
    have hAD : 1 + D = A := by
      dsimp [D]
      ring
    rw [hAD] at hscalar
    linarith
  · exact (le_of_not_gt hpos).trans (by norm_num)

variable {A : Type} [DecidableEq A]

/-- The exponent-three negative coefficient is at most `2 / 19` on every
nonempty finite menu. -/
lemma neg_menuCoeff_three_le_two_nineteenths {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ b ∈ t, 0 < q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 3 q a ≤ 2 / 19 := by
  rw [menuCoeff_three_eq_normalized ht hq ha]
  have hratio : ∀ b ∈ t, 0 < q a / q b :=
    fun b hb => div_pos (hq a ha) (hq b hb)
  have hself : q a / q a = 1 := div_self (hq a ha).ne'
  have h := normalized_ratio_sub_le ht hratio ha hself
  convert h using 1 <;> ring

/-- The improved absolute-coefficient cap on menus with at most four entries. -/
lemma sum_abs_menuCoeff_three_le_31_19 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ 31 / 19 := by
  have h := SafeAgents.Rough.Cap4.Three.M8NegativeMass.sum_abs_le_one_add_six_mul_of_card_le_four
    (fun a => menuCoeff t 3 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 2 / 19)
    (fun a ha => neg_menuCoeff_three_le_two_nineteenths ht hq ha)
  calc
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ 1 + 6 * (2 / 19 : ℝ) := h
    _ = 31 / 19 := by norm_num

/-- The exact rational arithmetic in the new negative-mass cap. -/
lemma negative_mass_cap_certificate :
    (1 + 6 * (2 / 19 : ℝ) = 31 / 19) := by
  norm_num

/-- The new cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_three_31_19 :
    MenuMeanBound (Fin 4) 4 3 (31 / 19) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_31_19 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_three_31_19 :
    UniversalMenuBound 4 3 (31 / 19) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_31_19 ht hcard hq

/-- The sharp universal exponent-three constant at budget four is at most `31 / 19`. -/
lemma sharpMenuConstant_four_three_le_31_19 :
    sharpMenuConstant 4 3 ≤ 31 / 19 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_three_31_19

/-- An exact rational sandwich using the existing optimized four-entry witness. -/
lemma sharpMenuConstant_four_three_sandwich_31_19 :
    (1454343605843099 / 1036453154955281 : ℝ) ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ 31 / 19 :=
  ⟨SafeAgents.Rough.Cap4.Three.M8NegativeMass.optimized_witness_le_sharpMenuConstant_four_three,
    sharpMenuConstant_four_three_le_31_19⟩

/-- The new cap is strictly below `5 / 3`. -/
lemma cap_31_19_lt_five_thirds : (31 / 19 : ℝ) < 5 / 3 := by
  norm_num

/-- The new cap strictly improves the previous `145 / 81` cap. -/
lemma cap_31_19_lt_145_81 : (31 / 19 : ℝ) < 145 / 81 := by
  norm_num

/-- The optimized lower witness remains strictly below the new cap. -/
lemma optimized_witness_lt_31_19 :
    (1454343605843099 / 1036453154955281 : ℝ) < 31 / 19 := by
  norm_num

end SafeAgents.Rough.Cap4.ThreeBelow.OrderStatisticM9
