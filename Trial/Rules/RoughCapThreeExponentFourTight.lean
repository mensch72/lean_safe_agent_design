import Trial.Rules.RoughCapThreeExponentFourSharp
import Trial.Rules.RoughCapThreeBridge

/-!
# A tighter exponent-four cap via the rational negative-part bound `3 / 28`

The one-variable polynomial certificate below also controls two reciprocal
ratios. Since at most two coefficients on a three-action menu are negative,
the resulting absolute-coefficient cap is `1 + 4 * (3 / 28) = 10 / 7`.
-/

namespace SafeAgents.Rough.Cap3.ExponentFourTight

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.UpperM7
open SafeAgents.Rough.Cap3.ExponentFourSharpM8

/-- The polynomial certificate for the exponent-four negative part at `3 / 28`.
The constant `31` is exactly the constant needed for the two-ratio certificate. -/
lemma thirtyOne_le_keyPoly_four_three_twentyEighth {t : ℝ} (ht : 0 ≤ t) :
    31 ≤ 3 * t ^ 7 - 81 * t ^ 4 + 115 * t ^ 3 + 31 := by
  have hcert : 3 * t ^ 7 - 81 * t ^ 4 + 115 * t ^ 3 + 31 =
      31 + 3 * t ^ 3 * ((t ^ 2 - 7 / 2) ^ 2 +
        7 * (t - 27 / 14) ^ 2 + 1 / 21) := by ring
  rw [hcert]
  have h : 0 ≤ 3 * t ^ 3 * ((t ^ 2 - 7 / 2) ^ 2 +
      7 * (t - 27 / 14) ^ 2 + 1 / 21) := by positivity
  linarith

/-- The scalar rational inequality used for the new exponent-four cap. -/
lemma normalized_neg_four_le_three_twentyEighth {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + t ^ 3) - 4 / (1 + t ^ 4) ≤ 3 / 28 := by
  have h₃ : 0 < 1 + t ^ 3 := by positivity
  have h₄ : 0 < 1 + t ^ 4 := by positivity
  have hg : 3 / (1 + t ^ 3) - 4 / (1 + t ^ 4) =
      (3 * t ^ 4 - 4 * t ^ 3 - 1) / ((1 + t ^ 3) * (1 + t ^ 4)) := by
    field_simp [h₃.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₄)]
  have h := thirtyOne_le_keyPoly_four_three_twentyEighth ht
  nlinarith

/-- The same rational bound for two nonnegative reciprocal ratios. -/
lemma normalized_neg_four_two_le_three_twentyEighth {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 / (1 + (u ^ 3 + v ^ 3)) - 4 / (1 + (u ^ 4 + v ^ 4)) ≤ 3 / 28 := by
  have hX : 0 < 1 + (u ^ 3 + v ^ 3) := by positivity
  have hY : 0 < 1 + (u ^ 4 + v ^ 4) := by positivity
  have hg : 3 / (1 + (u ^ 3 + v ^ 3)) - 4 / (1 + (u ^ 4 + v ^ 4)) =
      (3 * (u ^ 4 + v ^ 4) - 4 * (u ^ 3 + v ^ 3) - 1) /
        ((1 + (u ^ 3 + v ^ 3)) * (1 + (u ^ 4 + v ^ 4))) := by
    field_simp [hX.ne', hY.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hX hY)]
  have hu' := thirtyOne_le_keyPoly_four_three_twentyEighth hu
  have hv' := thirtyOne_le_keyPoly_four_three_twentyEighth hv
  have hcross₁ : 0 ≤ u ^ 3 * v ^ 4 := by positivity
  have hcross₂ : 0 ≤ u ^ 4 * v ^ 3 := by positivity
  nlinarith

variable {A : Type} [DecidableEq A]

/-- The new negative-part bound for a sum of at most two ratios. -/
lemma normalized_neg_four_sum_le_three_twentyEighth {s : Finset A}
    (hcard : s.card ≤ 2) {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ 3 / 28 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using normalized_neg_four_le_three_twentyEighth (hf x (by simp))
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (normalized_neg_four_two_le_three_twentyEighth
        (hf x (by simp)) (hf y (by simp)))

/-- Every exponent-four coefficient on a menu of cardinality at most three has
negative part at most `3 / 28`. -/
lemma neg_menuCoeff_four_le_three_twentyEighth {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : -menuCoeff t 4 q a ≤ 3 / 28 := by
  classical
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have h := normalized_neg_four_sum_le_three_twentyEighth hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  rw [menuCoeff_four_eq_normalized_erase ht hq ha]
  linarith

/-- An exact rational certificate strictly below the new scalar cap. -/
lemma normalized_neg_four_certificate_two_lt_three_twentyEighth :
    3 / (1 + (2 : ℝ) ^ 3) - 4 / (1 + (2 : ℝ) ^ 4) < 3 / 28 := by
  norm_num

/-- The improved exponent-four absolute-coefficient cap `10 / 7`. -/
lemma sum_abs_menuCoeff_four_le_ten_sevenths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 10 / 7 := by
  classical
  have h := sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 4 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 3 / 28)
    (fun a ha => neg_menuCoeff_four_le_three_twentyEighth ht hcard hq ha)
  calc
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 1 + 4 * (3 / 28 : ℝ) := h
    _ = 10 / 7 := by norm_num

/-- The improved coefficient estimate packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_four_ten_sevenths :
    MenuMeanBound (Fin 3) 3 4 (10 / 7) := by
  classical
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_ten_sevenths ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_four_ten_sevenths :
    UniversalMenuBound 3 4 (10 / 7) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_ten_sevenths ht hcard hq

/-- **Exponent-four upper bound below `13 / 9`.** -/
lemma sharpMenuConstant_three_four_le_ten_sevenths :
    sharpMenuConstant 3 4 ≤ 10 / 7 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_three_four_ten_sevenths

lemma ten_sevenths_lt_thirteen_ninths : (10 / 7 : ℝ) < 13 / 9 := by
  norm_num

end SafeAgents.Rough.Cap3.ExponentFourTight
