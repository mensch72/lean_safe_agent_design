import Trial.Rules.RoughCapThreeExponentFourTight

/-!
# An exponent-four cap below `10 / 7`

The negative-part certificate is sharpened from `3 / 28` to `107 / 1000`.
The key quartic has the exact square decomposition

`107*t^4 - 2893*t + 4107 =
  107*(t^2 - 7/2)^2 + 749*(t - 2893/1498)^2 + 2029/749`.

As before, at most two coefficients on a three-action menu are negative.
The resulting absolute-coefficient cap is
`1 + 4*(107/1000) = 357/250 < 10/7`.
-/

namespace SafeAgents.Rough.Cap3.BelowTenSevenths.M9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.UpperM7
open SafeAgents.Rough.Cap3.ExponentFourSharpM8

/-- The exact polynomial certificate behind the negative-part bound
`107 / 1000`.  After factoring out `t^3`, the remaining quartic is a
positive constant plus two squares. -/
lemma keyPoly_four_107_1000_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 107 * t ^ 7 - 2893 * t ^ 4 + 4107 * t ^ 3 := by
  have hcert : 107 * t ^ 7 - 2893 * t ^ 4 + 4107 * t ^ 3 =
      t ^ 3 * (107 * (t ^ 2 - 7 / 2) ^ 2 +
        749 * (t - 2893 / 1498) ^ 2 + 2029 / 749) := by
    ring
  rw [hcert]
  positivity

/-- The sharpened one-ratio rational inequality. -/
lemma normalized_neg_four_le_107_1000 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + t ^ 3) - 4 / (1 + t ^ 4) ≤ 107 / 1000 := by
  have h₃ : 0 < 1 + t ^ 3 := by positivity
  have h₄ : 0 < 1 + t ^ 4 := by positivity
  have hg : 3 / (1 + t ^ 3) - 4 / (1 + t ^ 4) =
      (3 * t ^ 4 - 4 * t ^ 3 - 1) / ((1 + t ^ 3) * (1 + t ^ 4)) := by
    field_simp [h₃.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₄)]
  have h := keyPoly_four_107_1000_nonneg ht
  nlinarith

/-- The same sharpened bound for two nonnegative reciprocal ratios. -/
lemma normalized_neg_four_two_le_107_1000 {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 / (1 + (u ^ 3 + v ^ 3)) - 4 / (1 + (u ^ 4 + v ^ 4)) ≤ 107 / 1000 := by
  have hX : 0 < 1 + (u ^ 3 + v ^ 3) := by positivity
  have hY : 0 < 1 + (u ^ 4 + v ^ 4) := by positivity
  have hg : 3 / (1 + (u ^ 3 + v ^ 3)) - 4 / (1 + (u ^ 4 + v ^ 4)) =
      (3 * (u ^ 4 + v ^ 4) - 4 * (u ^ 3 + v ^ 3) - 1) /
        ((1 + (u ^ 3 + v ^ 3)) * (1 + (u ^ 4 + v ^ 4))) := by
    field_simp [hX.ne', hY.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hX hY)]
  have hu' := keyPoly_four_107_1000_nonneg hu
  have hv' := keyPoly_four_107_1000_nonneg hv
  have hcross₁ : 0 ≤ u ^ 3 * v ^ 4 := by positivity
  have hcross₂ : 0 ≤ u ^ 4 * v ^ 3 := by positivity
  nlinarith

variable {A : Type} [DecidableEq A]

/-- The sharpened negative-part bound for a sum of at most two ratios. -/
lemma normalized_neg_four_sum_le_107_1000 {s : Finset A}
    (hcard : s.card ≤ 2) {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ 107 / 1000 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using normalized_neg_four_le_107_1000 (hf x (by simp))
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (normalized_neg_four_two_le_107_1000
        (hf x (by simp)) (hf y (by simp)))

/-- Every exponent-four coefficient on a menu of cardinality at most three
has negative part at most `107 / 1000`. -/
lemma neg_menuCoeff_four_le_107_1000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : -menuCoeff t 4 q a ≤ 107 / 1000 := by
  classical
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have h := normalized_neg_four_sum_le_107_1000 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  rw [menuCoeff_four_eq_normalized_erase ht hq ha]
  linarith

/-- An exact rational evaluation certifying strict slack at ratio `2`. -/
lemma normalized_neg_four_certificate_two_lt_107_1000 :
    3 / (1 + (2 : ℝ) ^ 3) - 4 / (1 + (2 : ℝ) ^ 4) < 107 / 1000 := by
  norm_num

/-- The improved exponent-four absolute-coefficient cap `357 / 250`. -/
lemma sum_abs_menuCoeff_four_le_357_250 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 357 / 250 := by
  classical
  have h := sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 4 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 107 / 1000)
    (fun a ha => neg_menuCoeff_four_le_107_1000 ht hcard hq ha)
  calc
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 1 + 4 * (107 / 1000 : ℝ) := h
    _ = 357 / 250 := by norm_num

/-- The improved coefficient estimate packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_four_357_250 :
    MenuMeanBound (Fin 3) 3 4 (357 / 250) := by
  classical
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_357_250 ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_four_357_250 :
    UniversalMenuBound 3 4 (357 / 250) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_357_250 ht hcard hq

/-- **Exponent-four upper bound strictly below `10 / 7`.** -/
lemma sharpMenuConstant_three_four_le_357_250 :
    sharpMenuConstant 3 4 ≤ 357 / 250 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_three_four_357_250

lemma cap_357_250_lt_ten_sevenths : (357 / 250 : ℝ) < 10 / 7 := by
  norm_num

lemma sharpMenuConstant_three_four_lt_ten_sevenths :
    sharpMenuConstant 3 4 < 10 / 7 :=
  sharpMenuConstant_three_four_le_357_250.trans_lt cap_357_250_lt_ten_sevenths

end SafeAgents.Rough.Cap3.BelowTenSevenths.M9
