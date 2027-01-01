import Trial.Rules.RoughCapThreeExponentFourUpper
import Trial.Rules.RoughCapThreeBridge

/-!
# A joint exponent-four coefficient cap via reciprocal ratios

For a selected entry, the exponent-four coefficient is determined by the at
most two reciprocal ratios of the other entries.  The negative part is at most
`1 / 9`; the proof is a direct rational certificate, rather than the looser
scalar estimate `2187 / 16384`.  Since at most two coefficients can be
negative, this gives the absolute-coefficient cap `13 / 9`.
-/

namespace SafeAgents.Rough.Cap3.ExponentFourSharpM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.UpperM7

/-- The one-variable polynomial certificate for the exponent-four negative
part.  In fact the polynomial is at least `10` on the nonnegative axis. -/
lemma ten_le_keyPoly_four {t : ℝ} (ht : 0 ≤ t) :
    10 ≤ t ^ 7 - 26 * t ^ 4 + 37 * t ^ 3 + 10 := by
  have hcert : t ^ 7 - 26 * t ^ 4 + 37 * t ^ 3 + 10 =
      10 + t ^ 3 * ((t ^ 2 - 7 / 2) ^ 2 +
        7 * (t - 13 / 7) ^ 2 + 17 / 28) := by ring
  rw [hcert]
  have h₁ : 0 ≤ t ^ 3 * ((t ^ 2 - 7 / 2) ^ 2 +
      7 * (t - 13 / 7) ^ 2 + 17 / 28) := by positivity
  linarith

/-- The scalar rational inequality behind the pointwise negative-part bound. -/
lemma normalized_neg_four_le_one_ninth {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + t ^ 3) - 4 / (1 + t ^ 4) ≤ 1 / 9 := by
  have h₃ : 0 < 1 + t ^ 3 := by positivity
  have h₄ : 0 < 1 + t ^ 4 := by positivity
  have hg : 3 / (1 + t ^ 3) - 4 / (1 + t ^ 4) =
      (3 * t ^ 4 - 4 * t ^ 3 - 1) / ((1 + t ^ 3) * (1 + t ^ 4)) := by
    field_simp [h₃.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₄)]
  have h := ten_le_keyPoly_four ht
  nlinarith

/-- The two-ratio rational inequality.  Its polynomial certificate is the sum
of the two one-variable certificates, plus two nonnegative cross terms. -/
lemma normalized_neg_four_two_le_one_ninth {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 / (1 + (u ^ 3 + v ^ 3)) - 4 / (1 + (u ^ 4 + v ^ 4)) ≤ 1 / 9 := by
  have hX : 0 < 1 + (u ^ 3 + v ^ 3) := by positivity
  have hY : 0 < 1 + (u ^ 4 + v ^ 4) := by positivity
  have hg : 3 / (1 + (u ^ 3 + v ^ 3)) - 4 / (1 + (u ^ 4 + v ^ 4)) =
      (3 * (u ^ 4 + v ^ 4) - 4 * (u ^ 3 + v ^ 3) - 1) /
        ((1 + (u ^ 3 + v ^ 3)) * (1 + (u ^ 4 + v ^ 4))) := by
    field_simp [hX.ne', hY.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hX hY)]
  have hu' := ten_le_keyPoly_four hu
  have hv' := ten_le_keyPoly_four hv
  have hcross₁ : 0 ≤ u ^ 3 * v ^ 4 := by positivity
  have hcross₂ : 0 ≤ u ^ 4 * v ^ 3 := by positivity
  nlinarith

variable {A : Type} [DecidableEq A]

/-- The same rational bound for a sum of at most two nonnegative ratios. -/
lemma normalized_neg_four_sum_le_one_ninth {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ 1 / 9 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using normalized_neg_four_le_one_ninth (hf x (by simp))
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (normalized_neg_four_two_le_one_ninth (hf x (by simp)) (hf y (by simp)))

/-- Scale the selected entry to one in the exponent-four coefficient formula. -/
lemma menuCoeff_four_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 4 q a =
      4 / (∑ b ∈ t, (q a / q b) ^ 4) -
        3 / (∑ b ∈ t, (q a / q b) ^ 3) := by
  have hZ₃pos : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₄pos : 0 < ∑ b ∈ t, q b ^ (-4 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₃pos : 0 < ∑ b ∈ t, (q a / q b) ^ 3 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₄pos : 0 < ∑ b ∈ t, (q a / q b) ^ 4 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₃ (b : A) (hb : b ∈ t) : q b ^ (-3 : ℝ) = ((q b) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₄ (b : A) (hb : b ∈ t) : q b ^ (-4 : ℝ) = ((q b) ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₃ : (∑ b ∈ t, (q a / q b) ^ 3) =
      q a ^ 3 * ∑ b ∈ t, q b ^ (-3 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) = ∑ b ∈ t, q a ^ 3 * ((q b) ^ 3)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 3 * ∑ b ∈ t, ((q b) ^ 3)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 3 * ∑ b ∈ t, q b ^ (-3 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₃ b hb).symm)
  have hN₄ : (∑ b ∈ t, (q a / q b) ^ 4) =
      q a ^ 4 * ∑ b ∈ t, q b ^ (-4 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 4) = ∑ b ∈ t, q a ^ 4 * ((q b) ^ 4)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 4 * ∑ b ∈ t, ((q b) ^ 4)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 4 * ∑ b ∈ t, q b ^ (-4 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₄ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₃, hN₄]
  field_simp [hZ₃pos.ne', hZ₄pos.ne', hN₃pos.ne', hN₄pos.ne']
  rw [hpow₃ a ha, hpow₄ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-four coefficient using only the other entries' ratios. -/
lemma menuCoeff_four_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 4 q a =
      4 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 4) -
        3 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3) := by
  classical
  have hsum₃ : (∑ b ∈ t, (q a / q b) ^ 3) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) =
          (q a / q a) ^ 3 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 3) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₄ : (∑ b ∈ t, (q a / q b) ^ 4) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 4 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 4) =
          (q a / q a) ^ 4 + ∑ b ∈ t.erase a, (q a / q b) ^ 4 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 4) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 4 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_four_eq_normalized ht hq ha
  rwa [hsum₃, hsum₄] at hcoeff

/-- Every exponent-four coefficient on a menu of cardinality at most three has
negative part at most `1 / 9`. -/
lemma neg_menuCoeff_four_le_one_ninth {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : -menuCoeff t 4 q a ≤ 1 / 9 := by
  classical
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have h := normalized_neg_four_sum_le_one_ninth hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  rw [menuCoeff_four_eq_normalized_erase ht hq ha]
  linarith

/-- The sharp rational certificate at ratio `2` is `5 / 51 < 1 / 9`. -/
lemma normalized_neg_four_certificate_two :
    3 / (1 + (2 : ℝ) ^ 3) - 4 / (1 + (2 : ℝ) ^ 4) = 5 / 51 := by
  norm_num

lemma normalized_neg_four_certificate_two_lt :
    3 / (1 + (2 : ℝ) ^ 3) - 4 / (1 + (2 : ℝ) ^ 4) < 1 / 9 := by
  rw [normalized_neg_four_certificate_two]
  norm_num

/-- The improved exponent-four absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_four_le_thirteen_ninths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 13 / 9 := by
  classical
  have h := sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 4 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 9)
    (fun a ha => neg_menuCoeff_four_le_one_ninth ht hcard hq ha)
  calc
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 1 + 4 * (1 / 9 : ℝ) := h
    _ = 13 / 9 := by norm_num

/-- The improved coefficient estimate packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_four_thirteen_ninths :
    MenuMeanBound (Fin 3) 3 4 (13 / 9) := by
  classical
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_thirteen_ninths ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_four_thirteen_ninths :
    UniversalMenuBound 3 4 (13 / 9) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_thirteen_ninths ht hcard hq

/-- **Improved exponent-four upper bound.** -/
lemma sharpMenuConstant_three_four_le_thirteen_ninths :
    sharpMenuConstant 3 4 ≤ 13 / 9 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_three_four_thirteen_ninths

/-- The new cap is strictly below the previous `6283 / 4096` cap. -/
lemma thirteen_ninths_lt_previous_cap :
    (13 / 9 : ℝ) < 6283 / 4096 := by norm_num

end SafeAgents.Rough.Cap3.ExponentFourSharpM8
