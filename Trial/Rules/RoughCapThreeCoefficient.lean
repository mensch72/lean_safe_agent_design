import Trial.Rules.RoughMenuDerivative
import Trial.Rules.RoughFiniteMenuCap
import Trial.Rules.RoughPacedEven

/-!
# A minimum-scaled coefficient estimate for three-action menus
-/

namespace SafeAgents.Rough.Cap3.M9MinScale

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_two_div_sum_neg_three {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-2 : ℝ)) / (∑ a ∈ t, q a ^ (-3 : ℝ)) := by
  have hZ₃ : 0 < ∑ a ∈ t, q a ^ (-3 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-3 : ℝ) ≤ q a ^ (-2 : ℝ) := by
    intro a ha
    rw [show (-2 : ℝ) = 1 + (-3) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha) (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₃).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma min_rpow_neg_three_le_sum {t : Finset A} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t) :
    q a₀ ^ (-3 : ℝ) ≤ ∑ a ∈ t, q a ^ (-3 : ℝ) := by
  exact single_le_sum (fun a ha => (Real.rpow_pos_of_pos (hq a ha) _).le) ha₀

lemma menuCoeff_three_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 3 q a =
      (q a ^ (-3 : ℝ) / (∑ b ∈ t, q b ^ (-3 : ℝ))) *
        (3 - 2 * q a / ((∑ b ∈ t, q b ^ (-2 : ℝ)) /
          (∑ b ∈ t, q b ^ (-3 : ℝ)))) := by
  have hZ₂ : 0 < ∑ b ∈ t, q b ^ (-2 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₃ : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-2 : ℝ) = q a * q a ^ (-3 : ℝ) := by
    rw [show (-2 : ℝ) = 1 + (-3) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₂.ne', hZ₃.ne']
  rw [hpow]
  ring

lemma rpow_neg_three_mul_le {x : ℝ} (hx : 3 / 2 ≤ x) :
    x ^ (-3 : ℝ) * (2 * x - 3) ≤ 32 / 243 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-3 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (3 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : 32 * x ^ 3 - 486 * x + 729 =
      (32 * x + 144) * (x - 9 / 4) ^ 2 := by ring
  have hnonneg : 0 ≤ (32 * x + 144) * (x - 9 / 4) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [← hfactor] at hnonneg
  norm_num at hnonneg ⊢
  linarith

lemma neg_menuCoeff_three_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 3 q a ≤ 32 / 243 := by
  let Z₂ : ℝ := ∑ b ∈ t, q b ^ (-2 : ℝ)
  let Z₃ : ℝ := ∑ b ∈ t, q b ^ (-3 : ℝ)
  let μ : ℝ := Z₂ / Z₃
  let x : ℝ := q a / q a₀
  have hZ₂ : 0 < Z₂ := by
    dsimp [Z₂]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₃ : 0 < Z₃ := by
    dsimp [Z₃]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₂ hZ₃
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₂, Z₃]
    exact min_le_sum_neg_two_div_sum_neg_three ht hq hmin
  have hZ₃min : q a₀ ^ (-3 : ℝ) ≤ Z₃ := by
    dsimp [Z₃]
    exact min_rpow_neg_three_le_sum hq ha₀
  have hcoeff : menuCoeff t 3 q a =
      (q a ^ (-3 : ℝ) / Z₃) * (3 - 2 * q a / μ) := by
    dsimp [μ, Z₂, Z₃]
    exact menuCoeff_three_eq_ratio ht hq ha
  by_cases hc : 0 ≤ menuCoeff t 3 q a
  · linarith
  have hcneg : menuCoeff t 3 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-3 : ℝ) / Z₃ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₃
  have hbracket : 3 - 2 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-3 : ℝ) / Z₃) * (3 - 2 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (3 : ℝ) / 2 < q a / μ := by
    have h1 : 3 < (2 * q a) / μ := by linarith [hbracket]
    have h2 : 3 * μ < 2 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 3 / 2 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-3 : ℝ) = q a₀ ^ (-3 : ℝ) * x ^ (-3 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-3 : ℝ) / Z₃ ≤ x ^ (-3 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₃).2
    have hmul := mul_le_mul_of_nonneg_right hZ₃min (Real.rpow_nonneg hx0.le (-3 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 2 * q a / q a₀ - 3 = 2 * x - 3 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-3 : ℝ) / Z₃) * (3 - 2 * q a / μ)) =
        (q a ^ (-3 : ℝ) / Z₃) * (2 * q a / μ - 3) := by ring
    _ ≤ (q a ^ (-3 : ℝ) / Z₃) * (2 * q a / q a₀ - 3) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 2 * q a / μ = 2 * (q a / μ) := by ring
      have h2q0 : 2 * q a / q a₀ = 2 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-3 : ℝ) / Z₃) * (2 * x - 3) := by rw [hfactor]
    _ ≤ x ^ (-3 : ℝ) * (2 * x - 3) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ 32 / 243 := rpow_neg_three_mul_le hx

end SafeAgents.Rough.Cap3.M9MinScale
