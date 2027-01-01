import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeUpper

/-!
# An exponent-four upper bound for the three-action sharp constant

At exponent four the generic cardinality estimate gives `sharpMenuConstant 3 4 ≤ 5`.
By bounding the negative part of every menu coefficient at exponent four by the
sharp scalar maximum `2187 / 16384` (attained at `x = 16/9`), we improve this to
`sharpMenuConstant 3 4 ≤ 6283 / 4096`.
-/

namespace SafeAgents.Rough.Cap3.ExponentBounds

open scoped Real
open Finset Set
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.UpperM7
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.FiniteMenuCap

variable {A : Type} [DecidableEq A]

/-- At exponent four the smallest value is at most the ratio of the negative
third-power and fourth-power normalizers. -/
lemma min_le_sum_neg_three_div_sum_neg_four {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-3 : ℝ)) / (∑ a ∈ t, q a ^ (-4 : ℝ)) := by
  have hZ₄ : 0 < ∑ a ∈ t, q a ^ (-4 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-4 : ℝ) ≤ q a ^ (-3 : ℝ) := by
    intro a ha
    rw [show (-3 : ℝ) = 1 + (-4) by norm_num, Real.rpow_add (hq a ha),
      Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₄).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

/-- The exponent-four menu coefficient as a fourth-power weight times a bracket. -/
lemma menuCoeff_four_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 4 q a =
      (q a ^ (-4 : ℝ) / (∑ b ∈ t, q b ^ (-4 : ℝ))) *
        (4 - 3 * q a / ((∑ b ∈ t, q b ^ (-3 : ℝ)) /
          (∑ b ∈ t, q b ^ (-4 : ℝ)))) := by
  have hZ₃ : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₄ : 0 < ∑ b ∈ t, q b ^ (-4 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-3 : ℝ) = q a * q a ^ (-4 : ℝ) := by
    rw [show (-3 : ℝ) = 1 + (-4) by norm_num, Real.rpow_add (hq a ha),
      Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₃.ne', hZ₄.ne']
  rw [hpow]
  ring

/-- The scalar bound behind the exponent-four negative-coefficient estimate.
The maximum occurs at `x = 16/9`. -/
lemma rpow_neg_four_mul_three_sub_four_le {x : ℝ} (hx : 4 / 3 ≤ x) :
    x ^ (-4 : ℝ) * (3 * x - 4) ≤ 2187 / 16384 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-4 : ℝ) = (x ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (4 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : 2187 * x ^ 4 - 49152 * x + 65536 =
      (9 * x - 16) ^ 2 * (27 * x ^ 2 + 96 * x + 256) := by ring
  have hnonneg : 0 ≤ (9 * x - 16) ^ 2 * (27 * x ^ 2 + 96 * x + 256) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hpoly : 0 ≤ 2187 * x ^ 4 - 49152 * x + 65536 := by
    rwa [hfactor]
  norm_num at hpoly ⊢
  nlinarith

/-- Every exponent-four menu coefficient has negative part at most
`2187 / 16384`. -/
lemma neg_menuCoeff_four_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 4 q a ≤ 2187 / 16384 := by
  let Z₃ : ℝ := ∑ b ∈ t, q b ^ (-3 : ℝ)
  let Z₄ : ℝ := ∑ b ∈ t, q b ^ (-4 : ℝ)
  let μ : ℝ := Z₃ / Z₄
  let x : ℝ := q a / q a₀
  have hZ₃ : 0 < Z₃ := by
    dsimp [Z₃]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₄ : 0 < Z₄ := by
    dsimp [Z₄]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₃ hZ₄
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₃, Z₄]
    exact min_le_sum_neg_three_div_sum_neg_four ht hq hmin
  have hZ₄min : q a₀ ^ (-4 : ℝ) ≤ Z₄ := by
    dsimp [Z₄]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 4 q a =
      (q a ^ (-4 : ℝ) / Z₄) * (4 - 3 * q a / μ) := by
    dsimp [μ, Z₃, Z₄]
    exact menuCoeff_four_eq_ratio ht hq ha
  by_cases hc : 0 ≤ menuCoeff t 4 q a
  · linarith
  have hcneg : menuCoeff t 4 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-4 : ℝ) / Z₄ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₄
  have hbracket : 4 - 3 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-4 : ℝ) / Z₄) * (4 - 3 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (4 : ℝ) / 3 < q a / μ := by
    have h1 : 4 < 3 * q a / μ := by linarith [hbracket]
    have h2 : 4 * μ < 3 * q a := by
      have := (lt_div_iff₀ hμ).mp h1
      nlinarith
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 4 / 3 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-4 : ℝ) = q a₀ ^ (-4 : ℝ) * x ^ (-4 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-4 : ℝ) / Z₄ ≤ x ^ (-4 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₄).2
    have hmul := mul_le_mul_of_nonneg_right hZ₄min
      (Real.rpow_nonneg hx0.le (-4 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 3 * q a / q a₀ - 4 = 3 * x - 4 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-4 : ℝ) / Z₄) * (4 - 3 * q a / μ)) =
        (q a ^ (-4 : ℝ) / Z₄) * (3 * q a / μ - 4) := by ring
    _ ≤ (q a ^ (-4 : ℝ) / Z₄) * (3 * q a / q a₀ - 4) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h3q : 3 * q a / μ = 3 * (q a / μ) := by ring
      have h3q0 : 3 * q a / q a₀ = 3 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-4 : ℝ) / Z₄) * (3 * x - 4) := by rw [hfactor]
    _ ≤ x ^ (-4 : ℝ) * (3 * x - 4) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ 2187 / 16384 := rpow_neg_four_mul_three_sub_four_le hx

/-- At exponent four every three-action coefficient sum is at most
`6283 / 4096`, strictly below the cardinality cap `5`. -/
lemma sum_abs_menuCoeff_four_le {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 6283 / 4096 := by
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have h := sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 4 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 2187 / 16384)
    (fun a ha => neg_menuCoeff_four_le ht hq ha₀ hmin ha)
  norm_num at h ⊢
  exact h

/-- The exponent-four coefficient estimate gives a genuine three-action
menu-mean bound `6283 / 4096`. -/
lemma menuMeanBound_fin_three_four :
    MenuMeanBound (Fin 3) 3 4 (6283 / 4096) := by
  classical
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le ht hcard hq

/-- The bound is universal over action types after reindexing. -/
lemma universalMenuBound_three_four : UniversalMenuBound 3 4 (6283 / 4096) := by
  intro Ar
  exact menuMeanBound_of_fin menuMeanBound_fin_three_four Ar

/-- **Improved exponent-four upper bound.**  The sharp universal constant at
budget three and exponent four is at most `6283 / 4096`. -/
lemma sharpMenuConstant_three_four_le : sharpMenuConstant 3 4 ≤ 6283 / 4096 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_four

/-- The new exponent-four upper bound is strictly below the cardinality cap `5`. -/
lemma exponentFour_upper_lt_cardFactor :
    (6283 / 4096 : ℝ) < cardFactor 3 4 := by
  norm_num [cardFactor]

end SafeAgents.Rough.Cap3.ExponentBounds
