import Trial.Rules.RoughCapFourFourSixExactNegativeM8

/-!
# Four-action exponent six with a joint negative-part estimate

A negative coefficient is distinct from a minimum entry.  Both entries thus
contribute to the sixth-power normalizer, which improves the universal
negative-part bound from `(5 / 6) ^ 11` to `1 / 8`.  The resulting four-action
absolute-coefficient cap is `3 / 2`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixJointNegative.M8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.BelowCardSix.M9
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8

set_option maxHeartbeats 4000000

/-- The improved universal negative-part constant. -/
noncomputable def negativeCapJointM8 : ℝ := 1 / 8

/-- The improved absolute-coefficient cap. -/
noncomputable def absCapJointM8 : ℝ := 3 / 2

/-- The scalar polynomial certificate for the improved negative estimate. -/
lemma joint_negative_keyPoly_nonneg {x : ℝ} (hx : 6 / 5 ≤ x) :
    0 ≤ x ^ 6 - 40 * x + 49 := by
  let y : ℝ := x - 6 / 5
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hcert : x ^ 6 - 40 * x + 49 =
      (y ^ 4 + (116 / 15) * y ^ 3 + (1924 / 75) * y ^ 2 +
        (32192 / 675) * y + 2769968 / 50625) * (y - 4 / 15) ^ 2 +
      (182264 / 253125) * y + 1083361 / 11390625 := by
    dsimp [y]
    ring
  rw [hcert]
  positivity

/-- The one-variable bound obtained by retaining both the minimum entry and
the selected negative entry in the sixth-power normalizer. -/
lemma joint_negative_scalar_le {x : ℝ} (hx : 6 / 5 ≤ x) :
    (5 * x - 6) / (1 + x ^ 6) ≤ negativeCapJointM8 := by
  have hx0 : 0 < x := by linarith
  have hden : 0 < 1 + x ^ 6 := by positivity
  rw [div_le_iff₀ hden]
  have hpoly := joint_negative_keyPoly_nonneg hx
  dsimp [negativeCapJointM8]
  nlinarith

variable {A : Type} [DecidableEq A]

/-- Every negative exponent-six coefficient has negative part at most `1 / 8`.
The proof keeps the selected entry as well as the minimum entry in `Z₆`. -/
lemma neg_menuCoeff_six_le_negativeCapJointM8 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 6 q a ≤ negativeCapJointM8 := by
  let Z₅ : ℝ := ∑ b ∈ t, q b ^ (-5 : ℝ)
  let Z₆ : ℝ := ∑ b ∈ t, q b ^ (-6 : ℝ)
  let μ : ℝ := Z₅ / Z₆
  let x : ℝ := q a / q a₀
  have hZ₅ : 0 < Z₅ := by
    dsimp [Z₅]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₅ hZ₆
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₅, Z₆]
    exact min_le_sum_neg_five_div_sum_neg_six ht hq hmin
  have hcoeff : menuCoeff t 6 q a =
      (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact menuCoeff_six_eq_ratio ht hq ha
  have hM : 0 ≤ negativeCapJointM8 := by norm_num [negativeCapJointM8]
  by_cases hc : 0 ≤ menuCoeff t 6 q a
  · linarith
  have hcneg : menuCoeff t 6 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₆
  have hbracket : 6 - 5 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (6 : ℝ) / 5 < q a / μ := by
    have h1 : 6 < (5 * q a) / μ := by linarith [hbracket]
    have h2 : 6 * μ < 5 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 6 / 5 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hm
  have ha_ne : a ≠ a₀ := by
    intro haa
    have hx1 : x = 1 := by
      dsimp [x]
      rw [haa, div_self hm.ne']
    rw [hx1] at hx
    norm_num at hx
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hpair : ({a₀, a} : Finset A) ⊆ t := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ha₀
    · exact ha
  have hZ₆pair : q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) ≤ Z₆ := by
    have h : (∑ b ∈ ({a₀, a} : Finset A), q b ^ (-6 : ℝ)) ≤
        ∑ b ∈ t, q b ^ (-6 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun b hb _ => (Real.rpow_pos_of_pos (hq b hb) (-6 : ℝ)).le)
    simpa [Finset.sum_pair (Ne.symm ha_ne), Z₆] using h
  have hweight : q a ^ (-6 : ℝ) / Z₆ ≤ 1 / (1 + x ^ 6) := by
    have hpairpos : 0 < q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) :=
      add_pos (Real.rpow_pos_of_pos hm (-6 : ℝ))
        (Real.rpow_pos_of_pos (hq a ha) (-6 : ℝ))
    have hweight₀ : q a ^ (-6 : ℝ) / Z₆ ≤
        q a ^ (-6 : ℝ) / (q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (hq a ha).le (-6 : ℝ)) hpairpos hZ₆pair
    have heq : q a ^ (-6 : ℝ) / (q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ)) =
        1 / (1 + x ^ 6) := by
      rw [hpow]
      have hxa : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
          Real.rpow_natCast]
      have hma : q a₀ ^ (-6 : ℝ) = (q a₀ ^ (6 : ℕ))⁻¹ := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm.le,
          Real.rpow_natCast]
      rw [hxa, hma]
      field_simp [hm.ne', hx0.ne']
      ring
    exact hweight₀.trans_eq heq
  have hfactor : 5 * q a / q a₀ - 6 = 5 * x - 6 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ)) =
        (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / μ - 6) := by ring
    _ ≤ (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / q a₀ - 6) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 5 * q a / μ = 5 * (q a / μ) := by ring
      have h2q0 : 5 * q a / q a₀ = 5 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) := by rw [hfactor]
    _ ≤ (1 / (1 + x ^ 6)) * (5 * x - 6) := by
      apply mul_le_mul_of_nonneg_right hweight
      linarith
    _ = (5 * x - 6) / (1 + x ^ 6) := by ring
    _ ≤ negativeCapJointM8 := joint_negative_scalar_le hx

/-- The improved ordered sign-case estimate for the absolute coefficient sum
on at most four actions. -/
lemma sum_abs_menuCoeff_six_le_absCapJointM8 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCapJointM8 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have hneg : ∀ a ∈ t, -menuCoeff t 6 q a ≤ negativeCapJointM8 :=
    fun a ha => neg_menuCoeff_six_le_negativeCapJointM8 ht hq ha₀ hmin ha
  have h := SafeAgents.Rough.Cap4.TwoCap.M7Exact.sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 6 q a) ht hcard (sum_menuCoeff ht hq)
    (U := positiveCapM8) (B := negativeCapJointM8)
    (by norm_num [negativeCapJointM8])
    (fun a ha => menuCoeff_six_le_positiveCap_m8 ht hcard hq ha) hneg
    (by norm_num [positiveCapM8, negativeCapJointM8])
  have heq : 2 * positiveCapM8 - 1 = absCapJointM8 := by
    norm_num [positiveCapM8, absCapJointM8]
  rwa [heq] at h

/-- The improved cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCapJointM8 :
    MenuMeanBound (Fin 4) 4 6 absCapJointM8 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapJointM8 ht hcard hq

/-- Explicit-fraction form of the improved canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_three_halves :
    MenuMeanBound (Fin 4) 4 6 (3 / 2) := by
  change MenuMeanBound (Fin 4) 4 6 absCapJointM8
  exact menuMeanBound_fin_four_six_absCapJointM8

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCapJointM8 :
    UniversalMenuBound 4 6 absCapJointM8 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapJointM8 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCapJointM8 :
    sharpMenuConstant 4 6 ≤ absCapJointM8 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCapJointM8

/-- The new cap strictly improves the committed exact-negative cap. -/
lemma absCapJointM8_lt_139527389_90699264 :
    absCapJointM8 < (139527389 / 90699264 : ℝ) := by
  norm_num [absCapJointM8]

/-- The sharp constant itself is strictly below the committed cap. -/
lemma sharpMenuConstant_four_six_lt_139527389_90699264 :
    sharpMenuConstant 4 6 < (139527389 / 90699264 : ℝ) :=
  sharpMenuConstant_four_six_le_absCapJointM8.trans_lt
    absCapJointM8_lt_139527389_90699264

/-- A sharp-constant bracket using the committed high-precision symmetric
witness and the improved upper cap. -/
theorem sharpMenuConstant_four_six_bracket_jointNegativeM8 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ absCapJointM8 := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · exact sharpMenuConstant_four_six_le_absCapJointM8

/-- Explicit-fraction upper endpoint for the improved sharp-constant bracket. -/
theorem sharpMenuConstant_four_six_bracket_three_halves :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ (3 / 2 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · change sharpMenuConstant 4 6 ≤ absCapJointM8
    exact sharpMenuConstant_four_six_le_absCapJointM8

end SafeAgents.Rough.Cap4.FourFourSixJointNegative.M8
