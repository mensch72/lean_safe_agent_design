import Trial.Rules.RoughCapFourFourSixGlobalMajorantM8

/-!
# Four-action exponent six with the exact universal negative constant

The preceding global-majorant certificate rounds `(5 / 6) ^ 11` up to
`13459 / 100000`.  This file keeps its positive bound and sign-case split,
but uses the exact rational negative constant `48828125 / 362797056`.
The resulting absolute-coefficient cap is `139527389 / 90699264`, strictly
below the preceding cap `38459 / 25000`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixExactNegative.M8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8

/-- The exact universal exponent-six negative-part constant. -/
noncomputable def negativeCapExactM8 : ℝ := 48828125 / 362797056

/-- The resulting sharpened absolute-coefficient cap. -/
noncomputable def absCapExactM8 : ℝ := 139527389 / 90699264

lemma negativeCapExactM8_eq : negativeCapExactM8 = (5 / 6 : ℝ) ^ 11 := by
  norm_num [negativeCapExactM8]

lemma absCapExactM8_eq : absCapExactM8 = 1 + 4 * negativeCapExactM8 := by
  norm_num [absCapExactM8, negativeCapExactM8]

variable {A : Type} [DecidableEq A]

/-- Every exponent-six coefficient has negative part at most the exact
universal constant, without any cardinality restriction. -/
lemma neg_menuCoeff_six_le_negativeCapExactM8 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 6 q a ≤ negativeCapExactM8 := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  apply (SafeAgents.Rough.Cap3.BelowCardSix.M9.neg_menuCoeff_six_le
    ht hq ha₀ hmin ha).trans
  norm_num [negativeCapExactM8]

/-- The exact-negative ordered sign-case estimate for the absolute coefficient
sum on at most four actions.  The one-positive and at-least-two-positive cases
are preserved from the preceding certificate. -/
lemma sum_abs_menuCoeff_six_le_absCapExactM8 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCapExactM8 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCapExactM8
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hp1 : p.card = 1
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
    have hap : a ∈ p := by rw [ha_eq]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
    have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
    have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
      calc
        (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
          simpa only [n, p] using
            (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
        _ = 1 := hsum
    rw [hsum_p] at hsum_split
    have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [habs, hneg_sum]
    have hfa : f a ≤ positiveCapM8 := by
      dsimp [f]
      exact menuCoeff_six_le_positiveCap_m8 ht hcard hq hat
    have hcap : 2 * positiveCapM8 - 1 ≤ absCapExactM8 := by
      norm_num [positiveCapM8, absCapExactM8]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * negativeCapExactM8 := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, negativeCapExactM8 := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact neg_menuCoeff_six_le_negativeCapExactM8 ht hq hb'.1
        _ = (n.card : ℝ) * negativeCapExactM8 := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn_le
    have hB : 0 ≤ negativeCapExactM8 := by norm_num [negativeCapExactM8]
    have hmul : (n.card : ℝ) * negativeCapExactM8 ≤ 2 * negativeCapExactM8 :=
      mul_le_mul_of_nonneg_right hncardR hB
    rw [habs]
    have hcap : 1 + 2 * (2 * negativeCapExactM8) ≤ absCapExactM8 := by
      norm_num [negativeCapExactM8, absCapExactM8]
    linarith

/-- The sharpened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCapExactM8 :
    MenuMeanBound (Fin 4) 4 6 absCapExactM8 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapExactM8 ht hcard hq

/-- Explicit-fraction form of the sharpened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_139527389_90699264 :
    MenuMeanBound (Fin 4) 4 6 (139527389 / 90699264) := by
  change MenuMeanBound (Fin 4) 4 6 absCapExactM8
  exact menuMeanBound_fin_four_six_absCapExactM8

/-- The sharpened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCapExactM8 :
    UniversalMenuBound 4 6 absCapExactM8 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapExactM8 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCapExactM8 :
    sharpMenuConstant 4 6 ≤ absCapExactM8 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCapExactM8

/-- The exact-negative cap strictly improves the preceding rational cap. -/
lemma absCapExactM8_lt_38459_25000 : absCapExactM8 < (38459 / 25000 : ℝ) := by
  norm_num [absCapExactM8]

/-- The sharp constant itself is strictly below the preceding cap. -/
lemma sharpMenuConstant_four_six_lt_38459_25000 :
    sharpMenuConstant 4 6 < (38459 / 25000 : ℝ) :=
  sharpMenuConstant_four_six_le_absCapExactM8.trans_lt absCapExactM8_lt_38459_25000

/-- A sharp-constant bracket using the committed high-precision symmetric
witness and the exact-negative upper cap. -/
theorem sharpMenuConstant_four_six_bracket_exactNegativeM8 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ absCapExactM8 := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · exact sharpMenuConstant_four_six_le_absCapExactM8

/-- Explicit-fraction upper endpoint for the sharpened sharp-constant bracket. -/
theorem sharpMenuConstant_four_six_bracket_139527389_90699264 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧
        sharpMenuConstant 4 6 ≤ (139527389 / 90699264 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · change sharpMenuConstant 4 6 ≤ absCapExactM8
    exact sharpMenuConstant_four_six_le_absCapExactM8

end SafeAgents.Rough.Cap4.FourFourSixExactNegative.M8
