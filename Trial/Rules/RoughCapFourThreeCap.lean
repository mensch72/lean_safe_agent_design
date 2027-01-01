import Trial.Rules.RoughCapThreeThreeTwoNegative
import Trial.Rules.RoughCapThreeFourEntryBetter

/-!
# An exponent-three negative-mass cap for four-action menus

The pointwise exponent-three estimate `-menuCoeff ≤ 32 / 243` is valid on
every nonempty finite menu.  On a menu with at most four entries, at most
three coefficients can be negative because all coefficients sum to one.
Consequently the absolute coefficient sum is at most
`1 + 6 * (32 / 243) = 145 / 81`.
-/

namespace SafeAgents.Rough.Cap4.Three.M8NegativeMass

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.M9MinScale

variable {A : Type}

/-- If at most four numbers sum to one and each has negative part at most `B`,
their absolute values sum to at most `1 + 6 * B`.  The point is that at most
three of the numbers can be negative. -/
lemma sum_abs_le_one_add_six_mul_of_card_le_four {t : Finset A} (f : A → ℝ)
    (ht : t.Nonempty) (hcard : t.card ≤ 4) {B : ℝ}
    (hsum : ∑ a ∈ t, f a = 1) (hB : 0 ≤ B) (hneg : ∀ a ∈ t, -f a ≤ B) :
    (∑ a ∈ t, |f a|) ≤ 1 + 6 * B := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a, ha, ha0⟩ := hex
  have hnsub : n ⊂ t :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨a, ha, by simp [not_lt_of_ge ha0]⟩
  have hncard : n.card ≤ 3 := by
    have := Finset.card_lt_card hnsub
    omega
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have hidentity : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hnegSum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * B := by
    calc
      (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, B := by
        apply sum_le_sum
        intro b hb
        exact hneg b (Finset.mem_filter.1 hb).1
      _ = (n.card : ℝ) * B := by simp [nsmul_eq_mul]
  rw [hidentity]
  have hncardR : (n.card : ℝ) ≤ 3 := by exact_mod_cast hncard
  have hmul : (n.card : ℝ) * B ≤ 3 * B :=
    mul_le_mul_of_nonneg_right hncardR hB
  linarith

variable [DecidableEq A]

/-- The exponent-three absolute-coefficient cap `145 / 81` on every nonempty
menu with at most four entries. -/
lemma sum_abs_menuCoeff_three_le_145_81 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ 145 / 81 := by
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have h := sum_abs_le_one_add_six_mul_of_card_le_four
    (fun a => menuCoeff t 3 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 32 / 243)
    (fun a ha => neg_menuCoeff_three_le ht hq ha₀ hmin ha)
  norm_num at h ⊢
  exact h

/-- The exact rational arithmetic in the negative-mass cap. -/
lemma negative_mass_cap_certificate :
    (1 + 6 * (32 / 243 : ℝ) = 145 / 81) := by
  norm_num

/-- The new cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_three_145_81 :
    MenuMeanBound (Fin 4) 4 3 (145 / 81) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_145_81 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_three_145_81 :
    UniversalMenuBound 4 3 (145 / 81) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_145_81 ht hcard hq

/-- The sharp universal exponent-three constant at budget four is at most
`145 / 81`. -/
lemma sharpMenuConstant_four_three_le_145_81 :
    sharpMenuConstant 4 3 ≤ 145 / 81 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_three_145_81

/-- The optimized four-entry rational witness supplies the matching lower
side of an exact budget-four sandwich. -/
lemma optimized_witness_le_sharpMenuConstant_four_three :
    (1454343605843099 / 1036453154955281 : ℝ) ≤ sharpMenuConstant 4 3 :=
  SafeAgents.Rough.Cap3.FourEntryBetter.fourEntryBetter_le_sharpMenuConstant
    (by norm_num)

/-- An exact rational sandwich for the open budget-four exponent-three
constant. -/
lemma sharpMenuConstant_four_three_sandwich :
    (1454343605843099 / 1036453154955281 : ℝ) ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ 145 / 81 :=
  ⟨optimized_witness_le_sharpMenuConstant_four_three,
    sharpMenuConstant_four_three_le_145_81⟩

/-- The optimized witness is strictly below the new upper cap. -/
lemma optimized_witness_lt_145_81 :
    (1454343605843099 / 1036453154955281 : ℝ) < 145 / 81 := by
  norm_num

/-- The clean `7 / 5` lower separator also remains strictly below the cap. -/
lemma seven_fifths_lt_145_81 : (7 / 5 : ℝ) < 145 / 81 := by
  norm_num

/-- The new cap strictly improves the generic cardinality factor `4`. -/
lemma cap_145_81_lt_cardFactor : (145 / 81 : ℝ) < cardFactor 4 3 := by
  norm_num [cardFactor]

/-- Consequently the sharp budget-four constant is strictly below the generic
cardinality factor. -/
lemma sharpMenuConstant_four_three_lt_cardFactor :
    sharpMenuConstant 4 3 < cardFactor 4 3 :=
  sharpMenuConstant_four_three_le_145_81.trans_lt cap_145_81_lt_cardFactor

end SafeAgents.Rough.Cap4.Three.M8NegativeMass
