import Trial.Rules.RoughCapThreeExponentLimit

/-!
# Fixed-exponent two-action menu constants

The uniform two-action cap optimizes over both the exponent and the input ratio.
Here the exponent is fixed.  The sharp universal constant is exactly the supremum
of the corresponding one-parameter scalar values.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFixedM9

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10

/-- Scalar two-action values at a fixed exponent `s`. -/
def fixedPairValueSet (s : ℝ) : Set ℝ :=
  {v | ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ v = pairValue (s - 1) w}

lemma mem_fixedPairValueSet {s v : ℝ} :
    v ∈ fixedPairValueSet s ↔ ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ v = pairValue (s - 1) w := by
  rfl

/-- One is always attained, at equal inputs. -/
lemma one_mem_fixedPairValueSet (s : ℝ) : (1 : ℝ) ∈ fixedPairValueSet s := by
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  exact (pairValue_one (s - 1)).symm

/-- Ordered two-coefficient values are fixed-exponent scalar values. -/
lemma twoCoeffValue_mem_fixedPairValueSet {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) : twoCoeffValue s x y ∈ fixedPairValueSet s := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨h₁, h₂⟩ := twoCoeff_pairU_ordered hs hx hy hxy
    refine ⟨x / y, div_pos hx hy, (div_le_one hy).2 hxy, ?_⟩
    unfold twoCoeffValue pairValue
    rw [h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := twoCoeff_pairU_ordered hs hy hx hyx
    refine ⟨y / x, div_pos hy hx, (div_le_one hx).2 hyx, ?_⟩
    unfold twoCoeffValue pairValue
    rw [add_comm, h₁, h₂]

/-- On a two-element menu, the finite-menu coefficient sum is the scalar value. -/
lemma sum_abs_menuCoeff_pair {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b)
    (s : ℝ) (q : A → ℝ) :
    (∑ x ∈ ({a, b} : Finset A), |menuCoeff ({a, b} : Finset A) s q x|) =
      twoCoeffValue s (q a) (q b) := by
  simp [hab, menuCoeff, menuDenWeight, menuNumWeight, twoCoeffValue, twoCoeff,
    twoDenWeight, twoNumWeight, add_comm]

/-- On a singleton menu, the absolute coefficient sum is one. -/
lemma sum_abs_menuCoeff_singleton {A : Type} [DecidableEq A] {a : A}
    (s : ℝ) (q : A → ℝ) (hq : 0 < q a) :
    (∑ x ∈ ({a} : Finset A), |menuCoeff ({a} : Finset A) s q x|) = 1 := by
  have h₁ : q a ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  have h₂ : q a ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  simp [menuCoeff, menuDenWeight, menuNumWeight, h₁, h₂]

/-- The fixed-exponent value set is nonempty. -/
lemma fixedPairValueSet_nonempty (s : ℝ) : (fixedPairValueSet s).Nonempty := by
  exact ⟨1, one_mem_fixedPairValueSet s⟩

/-- The sharp constant is an upper bound for the fixed-exponent value set. -/
lemma fixedPairValueSet_bddAbove {s : ℝ} (hs : 1 < s) :
    BddAbove (fixedPairValueSet s) := by
  refine ⟨sharpMenuConstant 2 s, ?_⟩
  rintro v ⟨w, hw, hw1, rfl⟩
  exact pairValue_le_sharpMenuConstant_two hs hw hw1

/-- Every menu with at most two actions has coefficient sum bounded by the
fixed-exponent scalar supremum. -/
lemma sum_abs_menuCoeff_le_sSup_fixedPairValueSet {A : Type} [DecidableEq A]
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 2) {s : ℝ} (hs : 1 < s)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t s q a|) ≤ sSup (fixedPairValueSet s) := by
  have hbdd := fixedPairValueSet_bddAbove hs
  have hc : t.card = 1 ∨ t.card = 2 := by
    have hpos := Finset.card_pos.2 ht
    omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    rw [sum_abs_menuCoeff_singleton s q (hq a (by simp))]
    exact le_csSup hbdd (one_mem_fixedPairValueSet s)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    rw [sum_abs_menuCoeff_pair hab]
    exact le_csSup hbdd (twoCoeffValue_mem_fixedPairValueSet hs
      (hq a (by simp)) (hq b (by simp)))

/-- The fixed-exponent scalar supremum is universally admissible. -/
lemma universalMenuBound_sSup_fixedPairValueSet {s : ℝ} (hs : 1 < s) :
    UniversalMenuBound 2 s (sSup (fixedPairValueSet s)) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_le_sSup_fixedPairValueSet ht hcard hs hq

/-- The sharp constant is no larger than the fixed-exponent scalar supremum. -/
lemma sharpMenuConstant_two_le_sSup_fixedPairValueSet {s : ℝ} (hs : 1 < s) :
    sharpMenuConstant 2 s ≤ sSup (fixedPairValueSet s) := by
  exact sharpMenuConstant_le_of_bound (by norm_num)
    (universalMenuBound_sSup_fixedPairValueSet hs)

/-- Every fixed-exponent scalar value lower-bounds the sharp constant, so their
supremum does as well. -/
lemma sSup_fixedPairValueSet_le_sharpMenuConstant_two {s : ℝ} (hs : 1 < s) :
    sSup (fixedPairValueSet s) ≤ sharpMenuConstant 2 s := by
  apply csSup_le (fixedPairValueSet_nonempty s)
  rintro v ⟨w, hw, hw1, rfl⟩
  exact pairValue_le_sharpMenuConstant_two hs hw hw1

/-- **Fixed-exponent two-action characterization.**  The sharp universal
constant is exactly the supremum of the one-parameter scalar values. -/
theorem sharpMenuConstant_two_eq_sSup_fixedPairValueSet {s : ℝ} (hs : 1 < s) :
    sharpMenuConstant 2 s = sSup (fixedPairValueSet s) := by
  apply le_antisymm
  · exact sharpMenuConstant_two_le_sSup_fixedPairValueSet hs
  · exact sSup_fixedPairValueSet_le_sharpMenuConstant_two hs

/-- The fixed-exponent supremum itself gives the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sSup_fixedPairValueSet {s : ℝ} (hs : 1 < s) :
    MenuMeanBound (Fin 2) 2 s (sSup (fixedPairValueSet s)) := by
  exact (universalMenuBound_sSup_fixedPairValueSet hs) (Fin 2)

end SafeAgents.Rough.Cap4.TwoActionFixedM9
