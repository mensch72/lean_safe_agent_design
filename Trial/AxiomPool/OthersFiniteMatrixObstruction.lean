import Mathlib

/-!
# A finite-matrix obstruction

Arbitrary finite payoff matrices need not have pure saddles.  Thus a proof of
two-state mean-payoff determinacy must use the special cycle-mean payoff
structure, not just finiteness of the two action sets.
-/

namespace SafeAgents.Others.FiniteMatrixObstruction

open Finset
open scoped BigOperators

/-- Matching pennies: Max receives zero on equal actions and one otherwise. -/
def matchingPayoff (a b : Bool) : ℝ :=
  if a = b then 0 else 1

/-- A pure saddle at `(a,b)`, with Max maximising and Min minimising. -/
def IsPureSaddle (f : Bool → Bool → ℝ) (a b : Bool) : Prop :=
  (∀ b', f a b ≤ f a b') ∧ (∀ a', f a' b ≤ f a b)

theorem matchingPayoff_no_pureSaddle :
    ¬ ∃ a b, IsPureSaddle matchingPayoff a b := by
  rintro ⟨a, b, hmax, hmin⟩
  cases a <;> cases b
  · have h := hmin true
    norm_num [matchingPayoff] at h
  · have h := hmax false
    norm_num [matchingPayoff] at h
  · have h := hmax true
    norm_num [matchingPayoff] at h
  · have h := hmin false
    norm_num [matchingPayoff] at h

private theorem boolUnivNonempty : (univ : Finset Bool).Nonempty :=
  ⟨false, mem_univ false⟩

/-- Pure max-min over the two-element finite action sets. -/
noncomputable def finiteMaxMin (f : Bool → Bool → ℝ) : ℝ :=
  univ.sup' boolUnivNonempty (fun a =>
    univ.inf' boolUnivNonempty (fun b => f a b))

/-- Pure min-max over the two-element finite action sets. -/
noncomputable def finiteMinMax (f : Bool → Bool → ℝ) : ℝ :=
  univ.inf' boolUnivNonempty (fun b =>
    univ.sup' boolUnivNonempty (fun a => f a b))

theorem finiteMaxMin_matchingPayoff : finiteMaxMin matchingPayoff = 0 := by
  apply le_antisymm
  · unfold finiteMaxMin
    apply Finset.sup'_le
    intro a _ha
    calc
      univ.inf' boolUnivNonempty (fun b => matchingPayoff a b)
          ≤ matchingPayoff a a := Finset.inf'_le _ (mem_univ a)
      _ = 0 := by norm_num [matchingPayoff]
  · unfold finiteMaxMin
    have hrow : 0 ≤ univ.inf' boolUnivNonempty
        (fun b => matchingPayoff false b) := by
      apply Finset.le_inf'
      intro b _hb
      cases b <;> norm_num [matchingPayoff]
    exact hrow.trans (Finset.le_sup'
      (f := fun a => univ.inf' boolUnivNonempty (fun b => matchingPayoff a b))
      (mem_univ false))

theorem finiteMinMax_matchingPayoff : finiteMinMax matchingPayoff = 1 := by
  apply le_antisymm
  · unfold finiteMinMax
    calc
      univ.inf' boolUnivNonempty (fun b =>
          univ.sup' boolUnivNonempty (fun a => matchingPayoff a b))
          ≤ univ.sup' boolUnivNonempty (fun a => matchingPayoff a false) :=
        Finset.inf'_le _ (mem_univ false)
      _ ≤ 1 := by
        apply Finset.sup'_le
        intro a _ha
        cases a <;> norm_num [matchingPayoff]
  · unfold finiteMinMax
    apply Finset.le_inf'
    intro b _hb
    have h : (1 : ℝ) ≤ matchingPayoff (!b) b := by
      cases b <;> norm_num [matchingPayoff]
    exact h.trans (Finset.le_sup'
      (f := fun a => matchingPayoff a b) (mem_univ (!b)))

/-- The strict pure-strategy gap for an arbitrary finite payoff matrix. -/
theorem finiteMaxMin_lt_finiteMinMax_matchingPayoff :
    finiteMaxMin matchingPayoff < finiteMinMax matchingPayoff := by
  rw [finiteMaxMin_matchingPayoff, finiteMinMax_matchingPayoff]
  norm_num

end SafeAgents.Others.FiniteMatrixObstruction
