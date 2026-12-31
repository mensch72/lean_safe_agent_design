import Trial.Power.BirthsCountedTime
import Trial.Power.BirthsTimeVerdicts

/-!
# Situation-dependent divisors in the over-time counting axioms

This file isolates the divisor issue in the situation-dependent lift of
`Births.AxiomCutOwn` and `Births.AxiomSameOrder`.  A divisor computed from the
total effective weight preserves both axioms when the weights themselves do
not depend on the evaluation.  An arbitrary positive divisor `n s u` need not:
the four-situation fork gives an explicit reversal of `SameOrder`, even though
all effective weights are positive and independent of the evaluation.
-/

namespace SafeAgents.CountedTime

open WholeLow Births Relation

variable {S H : Type}

/-- A divisor computed from the total effective weight introduces no new
 dependence on the evaluation situation. -/
theorem normalized_eq_of_totalWeightDivisor [Fintype H]
    (w : S → H → S → ℝ) (d : ℝ → ℝ)
    (hw : ∀ s s' u h, w s h u = w s' h u) (s s' u : S) (h : H) :
    normalized w (fun s u => d (∑ h, w s h u)) s h u =
      normalized w (fun s u => d (∑ h, w s h u)) s' h u := by
  unfold normalized
  change w s h u / d (∑ h, w s h u) = w s' h u / d (∑ h, w s' h u)
  have hsum : (∑ h, w s h u) = ∑ h, w s' h u := by
    apply Finset.sum_congr rfl
    intro h _
    exact hw s s' u h
  rw [hw s s' u h, hsum]

/-- **Total-weight divisors preserve the own-values cut and common-order
axioms.**  The divisor may vary with the situation `u` and with the total
weight there; what is excluded is an additional arbitrary dependence on the
evaluation `s`. -/
theorem cutOwn_and_sameOrder_of_totalWeightDivisor [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (d : ℝ → ℝ)
    (hwpos : ∀ s h u, 0 < w s h u)
    (hdpos : ∀ s u, 0 < d (∑ h, w s h u))
    (hw : ∀ s s' u h, w s h u = w s' h u) :
    CutOwn p w (fun s u => d (∑ h, w s h u)) ∧
      SameOrder p w (fun s u => d (∑ h, w s h u)) := by
  exact cutOwn_and_sameOrder_of_normalized p w _ hwpos hdpos
    (normalized_eq_of_totalWeightDivisor w d hw)

/-! ### A finite obstruction for an arbitrary situation-dependent divisor -/

/-- Parameters with all four numerical parameters equal to one. -/
def onePar : LongPar where
  ξ := 1
  η := 1
  κ := 1
  r := 1
  ξ_pos := by norm_num
  η_pos := by norm_num
  κ_pos := by norm_num
  r_pos := by norm_num

/-- One player, with effective weight one at every evaluation and situation. -/
def unitWeight : Four → Unit → Four → ℝ := fun _ _ _ => 1

/-- A positive divisor which really reads both the evaluation and the situation
where the sum is taken. -/
def forkDivisor : Four → Four → ℝ
  | .now, .left => 4
  | _, _ => 1

/-- Power zero at `left`, power one at `right`, and power zero elsewhere. -/
def forkPower : Unit → Four → ℝ
  | _, .right => 1
  | _, _ => 0

/-- The raw weights are positive and independent of the evaluation. -/
theorem unitWeight_pos_and_evalIndependent :
    (∀ s h u, 0 < unitWeight s h u) ∧
      ∀ s s' u h, unitWeight s h u = unitWeight s' h u := by
  constructor
  · intros
    norm_num [unitWeight]
  · intros
    rfl

/-- The example divisor is positive. -/
theorem forkDivisor_pos (s u : Four) : 0 < forkDivisor s u := by
  cases s <;> cases u <;> norm_num [forkDivisor]

/-- Since the total effective weight is always one, no divisor computed only
from that total can equal the example: it would have to be both one and four. -/
theorem forkDivisor_not_totalWeightDivisor (d : ℝ → ℝ) :
    ¬ (∀ s u, forkDivisor s u = d (∑ h, unitWeight s h u)) := by
  intro h
  have h₀ := h .before .left
  have h₁ := h .now .left
  norm_num [forkDivisor, unitWeight] at h₀ h₁
  linarith

/-- Even on the edge-only flow, the example's long-term family depends on the
 evaluation: at `left`, the values from `before` and `now` are `1` and `1/4`. -/
theorem not_lowFrom_evalIndependent_forkDivisor :
    ¬ (∀ (F : Flow Four) (I : Unit → Four → ℝ) (s s' u : Four),
      lowFrom F onePar unitWeight forkDivisor I s u =
        lowFrom F onePar unitWeight forkDivisor I s' u) := by
  intro h
  have e := h stays forkPower .before .now .left
  rw [lowFrom_stays, lowFrom_stays] at e
  norm_num [present, countedSum, unitWeight, forkDivisor, forkPower, onePar,
    lowOf, Real.rpow_neg_one] at e

/-- At `left`, evaluated from `before`, the long-term lack is one. -/
theorem lowFrom_forkDivisor_before_left :
    lowFrom fork onePar unitWeight forkDivisor forkPower .before .left = 1 := by
  rw [lowFrom_edge fork onePar unitWeight forkDivisor forkPower (Or.inl rfl)]
  norm_num [present, countedSum, unitWeight, forkDivisor, forkPower, onePar,
    lowOf, Real.rpow_neg_one]

/-- At `right`, evaluated from `before`, the long-term lack is one half. -/
theorem lowFrom_forkDivisor_before_right :
    lowFrom fork onePar unitWeight forkDivisor forkPower .before .right = 1 / 2 := by
  rw [lowFrom_edge fork onePar unitWeight forkDivisor forkPower (Or.inr rfl)]
  norm_num [present, countedSum, unitWeight, forkDivisor, forkPower, onePar,
    lowOf, Real.rpow_neg_one]

/-- At `left`, evaluated from `now`, the long-term lack is one quarter. -/
theorem lowFrom_forkDivisor_now_left :
    lowFrom fork onePar unitWeight forkDivisor forkPower .now .left = 1 / 4 := by
  rw [lowFrom_edge fork onePar unitWeight forkDivisor forkPower (Or.inl rfl)]
  norm_num [present, countedSum, unitWeight, forkDivisor, forkPower, onePar,
    lowOf, Real.rpow_neg_one]

/-- At `right`, evaluated from `now`, the long-term lack is one half. -/
theorem lowFrom_forkDivisor_now_right :
    lowFrom fork onePar unitWeight forkDivisor forkPower .now .right = 1 / 2 := by
  rw [lowFrom_edge fork onePar unitWeight forkDivisor forkPower (Or.inr rfl)]
  norm_num [present, countedSum, unitWeight, forkDivisor, forkPower, onePar,
    lowOf, Real.rpow_neg_one]

/-- **Sharp obstruction.**  Positive evaluation-independent raw weights do not
suffice for the natural situation-dependent lift of `SameOrder`: an arbitrary
positive `n s u` can reverse the order between the earlier and later
evaluation. -/
theorem not_sameOrder_forkDivisor :
    ¬ SameOrder onePar unitWeight forkDivisor := by
  intro h
  have e := h fork forkPower .before .now
    (ReflTransGen.single fork_moves.1) .left .right fork_moves.2.1 fork_moves.2.2
  rw [lowFrom_forkDivisor_before_left, lowFrom_forkDivisor_before_right,
    lowFrom_forkDivisor_now_left, lowFrom_forkDivisor_now_right] at e
  norm_num at e

end SafeAgents.CountedTime
