import Trial.Power.UncertainSupport

/-!
# Bayesian updating with countably many models

The model type need not be finite.  All model sums are real `tsum`s; the
summability hypotheses are therefore part of the statements rather than hidden
in a `Fintype` instance.
-/

namespace SafeAgents.Uncertain.Countable

open scoped BigOperators

variable {M O : Type}

/-- A real probability law on an arbitrary model type, with summability made explicit. -/
def IsLawTsum (p : M → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ Summable p ∧ ∑' m, p m = 1

/-- The probability of an observation, summed over countably many models. -/
noncomputable def seenChanceTsum (p : M → ℝ) (l : M → O → ℝ) (o : O) : ℝ :=
  ∑' m, p m * l m o

/-- The Bayesian posterior after an observation.  As in the finite definitions,
division by zero gives the zero function. -/
noncomputable def beliefAfterTsum (p : M → ℝ) (l : M → O → ℝ) (o : O) : M → ℝ :=
  fun m => p m * l m o / seenChanceTsum p l o

/-- A strictly positive real `tsum` is summable.  This supplies the summability of
the unnormalised posterior weights from positivity of the seen chance. -/
theorem summable_mul_likelihood_of_seenChanceTsum_pos {p : M → ℝ} {l : M → O → ℝ} {o : O}
    (ho : 0 < seenChanceTsum p l o) : Summable fun m => p m * l m o := by
  by_contra h
  have hz : seenChanceTsum p l o = 0 := by
    unfold seenChanceTsum
    exact tsum_eq_zero_of_not_summable h
  exact ho.ne' hz

/-- Bayesian updating preserves a summable probability law when the observation
has positive probability. -/
theorem beliefAfterTsum_law {p : M → ℝ} (hp : IsLawTsum p) {l : M → O → ℝ}
    (hl : ∀ m o, 0 ≤ l m o) {o : O} (ho : 0 < seenChanceTsum p l o) :
    IsLawTsum (beliefAfterTsum p l o) := by
  have hpl : Summable fun m => p m * l m o :=
    summable_mul_likelihood_of_seenChanceTsum_pos ho
  refine ⟨fun m => ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (hp.1 m) (hl m o)) ho.le
  · apply (hpl.div_const (seenChanceTsum p l o)).congr
    intro m
    rfl
  · unfold beliefAfterTsum
    rw [tsum_div_const]
    exact div_self ho.ne'

/-- The countable Bayes identity for a positive-probability observation.  The
explicit hypothesis `hf` says that the weighted unnormalised terms are summable;
it also yields summability of the corresponding posterior-weighted terms. -/
theorem seen_mul_afterTsum_of_pos {p : M → ℝ} {l : M → O → ℝ} (f : M → ℝ) (o : O)
    (hf : Summable fun m => p m * l m o * f m) (ho : 0 < seenChanceTsum p l o) :
    seenChanceTsum p l o * ∑' m, beliefAfterTsum p l o m * f m =
      ∑' m, p m * l m o * f m := by
  have hq : Summable fun m => beliefAfterTsum p l o m * f m := by
    apply (hf.div_const (seenChanceTsum p l o)).congr
    intro m
    unfold beliefAfterTsum
    ring
  calc
    seenChanceTsum p l o * ∑' m, beliefAfterTsum p l o m * f m =
        ∑' m, seenChanceTsum p l o * (beliefAfterTsum p l o m * f m) :=
      (hq.tsum_mul_left _).symm
    _ = ∑' m, p m * l m o * f m := by
      apply tsum_congr
      intro m
      unfold beliefAfterTsum
      field_simp [ho.ne']

end SafeAgents.Uncertain.Countable
