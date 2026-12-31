import Trial.Power.UncertainCountableTime

/-!
# The weighted summability hypothesis in the countable Bayes rule is necessary

The prior is geometric and the likelihood is identically one.  The power values
are `-(n : ℝ)`, so their order-one powerlessness values are `2 ^ n`.  Every
weighted term is therefore constantly `1 / 2`: the series is not summable and
Mathlib's `tsum` assigns it the value zero.  The normalized mean instead
collapses to `levelL 1 0 = 0`, whose powerlessness is one.  Thus the Bayes
identity without its weighted summability hypothesis would say `1 = 0`.
-/

namespace SafeAgents.Uncertain.CountableSummabilityCounterexample

open scoped BigOperators
open WholeLow
open SafeAgents.Uncertain.Countable

/-- The geometric probability mass function `(1 / 2) * (1 / 2) ^ n`. -/
noncomputable def prior (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n

/-- The unique observation has likelihood one in every model. -/
def likelihood (_n : ℕ) (_ : Unit) : ℝ := 1

/-- Powers whose order-one powerlessness grows like `2 ^ n`. -/
noncomputable def power (n : ℕ) : ℝ := -(n : ℝ)

lemma prior_nonneg (n : ℕ) : 0 ≤ prior n := by
  unfold prior
  positivity

lemma prior_summable : Summable prior := by
  unfold prior
  exact Summable.mul_left (1 / 2 : ℝ) summable_geometric_two

lemma prior_tsum : ∑' n, prior n = 1 := by
  simp only [prior, tsum_mul_left, tsum_geometric_two]
  norm_num

lemma prior_law : IsLawTsum prior :=
  ⟨prior_nonneg, prior_summable, prior_tsum⟩

lemma likelihood_nonneg (n : ℕ) (o : Unit) : 0 ≤ likelihood n o := by
  simp [likelihood]

lemma seenChance_eq_one : seenChanceTsum prior likelihood () = 1 := by
  unfold seenChanceTsum
  simpa only [likelihood, mul_one] using prior_tsum

lemma seenChance_pos : 0 < seenChanceTsum prior likelihood () := by
  rw [seenChance_eq_one]
  exact zero_lt_one

lemma likelihood_series_summable :
    Summable (fun n => prior n * likelihood n ()) := by
  simpa only [likelihood, mul_one] using prior_summable

lemma beliefAfter_eq_prior (n : ℕ) :
    beliefAfterTsum prior likelihood () n = prior n := by
  unfold beliefAfterTsum
  rw [seenChance_eq_one]
  simp [likelihood]

lemma posterior_law : IsLawTsum (beliefAfterTsum prior likelihood ()) :=
  beliefAfterTsum_law prior_law likelihood_nonneg seenChance_pos

lemma lowOf_power (n : ℕ) : lowOf 1 (power n) = 2 ^ n := by
  simp [power, lowOf, Real.rpow_natCast]

lemma weighted_term (n : ℕ) :
    prior n * likelihood n () * lowOf 1 (power n) = 1 / 2 := by
  rw [lowOf_power]
  simp only [likelihood, mul_one]
  unfold prior
  calc
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * 2 ^ n =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * 2) ^ n := by rw [mul_pow]; ring
    _ = 1 / 2 := by norm_num

lemma posterior_weighted_term (n : ℕ) :
    beliefAfterTsum prior likelihood () n * lowOf 1 (power n) = 1 / 2 := by
  rw [beliefAfter_eq_prior]
  simpa only [likelihood, mul_one] using weighted_term n

/-- A nonzero constant real sequence on `ℕ` is not summable. -/
lemma constant_half_not_summable : ¬ Summable (fun _ : ℕ => (1 / 2 : ℝ)) := by
  intro h
  have hgroup : @Summable ℝ ℕ Real.instAddCommGroup.toAddCommMonoid _
      (fun _ : ℕ => (1 / 2 : ℝ)) (SummationFilter.unconditional ℕ) := by
    convert h using 1
  have hhalf := (summable_const_iff (β := ℕ) (1 / 2 : ℝ)).1 hgroup
  norm_num at hhalf

lemma weighted_not_summable :
    ¬ Summable (fun n => prior n * likelihood n () * lowOf 1 (power n)) := by
  have heq : (fun n => prior n * likelihood n () * lowOf 1 (power n)) =
      (fun _ : ℕ => (1 / 2 : ℝ)) := funext weighted_term
  rw [heq]
  exact constant_half_not_summable

lemma posterior_weighted_not_summable :
    ¬ Summable (fun n => beliefAfterTsum prior likelihood () n * lowOf 1 (power n)) := by
  have heq : (fun n => beliefAfterTsum prior likelihood () n * lowOf 1 (power n)) =
      (fun _ : ℕ => (1 / 2 : ℝ)) := funext posterior_weighted_term
  rw [heq]
  exact constant_half_not_summable

lemma levelPCount_eq_zero :
    levelPCount 1 (beliefAfterTsum prior likelihood ()) power = 0 := by
  unfold levelPCount
  rw [tsum_eq_zero_of_not_summable posterior_weighted_not_summable]
  simp [levelL]

lemma bayes_left_eq_one :
    seenChanceTsum prior likelihood () *
      lowOf 1 (levelPCount 1 (beliefAfterTsum prior likelihood ()) power) = 1 := by
  rw [seenChance_eq_one, levelPCount_eq_zero, lowOf_zero, one_mul]

lemma bayes_right_eq_zero :
    (∑' n, prior n * likelihood n () * lowOf 1 (power n)) = 0 :=
  tsum_eq_zero_of_not_summable weighted_not_summable

/-- **Counterexample to dropping the weighted summability hypothesis.**
All the other hypotheses of `seen_mul_lowOf_levelPCount` hold at `η = 1`:
the prior and posterior are laws, the likelihood is nonnegative, its series is
summable, and the seen chance is positive.  Nevertheless the conclusion fails. -/
theorem seen_mul_lowOf_levelPCount_fails_without_weighted_summability :
    IsLawTsum prior ∧
      IsLawTsum (beliefAfterTsum prior likelihood ()) ∧
      (∀ n o, 0 ≤ likelihood n o) ∧
      Summable (fun n => prior n * likelihood n ()) ∧
      0 < seenChanceTsum prior likelihood () ∧
      ¬ Summable (fun n => prior n * likelihood n () * lowOf 1 (power n)) ∧
      seenChanceTsum prior likelihood () *
          lowOf 1 (levelPCount 1 (beliefAfterTsum prior likelihood ()) power) ≠
        ∑' n, prior n * likelihood n () * lowOf 1 (power n) := by
  refine ⟨prior_law, posterior_law, likelihood_nonneg, likelihood_series_summable,
    seenChance_pos, weighted_not_summable, ?_⟩
  rw [bayes_left_eq_one, bayes_right_eq_zero]
  norm_num

end SafeAgents.Uncertain.CountableSummabilityCounterexample
