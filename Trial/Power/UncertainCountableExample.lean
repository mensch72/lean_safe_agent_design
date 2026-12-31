import Trial.Power.UncertainSupport

/-!
# A non-vacuous countable Bayesian update

The models are `ℕ`.  The prior and the posterior are different geometric laws,
and the score `2 ^ n` is nonconstant.  Both weighted series below are proved
summable and are evaluated explicitly using Mathlib's geometric-series lemmas.
-/

namespace SafeAgents.Uncertain.CountableGeometricExample

open scoped BigOperators

/-- A probability law on an arbitrary, possibly countably infinite, type. -/
def CountableLaw {M : Type*} (p : M → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ Summable p ∧ ∑' m, p m = 1

/-- The chance of an observation, summed over countably many models. -/
noncomputable def seenChanceTsum {M O : Type*} (p : M → ℝ) (l : M → O → ℝ) (o : O) : ℝ :=
  ∑' m, p m * l m o

/-- Bayesian updating over countably many models, with the same zero-denominator
convention as `Uncertain.beliefAfter`. -/
noncomputable def beliefAfterTsum {M O : Type*} (p : M → ℝ) (l : M → O → ℝ) (o : O) : M → ℝ :=
  fun m => p m * l m o / seenChanceTsum p l o

/-- The geometric prior `(1/2) * (1/2)^n`, with total mass one. -/
noncomputable def prior (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n

/-- A likelihood law on two observations.  The observed value `true` has
likelihood `(1/2)^n`; the other observation carries the complementary mass. -/
noncomputable def likelihood (n : ℕ) : Bool → ℝ
  | false => 1 - (1 / 2 : ℝ) ^ n
  | true => (1 / 2 : ℝ) ^ n

/-- A nonconstant, unbounded score whose prior- and posterior-weighted series
are nevertheless summable. -/
noncomputable def score (n : ℕ) : ℝ := 2 ^ n

lemma prior_nonneg (n : ℕ) : 0 ≤ prior n := by
  unfold prior
  positivity

lemma prior_summable : Summable prior := by
  unfold prior
  exact Summable.mul_left (1 / 2 : ℝ) summable_geometric_two

lemma prior_tsum : ∑' n, prior n = 1 := by
  simp only [prior, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- The prior is a countable probability law. -/
lemma prior_law : CountableLaw prior :=
  ⟨prior_nonneg, prior_summable, prior_tsum⟩

lemma likelihood_nonneg (n : ℕ) (o : Bool) : 0 ≤ likelihood n o := by
  cases o <;> simp only [likelihood]
  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · positivity

/-- Every model has a genuine two-observation likelihood law. -/
lemma likelihood_law (n : ℕ) : IsLaw (likelihood n) := by
  refine ⟨likelihood_nonneg n, ?_⟩
  rw [Fintype.sum_bool]
  simp only [likelihood]
  ring

lemma prior_mul_likelihood (n : ℕ) :
    prior n * likelihood n true = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
  simp only [prior, likelihood]
  calc
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ n := by rw [mul_pow]; ring
    _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by norm_num

lemma weighted_likelihood_summable : Summable fun n => prior n * likelihood n true := by
  simp_rw [prior_mul_likelihood]
  exact Summable.mul_left (1 / 2 : ℝ)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The observed chance is strictly positive and equals `2/3`. -/
lemma seenChance_eq : seenChanceTsum prior likelihood true = 2 / 3 := by
  unfold seenChanceTsum
  simp_rw [prior_mul_likelihood]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The posterior is the geometric law `(3/4) * (1/4)^n`, not the prior. -/
lemma beliefAfter_eq (n : ℕ) :
    beliefAfterTsum prior likelihood true n = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
  unfold beliefAfterTsum
  rw [seenChance_eq, prior_mul_likelihood]
  ring

lemma beliefAfter_nonneg (n : ℕ) : 0 ≤ beliefAfterTsum prior likelihood true n := by
  rw [beliefAfter_eq]
  positivity

lemma beliefAfter_summable : Summable (beliefAfterTsum prior likelihood true) := by
  apply Summable.congr (Summable.mul_left (3 / 4 : ℝ)
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)))
  intro n
  exact (beliefAfter_eq n).symm

lemma beliefAfter_tsum : ∑' n, beliefAfterTsum prior likelihood true n = 1 := by
  simp_rw [beliefAfter_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Bayesian updating preserves the probability-law property in this example. -/
lemma beliefAfter_law : CountableLaw (beliefAfterTsum prior likelihood true) :=
  ⟨beliefAfter_nonneg, beliefAfter_summable, beliefAfter_tsum⟩

lemma posterior_mul_score (n : ℕ) :
    beliefAfterTsum prior likelihood true n * score n = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [beliefAfter_eq]
  simp only [score]
  calc
    (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n * 2 ^ n =
        (3 / 4 : ℝ) * ((1 / 4 : ℝ) * 2) ^ n := by rw [mul_pow]; ring
    _ = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by norm_num

lemma prior_weighted_mul_score (n : ℕ) :
    prior n * likelihood n true * score n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [prior_mul_likelihood]
  simp only [score]
  calc
    (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * 2 ^ n =
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) * 2) ^ n := by rw [mul_pow]; ring
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by norm_num

/-- The posterior expectation of the nonconstant score is `3/2`. -/
lemma posterior_expectation :
    (∑' n, beliefAfterTsum prior likelihood true n * score n) = 3 / 2 := by
  simp_rw [posterior_mul_score]
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

/-- The unnormalised weighted expectation is `1`. -/
lemma prior_weighted_expectation :
    (∑' n, prior n * likelihood n true * score n) = 1 := by
  simp_rw [prior_weighted_mul_score]
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

lemma score_nonconstant : score 0 ≠ score 1 := by
  norm_num [score]

/-- A fully explicit, non-vacuous countable Bayes identity.  Both laws and the
likelihood laws are proved, the seen chance is nonzero, the score is
nonconstant, and both sides of the expectation identity evaluate to `1`. -/
theorem geometric_bayes_example :
    CountableLaw prior ∧
      (∀ n, IsLaw (likelihood n)) ∧
      seenChanceTsum prior likelihood true = 2 / 3 ∧
      CountableLaw (beliefAfterTsum prior likelihood true) ∧
      score 0 ≠ score 1 ∧
      (∑' n, beliefAfterTsum prior likelihood true n * score n) = 3 / 2 ∧
      seenChanceTsum prior likelihood true *
          (∑' n, beliefAfterTsum prior likelihood true n * score n) =
        (∑' n, prior n * likelihood n true * score n) ∧
      (∑' n, prior n * likelihood n true * score n) = 1 := by
  refine ⟨prior_law, likelihood_law, seenChance_eq, beliefAfter_law, score_nonconstant,
    posterior_expectation, ?_, prior_weighted_expectation⟩
  rw [seenChance_eq, posterior_expectation, prior_weighted_expectation]
  norm_num

end SafeAgents.Uncertain.CountableGeometricExample
