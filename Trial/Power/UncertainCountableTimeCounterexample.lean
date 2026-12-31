import Trial.Power.UncertainCountableTime

/-!
# Summability is essential for the countable belief time rule

This file gives an explicit countable-model counterexample to the conclusion of
`beliefs_timeRule_tsum` when its two weighted-summability hypotheses are omitted.
All its other hypotheses hold.  The example uses a geometric prior on `ℕ`, one
situation, zero discount, and `κ = 2`.  Both weighted series are nonzero constant
series, so Mathlib's `tsum` of each series is zero by the non-summable convention.
-/

namespace SafeAgents

open scoped BigOperators
open Finset WholeLow WholeAgg

namespace Uncertain.Countable

namespace SummabilityCounterexample

/-- The geometric probability law `(1/2) * (1/2)^n` on the models `ℕ`. -/
noncomputable def prior (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n

/-- Long-term power chosen so that its order-one powerlessness is `2^(n+1)`. -/
noncomputable def longPower (n : ℕ) : ℝ := levelL 1 (2 ^ (n + 1) : ℝ)

/-- Present power chosen so that its order-one powerlessness is `2^n`. -/
noncomputable def presentPower (n : ℕ) : ℝ := levelL 1 (2 ^ n : ℝ)

/-- There is only one situation. -/
noncomputable def L (n : ℕ) (_ : Unit) : ℝ := longPower n

/-- There is only one person, of weight one. -/
noncomputable def w (_ : Unit) : ℝ := 1

/-- Present individual power in the one-person, one-situation example. -/
noncomputable def I (n : ℕ) (_ : Unit) (_ : Unit) : ℝ := presentPower n

/-- The unique transition row is the point mass. -/
noncomputable def T (_n : ℕ) (_ _ : Unit) : ℝ := 1

/-- The common discount is zero. -/
noncomputable def a (_ : Unit) : ℝ := 0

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

lemma T_law (n : ℕ) (s : Unit) : IsLaw (T n s) := by
  refine ⟨fun s' => by norm_num [T], ?_⟩
  norm_num [T]

lemma lowOf_longPower (n : ℕ) : lowOf 1 (longPower n) = 2 ^ (n + 1) := by
  exact lowOf_levelL one_ne_zero (by positivity)

lemma lowOf_presentPower (n : ℕ) : lowOf 1 (presentPower n) = 2 ^ n := by
  exact lowOf_levelL one_ne_zero (by positivity)

lemma lowOf_L (n : ℕ) (s : Unit) : lowOf 1 (L n s) = 2 ^ (n + 1) := by
  exact lowOf_longPower n

lemma lowOf_present (n : ℕ) (s : Unit) :
    lowOf 1 (levelP 1 w (I n s)) = 2 ^ n := by
  rw [lowOf_levelP one_ne_zero (fun _ => by norm_num [w]) (by norm_num [w])]
  simp [w, I, lowOf_presentPower]

/-- Every model satisfies the finite `TimeRule`; the transition term vanishes
because the discount is zero. -/
lemma timeRule (n : ℕ) : TimeRule 1 2 a (T n)
    (fun s => levelP 1 w (I n s)) (L n) := by
  intro s
  change lowOf 1 (L n s) = 2 * (1 - a s) * lowOf 1 (levelP 1 w (I n s)) +
    a s * ∑ s', T n s s' * lowOf 1 (L n s')
  rw [lowOf_L, lowOf_present]
  norm_num [a, pow_succ]
  ring

lemma prior_mul_lowOf_L (n : ℕ) : prior n * lowOf 1 (L n ()) = 1 := by
  rw [lowOf_L]
  calc
    prior n * (2 ^ (n + 1) : ℝ) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * 2 ^ n) * 2 := by
      simp only [prior, pow_succ]
      ring
    _ = 1 := by rw [← mul_pow]; norm_num

lemma prior_mul_lowOf_present (n : ℕ) :
    prior n * lowOf 1 (levelP 1 w (I n ())) = 1 / 2 := by
  rw [lowOf_present]
  calc
    prior n * (2 ^ n : ℝ) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * 2 ^ n) := by
      unfold prior
      ring
    _ = 1 / 2 := by rw [← mul_pow]; norm_num

/-- The long-term weighted series is the constant-one series, hence is not
summable on `ℕ`. -/
lemma not_summable_prior_mul_lowOf_L :
    ¬ Summable fun n => prior n * lowOf 1 (L n ()) := by
  intro h
  have hconst : Summable (fun _ : ℕ => (1 : ℝ)) := by
    simpa only [prior_mul_lowOf_L] using h
  have hgroup : @Summable ℝ ℕ Real.instAddCommGroup.toAddCommMonoid _
      (fun _ : ℕ => (1 : ℝ)) (SummationFilter.unconditional ℕ) := by
    convert hconst using 1
  have h10 := (summable_const_iff (β := ℕ) (1 : ℝ)).1 hgroup
  norm_num at h10

/-- The present weighted series is the constant-`1/2` series, hence is not
summable on `ℕ`. -/
lemma not_summable_prior_mul_lowOf_present :
    ¬ Summable fun n => prior n * lowOf 1 (levelP 1 w (I n ())) := by
  intro h
  have hconst : Summable (fun _ : ℕ => (1 / 2 : ℝ)) := by
    simpa only [prior_mul_lowOf_present] using h
  have hgroup : @Summable ℝ ℕ Real.instAddCommGroup.toAddCommMonoid _
      (fun _ : ℕ => (1 / 2 : ℝ)) (SummationFilter.unconditional ℕ) := by
    convert hconst using 1
  have h10 := (summable_const_iff (β := ℕ) (1 / 2 : ℝ)).1 hgroup
  norm_num at h10

/-- Both weighted-summability hypotheses of `beliefs_timeRule_tsum` fail. -/
lemma weighted_summability_hypotheses_fail :
    (¬ ∀ s : Unit, Summable fun n => prior n * lowOf 1 (L n s)) ∧
    (¬ ∀ s : Unit, Summable fun n =>
      prior n * lowOf 1 (levelP 1 w (I n s))) := by
  constructor
  · intro h
    exact not_summable_prior_mul_lowOf_L (h ())
  · intro h
    exact not_summable_prior_mul_lowOf_present (h ())

lemma tsum_prior_mul_lowOf_L : (∑' n, prior n * lowOf 1 (L n ())) = 0 :=
  tsum_eq_zero_of_not_summable not_summable_prior_mul_lowOf_L

lemma tsum_prior_mul_lowOf_present :
    (∑' n, prior n * lowOf 1 (levelP 1 w (I n ()))) = 0 :=
  tsum_eq_zero_of_not_summable not_summable_prior_mul_lowOf_present

lemma aggregate_left_eq_one :
    lowOf 1 (levelPCount 1 prior (fun n => L n ())) = 1 := by
  unfold levelPCount
  rw [tsum_prior_mul_lowOf_L]
  norm_num [levelL, lowOf, Real.logb]

lemma aggregate_present_eq_one :
    lowOf 1 (levelPCount 1 prior (fun n => levelP 1 w (I n ()))) = 1 := by
  unfold levelPCount
  rw [tsum_prior_mul_lowOf_present]
  norm_num [levelL, lowOf, Real.logb]

/-- **The countable belief time rule fails without its weighted-summability
hypotheses.**  This is the exact conclusion shape of `beliefs_timeRule_tsum`,
instantiated at `η = 1`, `κ = 2`, `ξ = 1`, the data above, and `s = ()`.
Every other hypothesis is proved by `prior_law`, `T_law`, and `timeRule`. -/
theorem beliefs_timeRule_tsum_fails_without_weighted_summability :
    lowOf 1 (levelPCount 1 prior (fun n => L n ())) ≠
      2 * (1 - a ()) * lowOf 1 (levelPCount 1 prior
        (fun n => levelP 1 w (I n ()))) +
      a () * ∑ s' : Unit, seenChanceTsum prior (fun n => T n ()) s' *
        lowOf 1 (levelPCount 1 (beliefAfterTsum prior (fun n => T n ()) s')
          (fun n => L n s')) := by
  rw [aggregate_left_eq_one, aggregate_present_eq_one]
  norm_num [a]

end SummabilityCounterexample

end Uncertain.Countable

end SafeAgents
