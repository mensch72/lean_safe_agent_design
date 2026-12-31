import Mathlib

/-!
# An obstruction to countable Bayes normalization without summability

Mathlib's `tsum` is defined to be zero when the function is not summable.  Consequently,
a non-summable prior cannot have `tsum` equal to one, and applying the usual Bayes
normalization to such a prior with unit likelihood makes every posterior mass zero.
-/

namespace SafeAgents.Uncertain.CountableObstruction

variable {M O : Type}

/-- The probability of an observation, using an unrestricted countable sum. -/
noncomputable def seenChanceTSum (p : M → ℝ) (l : M → O → ℝ) (o : O) : ℝ :=
  ∑' m, p m * l m o

/-- The usual Bayes normalization, with no summability assumption built in. -/
noncomputable def beliefAfterTSum (p : M → ℝ) (l : M → O → ℝ) (o : O) : M → ℝ :=
  fun m => p m * l m o / seenChanceTSum p l o

/-- A function whose `tsum` is one must be summable.  In particular, non-summability
cannot be combined with the equation `∑' m, p m = 1`. -/
theorem summable_of_tsum_eq_one {p : M → ℝ} (hp : ∑' m, p m = 1) : Summable p := by
  by_contra h
  rw [tsum_eq_zero_of_not_summable h] at hp
  exact zero_ne_one hp

/-- With unit likelihood, a non-summable prior gives seen chance zero. -/
theorem seenChanceTSum_eq_zero_of_not_summable (p : M → ℝ) (hp : ¬Summable p) (o : O) :
    seenChanceTSum p (fun _ _ => 1) o = 0 := by
  unfold seenChanceTSum
  simpa only [mul_one] using (tsum_eq_zero_of_not_summable hp)

/-- With unit likelihood, Bayes normalization of a non-summable prior is identically zero. -/
theorem beliefAfterTSum_eq_zero_of_not_summable (p : M → ℝ) (hp : ¬Summable p) (o : O) :
    beliefAfterTSum p (fun _ _ => 1) o = fun _ => 0 := by
  funext m
  simp [beliefAfterTSum, seenChanceTSum_eq_zero_of_not_summable p hp o]

/-- The normalized belief arising from a non-summable prior has total mass zero, not one. -/
theorem tsum_beliefAfterTSum_ne_one_of_not_summable (p : M → ℝ) (hp : ¬Summable p) (o : O) :
    (∑' m, beliefAfterTSum p (fun _ _ => 1) o m) ≠ 1 := by
  rw [beliefAfterTSum_eq_zero_of_not_summable p hp o]
  simp

/-- The complete normalization collapse for a non-summable prior and unit likelihood. -/
theorem normalization_collapse_of_not_summable (p : M → ℝ) (hp : ¬Summable p) (o : O) :
    seenChanceTSum p (fun _ _ => 1) o = 0 ∧
      beliefAfterTSum p (fun _ _ => 1) o = (fun _ => 0) ∧
      (∑' m, beliefAfterTSum p (fun _ _ => 1) o m) ≠ 1 :=
  ⟨seenChanceTSum_eq_zero_of_not_summable p hp o,
    beliefAfterTSum_eq_zero_of_not_summable p hp o,
    tsum_beliefAfterTSum_ne_one_of_not_summable p hp o⟩

/-- The constant one prior on countably many models is nonnegative but not summable. -/
def constantPrior : ℕ → ℝ := fun _ => 1

theorem constantPrior_nonneg : ∀ n, 0 ≤ constantPrior n := by
  intro n
  norm_num [constantPrior]

theorem constantPrior_not_summable : ¬Summable constantPrior := by
  intro h
  have hgroup : @Summable ℝ ℕ Real.instAddCommGroup.toAddCommMonoid _
      (fun _ : ℕ => (1 : ℝ)) (SummationFilter.unconditional ℕ) := by
    convert h using 1
    ext n
    rfl
  have h10 := (summable_const_iff (β := ℕ) (1 : ℝ)).1 hgroup
  norm_num at h10

/-- This explicit countable prior satisfies the hypotheses of the collapse theorem. -/
theorem constantPrior_counterexample :
    (∀ n, 0 ≤ constantPrior n) ∧ ¬Summable constantPrior ∧
      seenChanceTSum constantPrior (fun _ _ => 1) () = 0 ∧
      (∑' n, beliefAfterTSum constantPrior (fun _ _ => 1) () n) ≠ 1 := by
  refine ⟨constantPrior_nonneg, constantPrior_not_summable, ?_, ?_⟩
  · exact seenChanceTSum_eq_zero_of_not_summable constantPrior constantPrior_not_summable ()
  · exact tsum_beliefAfterTSum_ne_one_of_not_summable constantPrior constantPrior_not_summable ()

end SafeAgents.Uncertain.CountableObstruction
