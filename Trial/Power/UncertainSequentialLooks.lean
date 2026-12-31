import Trial.Power.UncertainLearning

/-!
# Successive looks under an uncertain model

This file proves that two Bayesian updates compose, including when an observation has
probability zero and `beliefAfter` consequently returns the all-zero function.
-/

namespace SafeAgents

open Finset

namespace Uncertain

variable {M O O' : Type} [Fintype M]

/-- The likelihood of a pair of successive observations. The second likelihood may depend on
the first observation and on the model. -/
noncomputable def seqLikelihood (l : M → O → ℝ) (l' : O → M → O' → ℝ) :
    M → O × O' → ℝ :=
  fun m x => l m x.1 * l' x.1 m x.2

/-- The probability of two successive observations factors into the probability of the first and
the conditional probability of the second under the updated belief. -/
theorem seenChance_seq {p : M → ℝ} (hp : ∀ m, 0 ≤ p m) {l : M → O → ℝ}
    (hl : ∀ m o, 0 ≤ l m o) (l' : O → M → O' → ℝ) (o : O) (o' : O') :
    seenChance p l o * seenChance (beliefAfter p l o) (l' o) o' =
      seenChance p (seqLikelihood l l') (o, o') := by
  simpa only [seenChance, seqLikelihood, mul_assoc] using
    (seen_mul_after hp hl (fun m => l' o m o') o)

/-- Two successive Bayesian updates equal the update by the joint observation. This also holds
when the first or second observation has probability zero: both sides are then the all-zero
function, consistently with the convention for `beliefAfter`. -/
theorem beliefAfter_seq {p : M → ℝ} (hp : ∀ m, 0 ≤ p m) {l : M → O → ℝ}
    (hl : ∀ m o, 0 ≤ l m o) {l' : O → M → O' → ℝ}
    (hl' : ∀ o m o', 0 ≤ l' o m o') (o : O) (o' : O') (m : M) :
    beliefAfter (beliefAfter p l o) (l' o) o' m =
      beliefAfter p (seqLikelihood l l') (o, o') m := by
  by_cases hP : seenChance p l o = 0
  · have hP' : ∑ k, p k * l k o = 0 := by simpa only [seenChance] using hP
    have hzero : ∀ k, p k * l k o = 0 := fun k =>
      (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp k) (hl k o)).1 hP' k (mem_univ k)
    have hfirst : ∀ k, beliefAfter p l o k = 0 := by
      intro k
      simp [beliefAfter, hP, hzero k]
    have hQ : seenChance (beliefAfter p l o) (l' o) o' = 0 := by
      simp [seenChance, hfirst]
    have hR : seenChance p (seqLikelihood l l') (o, o') = 0 := by
      rw [← seenChance_seq hp hl l' o o', hP, zero_mul]
    change (beliefAfter p l o m * l' o m o') /
        seenChance (beliefAfter p l o) (l' o) o' =
      (p m * (l m o * l' o m o')) / seenChance p (seqLikelihood l l') (o, o')
    rw [hfirst m, hQ, hR]
    simp
  · by_cases hQ : seenChance (beliefAfter p l o) (l' o) o' = 0
    · have hQ' : ∑ k, beliefAfter p l o k * l' o k o' = 0 := by
        simpa only [seenChance] using hQ
      have hP0 : 0 ≤ seenChance p l o :=
        sum_nonneg fun k _ => mul_nonneg (hp k) (hl k o)
      have hfirst0 : ∀ k, 0 ≤ beliefAfter p l o k := fun k =>
        div_nonneg (mul_nonneg (hp k) (hl k o)) hP0
      have hzero : ∀ k, beliefAfter p l o k * l' o k o' = 0 := fun k =>
        (sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (hfirst0 k) (hl' o k o')).1 hQ' k (mem_univ k)
      have hR : seenChance p (seqLikelihood l l') (o, o') = 0 := by
        rw [← seenChance_seq hp hl l' o o', hQ, mul_zero]
      change (beliefAfter p l o m * l' o m o') /
          seenChance (beliefAfter p l o) (l' o) o' =
        (p m * (l m o * l' o m o')) / seenChance p (seqLikelihood l l') (o, o')
      rw [hzero m, hQ, hR]
      simp
    · change (beliefAfter p l o m * l' o m o') /
          seenChance (beliefAfter p l o) (l' o) o' =
        (p m * (l m o * l' o m o')) / seenChance p (seqLikelihood l l') (o, o')
      rw [beliefAfter]
      rw [show seenChance p (seqLikelihood l l') (o, o') =
        seenChance p l o * seenChance (beliefAfter p l o) (l' o) o' from
          (seenChance_seq hp hl l' o o').symm]
      field_simp [hP, hQ]

omit [Fintype M] in
/-- The joint likelihood of two successive observation laws is again a law in each model. -/
theorem seqLikelihood_law [Fintype O] [Fintype O'] {l : M → O → ℝ}
    (hl : ∀ m, IsLaw (l m)) {l' : O → M → O' → ℝ}
    (hl' : ∀ o m, IsLaw (l' o m)) (m : M) : IsLaw (seqLikelihood l l' m) := by
  refine ⟨fun x => mul_nonneg ((hl m).1 x.1) ((hl' x.1 m).1 x.2), ?_⟩
  simp only [seqLikelihood, Fintype.sum_prod_type]
  rw [← (hl m).2]
  apply sum_congr rfl
  intro o _
  rw [← mul_sum, (hl' o m).2, mul_one]

end Uncertain

end SafeAgents
