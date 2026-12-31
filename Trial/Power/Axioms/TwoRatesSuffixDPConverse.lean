import Trial.Power.Axioms.TwoRatesSuffixDP

/-!
# The converse Bellman splice on a fixed prefix

`Trial.Power.Axioms.TwoRatesSuffixDP` proves that the suffix of a least-loss
plan is optimal among admissible replacements.  This file proves the converse
splicing statement: if a replacement suffix is optimal among all admissible
suffixes with the same boundary count and residual budget, then the spliced
plan is least-loss among all full plans having the same prefix through the
boundary date.
-/

namespace SafeAgents.TwoRates

/-- A full profile is reconstructed by retaining another profile's prefix
through date `t` and appending the original profile's suffix from `t`. -/
theorem roundReplaceSuffix_roundSuffix_of_prefix {t : ℕ} {V W : ℕ → ℝ}
    (hprefix : ∀ j ≤ t, V j = W j) :
    roundReplaceSuffix t V (roundSuffix t W) = W := by
  funext j
  by_cases hj : j < t
  · rw [roundReplaceSuffix_of_lt hj]
    exact hprefix j (by omega)
  · rw [roundReplaceSuffix_of_not_lt hj]
    simp only [roundSuffix_apply]
    congr 1
    omega

/-- Replacing a suffix by the profile's own suffix leaves the profile unchanged. -/
@[simp] theorem roundReplaceSuffix_roundSuffix (t : ℕ) (V : ℕ → ℝ) :
    roundReplaceSuffix t V (roundSuffix t V) = V := by
  exact roundReplaceSuffix_roundSuffix_of_prefix (fun _ _ => rfl)

/-- The suffix of a feasible plan is feasible with its **exact** remaining use
as budget, rather than merely with the original stock as an upper bound. -/
theorem roundPlan_roundSuffix_exactBudget {t N : ℕ} {a R : ℝ} {W : ℕ → ℝ}
    (hW : RoundPlan (t + N) a R W) :
    RoundPlan N a (roundTotalUse a N (roundSuffix t W)) (roundSuffix t W) := by
  have h := roundPlan_roundSuffix hW (show t ≤ t + N by omega)
  rw [show t + N - t = N by omega] at h
  exact ⟨h.1, h.2.1, h.2.2.1, le_rfl⟩

/-- **Bellman sufficiency for a suffix splice.**  Suppose `U` has the same
initial count as the boundary count of `V`, fits after the retained prefix,
and has no greater loss than every feasible replacement suffix with that
boundary count and residual budget.  Then the splice is feasible and has no
greater loss than any feasible full plan with the same prefix through `t`.

The exact-budget suffix of a competing plan is an admissible replacement, so
the competing full loss splits into the same prefix loss plus a discounted
suffix loss.  Nonnegativity of `g` is enough; no strict discount is needed. -/
theorem roundPlan_replaceSuffix_of_suffix_leastLoss
    {t N : ℕ} {a R B g θ : ℝ} {V U : ℕ → ℝ}
    (hV : RoundPlan (t + N) a R V)
    (hU : RoundPlan N a B U)
    (hU0 : U 0 = V t)
    (hB : roundTotalUse a t V + B ≤ R)
    (hg : 0 ≤ g)
    (hUleast : ∀ (C : ℝ) (Z : ℕ → ℝ), RoundPlan N a C Z →
      Z 0 = V t → roundTotalUse a t V + C ≤ R →
      roundLoss g θ N U ≤ roundLoss g θ N Z) :
    RoundPlan (t + N) a R (roundReplaceSuffix t V U) ∧
      ∀ W : ℕ → ℝ, RoundPlan (t + N) a R W →
        (∀ j ≤ t, V j = W j) →
        roundLoss g θ (t + N) (roundReplaceSuffix t V U) ≤
          roundLoss g θ (t + N) W := by
  refine ⟨roundPlan_replaceSuffix hV hU hU0 hB, ?_⟩
  intro W hW hprefix
  let Z := roundSuffix t W
  have hZ0 : Z 0 = V t := by
    simp only [Z, roundSuffix_apply, Nat.add_zero]
    exact (hprefix t le_rfl).symm
  have hrecW : roundReplaceSuffix t V Z = W := by
    exact roundReplaceSuffix_roundSuffix_of_prefix hprefix
  have hZ : RoundPlan N a (roundTotalUse a N Z) Z := by
    exact roundPlan_roundSuffix_exactBudget hW
  have hC : roundTotalUse a t V + roundTotalUse a N Z ≤ R := by
    have hsplit := roundTotalUse_replaceSuffix (t := t) (N := N)
      (a := a) (V := V) (U := Z) hZ0
    rw [hrecW] at hsplit
    rw [← hsplit]
    exact hW.2.2.2
  have hle := hUleast (roundTotalUse a N Z) Z hZ hZ0 hC
  have hlossW := roundLoss_replaceSuffix g θ t N V Z
  rw [hrecW] at hlossW
  calc
    roundLoss g θ (t + N) (roundReplaceSuffix t V U) =
        roundLoss g θ t V + g ^ t * roundLoss g θ N U :=
      roundLoss_replaceSuffix g θ t N V U
    _ ≤ roundLoss g θ t V + g ^ t * roundLoss g θ N Z :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hle (pow_nonneg hg t))
    _ = roundLoss g θ (t + N) W := hlossW.symm

end SafeAgents.TwoRates
