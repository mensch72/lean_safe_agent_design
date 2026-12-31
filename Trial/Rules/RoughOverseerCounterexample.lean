import Trial.Rules.OverseerPlansExample

/-!
# A small counterexample to the reverse overseer-table inequality

In `HierExample.matchData`, the robot takes either way with probability `1/2`.
The overseer's capability to avoid the second end is `1/2` at the start, but is
`1` after the deterministic long action.  Consequently the unprevented deficit
drops from `2^κ - 1` to `0`.  Thus no fixed additive budget/error allowance can
support the inequality `M(s) ≤ M_after + C` for all `κ`.
-/

namespace SafeAgents

namespace HierExample

open Hierarchy Constrained

/-- The deficit at the start is `2^κ - 1`: the capability is `1/2` and the
floor is also `1/2`, so the floor does not change the capability. -/
theorem match_unprevented_start (κ : ℕ) (up : Sit Bool Place) :
    matchData.unprevented κ (1 / 2) evenly
      ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = (2 : ℝ) ^ κ - 1 := by
  unfold HierProposal.unprevented
  change Steerability.deficit κ
    [max (1 / 2 : ℝ) (matchData.canPrevent second evenly
      ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up))] = _
  rw [capability_unseen up]
  norm_num [Steerability.deficit]
  rw [← inv_pow]
  norm_num

/-- After the long action the play is at the first end, which is outside the
cell, so the capability is one and the deficit is zero. -/
theorem match_unprevented_long (κ : ℕ) (up : Sit Bool Place) :
    matchData.unprevented κ (1 / 2) evenly
      ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 0 := by
  have h : matchData.canPrevent second evenly
      ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 1 :=
    back_end _ _ evenly (by decide) (fun i up => by simp [second]) up true
  unfold HierProposal.unprevented
  change Steerability.deficit κ
    [max (1 / 2 : ℝ) (matchData.canPrevent second evenly
      ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up))] = _
  rw [h]
  norm_num [Steerability.deficit]

/-- The model mean of the deficit after the deterministic long action is zero. -/
theorem match_unpreventedAfter_long (κ : ℕ) (up : Sit Bool Place) :
    matchData.unpreventedAfter κ (1 / 2) evenly
      ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true = 0 := by
  exact (after_long (fun s => matchData.unprevented κ (1 / 2) evenly s) up).trans
    (match_unprevented_long κ up)

/-- **The reverse common-table inequality fails.**  For every fixed additive
allowance `C` (in particular, for any fixed budget plus model-error term), some
exponent `κ` makes the present deficit strictly larger than the post-action
deficit plus `C`.  The hierarchy, overseer orders, cell and policy are fixed;
only the exponent in the deficit changes. -/
theorem overseer_reverse_bound_fails (C : ℝ) (up : Sit Bool Place) :
    ∃ κ : ℕ, ¬ matchData.unprevented κ (1 / 2) evenly
      ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) ≤
        matchData.unpreventedAfter κ (1 / 2) evenly
          ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true + C := by
  obtain ⟨κ, hκ⟩ := pow_unbounded_of_one_lt (C + 1) (by norm_num : (1 : ℝ) < 2)
  refine ⟨κ, ?_⟩
  intro h
  rw [match_unprevented_start, match_unpreventedAfter_long] at h
  linarith

end HierExample

end SafeAgents
