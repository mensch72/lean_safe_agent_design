import Trial.Rules.TeamRule

/-!
# Several robots on a continuum of states: local and global existence

The state type is arbitrary in this file; the main corollary takes it to be `ℝ`.
Only the robots and each menu are finite.  In particular, no topology on the
state space and no finite-state fixed-point theorem are needed.
-/

namespace SafeAgents.Constrained

open Finset

namespace TeamRule

variable {X Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A]
  {R : TeamRule X Rb A}

omit [DecidableEq A] in
/-- **A following behaviour exists by direct rank recursion, on any state type.**

At one state, `solves_exists` uses Brouwer's theorem only on the finite simplex of
present robot choices.  `StepRule.build` then assembles those choices from low rank
to high rank.  No finiteness assumption on `X` is used. -/
theorem exists_follows_of_rank (hR : R.Ok) : ∃ p, R.Follows p := by
  classical
  obtain ⟨P, hP, h⟩ := StepRule.build (R := R.whole)
    (fun s hs => Finset.toList_eq_nil.not.2
      (Fintype.piFinset_nonempty.2 (hR.nonempty s hs)).ne_empty)
    (fun s _ => Finset.nodup_toList _)
    (good := fun P s Q => ∃ q, R.SolvesAt P s q ∧ joint q = Q)
    (fun P hP s hs => by
      obtain ⟨q, hq⟩ := solves_exists hR hP hs
      exact ⟨joint q, joint_mem hq.1, q, hq, rfl⟩)
    (fun P P' hP hP' s hs hl Q _ h => by
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq.congr hR hP hP' hs hl, e⟩)
  choose! p hp using h
  refine ⟨p, fun s hs => ?_⟩
  have hl : R.whole.Laws (together p) := fun s hs => joint_mem (hp s hs).1.1
  exact (hp s hs).1.congr hR hP hl hs fun s' hs' _ => (hp s' hs').2.symm

omit [DecidableEq A] in
/-- **The local and global existence parts carry over to a continuum of states.**

For every real state and every lawful later behaviour, the present solutions are
nonempty and compact; moreover one behaviour follows the rule at every real state.
The finite-dimensional compactness is in robot/action space, not in `ℝ`. -/
theorem continuum_local_and_global_existence (R : TeamRule ℝ Rb A) (hR : R.Ok) :
    (∃ p, R.Follows p) ∧
      ∀ P, R.whole.Laws P → ∀ s, R.moves s →
        (∃ q, R.SolvesAt P s q) ∧ IsCompact {q | R.SolvesAt P s q} := by
  refine ⟨exists_follows_of_rank hR, fun P hP s hs => ?_⟩
  exact ⟨solves_exists hR hP hs, isCompact_solutions hR hP hs⟩

end TeamRule

end SafeAgents.Constrained
