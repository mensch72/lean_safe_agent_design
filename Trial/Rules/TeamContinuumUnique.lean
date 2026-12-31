import Trial.Rules.TeamContinuum
import Trial.Rules.TeamWeak

/-!
# Uniqueness for team rules on arbitrary and continuum state spaces

Existence in `Trial/Rules/TeamContinuum.lean` needs no finiteness or topology on
the state type.  The theorems here add the corresponding uniqueness statement:
if the local solutions are unique for every lawful continuation, then any two
behaviours following the rule agree at every state with a move.  The proof
transports one local solution across `SameLater` and then uses rank induction.
-/

namespace SafeAgents.Constrained

open Finset

namespace TeamRule

variable {X Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A]
  {R : TeamRule X Rb A}

omit [DecidableEq A] in
/-- **Local uniqueness lifts to whole behaviours on any state type.**

The hypothesis says that, for every lawful joint behaviour `P` and every moving
state `s`, at most one present choice solves the team rule against `P`.  No
finiteness, decidability, or topology on `X` is required.  As usual for
`TeamRule.Follows`, behaviour at states without a move is not constrained. -/
theorem follows_unique_of_unique_solves (hR : R.Ok)
    (hunique : ∀ P, R.whole.Laws P → ∀ s, R.moves s →
      ∀ (q q' : Rb → A → ℝ), R.SolvesAt P s q → R.SolvesAt P s q' → q = q')
    {p p' : X → Rb → A → ℝ} (hp : R.Follows p) (hp' : R.Follows p') :
    ∀ s, R.moves s → p' s = p s := by
  refine same_of fun s hs hl => ?_
  have hlocal : R.SolvesAt (together p) s (p' s) :=
    (hp' s hs).congr hR hp'.laws hp.laws hs
      (fun s' hs' hr => (hl s' hs' hr).symm)
  exact hunique (together p) hp.laws s hs (p' s) (p s) hlocal (hp s hs)

omit [DecidableEq A] in
/-- **Exactly one behaviour on any state type when all local solutions are unique.**

Existence is the rank-recursion theorem from `TeamContinuum`; uniqueness is
`follows_unique_of_unique_solves`.  Equality is asserted at moving states only. -/
theorem exactly_one_of_unique_solves (hR : R.Ok)
    (hunique : ∀ P, R.whole.Laws P → ∀ s, R.moves s →
      ∀ (q q' : Rb → A → ℝ), R.SolvesAt P s q → R.SolvesAt P s q' → q = q') :
    ∃ p, R.Follows p ∧ ∀ p', R.Follows p' → ∀ s, R.moves s → p' s = p s := by
  obtain ⟨p, hp⟩ := exists_follows_of_rank hR
  exact ⟨p, hp, fun p' hp' => follows_unique_of_unique_solves hR hunique hp hp'⟩

omit [DecidableEq A] in
/-- **The local-uniqueness theorem specialized to a continuum of real states.** -/
theorem continuum_exactly_one_of_unique_solves (R : TeamRule ℝ Rb A) (hR : R.Ok)
    (hunique : ∀ P, R.whole.Laws P → ∀ s, R.moves s →
      ∀ (q q' : Rb → A → ℝ), R.SolvesAt P s q → R.SolvesAt P s q' → q = q') :
    ∃ p, R.Follows p ∧ ∀ p', R.Follows p' → ∀ s, R.moves s → p' s = p s :=
  exactly_one_of_unique_solves hR hunique

omit [DecidableEq A] in
/-- **Weak interplay gives exactly one behaviour on a continuum of states.**

This is the explicit contraction-style hypothesis: at every lawful continuation
and moving state, `Weak (R.menu s) (R.score P s)`.  Local uniqueness follows
from `once_unique`, and the arbitrary-state theorem above supplies the global
statement. -/
theorem continuum_exactly_one_of_weak (R : TeamRule ℝ Rb A) (hR : R.Ok)
    (h : ∀ P, R.whole.Laws P → ∀ s, R.moves s → Weak (R.menu s) (R.score P s)) :
    ∃ p, R.Follows p ∧ ∀ p', R.Follows p' → ∀ s, R.moves s → p' s = p s := by
  refine exactly_one_of_unique_solves hR ?_
  intro P hP s hs q q' hq hq'
  exact once_unique (h P hP s hs) hq hq'

end TeamRule

end SafeAgents.Constrained
