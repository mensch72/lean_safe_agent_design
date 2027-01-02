# Set-valued elimination for rank-local recursions

**Source:** `Trial/Aspiration/SetValuedElimination.lean` (namespace `SafeAgents.Aspiration.SetElim`).

**Intended Lean target:** `Trial/Aspiration/SetValuedElimination.lean` (new).  
**Intended note target:** `notes/set-valued-elimination.md` (new), with a short link from the P07 row.

## Answer first

A rank-local recursion can be eliminated onto the subtype of retained states without changing its
fixed point there.  The construction expands each original step through eliminated successors and
uses candidate values only at retained successors.  It applies to any value type, hence in
particular to `Set V` and to the feasibility sets of `SetSpec`.

For `F : X → (X → β) → β`, `RankLocal rank F`, a decidable eliminated set `Z`, and any fixed point
`v x = F x v`, the checked theorem is

```lean
SafeAgents.Aspiration.SetElim.value_eq_restrict :
  SetElim.value rank F Z bot = fun x : {x // x ∉ Z} => v x.1
```

There is no probability, nonnegativity, convexity, well-formedness, or bottom-value hypothesis.
The eliminated operator is rank-local (`SetElim.step_local`), has its defining equation
(`SetElim.value_eq`), and has a unique solution (`SetElim.value_unique`).

## Construction

`SetElim.expand rank F Z w` is the rank recursion for

```lean
F x (fun y => if y ∈ Z then rec y else w y)
```

so eliminated successors are expanded recursively and retained successors stop at `w y`.
`SetElim.input` extends a candidate family on `{x // x ∉ Z}` to all states, and `SetElim.step`
uses that extension in `expand`.  `SetElim.value` solves this step operator on the retained
subtype.  Thus eliminated states remain in the *data* needed to form the Schur complement, but not
in the candidate family being solved.

The auxiliary results are `SetElim.expand_eq`, `SetElim.expand_congr`, and
`SetElim.expand_eq_of_fixed`.  The proof is by strong induction on rank; uniqueness uses the
proved locality of the eliminated operator.

## Agreement with linear elimination

This is the usual first-arrival/Schur-complement construction, not a renaming of restriction.  For
`F = linStep c k` and `RankDecreasing rank k`, `SetElim.expand_linStep` proves

```lean
SetElim.expand rank (linStep c k) Z w x =
  elimConst rank c k Z x + (elimKernel rank k Z x).expect w
```

using only `Semiring K`, `AddCommMonoid V`, and `Module K V`.  `SetElim.value_linStep` identifies
the eliminated fixed point with the core's `linSolve` using `elimConst` and the subtype-restricted
`elimKernel`, exactly as in `elimination_subtype`.

## Feasibility sets

`SetSpec.eliminatedFeas P Z bot` specialises the construction to `P.stages.step` with values
`Set V`.  Under only `G.RankLaw` and `P.σ.OnMenu G`,

- `SetSpec.eliminatedFeas_eq` proves that the eliminated family equals `fun x => P.feas x.1`;
- `SetSpec.eliminatedFeas_apply` gives the same equality at one retained state.

The scalar hypotheses are exactly `Field K`, `LinearOrder K`, `AddCommGroup V`, and `Module K V`.
No `G.WF`, policy legality beyond `OnMenu`, `IsStrictOrderedRing`, `SourceDetermined`, or
convex-hull characterisation is needed.

## Source correspondence

Plan task 9.2 names set-valued elimination but supplies no defining formula, and the local Dima et
al. source contains no corresponding elimination theorem.  This is therefore a new general
formulation of the named gap, not a claim to formalise a theorem from that paper.  Its mathematical
anchor is the checked agreement with the repository's existing linear `elimConst`/`elimKernel`
construction.

## Remaining gaps

1. This is elimination of a rank-local operator onto a retained subtype.  It does not construct a
   new `EventGameForm` or `SetSpec` on a separately presented coarse state type.
2. It does not derive `SetSpec.MacroSound` from a micro/macro model relation, and it does not
   change the policy class in `feas_eq_values_hist`.
3. Transitivity for iterated set-valued elimination is not stated here.
4. The recursive-Bayes own-draw fibre identity is untouched.

## Verification

`bash scripts/check.sh Trial/Aspiration/SetValuedElimination.lean` and
`lake env lean -DautoImplicit=false Trial/Aspiration/SetValuedElimination.lean` exited 0; the
forbidden-token scan was empty. Representative axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`.
