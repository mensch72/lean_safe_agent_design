# Macro-count aggregation over finite joined plays

**Source:** `Trial/Levels/FamilyCountAggregation.lean`.

**Intended Lean target:** `Trial/Levels/FamilyCountAggregation.lean`  
**Intended note target:** `notes/family-count-aggregation.md` (new note)

## Answer

For a real `countFamily` with finite model and state types, probability entry laws, nonnegative
waypoint terms, no circle consisting only of hand-overs, and positive inputs at unused exits, the
finite-cut sums are bounded exactly when the joined system is well posed **and** its value is
nonnegative. Under those two conditions, the macro count at every place is the supremum of the
finite-cut sums:

$$
F.\mathrm{value}\ r\ b\ p
 = \sup_n \mathrm{cutSolve}(F.\mathrm{joinPay}\ r\ b,
   F.\mathrm{joinKern}\ r,0,n,p),
$$

where $F = \mathrm{countFamily}(M,L,\mathrm{term},p_0,\mathrm{disc},h)$. Here `cutSolve` is the
library's finite-cut approximation, with its existing recursion convention; no new horizon or
limit order is introduced.

The checked declarations are:

- `SafeAgents.countFamily_sums_bounded_iff`: the boundedness equivalence.
- `SafeAgents.countFamily_value_eq_iSup`: the value/supremum identity.

These are count-specific interfaces to the generic `ModelFamily` theorems: the new content is the
explicit `countFamily` kernel and payment hypotheses, not a new canonical trajectory-goal theorem.

## Hypotheses made explicit

Both theorems assume `[Finite ι]`, `[∀ i, Finite (St i)]`, `(L i j).EntryProb`, nonnegativity of
every `(M i).wayTerm term (p₀ i) disc h x y`, `F.HandEnds r`, and positivity of `b ⟨i,x⟩` whenever
`F.handAt r ⟨i,x⟩ = none` and `(M i).terminal x = true`. The value identity additionally assumes
`WellPosed ℝ (F.joinKern r)` and `∀ p, 0 ≤ F.value r b p`.

No row-sum bound, `WayModel.RankLaw`, `WayModel.Sound`, or acyclicity of moves is assumed.
`HandEnds` restricts hand-over-only circles, not ordinary move loops. Nonnegativity is not redundant:
`Trial/Levels/FamilyCountLoops.lean` already proves `not_WellPosedIsCount`, with a well-posed family
whose unique value is negative and whose finite-cut sums are unbounded.

## Proof

Unfolding `countFamily`, `WayModel.countKern_nonNeg` supplies nonnegativity of every model kernel.
At a place with no hand-over, `ModelFamily.joinPay_stop` and `ModelFamily.joinPay_move` reduce the
joined constant to the exit input or to `1`, respectively, so the exit-input hypothesis gives
strict positivity. The two results then apply `ModelFamily.sums_bounded_iff` and
`ModelFamily.value_eq_iSup` from `Trial/Levels/FamilyCountSum.lean`.

## Remaining gaps

This is aggregation over plays of the **joined family**. It does not identify those cuts with a
separately defined canonical trajectory-goal type or with a path law on an external reality, and it
does not prove spliced-model consistency or a partial-overlap design. It also does not remove the
nonnegativity hypothesis or address the root/internal-node responsibility-tree identities.

## Verification

At HEAD `419d4546b`, both commands exited 0:

```bash
lake env lean -DautoImplicit=false .ultramath/smyeqyrv8/m7/FamilyCountAggregation.lean
bash scripts/check.sh .ultramath/smyeqyrv8/m7/FamilyCountAggregation.lean
```

`#print axioms` for both new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`.
A scan of the new Lean file found no `sorry`, `admit`, or `axiom` token.
