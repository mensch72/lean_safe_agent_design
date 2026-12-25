# S5D, round 1: model codes (plan task 5.4, extension point A). Task finished
Seven new files `Trial/Mind/Code*.lean`, no `sorry`. The agent stopped at the usage limit after its
last commit; the leading session checked its results and wrote this report.
## The main point, for HX-4 (the user decides)
- **proved** `isEmpty_of_refersBelow` (`CodeOrder.lean`): the standing hypothesis on codes, as
  formalised (`RefersBelow lt` with `lt` well-founded), holds only if there is NO code, for any
  start states: every state holds a code there, and the start state counts as a reference. A
  theorem with this hypothesis would hold only emptily.
- **Repair**: `RefersAfter` counts only states after at least one move, and a state may hold no code;
  `WellNested` asks that no chain of such references goes on for ever.
- **proved** `wellNested_iff_existsUnique`: `WellNested R` holds if and only if every step that reads
  along `R` has exactly one solution (the converse uses steps with values in `Bool`). So the
  condition is necessary as well as sufficient. For finitely many codes it says that no code
  contains itself, not even through others (`wellNested_iff_no_cycle`).
- **To decide**: is `WellNested (RefersAfter …)` the standing hypothesis of HX-4, instead of
  `RefersBelow`?
```lean
def RefersAfter [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → Option C)
    (c c' : C) : Prop :=
  ∃ x, Relation.TransGen (cs.mean c).Succ (start c) x ∧ codeOf x = some c'
def WellNested (R : C → C → Prop) : Prop := WellFounded fun c' c => R c c'
def ReadsOnly (R : C → C → Prop) (Φ : C → (C → β) → β) : Prop :=
  ∀ c q q', (∀ c', R c c' → q c' = q' c') → Φ c q = Φ c q'
```
## Other items, all proved
- **Finiteness** (`CodeFinite.lean`): `reachable_beliefs`: finitely many beliefs are reachable, for
  every updating rule, at most as many as the reading histories; `reachable_codes`.
- **Depth** (`CodeDepth.lean`): `rankRec_eq_of_nestLE`: the evaluation cut off at depth `n` is exact
  for codes of nesting depth at most `n`; `wellNested_iff_nestLE_refersAfter`; the order by the
  horizon (`nestLE_of_horizon`); codes paired with a state (`CodeSpec.atState`), with which even the
  self-model is well nested (`selfModel_wellNested_atState`); from its own start state it is not
  (`selfModel_not_wellNested`).
- **Inner values** (`CodeInner.lean`): `InnerMetric`, `innerStep`: the linear value of `cs.mean c`
  whose contributions read the values of the codes held at the landing states.
- **MARKED fixed-point construction**, kept apart (`CodeFixedPoint.lean`, `…Model.lean`):
  `fixedPoint_existsUnique` for `v = b + A v`, finitely many codes, `∀ c, ∑ c', |A c c'| ≤ q < 1`,
  over any ordered field; `fixedPoint_model_existsUnique` for models (expected total weight on
  inner values at most `q < 1`); it agrees with the evaluation along the references where the
  codes are well nested (`fixedPoint_model_eq_innerBelow`).
- **Without the bound** (`CodeFixedPointEx.lean`): a self-reference with no solution
  (`self_noSolution`, `v = v + 1`) and with every value a solution (`self_everySolution`).
  `self_readings_differ`: the two readings of a model that contains itself (its value from its own
  start, or from the state at hand) give 2 against 1, and over two steps none against 5/2.
## New definitions for review (plan rule 37), beside the three above
`NestLE`, `CodeSpec.atState`, `heldAt`, `InnerMetric`, `innerStep`, `LinearInnerMetric`,
`IsFixedPointOfCodes`, `fixedPointValue`, `readingHistories`, `reachableMems` (texts in the files).
## Checks
- `lake build` of all `Trial.Mind` modules after the merge of batches 8 and 9: completed; no `sorry`.
- `#print axioms` of ten main results: at most `propext`, `Classical.choice`, `Quot.sound`.
## Points for the user
HX-4 as above; and which reading of a self-model is meant (`self_readings_differ`).
## Not done
Inner values under a maximum or a soft choice (only planned, no file). Proposed rows: `NAMES.md` for
`RefersAfter`, `WellNested`, `innerStep`; `notes/mind.md`, Section 3: `RefersBelow` is empty.
