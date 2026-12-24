# S4D, round 1: the recall predicates (task 4.3)

Branch `wave12-a`. Round 1 delivers task 4.3 complete; task 4.4 is not started in Lean (its
time box of two rounds has not begun). No `sorry`. Nothing in `Responsibility/` was opened; the
files import only `SafeAgents.Examples.Toy` (hence the core), not `Trial/Resp/Unfold.lean`.

## Items
`Trial/Resp/Recall.lean` (namespace `SafeAgents.EventGameForm`):
- stated (definition, for review): `groupRecord`, `CompleteInformation`, `PerfectGroupRecall`
  (decision points), `PerfectGroupRecallAll`, `PerfectRecallAll` (all histories).
- proved: `PerfectGroupRecallAll.atDecisions` (the implication between the two strengths),
  `PerfectRecallAll.atDecisions` (same for one mover, to the core's `PerfectRecall`).
- proved: `perfectGroupRecall_single`, `perfectGroupRecallAll_single` (a group of one member has
  exactly the recall of that member), `groupRecord_single`.
- proved: `CompleteInformation.perfectGroupRecall`, `CompleteInformation.noAbsentMindedness`,
  `CompleteInformation.mono`, `PerfectGroupRecall.noAbsentMindedness`; helpers
  `isHistory_prefix`, `groupRecord_length_lt`.
`Trial/Resp/RecallCheck.lean`:
- proved: `perfectGroupRecall_of_B` (soundness of the Boolean check `perfectGroupRecallB` under
  the rank law).
- proved (toy, from `s0`): `toy_human_perfectRecall`; disproved for the toy:
  `toy_human_not_completeInformation`, `toy_human_not_perfectRecallAll`. So complete information
  is strictly stronger than perfect recall at decision points, and the all-histories strength is
  strictly stronger than the decision-point strength.
- open: task 4.4 (reordering relation, invariance of the waypoint chain and linear metrics).

## New statements that carry meaning (all quantify `h h' m m'` with
`G.IsHistory x₀ (h ++ [m])` and `G.IsHistory x₀ (h' ++ [m'])`)
```lean
def groupRecord (who : S.M → Bool) (h : List (Move S X)) : List (S.Label × S.A) :=
  (h.filter fun m => who (S.owner m.e)).map fun m => (G.labelOf m, m.a)
def CompleteInformation (who : S.M → Bool) (x₀ : X) : Prop := ∀ h h' m m', … → … →
  who (S.owner m.e) = true → who (S.owner m'.e) = true → G.labelOf m = G.labelOf m' → h = h'
def PerfectGroupRecall (who : S.M → Bool) (x₀ : X) : Prop := ∀ h h' m m', … → … →
  who (S.owner m.e) = true → who (S.owner m'.e) = true → G.labelOf m = G.labelOf m' →
  G.groupRecord who h = G.groupRecord who h'
def PerfectGroupRecallAll (who : S.M → Bool) (x₀ : X) : Prop := ∀ h h' m m' i, … → … →
  who i = true → G.info i m.y = G.info i m'.y → G.groupRecord who h = G.groupRecord who h'
def PerfectRecallAll (x₀ : X) (i : S.M) : Prop := ∀ h h' m m', … → … →
  G.info i m.y = G.info i m'.y → G.ownRecord i h = G.ownRecord i h'
```

## Checks
- `leancheck Trial/Resp/Recall.lean: rc=0 errors=0 warnings=1` (a deprecated lemma name, since
  replaced; `lake build Trial.Resp.Recall` then succeeded).
- `leancheck Trial/Resp/RecallCheck.lean: rc=0 errors=0 warnings=0`; `lake build
  Trial.Resp.RecallCheck` succeeded.
- `#print axioms`: `PerfectGroupRecallAll.atDecisions`: none;
  `PerfectGroupRecall.noAbsentMindedness`: `[propext, Quot.sound]`; `toy_human_perfectRecall`,
  `toy_human_not_perfectRecallAll`: `[propext, Classical.choice, Quot.sound]`.

## To merge
- Import lines for `Trial.lean`: `import Trial.Resp.Recall`, `import Trial.Resp.RecallCheck`.
- `NAMES.md` (rows proposed): recall, complete information: `CompleteInformation`; perfect
  group recall at decision points: `EventGameForm.PerfectGroupRecall` (distinct from the
  library's `GTree.PerfectGroupRecall`); at all histories: `PerfectGroupRecallAll`,
  `PerfectRecallAll`. Section 6, item 4: the core's `PerfectRecall` keeps its name as the
  decision-point form; the all-histories form has the suffix `All`.
- `Trial/README.md`: `Resp/Recall.lean`: recall predicates and their implications (task 4.3);
  `Resp/RecallCheck.lean`: Boolean check and the toy as separating example.

## Points for the user's review
1. "Move of the group" means any move owned by a member (forced moves and non-player kinds
   included, as in the core's `PerfectRecall`); `NoAbsentMindedness` speaks of decision moves of
   players only. A variant restricted to `isDecision` is weaker and is not stated.
2. The all-histories strength reads the information map at the pre-event state `m.y` of the next
   move (where labels read it), for histories that continue with some move; it says nothing at
   terminal states. A variant at landing states (`endState`) is a different predicate.
3. `PerfectGroupRecallAll` asks equal group records whenever *some* member cannot tell the two
   pre-event states apart (the owner-information reading); a pooled reading (all members' states
   equal) is weaker and does not imply the decision-point form by the same argument.
4. No bridge to `GTree.PerfectGroupRecall` of the library is stated (that needs
   `Responsibility/`, which this task does not open).

## Next round (task 4.4, time box of two rounds starts) [a sketch, nothing compiled]
`Trial/Models/Reorder.lean`: a relation `ReorderWithinEvent G G' …` between two game forms on
the same waypoint states that differ in the order of the non-waypoint (hidden) sub-moves of an
event, with the correspondence of profiles given at the level of one composed kernel per event;
claims: equal waypoint chains, hence equal linear metrics. First step: read the core's waypoint
chain and the composed kernel per event, then the smallest case (two adjacent hidden sub-moves
of different owners, neither seeing the other).
