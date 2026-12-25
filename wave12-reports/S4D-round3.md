# S4D, round 3: reordering hidden sub-moves (task 4.4, second and last time-boxed round)

Branch `wave12-a`. Six new files in `Trial/Models/`, no `sorry`; `Reorder.lean` is unchanged. Import
chain `Reorder → ReorderChain → ReorderSwap → ReorderClosure → ReorderMetrics → ReorderPerm →
ReorderGoals`. `Responsibility/` was not opened; nothing is claimed for it.

## Items
1. **Kernel to chain, proved.** `waypointChain` (law of the n-th waypoint), `waypointPath` (joint
   law of the first n): equal for all n if the kernels agree on a set that contains the start and
   is closed under the kernel (`waypointChain_congr`, `waypointPath_congr`; `ReorderChain`).
   Swaps on a set `C` of common states, the same step elsewhere: `IsSwapOn.nextWaypointAt_eq`,
   `.waypointClosed`, `.waypointChain_eq`, `.waypointPath_eq`. One pair, without `hcont` (it is the
   induction hypothesis on the rank): `IsSwapAt.waypointChain_eq` (`ReorderSwap`).
2. **Reordering as a relation, proved.** `PlayedForm.IsReordering` (closure of `SwapStep`): an
   equivalence (`isReordering_equivalence`); invariance `IsReordering.nextWaypointAt_eq`,
   `.waypointChain_eq`, `.waypointPath_eq`, `.waypointValue_eq` (`ReorderClosure`).
   **Any number of sub-moves, any permutation, proved for simultaneous events** (`GroupEvents.game`,
   members may be chance): `GroupEvents.isModelReordering` (orders that differ at finitely many
   states), `GroupEvents.waypointChain_eq`, `.waypointPath_eq` (no such bound) (`ReorderPerm`).
3. **Linear metrics.** For every `linValue`: **disproved**, `not_LinValueReorderInvariant` (a metric
   that pays for moving first). Repair, **proved**: metrics that read the model at waypoints only
   (`waypointValue`), with GAC (`IsReordering.gac_eq`; `ReorderMetrics`), the sequence capability
   and `capability` of both goal types (`PlayedForm.seqCap_eq`, `IsModelReordering.capability_eq`,
   `GroupEvents.capability_eq`; `ReorderGoals`).

## New definitions that carry meaning (docstrings in the files)
`waypointChain`, `waypointPath`, `WaypointClosed`; `waypointValue` (`linValue` with contribution
`r(dst)` and factor `k(dst)` at waypoint moves, 0 and 1 at hidden ones); `IsSameStepAt` (same
terminal flag, same weighted law of one move, same flags); `PlayedForm` (form, policy, weight);
`IsModelReordering` (the same for every profile on the menus); `seqFrom`;
`GroupEvents`, `.game`, `.Law`; `LinValueReorderInvariant`. The swap itself:
```lean
structure IsHiddenPairAt G σ z e₁ e₂ (ρ₂ : S.A → FinDist K S.A) (last : Bool) : Prop where
  pre : G.pre z = FinDist.pure (e₁, z);  wp : G.wp e₁ z = false
  -- for every a₁ of the menu and every y charged by G.land e₁ z a₁:
  pre₂ : G.pre y = FinDist.pure (e₂, y);  wp₂ : G.wp e₂ y = last;  pol₂ : σ e₂ y = ρ₂ a₁
structure IsHiddenSwapAt G G' σ σ' w w' z e₁ e₂ ρ₂ ρ₁ last : Prop where
  fst : IsHiddenPairAt G σ z e₁ e₂ ρ₂ last;  snd : IsHiddenPairAt G' σ' z e₂ e₁ ρ₁ last
  pol : (jointLaw (σ e₁ z) ρ₂).toFinsupp = ((jointLaw (σ' e₂ z) ρ₁).map Prod.swap).toFinsupp
  -- for a₁, a₂ on the menus:
  law : (G.pairLaw w z e₁ e₂ a₁ a₂).toFinsupp = (G'.pairLaw w' z e₂ e₁ a₂ a₁).toFinsupp
```
## Checks
`leancheck` of each of the six files: `rc=0 errors=0 warnings=0`; `lake build
Trial.Models.ReorderGoals` succeeded. `#print axioms` of all 63 theorems of these files: none beyond
`[propext, Classical.choice, Quot.sound]`. Not empty: `ReorderToy.isReordering`,
`GroupEvents.exists_orders_ne` (two players and a coin). Not run: a full build and
`scripts/check_argdocs.py` (it needs the browser's `decls.json`; I used a rough check of my own).

## Open at the end of the time box
- Models not of the form `GroupEvents.game`: that a permutation of three or more sub-moves is a
  chain of swaps is not shown; the intermediate orders need room for their middle states in `X`.
- That the library's rounds (`IsRound`) are of this form; the cross-check with GameTheory's theorem.
- Correlated joint policies: allowed by `pol`, but no example is compiled (`GroupEvents`: profiles).
## For the user's review
1. Policies correspond by the joint law of the pair's actions (`pol`). 2. `IsReordering` is wider
than its name: models that differ only outside the common states are related too. 3. In
`GroupEvents` a mover sees the state before the event only; the wait reads the states around it.
## To merge
`Trial.lean`: import the six modules. `Trial/README.md`: one row each. `NAMES.md`: the names above.
