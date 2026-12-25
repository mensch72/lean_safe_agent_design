# S4A, round 2 (branch `wave12-a`): the unfolding is correct (task 4.1)

Covers 21338b1 and 5b4af6d (earlier agent) and the commits 191b8bc to the one of this report. The
files are in `Trial/Resp/`, without `sorry`. Hypotheses: `G.WF`, `π.IsPolicy`, unless named.
## Items
- **proved** (21338b1) `roundTrip_renaming`, `EmbedRoundTrip.lean`: now under its own name; the copy
  with `sorry` is removed from `Embed.lean`, `Examples.lean` imports the proof ("Merge" of round 1).
- **defined** (5b4af6d) `UnfoldClosed.lean`: `pathLawH`, `HistRes`, `pointAt`, `closeStep`,
  `closedLike`; **proved** its recursion (`closedLike_zero`, `_terminal`, `_succ`) and
  `closedLike_const` (a resolution per draw gives the core's `pathLaw`).
- **proved (i)** `like_unfold`, `like_treeView`, `like_treeView_profile`, `UnfoldLike.lean`: the
  library's `like` in the tree under `treeRes ρ` is `closedLike … κ ε ρ`, for every outcome set `ε`,
  group and pure profile `κ`. `like_unfold` also assumes the decision labels are in `occ`.
- **defined** `treeRes ρ`, `UnfoldRes.lean`: the correspondence of resolutions; at the draw `(e, y)`
  after the moves `h'` it chooses the successor at the position `ρ h' e y` of the menu.
- **proved** `treeRes_surj` (every resolution of the tree is a `treeRes ρ`), `range_like_treeView`
  (equal sets of attained values), `isLeast_rmin_like_treeView`, `isGreatest_rmax_like_treeView`
  (the library's `rmin`, `rmax` are the extreme values of the closed model), `UnfoldAttain.lean`.
- **proved (ii)** `nodeProb_treeView`, `UnfoldReach.lean`: every node has a partial history `s` that
  marks it, and is reached with the probability of the histories that begin with `s`; for a decision
  node `s` ends with a draw of its label. Also `nodeProb_treeView_leavesBelow`, `unfold_marks`;
  tools `like_eq_nodeProb` (`UnfoldMark.lean`), `unfoldNode_parts` (`UnfoldParts.lean`).
- **proved** `likeAt_treeView_eq_div`, `UnfoldAt.lean`: the library's `likeAt` from a node is the
  conditional probability in the closed model given an event that marks the node (if not 0).
- **proved** `like_treeView_closeProfile`, `UnfoldProfile.lean`: for a resolution per label the
  likelihood is the core's `pathLawFrom` probability of the policy `closeProfile`;
  `like_treeView_of_no_ambiguity`, `UnfoldCore.lean`: without ambiguity, for every resolution.
- **disproved** `PerDrawAttains` (B6), by `not_PerDrawAttains`, `UnfoldPerState.lean`: an event has
  likelihood 1 under a resolution of the tree and 1/2 under every resolution per state. **Repair
  proved**: `range_like_treeView_treeShaped` (`UnfoldCore.lean`), on tree-shaped models they agree;
  with `AmbiguityObservesState` in terms of profiles, `range_like_treeView_closeProfile`.

## New definitions with meaning (rule 37; full text and docstrings in the files)
    nodeProb κ : Res t → Path t → K   -- 1 at the root; ×(if κ y = a), ×(if i = j), ×(p j) per step
    PartHist := moves h | drawn h e y | acted h e y a
    IsPrefix (drawn h e y) H := ∃ m, h ++ [m] <+: H ∧ m.e = e ∧ m.y = y     -- others alike
    Marks P q := AllLeaves P q.subtree ∧ OffPath P q   -- the outcomes in P are those below q
    closeProfile opened π occ κ kA   -- κ on opened, position kA on ambiguity, π on closed movers
Also `treeRes`, `HistRes`, `closedLike`, `leavesBelow`, `PerDrawAttains`.

## Checks
`leancheck`, the 11 files `UnfoldClosed, Res, Like, Attain, Mark, Parts, Reach, At, Core, PerState,
Profile`: rc=0 errors=0 warnings=0 each. `lake build` of them, `EmbedRoundTrip` and `Examples`:
completed. `#print axioms` of 20 main results: only `propext, Classical.choice, Quot.sound`.
## Not checked
- That `nodeProb` is the library's `Path.prob` if `Path.reachP` holds, else 0 (`Results/Weighted`,
  76 unbuilt modules): only `[by hand]`; `like_eq_nodeProb` ties it to the library's `like`.
- The converse of (ii), a node for every partial history possible under `π`: `[open]`, not stated.
- No full build; no numerical example of (i) or (ii) on the toy model.
## Proposed rows
- `Trial/README.md`: rows for the 11 files; the row of `Resp/Embed.lean` no longer has a `sorry`.
  `NAMES.md`: `treeRes`, `closedLike`, `nodeProb`, `PartHist`, `Marks`, `closeProfile`.
- `DECISIONS.md`, B6: proved per history; per state differs, but not on tree-shaped models.
## Points for review
- The label condition (D8) and the rank law are not used in (i) and (ii), only in `treeView_wf`.
- B6: the library's `rmax` on the view can exceed the maximum over resolutions per state (in the
  example 1 against 1/2; `[by hand]` from the theorems above).
## Next round
Task 4.2, `Trial/Resp/Apply*.lean`: variants 0 to 4 on `treeView`, by `likeAt_treeView_eq_div`.
