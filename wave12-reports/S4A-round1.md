# S4A, round 1 (branch `wave12-a`): the round trip gives the tree back up to renaming

## Items
- **proved** `SafeAgents.Resp.RoundTripProof.roundTrip_renaming`
  (`Trial/Resp/EmbedRoundTrip.lean`): the open statement of `Trial/Resp/Embed.lean`, statement
  verbatim. The hypothesis `hT : T.WF` is not used (only `PosProb T` and `T.NoUnary`).
- **proved** `roundTrip_aux` (same file): the statement at every position `x` of `T`, for a
  history `h` from the root ending at `x` and fuel `n ≥ height x.subtree`:
  `Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag) (unfold … n h x) (x.subtree.mapO some))`.
- **proved**, tools (`Trial/Resp/EmbedRenaming.lean`): `normal_entries_of_nodup` (the canonical
  form of a list with distinct points and weights not zero is the list), `normal_pure_entries`,
  `weight_of_nodup`, `snoc_injective`, `noUnary_target`, `posB_target`,
  `stepWeight_ne_zero_of_posB`, `two_le_stepAll`, `height_pos_of_nodeEv`,
  `renaming_mkAmbiguity`, `renaming_mkChance`, `renaming_amb_of`, `renaming_chn_of`,
  `renaming_outcome_of`, `stepAll_{dec,amb,chn}_idxOf`.
- **proved**, on the image (`EmbedRoundTrip.lean`): `embed_pre_normal_some/none`,
  `embed_land_pure`, `embed_land_chn`, `embed_land_normal_pure/chn`, `embed_isMove_step`,
  `renaming_dec_of`, `rt_outcome`, `mkChance_nil`, `mkChance_one`.
- **stated, still with `sorry`**: `SafeAgents.Resp.roundTrip_renaming` in `Embed.lean` (kept, see
  "Merge"); its docstring and the file header now point to the proof.
- **open** (rest of 4.1): correctness of the unfolding for a general model (likelihood of every
  outcome set and reach probabilities of the tree equal those of the closed model, for every
  pure profile of the opened movers). `GTree.WF`, `PosProb`, `NoUnary` of the unfolding are
  already in `Unfold.lean` (`treeView_wf`, `treeView_posProb`, `treeView_noUnary`).
- **open**: task 4.2 (`Trial/Resp/Apply*.lean`), not started.

## Merge (large-file rule not completed, on purpose)
The `sorry` statement was not deleted from `Embed.lean`: `Trial/Resp/Examples.lean` (read only
for this task) uses `roundTrip_renaming` at line 116 and imports only `Trial.Resp.Embed`.
Hence the proof sits in the sub-namespace `RoundTripProof`. To finish (main session):
1. delete `theorem roundTrip_renaming … sorry` with its docstring from `Embed.lean`;
2. in `EmbedRoundTrip.lean` remove `namespace RoundTripProof` / `end RoundTripProof`;
3. in `Examples.lean` change the import to `import Trial.Resp.EmbedRoundTrip`.
No new definition that carries meaning in this round (plan rule 37: nothing to review).

## Files and import lines
- new `Trial/Resp/EmbedRenaming.lean` (about 400 lines; imports `Trial.Resp.Embed`)
- new `Trial/Resp/EmbedRoundTrip.lean` (about 455 lines; imports `Trial.Resp.EmbedRenaming`)
- changed `Trial/Resp/Embed.lean`: two docstring passages only.
- for `Trial.lean`: `import Trial.Resp.EmbedRenaming`, `import Trial.Resp.EmbedRoundTrip`.

## Checks
    leancheck Trial/Resp/EmbedRenaming.lean: rc=0 errors=0 warnings=0
    leancheck Trial/Resp/EmbedRoundTrip.lean: rc=0 errors=0 warnings=0
    leancheck Trial/Resp/Embed.lean: rc=0 errors=0 warnings=1   (the `sorry`)
    lake build Trial.Resp.Embed Trial.Resp.Examples Trial.Resp.EmbedRenaming
      Trial.Resp.EmbedRoundTrip: completed successfully
    'SafeAgents.Resp.RoundTripProof.roundTrip_renaming' depends on axioms:
      [propext, Classical.choice, Quot.sound]
    'SafeAgents.Resp.roundTrip_aux' depends on axioms: [propext, Classical.choice, Quot.sound]

## Proposed rows
- `Trial/README.md`: `Resp/EmbedRenaming.lean` (tools: canonical forms, renamings from
  contracted nodes), `Resp/EmbedRoundTrip.lean` (`roundTrip_renaming` proved; question D7 /
  ruling 49 closed for trees with `PosProb` and `NoUnary`; `roundTrip_needs` shows both are needed).
- `NAMES.md`: `roundTrip_aux`, `renaming_amb_of`, `renaming_chn_of`, `renaming_dec_of`,
  `normal_entries_of_nodup`.

## Points for review
- `hT : T.WF` is superfluous in `roundTrip_renaming` (kept, statement verbatim).
- `Embed.lean` has four lines over 100 characters from before this round (193, 581, 1214,
  1350); not touched.

## Next round
1. Correctness of the unfolding (4.1) in `Trial/Resp/UnfoldCorrect*.lean`: first fix the
   library's notions of likelihood and reach probability on `GTree` for a pure profile and the
   closed model's law of histories; state for `unfold` with fuel by recursion, as in `unfold_wf`.
2. Then 4.2: library theorems applied to `treeView`, variants 0 to 4 first.
