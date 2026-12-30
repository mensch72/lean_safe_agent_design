# Independent review note: the 58 main theorems and the paper draft

27 December 2026. Reviewed public `main` at `909eb3c1`; paper draft from sandbox `e3b6fd17`
(`lean_safe_agent_design/drafts/paper-power/`).

## Verdict in brief

All 58 main-theorem entries in `MAP.md` resolve to Lean declarations in `SafeAgents/`, all 58
appear in `notes/readings.md`, and all 681 declaration citations in `readings.md` resolve to the
files named there. I found no statement in which the Lean declaration contradicts its plain-word
description in `readings.md`. I found three wording problems in `readings.md` and several
paper-correspondence gaps: all Lean names and file paths in `main.tex` resolve, but 30 of the 58
main theorems never appear in the draft, four claims in `claims.md` are unused, and one external
calculation is not marked as non-Lean. No full Lean build is available in this container, so this
is a source-and-arithmetic review, not a kernel check.

## 1. Coverage and checks

- `MAP.md` marks 58 main theorems. All 58 are declared in `SafeAgents/` (not only in `Trial/`);
  each link's line lies in the declaration's docstring block and the declaration exists.
- Every one of the 58 names occurs in `notes/readings.md`. The file has 170 bold definition
  entries; its counts 146 *In Lean*, 11 *In Lean, in part*, 2 *Not in Lean* agree with the text.
- Every backticked declaration in `readings.md` with a named file (681 pairs) exists in that
  file; there are no stale name/file pairs. The one remaining backticked token is `MAP.md`.
- `SafeAgents/` contains no exact `sorry`/`admit`; the one remaining exact `sorry` is in
  `Trial/GameTheoryBridge.lean`. `scripts/audit.sh` and `scripts/check_sources.py` (684 files)
  pass; `scripts/check_cites.py --lib SafeAgents --lib Trial` passes (157 citations in 75
  documents, source-index fallback because the compiled dump is two files behind).
- I compared each main theorem's statement (quantifiers, hypotheses, conclusion) with its
  description and definitions in `readings.md`. The appendix lists all 58 with the result.

## 2. Findings in `notes/readings.md`

1. **Direct contradiction on the proposed rule where situations recur.** At
   `notes/readings.md:1465` the text says: “For the proposed rule nothing is proved there yet.”
   The next sentence (`:1466-1469`) cites `HierProposal.fits_exists` and `HierProposal.three_fit`
   as proved results for finitely many recurrent situations. The first sentence is stale. The
   proved facts are existence of a fitting behaviour and an example with three; uniqueness is the
   part that remains unproved. Correct the sentence to distinguish existence from uniqueness.
2. **Index convention for `Truncate.cut_error_horizon`.** `notes/readings.md:2595-2598` says “cut
   at the `n`-th event ... a Poisson number ... at least `n`”, while the theorem
   `Truncate.cut_error_horizon` (`SafeAgents/Measurable/TruncateHorizon.lean:300-307`) states
   the error with `W (n + 1)` at most `R * poissonTail (Λ * t) (n + 1)`. Both conventions can be
   made correct, but the note and the theorem currently use different indexing. State whether
   `n` counts allowed events or the event at which the cut is made.
3. **“Variant 4 is not treated” is too broad.** At `notes/readings.md:1625` this is said under
   the alternative in which people see the robot's action before deciding. Later
   (`:1641-1643`) the note proves the sums for variants 1, 3 and 4 at every node of the tree
   (`OpenHier.negligence_degree`). The intended reading is “variant 4 is not treated under this
   alternative”; say that, or a reader sees a contradiction.

## 3. The 58 main theorem statements

No main theorem statement failed the audit. The three entries marked below have a wording issue
in their surrounding readings passage, not in the Lean theorem. The list follows `MAP.md` order.

## 4. The LaTeX paper draft

Checked `drafts/paper-power/main.tex` (6,683 lines), `parts/`, `claims.md`, `check.py` and
`check_names.py` from sandbox `e3b6fd17`.

- All 827 `\lean{...}` declarations in `main.tex` exist in the current Lean sources; all 352
  path-valued `\lean{...}` index entries resolve to existing files. The structural checker
  `check.py` finds no brace, environment, label/reference, citation, table or claim-ID errors;
  its only complaints are a stale LaTeX macro allowlist (for example it flags `\ln`, `\exp`,
  `\varepsilon`, `\varrho`), not content errors.
- `claims.md` has 333 claim IDs; 329 are attached to statements in `main.tex`, and all used IDs
  exist. The four unused IDs are `I13`, `K2`, `V4`, `V7`: trajectory count as power, embedding of
  the EMPO formulas into the general layer, `weightTheorem`, and the random-wait event/capability
  rule. Decide whether these are intentionally out of scope or missing from the paper.
- **The draft is narrower than the 58 main theorems.** Only 28 of the 58 names appear literally
  in `main.tex`, mostly in the appendix index; 30 do not appear. The missing ones include the six
  steerability theorems, the three responsibility theorems, the belief/assistance/active-inference
  results, the hierarchy/measurable/analyst results and several EMPO/count variants. The paper
  is a power-metric and robot-rule paper, and Appendix “What else is in the library” (`K3`) only
  summarises the other strands in prose without theorem names. That is acceptable if the stated
  scope is intended; it should not be presented as a companion to all 58 without either adding
  those references or naming the restriction.
- **One non-Lean example lacks the `byhand` mark.** Claim `E42` (the flat/ice example, computed
  by `figures/flat.py` according to `claims.md`) is not in Lean, but the paragraph at
  `main.tex:2437-2445` does not carry `\byhand`. Section “How the results were checked” says
  short calculations not checked by Lean are marked `\byhand`; add the mark or an explicit
  “computed by script” sentence.
- `claims.md:88` writes the file names `WholeMetricRival.lean` and `WholeMetricIndep.lean`
  without the `T/P/` prefix used elsewhere; the actual files are
  `Trial/Power/WholeMetricRival.lean` and `Trial/Power/WholeMetricIndep.lean`.
- Tooling: `check_names.py` hard-codes `/home/user/lean_safe_agent_design`, so it reports every
  name as missing in any other checkout; replacing that path with the repository root makes it
  pass apart from the deliberately listed non-existent names and the field name `sooner`. The
  script should take the repository root as an argument or from its own location.

## 5. Recommended actions

1. Fix the three wording issues in `notes/readings.md` (lines 1465, 1625, 2595-2598).
2. In the paper, either add the 30 absent main theorems (at least in a results/comparison table
   with Lean names) or state the narrower scope explicitly. Mark the E42 calculation `\byhand`.
3. Resolve the four unused claim IDs and add the `T/P/` prefix at `claims.md:88`.
4. Make `check_names.py` root-independent and update the macro allowlist in `check.py`.
5. Keep the 58-theorem list in `MAP.md` as the canonical index; it is accurate at this commit.

## Appendix: all 58 main theorems

 1. `timeMetricAxioms_iff_unique` — pass; statement matches the readings entry.
    `SafeAgents/Power/RandMetricSure.lean:305`
 2. `endless_iff_unique` — pass; statement matches the readings entry.
    `SafeAgents/Power/EndlessRec.lean:63`
 3. `GoalFree.goalFree_iff` — pass; statement matches the readings entry.
    `SafeAgents/GoalFree/Unique.lean:116`
 4. `GoalFree.klyubin_iff` — pass; statement matches the readings entry.
    `SafeAgents/GoalFree/Bits.lean:125`
 5. `GoalFree.regAxioms_iff` — pass; statement matches the readings entry.
    `SafeAgents/GoalFree/RegUnique.lean:210`
 6. `GoalFree.regKlyubin_le` — pass; statement matches the readings entry.
    `SafeAgents/GoalFree/Regularised.lean:149`
 7. `GoalFree.family_iff` — pass; statement matches the readings entry.
    `SafeAgents/GoalFree/Family.lean:301`
 8. `GoalFree.game_chain` — pass; statement matches the readings entry.
    `SafeAgents/GoalFree/RevealingGame.lean:544`
 9. `hier_iff_unique` — pass; statement matches the readings entry.
    `SafeAgents/GoalFree/HierComplete.lean:464`
10. `Constrained.severalForm_iff_unique` — pass; statement matches the readings entry.
    `SafeAgents/Rules/SeveralFormIff.lean:267`
11. `Constrained.obeys_exactly_one` — pass; statement matches the readings entry.
    `SafeAgents/Rules/ProposalExists.lean:210`
12. `Constrained.Proposal.Held.play_all` — pass; statement matches the readings entry.
    `SafeAgents/Rules/ProposalBounds.lean:377`
13. `OpenHier.consistent_exactly_one` — pass; statement matches the readings entry.
    `SafeAgents/Rules/HierRule.lean:556`
14. `HierProposal.obeys_exactly_one` — pass; readings section 5 sentence flagged above.
    `SafeAgents/Rules/HierProposal.lean:568`
15. `HierProposal.play_all` — pass; statement matches the readings entry.
    `SafeAgents/Rules/HierPlay.lean:872`
16. `OpenHier.worst_degree` — pass; context wording at readings:1625 flagged above.
    `SafeAgents/Rules/HierDegree.lean:534`
17. `OpenHier.steady_exists` — pass; statement matches the readings entry.
    `SafeAgents/Rules/EndlessRuleExists.lean:115`
18. `Aspiration.guarantee` — pass; statement matches the readings entry.
    `SafeAgents/Aspiration/RuleGuarantee.lean:479`
19. `Aspiration.exists_rule_of_sourceDetermined` — pass; statement matches the readings entry.
    `SafeAgents/Aspiration/RuleRepair.lean:488`
20. `firstTheoremGAC_uncond` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/UncondQ1.lean:29`
21. `firstTheoremIPRound_uncond` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/UncondQ1.lean:52`
22. `firstTheoremPRoundSum_uncond` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/UncondQ3.lean:100`
23. `firstTheoremTRoundSC` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/FirstTSC.lean:525`
24. `firstTheoremLRoundSC` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/FirstLRound.lean:420`
25. `smFirstTheoremGACEnd_uncond` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/UncondQ1.lean:41`
26. `smFirstTheoremIPC01` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/SMIPC01LogClaim.lean:33`
27. `smFirstTheoremPSum_uncond` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/UncondQ1.lean:70`
28. `smFirstTheoremTEv_uncond` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/UncondQ1.lean:87`
29. `smFirstTheoremLEv_uncond` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/UncondQ1.lean:107`
30. `firstTheoremCountTree` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/CountTreeFirst.lean:1053`
31. `firstTheoremCountGraph` — pass; statement matches the readings entry.
    `SafeAgents/Power/Axioms/CountGraph.lean:225`
32. `firstTheoremCountKinds` — pass; statement matches the readings entry.
    `SafeAgents/Power/CountKindThm.lean:95`
33. `Steerability.eventProp3a` — pass; statement matches the readings entry.
    `SafeAgents/Steer/EventProp3.lean:125`
34. `Steerability.prop1b` — pass; statement matches the readings entry.
    `SafeAgents/Steer/StrategicForm.lean:335`
35. `Steerability.fleet_iff` — pass; statement matches the readings entry.
    `SafeAgents/Steer/StrategicFleetSuff.lean:232`
36. `Steerability.kindForm_iff` — pass; statement matches the readings entry.
    `SafeAgents/Steer/StrategicKinds.lean:437`
37. `Steerability.kind_sP8_iff` — pass; statement matches the readings entry.
    `SafeAgents/Steer/StrategicKinds.lean:449`
38. `Steerability.powerWeight_iff` — pass; statement matches the readings entry.
    `SafeAgents/Steer/StrategicPower.lean:179`
39. `Resp.treeView_wf` — pass; statement matches the readings entry.
    `SafeAgents/Resp/Unfold.lean:1699`
40. `Resp.viewRb_lbods_allAgents` — pass; statement matches the readings entry.
    `SafeAgents/Resp/ApplyVoid.lean:414`
41. `Resp.noVoid_clbodm` — pass; statement matches the readings entry.
    `SafeAgents/Resp/ApplyVoid.lean:376`
42. `Mind.agree_iff_propOn` — pass; statement matches the readings entry.
    `SafeAgents/Mind/ShareAgree.lean:275`
43. `Mind.fixedPoint_model_existsUnique` — pass; statement matches the readings entry.
    `SafeAgents/Mind/CodeFixedPointModel.lean:373`
44. `CIRL.cirlStep_exact_rule` — pass; statement matches the readings entry.
    `SafeAgents/CIRL/BeliefPost.lean:334`
45. `CIRL.Kitchen.reduction_rounds` — pass; statement matches the readings entry.
    `SafeAgents/CIRL/KitchenBelief.lean:111`
46. `Mind.bayes_believesSuccessors` — pass; statement matches the readings entry.
    `SafeAgents/Mind/Inference.lean:897`
47. `Mind.classicalEFE_le_sum_cost` — pass; statement matches the readings entry.
    `SafeAgents/Mind/InferenceRealJensen.lean:171`
48. `BldgExample.mixed_exact` — pass; statement matches the readings entry.
    `SafeAgents/Levels/HierarchyOptionsEx.lean:160`
49. `linValueRepl_macro_mean` — pass; statement matches the readings entry.
    `SafeAgents/Levels/HierarchyOptionsMean.lean:115`
50. `isLeast_coarseGamma` — pass; statement matches the readings entry.
    `SafeAgents/Levels/BracketLike.lean:94`
51. `Discretise.waitValue_roundUp_mem` — pass; statement matches the readings entry.
    `SafeAgents/Levels/DiscreteModel.lean:183`
52. `agreement` — pass; statement matches the readings entry.
    `SafeAgents/Measurable/Agree.lean:349`
53. `agreement_laws` — pass; statement matches the readings entry.
    `SafeAgents/Measurable/Agree.lean:404`
54. `Truncate.cut_error_horizon` — pass; indexing wording at readings:2595-2598 flagged above.
    `SafeAgents/Measurable/TruncateHorizon.lean:275`
55. `InterpMap.CommutesOpen.filter_exact` — pass; statement matches the readings entry.
    `SafeAgents/Analyst/BeliefImage.lean:234`
56. `InterpMap.Comparable.gac_error_le` — pass; statement matches the readings entry.
    `SafeAgents/Analyst/Misspec.lean:451`
57. `InterpMap.ComparableOn.gac_error_le` — pass; statement matches the readings entry.
    `SafeAgents/Analyst/Partial.lean:314`
58. `MisspecExample.chain_error` — pass; statement matches the readings entry.
    `SafeAgents/Analyst/MisspecEx.lean:273`
