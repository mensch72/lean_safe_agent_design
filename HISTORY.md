# History of the work

The log of this project up to 26 December 2026, moved here word for word from `HANDOVER.md`. It is a
record: names of files and of theorems are those of the day of each entry, and branches, working
copies and open points may be out of date. The present state is in `HANDOVER.md`, the overview in
`README.md`.

## The merge batches of wave 12 (24 to 26 December 2026)

- **The user's questions of 25 December on the weighted metric.** 09:20 UTC: is the metric of the
  published note characterised by formalised axioms? Yes, as a whole: one list of 31 axioms holds
  exactly for it, with exactly one choice of its six numbers (`metricAxiomsUnit_iff_unique`,
  `notes/weighted-metric.md`), on hierarchies without recurrence, and none of the 31 follows from
  the others. 12:07 UTC: are the candidate axioms of the private catalogue formalised, and do they
  take into account that players stand for different numbers of humans? Not as such; the overview
  sent at 12:26 UTC says for each of the 137 entries what is in Lean (3 the same, 14 for some cases,
  37 nearly, 83 not) and gives the wording corrected for the numbers of humans (24 entries). The
  axioms leave the six numbers, the weights and `p₀` open. About 14:20 UTC: "when will you formalize
  them then in a way compatible to the weighted case?" Begun at once; births and deaths count as
  done (16 entries, batch 25), so 118 are left. Then ruling 120 on the choice of readings.
- **Merge batch 1 (24 December, GATE-OK at 19:41 UTC): the helpers' first rounds**, twenty-three
  Lean files taken verbatim from the branches `wave12-a` (to `5b90bc8`) and `wave12-b` (to
  `7a378c8`); registers written (`NAMES.md`, `Trial/README.md`, `DECISIONS.md`, notes, plan).
  - S3TK: the named hypothesis Q3 is proved (`additiveOuter_holds`,
    `SafeAgents/Axiomatics/ClassicalProofs.lean`); five corollaries `_uncond` without it
    (`SafeAgents/Power/Axioms/UncondQ3.lean`), Q1 still an argument. Q2 not started.
  - S3TI: `FirstTheoremIP` is false under the hypotheses `QuasiArithRepSeq` and
    `InvariantGeneratorScale` (`not_firstTheoremIP'`); `FirstTheoremIP4S` is false outright
    (`not_firstTheoremIP4S'`; counter-model `paperC (1/2)`;
    `Trial/Power/Axioms/FirstIPVerdict*.lean`). `FirstTheoremIPZRel` is open; its last step
    is proved.
  - S3TF: the goal-coupled split of waits is stated (`Trial/Power/SMSplitGoal.lean`); both
    verbatim claims are false (a chain with weight 2); two unit-weight repairs are open.
  - S3TH: G5 proved on the rule of a state (`Trial/Power/CountRand*.lean`): the event rule
    and the capability rule are characterised, both only at ζ = 1. Models and several robots
    are open; G6 is next.
  - S4D: task 4.3 done in the trial (`Trial/Resp/Recall.lean`, `RecallCheck.lean`), with a
    toy as separating example. Task 4.4 not started.
  - S4A: `roundTrip_renaming` proved in the namespace `RoundTripProof`
    (`Trial/Resp/EmbedRoundTrip.lean`); the copy with `sorry` stays in `Trial/Resp/Embed.lean`
    because `Trial/Resp/Examples.lean` uses it.
  - S9A: `convexHull_subset_mix` and the three splits proved
    (`Trial/Aspiration/SetValuedSplit.lean`). Lemma 1, `feas_eq_values_hist`, `exists_rule`
    are open.
  - S9B: lemmas on the occupation measure proved (`Trial/Mind/InferenceOcc.lean`). By hand:
    `sophFixed_eq_linear` fails at n = rank x₀ when b₀ lists cancelling entries; the repair
    is not yet in Lean.
  - S7A: four statements of the measurable layer proved (`Trial/Measurable/Proofs*.lean`);
    six `sorry` are left in `Stated.lean`. Next: `isProbabilityMeasure_moveLaw`.
  - S6A: `macroForm_weight'` proved (`Trial/Levels/HierarchyWeight.lean`); `macroForm_wf` open.
  - S3BG: count-level definitions on a Round model (`Trial/Examples/PowerCount.lean`); the
    worked example over ℚ is not yet in.
  - Handed back to the helpers (text checks): argument lists in `UncondQ3.lean`,
    `EmbedRenaming.lean`, `ProofsCons.lean`; one line of 105 characters in
    `EmbedRenaming.lean`; headers that name files not yet committed. `check_argdocs.py`
    sees nothing in the new files until `tools/browser/build.py` has been rerun.
  - **For the user's review (plan rule 37), new trial definitions that carry meaning:**
    `TimedSit.GoalSplitOf`, `GoalSplitExposes`, `GoalStepExposed`, `GoalInstValue`,
    `GoalInstPath`, `GoalStepConstant` (`Trial/Power/SMSplitGoal.lean`); `IsWait`, `waitMean`,
    `eventRule`, `capRule`, `capMeanRule`, `AxiomG5Sure`, `AxiomG5Chance`, `AxiomG5Cap`,
    `AxiomG5CapZ`, `waitAdd`, `AxiomG5Split` (`Trial/Power/CountRand*.lean`); `groupRecord`,
    `CompleteInformation`, `PerfectGroupRecall`, `PerfectGroupRecallAll`, `PerfectRecallAll`
    (`Trial/Resp/Recall.lean`); `countPower`, `countAggregate`, `countLongTerm`
    (`Trial/Examples/PowerCount.lean`).
- **Merge batch 2 (24 December, GATE-OK at 19:48 UTC): first rounds of Phase B**, the four
  tasks that Checkpoint 3 asks for; none of them is complete. Nine files, registers written.
  - S3BA (task 3.1, embedding): level C proved (`SafeAgents/Power/EmbeddingGAC.lean`): the
    capability of the embedded model obeys equation (1) of the paper
    (`RoundModel.embedded_cap_step`), and `paperGAC` on the Round domain has the form of
    Proposition 1 (`paperGAC_onRound_gacForm`). Open: the rank from acyclicity, agreement
    with the trial `paperC`, levels I, P and L.
  - S3BB (task 3.2 (b), trajectory count): lemmas only (`SafeAgents/Power/TrajCountSeq.lean`,
    `TrajCountPaths.lean`): the sequence capability by its first leg, and `V = 1 + K V` as a
    sum over paths. The count and the agreement theorem are not yet stated.
  - S3BC (task 3.2 (a) and level L): the Bellman equation of L for ρ = 1 on the Round domain,
    for the positive sum and in the paper's form (7) (`SafeAgents/Power/LPBellman.lean`,
    `RoundModel.lpBellman_paper_form`); count-level individual power in the trial
    (`Trial/Power/IPPointwise.lean`); note `notes/phase-b-ip-lp.md`. Open: `W = linSolve`,
    the general layer, the instance for `paperT`/`paperL`, the candidates of ruling 71.
  - S3BD (task 3.3, relabelling): linear metrics and GAC proved invariant along maps of
    models (`SafeAgents/Power/RelabelLinear.lean`); the relabelling relation in the trial
    (`Trial/Power/Relabel.lean`). Open: goal labels, records, world models, `seqCap`, the
    metrics above GAC.
  - S3BE (task 3.6, decision 13): three comparison lemmas
    (`SafeAgents/Power/PolicyModelCompare.lean`, `EventGameForm.Staged.value_rel`). Open: the
    policy model, the decision and tie rules, uniqueness, the candidate theorem (true by hand
    only so far), the counterexample on the new definitions.
  - **For the user's review (plan rule 37):** `listPowSum`, `RoundGACObject.powerCount`
    (`Trial/Power/IPPointwise.lean`; the same sum as `countPower` of batch 1, to be unified);
    `GameSig.Relabelling`, `EventGameForm.RelabelledAlong`, `StatePolicy.RelabelledAlong`
    (`Trial/Power/Relabel.lean`). Readings inside library theorems: γ_h is χ_h(1)
    (`EmbeddingGAC.lean`); L is read through 2^(−κL) with κ·lamL = 1 (`LPBellman.lean`).
  - Open housekeeping: the header of `SafeAgents/Power.lean` does not yet describe the Phase B
    files that sit directly in `SafeAgents/Power/` (the plan's Section 7.3 does since batch 3).
- **Merge batch 3 (gate passed on 24 December at 19:53 UTC, committed on 25 December after the
  pause): Q2 proved, step (g) on models, level C of the embedding, the worked example over ℚ.**
  - S3TK round 2: the named hypothesis Q2, `InvariantGeneratorShift`, is proved
    (`invariantGeneratorShift_holds`, `SafeAgents/Axiomatics/ClassicalProofsShift.lean`). With Q3
    (batch 1) only Q1 (`QuasiArithRepSeq`) and the trial variant `InvariantGeneratorScale` have no
    proof here yet. The statements keep Q1 to Q3 as named arguments (rule 8a).
  - S3TG round 1 (step (g), item G3 on SemiMarkov models): `firstTheoremCountSMT` and
    `firstTheoremCountSM` proved (`Trial/Power/CountSM.lean`, `CountSMFirst.lean`; lemmas in
    `SafeAgents/Power/Axioms/CountSMChain.lean`): the splitting axioms force
    δ(d) = a^(ζd) and c(d) = (1 − a^(ζd))/(1 − a^ζ), or c(d) = d. Open: G4.
  - S3TH round 2 (item G6 at the level of the kernel): `actSplit_iff` (which weights the axiom on
    splitting an action allows) and `actKernel_forced` (the kernel at θ = 1) in
    `Trial/Power/CountAct.lean`. Whether θ = 1 or θ = 0 is meant is a point for review.
  - S3BA round 2 (task 3.1): the rank from acyclicity (`SafeAgents/Power/EmbeddingRank.lean`) and
    the agreement with the trial `paperC` (`paperGAC_onRound_eq_paperC`). Levels I, P, L open.
  - S3TD round 1: four repaired variants proved, `FindingI6nI2aSMZero`, `FindingI6nI2aTickZero`,
    `FindingI6nI2aSMPow`, `FindingI6nI2aTickPow`. The originals `FindingI6nI2aSM` and
    `FindingI6nI2aTick` are false by hand; their disproofs in Lean are still missing.
  - S3TB round 1: `FindingI6aPowerWCCDtEndMono` proved (`SafeAgents/Power/Axioms/I6aMono*.lean`;
    its trial file is deleted). That its hypotheses, and those of the two other monotone claims
    on Tick, can be met was still open then; batch 5 proves it.
  - S3BG round 1: `Trial/Examples/PowerRound.lean`, a Round model over ℚ with 8 states, 3 rounds
    and chance moves: 48 exact capability values and exact count-level values of levels I, P, L.
    Missing for the criterion of Checkpoint 3: `model.WF`, the review of its definitions, the
    move to `Examples/`.
  - S7A round 1: seven of the ten statements of `Trial/Measurable/Stated.lean` proved; open are
    `measurable_linValue`, `pathLaw_toKernelForm`, `WaitLaw.laplaceWeight_toMeasure`.
  - S3TI and S3TF round 2, not decided: `FirstTheoremIPZRel` (a doubt by hand that it is false as
    stated); the split variants of `Trial/Power/SMSplitGoalUnit.lean`, `SMSplitGoalSit.lean`.
  - `Audit/Sketch.lean` now covers every trial module without `sorry` in its imports (84), and
    `Trial/README.md` agrees with it.
  - **For the user's review (plan rule 37):** for G3 `SMCountObject`, `CountObject.onSemiMarkov`,
    `SemiMarkovModel.ofDur`, `DurDomain`, `durDagDomain`, `durDagDomainT`, `durPairs`,
    `CountRecD`, `AxiomCN1D`, `AxiomG3SplitSM`, `AxiomG3ZeroSM`, `AxiomG3UnitSM`,
    `AxiomG3CompatSM`, `G3ShapeWith` (which wait a terminal state has; the shape as a premise);
    for G6 `AxiomG6ActSplit`, `actKernel`; for the embedding `RoundForm.Next`,
    `RoundForm.Acyclic`, `RoundForm.PaperLaws`; for the split `TimedSit.GoalSplitOfStrict`,
    `SplitCond` and the predicates built on it (`Trial/Power/SMSplitGoalUnit.lean`); the example's
    model, policies and exponents (`Trial/Examples/PowerRound.lean`); the reading of
    `AxiomI6aTick`, which compares any two states with proportional capabilities.
  - Docstrings to correct in the next batches: `I6VerdictsClaim.lean:12`,
    `LevelCEndClaims.lean:193` (call a proved claim open); `SMScaledReal`, `TickScaledReal`,
    `TickPowMono`, `LevelCSelectionForms.lean:317` (name the deleted trial file); the headers of
    `SMSplitGoalUnit.lean` and `FirstIPVerdictZ.lean`.
- **Merge batch 4 (25 December, GATE-OK at 00:36 UTC): both parallel claims proved, the
  trajectory count, the candidate metric in the trial, levels I and P of the embedding.**
  - S3TE round 1 (task 3.4): `parA_pair_ge_of_carrier` (Tick) and `parA_pair_ge_of_carrier'`
    (SemiMarkov) proved and moved verbatim to `SafeAgents/Power/Axioms/ParPrime*.lean`; no
    `sorry` is left in the two trial files of the parallel evolution.
  - S3BB round 2 (task 3.2 (b)): the weighted trajectory count (`Trial/Power/TrajCount.lean`) and
    its agreement with the Bellman form for natural ζ ≥ 1
    (`HumanModel.trajCount_hasIntegral`, `Trial/Power/TrajCountAgree.lean`); note
    `notes/phase-b-trajectory-count.md`. Open: real ζ > 0, the tree case, the bridge to N2.
  - S3BH round 1 (the candidate metric on a hierarchy of models, trial definitions for review):
    `Trial/Power/Compound.lean`; the recursion is well defined and unique (`CompoundRec.lean`),
    the hand-over equation of the note (`Hierarchy.count_handover`), a hierarchy of one model
    gives N2-w (`RoundModel.single_count_eq_n2Weight`), the neutral split
    (`handoverNeutral_iff`, a statement about the term formula, not yet derived from an axiom);
    note `notes/hierarchy-metric.md`. Not yet stated: the quantities I, P, L, Q_r and the
    conditions (H1) to (H4), (GR).
  - S3BA round 3 (task 3.1): levels I and P of the embedding per form
    (`SafeAgents/Power/EmbeddingIP.lean`). Equation (2) of the paper is covered as a form only,
    since the library names no general individual power with ζ ≠ 1. Open: level L, the note.
  - S3TK round 3: the variant `InvariantGeneratorScale` of Q2 proved
    (`invariantGeneratorScale_holds`, `SafeAgents/Axiomatics/ClassicalProofsScale.lean`) and
    corollaries without Q2 (`SafeAgents/Power/Axioms/UncondQ2.lean`). **Q1 (`QuasiArithRepSeq`,
    `QuasiArithRepLottery`) is the only classical hypothesis without a proof here**, and
    ¬ `FirstTheoremIP` now needs Q1 alone (the corollary follows in the next batch).
  - S3TF round 3: `SMSplitGoal.aimSitWorld` proved; every variant of the split now follows from
    the single open claim `GoalSplitCoverage` (`Trial/Power/SMSplitGoalCover.lean`).
  - S3TH rounds 3 and 4 (item G6 on models): the count with volumes on actions on a one-state
    model and on whole trees, invariant under the split of the first action for every θ
    (`Trial/Power/CountActModel.lean`, `CountActTree.lean`).
  - S3TI round 3: a repaired claim `FirstTheoremIPZRelRec`, stated only.
  - S4A rounds 1 and 2 (task 4.1): the round trip of the unfolding is proved up to renaming
    (`roundTrip_renaming`, `Trial/Resp/EmbedRoundTrip.lean`); no `sorry` is left in `Trial/Resp/`.
  - S4D round 2 (task 4.4): the swap of two adjacent hidden sub-moves
    (`IsSwapAt.nextWaypointAt_eq`, `Trial/Models/Reorder.lean`). Open: the level of profiles.
  - S7A round 2 (task 2.11): all ten statements of `Trial/Measurable/Stated.lean` proved.
  - S3BG round 2 (worked example): `model_wf`, `game_wf` and equation (7) of the paper at all
    eight states (`Trial/Examples/PowerRoundWF.lean`, `PowerRoundPaper.lean`). Two weaknesses:
    these results are at ζ = 1, outside the paper's range ζ > 1; and the robot's action never
    changes the law of the next state, so equation (5) is tested only trivially. Round 3 adds a
    variant with ζ = 2 in which the robot's action matters.
  - **For the user's review (plan rule 37):** `WorldModel.posStates`, `HumanModel.aimStep`,
    `trajStep`, `trajKernel`, `trajCount`, `powContribution`; `WayModel`, `Hierarchy` with
    `Sit`, `hand`, `settle`, `count`, `IsTree`, `IsSit`, `HandLaw`, `WayLaw`, `single`, and
    `RoundModel.wayModel`; `ActModel`, `actCount`, `jointAim`, `ActTreeN`, `actTreeCount` (both
    readings θ = 1 and θ = 0 stand side by side); `coverageRecDomain`; `countAction`,
    `powerLawWeight` and the example's exponents.
- **Merge batch 5 (25 December, GATE-OK at 00:48 UTC): equation (7) for the paper's L, the
  unit-discount variant, witnesses for the monotone findings.**
  - S3BC round 2 (task 3.2 (a) and level L): the positive sum of L is `linSolve` of the linear
    core (`RoundModel.lpBellman_eq_linSolve`, `SafeAgents/Power/LPBellmanLin.lean`); equation (7)
    holds for the trial `paperLP` at ρ = 1 (`paperLP_bellman`, `Trial/Power/LPBellman.lean`); the
    count of any goal set with volumes as an integral of the contributions μ (C/μ)^z
    (`GoalSet.IsPowerCount`, `Trial/Power/IPPointwiseGen.lean`), individual power as `lam · ld` of
    a positive count (`GoalSet.IsIndividualPower`), and the Round domain
    (`IPPointwiseRound.lean`, `IPPointwiseLog.lean`). Open: volumes with a real exponent ζ; the
    long-term sum on the general layer (together with task 3.1).
  - S3TE round 2 (task 3.4, finished): on the unit-discount domain the original pair-capability
    claim holds (`parAGacPairGeOfWaypointEndOfUnitDiscount`, `Trial/Parallel/UnitDiscount.lean`);
    the library theorem behind it asks only sub-move discounts of at most 1
    (`parA_gac_pair_ge_of_waypointEnd_of_subUnit`, `SafeAgents/Power/Axioms/ParUnitCap.lean`).
  - S3TB round 2 (finished): the hypotheses of the monotone findings can be met on both domains
    (`I6aMono.exists_tick_hypotheses`, `I6aMono.exists_sm_hypotheses`, `I6aMonoWitness.lean`), and
    the SemiMarkov counterpart holds from level C alone (`I6aMonoSM.power_of_levelC`).
  - S3BG round 3 (the worked example of Checkpoint 3): a second model whose robot actions change
    the law of the next state, at ζ = 2, ξ = η = ρ = β_r = 1, γ_h = γ_r = 1/2 (all in the paper's
    range); its robot policy solves equation (5) exactly at every state that is not terminal
    (`PowerPolicy.policy_solves`, `Trial/Examples/PowerPolicy.lean`, `PowerPolicyModel.lean`);
    equations (1) to (4) and (7) hold with exact rational values at all states. The results of
    rounds 1 and 2 at ζ = 1 are true but outside the paper's range ζ > 1; the docstrings say so.
  - S9A round 1: completeness of the guarantee with policies that depend on the history
    (`feas_eq_values_hist`), `guarantee` (`Trial/Aspiration/RuleGuarantee.lean`), the three split
    lemmas and `convexHull_subset_mix` (`SetValuedSplit.lean`) proved, statements unchanged. Open:
    `exists_rule` (`RuleExists.lean`; the rule does not read the source state, the splits do) and
    `SetSpec.feas_eq_convexHull_pure`.
  - S6A round 1: `macroForm_wf` and `macroForm_weight` proved under primed names
    (`Trial/Levels/HierarchyWF.lean`, `HierarchyWeight.lean`); the renaming follows.
  - The docstrings listed under batch 3 are corrected, and the header of `SafeAgents/Power.lean`
    describes the files of Phase B.
  - New tasks since 00:36 UTC: S3BI (candidate axioms on the robot's decision rule, ruling 71) and
    an independent review of the hierarchy metric's definitions against the published note.
  - **For the user's review (plan rule 37):** `goalContribution`, `GoalSet.IsPowerCount`,
    `HumanModel.IsPowerCount`, `GoalSet.IsIndividualPower` (asks a positive count),
    `RoundModel.longCost`, `RoundModel.actionCost`, `RoundModel.longCostPow`;
    `EventGameForm.UnitDiscount` (relative to a weight, used in the claim) and
    `EventGameForm.UnitDiscountAll`.
- **Merge batch 6 (25 December, GATE-OK at 05:39 UTC): exact beliefs, assistance games, first half
  of tasks 3.3 and 3.6, Q1 for lotteries.**
  - Classical theorems (helper A, S3TK round 4): the lottery form of Q1 is proved
    (`quasiArithRepLottery_holds`, `SafeAgents/Axiomatics/ClassicalProofsLottery.lean`). With Q2
    and Q3 proved earlier, only `QuasiArithRepSeq` (Q1 for sequences) has no proof; it is being
    worked on. The statements keep all of them as named arguments (rule 8a).
  - S3TF (helper A, finished): the split of an event with a record of its goal has weak coverage
    (`SMSplitGoal.goalSplitCoverage`, `Trial/Power/SMSplitGoalGac.lean`), so all eight repaired
    claims are theorems without a hypothesis (`SMSplitGoalVerdict.lean`); the two verbatim claims
    stay false.
  - S3BD round 2, first part (task 3.3): relabelling of goal labels, aims, records and whole world
    models (`Trial/Power/RelabelModels.lean`); on the Round domain the invariance of all five
    levels C, I, P, T, L follows from the form of the first theorem and (I1a), (P1a), (T1a), (L1a)
    (`roundAxiomRelabel_chain`, `RelabelRoundTL.lean`); the relation is an equivalence
    (`RelabelRoundClosure.lean`); the count on 𝒟₀ follows from (CN1) (`RelabelRoundCount.lean`).
  - S3BE round 2, first part (task 3.6): the joint backward induction under two policy models, one
    for evaluation and one for the path (`Trial/Power/PolicyModelJoint.lean`); binding later
    choices gains nothing when the evaluation reads capabilities only (`bindingGainsNothing`),
    also with a policy model that may turn harmful (`bindingGainsNothing_switching`, ruling 74);
    it is false for the actual policy (`not_bindingGainsNothingActual`, Tree 1 over ℚ: 1237/950
    against 47/36).
  - S3TD round 2, first part: `FindingI6nI2aSM` and `FindingI6nI2aTick` are false as stated
    (`Trial/Power/I6nI2aNot.lean`; the counter-model is the largest entry on a thin family of
    profiles, `SafeAgents/Power/Axioms/I6nI2aThin.lean`, `I6nI2aThinModel.lean`).
  - S5A round 1: all seven open statements on exact beliefs are proved, with three dependents, so
    `Trial/Mind/Belief.lean` has no `sorry` (`Trial/Mind/BeliefOcc.lean`, `BeliefPath.lean`,
    `BeliefExact.lean`, `BeliefFactor.lean`, `BeliefRecall.lean`, `BeliefMarkov.lean`).
  - S5B round 1: `beliefValue_eq_mean` and `cirlStep_exact` are proved; the second does not cover
    the game itself, since its own movers do not read the memory; the variant for every rule of
    the AI player on its belief is `cirlStep_exact_rule` (`Trial/CIRL/BeliefPost.lean`), with the
    kitchen example (`KitchenBelief.lean`). `Trial/CIRL/` has no `sorry`.
  - S4B round 1 (steerability as cells of behaviour): Propositions 2, 7(c), 9(a) and equation (16)
    proved (`Trial/Steer/StrategicProps.lean`); open: `prop8a_prod`, `prop7b_transfer`,
    `prop7b_two`. S4C round 1 (steerability as trajectory goals): ten of fourteen statements
    proved, among them Proposition 3 (a) to (e) at count level (`Trial/Steer/Sequential*.lean`).
  - S6A round 1 (helper B, finished): `macroForm_wf` and `macroForm_weight` under their own names.
    S4A round 2 (helper A): the model side of the unfolding (`Trial/Resp/UnfoldClosed.lean`).
  - **For the user's review (plan rule 37):** `GoalSet.RelabelledAlong`,
    `HumanModel.RelabelledAlong`, `WorldModel.RelabelledAlong`, `RoundModel.RelabelledAlong`,
    `RoundRelabelPair` and the candidate axioms `AxiomRelabelC`, `RoundAxiomRelabelC` (…`I`, …`P`,
    …`T`, …`L`, …`Count`); `DecisionRule`, `TieRule`, `PolicyModel` with its laws, `JointData`,
    `jointValue`, `PolicyModel.switching`, `PolicyModel.adversary`; `CIRL.PlaysLabel`,
    `CIRL.cirlPolicy`. A question: `freeRobot K k` never satisfies `StratSetting.WF`, so two
    propositions of the strategic setting do not apply to it; a repair with weaker hypotheses is
    planned.
- **Merge batch 7 (25 December, GATE-OK at 06:10 UTC): every named classical hypothesis is proved;
  step (g) on models complete; tasks 3.2 (b) and 3.6 nearly complete.**
  - **Q1 for sequences is proved** (helper A, S3TK round 5: `quasiArithRepSeq_holds`,
    `SafeAgents/Axiomatics/ClassicalProofsSeq.lean`; Debreu's additive representation). So Q1 in
    both forms, Q2 and Q3 are theorems. The statements keep them as arguments (rule 8a); the main
    theorem of each level without hypotheses is in `SafeAgents/Power/Axioms/UncondQ1.lean`
    (`firstTheoremGAC_uncond`, …, `smFirstTheoremLEv_uncond`), and `FirstTheoremIP`, as the paper
    claims it, is false outright (`not_firstTheoremIP_uncond`).
  - Step (g), S3TG round 2: on models with durations the count of G3 is D-t
    (`firstTheoremCountSMFull`, `Trial/Power/CountSMUnique.lean`); it meets the axioms
    (`dtCount_axioms`), the per-state count fails the splitting axiom
    (`not_perStateCount_split`). Open for decision 1: events that are not observed (G4, running).
  - Task 3.2 (b), S3BB round 3: the weighted trajectory count is the integral of the paper's
    power count for every real exponent ζ > 0 (`HumanModel.trajCount_isPowerCountReal`), and on a
    tree with volume 1 it is the count over state goals (`HumanModel.trajCount_tree_real`) with
    2^(I_h/λ) = V_h (`HumanModel.two_rpow_individualPower_tree`). Open: which of the paper's
    axioms the count satisfies, and the bridge to the count of step (g) (round 4, running).
  - Task 3.6, S3BE round 2: a policy model that may turn harmful with a probability per unit of
    time (`bindingGainsNothing_change`; false under the actual policy,
    `not_bindingGainsNothingChange`, Tree 1), commitments as a form of their own
    (`commitmentGainsNothing_form`, `not_commitmentGainsNothingAdversary`), the volume tie rule
    (`Trial/Power/PolicyModelVolume.lean`). Open: ρ ≠ 1, unobserved states, the agreement of the
    two forms of the switching basis.
  - Task 3.3, S3BD round 2: relabelling on the general layer and on the SemiMarkov domain, all
    five levels (`Trial/Power/RelabelPath.lean`, `RelabelLevels.lean`, `RelabelSM.lean`:
    `paperForms_axiomRelabel`, `smAxiomRelabel_chain`). Running: the general count.
  - Helper A: the coverage domain is closed under the parallel product (`coverageDomain_par`);
    any order of the hidden sub-moves of simultaneous events is a reordering, and the metrics
    read at waypoints do not change (`Trial/Models/Reorder*.lean`, `GroupEvents.isModelReordering`);
    the unfolding of a model into a tree carries the likelihoods, and the round trip gives the
    tree back up to renaming (`Trial/Resp/Unfold*.lean`, `EmbedRoundTrip.lean`).
  - Helper B: the macro model is exact for policies over its options
    (`linValueRepl_macro_options`, `Trial/Levels/HierarchyOptionsExact.lean`); `exists_rule` is
    proved as stated (`Trial/Aspiration/RuleExists.lean`); `sophFixed_eq_linear` is false
    (`not_sophFixedEqLinear`), with three proved repairs (`Trial/Mind/InferenceFixed.lean`).
  - Docstrings that the claims audit found outdated are corrected (parts 1 and 2 of the audit:
    commit `f862878`; part 3 is running).
  - **For the user's review (plan rule 37):** `SemiMarkovModel.durAt`, `durShapeCount`, `dtCount`,
    `dtCountOne`, `perStateCount`; `goalContributionReal`, `GoalSet.IsPowerCountReal`,
    `GoalSet.IsIndividualPowerReal`, `GoalSet.statePoints`, `EventGameForm.IsNextWaypoint`,
    `WaypointReach`, `WaypointTree`, `HumanModel.OneTargetAt`; `SwitchWeights.perTime`,
    `switchStaged`, `EventGameForm.withCommitment`, `volumeTie`; `AxiomRelabelI` (…`P`, …`T`,
    …`L`, …`Count`) and their SemiMarkov forms.
- **Merge batch 8 (25 December, GATE-OK at 06:24 UTC): tasks 3.1 and 3.3 complete, 3.6 but for one
  corollary; axioms on decision rules; results of the paper in corrected form.**
  - Task 3.1, S3BA round 4 (complete): the paper's finite acyclic form is the synchronous special
    case at all levels, with the law of whole paths (`RoundModel.embedded_path_law`), the level L
    under per-event aggregation (`smEvLP_onRound_occ`, every ρ: `smEvLP_onRound_paper`) and as a
    time integral with the factor (1 − γ_r)/ω_r (`smEvLP_onRound_integral`); the paper's product
    data give `PaperSetting` (`RoundModel.toHumanModel_paperSetting_of_product`). Files
    `SafeAgents/Power/Embedding*.lean`, note `notes/phase-b-embedding.md`.
  - Task 3.3, S3BD round 2 (complete): invariance under relabelling on the Tick domain too
    (`tickAxiomRelabel_chain`), of the general count (`HumanModel.RelabelledAlong.trajCount_eq`)
    and of the counts on weights (`Trial/Power/RelabelCountW.lean`); each model has exactly one
    relabelled model (`WorldModel.existsUnique_relabelled`); an object that reads names violates
    the axiom (`not_axiomRelabelC_nameReader`).
  - Task 3.6, S3BE round 3: the switching basis agrees with `RoundModel.withSwitch` in form and in
    the law of a round (`RoundModel.withSwitch_toGame`, `RoundModel.withSwitch_lawAfter`), if the
    flag is drawn once per round; not if it is drawn at every move. Open: the values, ρ ≠ 1.
  - Ruling 71, S3BI round 1 (`notes/phase-b-decision-rules.md`): seven axioms on the robot's
    decision rule. With at least three actions they give exactly the Luce form (`luceForm_iff`),
    the power form (`powerForm_iff`), the exponential form (`expForm_iff`) and the uniform rule
    (`uniformForm_iff`); with two actions they do not (`not_PowerFormAnyActions`, …). On laws of L
    two forms remain, told apart by whether β_r carries the unit of L (`policyFormB_family`,
    `policyFormC_family`); the third form can favour the action with the lower long-term power
    (`policyFormA_reversal`). Both stay as candidates. Round 2 is running.
  - Task 3.7, S3BF: Corollary 1 for any initial level, with the exact bound
    (`Trial/Power/PaperResultsCor1.lean`), and Proposition 7: the best menu size is within 1 of
    t* = (e^β − 1)/(ζ − 1), but not always the nearest integer (`not_menuNearestInteger`).
  - S3TA: `SMFirstTheoremTStep` is proved, but only because under its axioms every step play has
    the duration 0 (`SMInstTZero.lean`): the instant reading of level T says nothing on waits.
  - Helper A: `FirstTheoremIPZRel` and `FirstTheoremIPZRelRec` hold emptily
    (`FirstIPVerdictZEmpty.lean`); the repair for components that the product represents
    faithfully is proved and its hypotheses are met (`firstTheoremIPZFaithful`). So no claim of
    level I is open. Task 4.2 begun: the axioms of the responsibility library on unfolded models
    (`Trial/Resp/Apply*.lean`).
  - Helper B: Lemma 1 of the aspiration paper is proved (`SetSpec.feas_eq_convexHull_pure`), both
    hypotheses are needed (`SetValuedCounter.lean`); `sophFixed_eq_linear_bayes` is proved, also
    with a self-model in place of the own action (`InferenceSelf.lean`); the macro model is exact
    on average (`linValueRepl_macro_mean`).
  - Claims audit of Checkpoint 3: all three parts done, corrections in eleven documents.
  - Build tools: Lake writes trace files in place, so the gate and the main checkout must not
    share them; they are copied now, only `.olean` files are linked. Two declarations of the same
    name stop the assembly.
  - **For the user's review (plan rule 37):** `EventGameForm.occSum`; the axioms `AxiomD1` to
    `AxiomD7`, `DataRule`, `powerLaw`, `expRule`, `policyFormA`, `policyFormB`, `policyFormC`;
    `EventGameForm.withSwitchFlag`; `TickSit.RelabelledAlong`; `LossNotMadeUp`, `MenuOptimal`;
    `ParFaithful`, `AxiomI7ZGenFaithful`, `AxiomI7SGenFaithful`, `AxiomI6DGenRel`.
- **Merge batch 9 (25 December, GATE-OK at 06:31 UTC): the metric on a hierarchy of models, step (g)
  with unobserved events, the claims (P5a) with (A-P).**
  - S3BH (note `notes/hierarchy-metric.md`, files `Trial/Power/Compound*.lean`): the compound model
    of a hierarchy, all levels of the metric on it, and the proposed axioms. Proved for the count:
    locality (`axiomH2In_compoundCount`, `axiomH2Out_compoundCount`), monotone refinement for
    ζ ≥ 1 (`axiomH3_compoundCount`), no gain from consistent detail for stretches of one fine move
    (`axiomH1Step_compoundCount`), generic refinement exactly for the yardstick
    p₁ = p₀ C^(1/(ζ − 1)) (`axiomGR_iff`). Disproved: (H1) as first worded (`not_axiomH1`: 2 before,
    3 after). For one model without recurrence the count is the sum over all goals
    (`count_eq_sum_goals`). The public note on this metric had errors in nine places; it is
    corrected (25 December, 06:32 UTC).
  - S3TG (step (g), G4; `Trial/Power/CountInfo*.lean`): events that a human does not observe. If the
    recursion is asked of the world states, the count is that of the same model with full
    information (`infoCount_eq_of_rec`, `firstTheoremCountInfo`): decision 1 carries over. If
    composition is asked of the observed sequences, the waypoints are the observed states
    (`obsReadingC1`). For ζ ≠ 1 the two exclude each other (`obsReadingExponentOne`,
    `seqCount_rec_iff`, `cellCount_c1_iff`); the second meets the recursion on beliefs
    (`RoundModel.beliefCount_rec`). A count that is N2 on trees and meets the recursion is N2 on
    acyclic graphs, whatever its goals mean (`countGraphOfTree`); a choice of events has no effect
    under one rule for all choices (`eventCount_eq_of_rec`). Left for decision 1: events of
    different kinds within one model (agent S3BK works on it).
  - S3TD: `FindingP5aExpSM` and `FindingP5aExpWC` are proved, with their restatements for the end
    of the event; sharp forms `findingP5aExpSM_iff`, `findingP5aExpWC_iff`. So (P5a), read with
    changing numbers of humans, leaves only f(x) = a e^(r x).
  - Helper A, task 4.2 (`Trial/Resp/Apply*.lean`): what the variants 0 to 4 of the responsibility
    library satisfy on unfolded models, no responsibility voids without uncertainty, variants 1
    and 3 read in the closed model. Helper B, task 5.4 (`Trial/Mind/Code*.lean`): finitely many
    beliefs and codes are reachable; the well-founded order of codes and finite nesting depth
    are one hypothesis (`wellNested_iff_nestLE_refersAfter`).
  - Build outputs are now checked against the hashes in their trace files before each merge; all
    agree, so the time of shared build files has left no stale output.
  - **For the user's review (plan rule 37):** `Hierarchy.metricV`, `…metricI`, `…metricP`,
    `…metricVL`, `…metricL`, `…metricQ`, `…metricPi`, `Hierarchy.mergedCount`, `Consistent`,
    `SubConsistent`, `Proportional`, `OneMove`, the axioms (H1) to (H4) and (GR); `InfoModel`,
    `InfoAdm`, `AxiomRecWorld`, `AxiomC1Obs`, `AxiomRecObs`, `EventCountObject`; `AxiomP5aSMEq`,
    `AxiomP5aTickEq` (may the second situation of (P5a) count a different number of humans?).
- **Merge batch 10 (25 December, GATE-OK at 07:05 UTC): the trajectory count on the Round domain, the
  axioms behind the robot's decision rule, codes that contain themselves.**  The usage limit
  stopped all agents at about 06:35 UTC; work goes on since 07:02 with fewer agents at a time, at
  the user's request, Checkpoint 3 first.
  - S3BB, round 4 (task 3.2 (b), complete; `Trial/Power/TrajCount*.lean`): the weighted trajectory
    count is `n2WeightCount` on the Round domain
    (`HumanModel.ReadsRound.trajCount_eq_n2WeightCount`). Its power satisfies (I2), (I3), (I4);
    (I1), (I5a), (I6n) and additivity over products fail, each by a small example
    (`not_TrajPowerNeutral`, `not_TrajPowerTransfer`, `not_TrajPowerScale`,
    `not_TrajPowerProduct`); weaker forms that hold stand in their place, for instance: only the
    pairs (volume, capability) matter (`TrajPowerAt.eq_of_volume`).
  - S3BI, round 2 (`CertEquiv*.lean`, note `notes/phase-b-certainty-equivalents.md`): how a robot
    that randomises softly weighs an uncertain loss L. Four axioms on certainty equivalents hold
    exactly for −(1/λ) ld E 2^(−λ L), with the mean at λ = 0 (`certEquiv_iff`,
    `certEquiv_unique`), and a decision rule built on them is exactly π ∝ 2^(β m), m being this
    equivalent (`certRule_iff`). Agreement with the metric's own recursion forces λ = ηρ
    (`axiomM5_iff`, `axiomM6_iff`, `certRule_axiomD8_iff`; at ρ = 1), which leaves form (b) of
    the rule (`policyFormB_iff`). Without (D3) only "least cost, ties uniform" is added
    (`powerForm_closed_iff`), the limit β → ∞ (`tendsto_powerLaw_leastRule`).
  - Helper A, task 4.2: the variants 1 and 3 of responsibility read in the closed model
    (`isLeast_gamma_treeView`, `viewRf_odquws_isGreatest`); every possible decision draw is a
    node of the tree view (`exists_node_of_possible`); complete information of a group read off
    the model (`label_unique_of_completeInformation`). Helper B, task 5.4: the separate, marked
    fixed-point construction for codes that contain themselves (`fixedPoint_existsUnique`,
    `fixedPoint_model_eq_innerBelow`), with examples that have one solution, none, or every value
    as a solution (`self_fixedPoint_iff`).
  - **For the user's review (plan rule 37):** `HumanModel.ReadsRound`, `TrajPowerAt`; `AxiomM1`
    to `AxiomM6`, `IsCertEquiv`, `certEquiv`, `certRule`, `AxiomD1Cert`, `AxiomD8`;
    `CompleteInformationAtDraws`; `IsFixedPointOfCodes`, `fixedPointValue`, `LinearInnerMetric`.
- **Merge batch 11 (25 December, GATE-OK at 07:19 UTC): how the steerability of a fleet of robots adds
  up, the product claims on the Tick and SemiMarkov domains, responsibility on models.**
  - S4B, rounds 2 and 3 (task 4.5 (A); `Trial/Steer/Strategic*.lean`): the last three open
    statements of this part are proved. Of a product fleet the joint attainment steerability is
    the sum of the robots' (`prop8a_prod`, `prop8a_prod_count`), and there is exactly one
    extension from one robot to fleets that ignores how robots are grouped
    (`prop7b_existsUnique`). New: the fleet aggregate F = −(1/ξ) log₂ Σ 2^(−ξ S_r), up to a
    positive factor, is characterised by six axioms over all reals (`fleetSumForm_iff`,
    `fleet_iff`), and so is the mean form (`fleetMeanForm_iff`). By hand only: that the axioms
    are independent, and the case of values ≤ 0, which is that of the standard S_r (part C of
    this task, not begun).
  - S3TC (`SafeAgents/Power/Axioms/{TickZ2*,TickP8ZRepair,SMZ2*}.lean`): the claims `TickZ2`,
    `TickP8Z`, `SMZ2`, `SMP8Z` and their eight forms with the step read at the end of the event
    hold, but only emptily (`Trial/Power/Z2Empty.lean`, `Z2EmptyEnd.lean`): (I7-Z) is also asked
    of products in which one component stops inside its event, and this contradicts (I5a). The
    core of the repair is proved on the Tick domain: with the axiom asked of good products only,
    additivity gives formula (2) (`Z2Gadget.logPowTick_of_addsAtPairs`), and additive P means
    P = μ I (`Z2Gadget.linear_of_pAddsAtPairs`). The repaired axioms and claims are not yet
    stated as such.
  - Helper A, task 4.2, complete: theorems on the variants 0 to 4 of the responsibility library
    stated on models, among them no responsibility along a dominant plan
    (`Trial/Resp/ApplyDominant.lean`). The repaired first theorem of level I on general models is
    not empty (`firstTheoremIPZFaithful_nonempty`, `paperForm_iff`). Helper B: task 5.4 complete;
    both helpers have no running agent.
  - **For the user's review (plan rule 37):** the axioms (sP1a) to (sP8) as `AxiomSP1a` to
    `AxiomSP8`, `FleetSumForm`, `FleetMeanForm`; whether (I7-Z) and (P8-Z) are asked only of
    products along a matching in which both components reach a waypoint before they end; whether
    (I6-D) should bind only the humans that count (`AxiomI6DGenRel`).
- **Merge batch 12 (25 December, GATE-OK at 07:22 UTC): events of different kinds; the note of
  Checkpoint 3.**
  - S3BK (step (g) of task 3.8, the last gap for decision 1; `Trial/Power/CountKind*.lean`,
    `notes/phase-a-g-semimarkov.md`, Section 5.4a). If each kind of event alone is counted as in
    the first characterisation, and the recursion holds with one rule per kind, then every event
    of every kind counts, whoever decides it (`firstTheoremCountKindRule`,
    `firstTheoremCountKinds`; converse `kindCount_axioms`). The discount of a kind stays free
    (`kindDiscounts_free`): it is a duration (`kindCount_eq_perStateCount`). A round played in two
    sub-rounds keeps its D-t count exactly if no time passes after the first, provided that the
    aims agree and later states record its outcome (`dtCount_subRounds`,
    `dtCount_subRound_iff`). Robots that act at once are one robot with joint actions
    (`robotsCount_eq_n2`). Open: a model of robots that act one after the other; kinds with
    weights, random waits or partial observation.
  - `checkpoints/CHECKPOINT-3.md`: the criteria one by one, the freeze of decision 1 for the
    user, eight open points with their defaults.
  - **For the user's review (plan rule 37):** `RoundModel.SubRounds`, `SubRoundAims`,
    `SubRoundRecorded`, `SubRoundWaits`; `KindCountObject`, `AxiomKindPure`, `AxiomRecKind`,
    `AxiomC1Kind`, `kindCount`; `robotsMenu`.
- **Merge batch 13 (25 December, GATE-OK at 07:40 UTC): task 3.6 complete for ρ = 1.**
  - S3BE, round 4 (`Trial/Power/PolicyModelRoundSwitch{Data,Rounds,Values,Evil,Levels,Path}.lean`):
    the values of the switching basis on the Round domain are those of a change drawn once per
    round, on the levels C, I, P and T, for a change to a reference policy
    (`RoundModel.switchValue_perTime_paper`) and to the adversary
    (`RoundModel.switchValue_perTime_paper_evil`). At the level L they are the values along the
    planned path: the change enters through the capabilities only. With the change on the path as
    well, L is another number (`not_levelLOnFlaggedModel`; 13/6 against 8/3 in an example). Open:
    ρ ≠ 1 (`not_aggregateGivesRhoTwo` shows that the square of the aggregate is not the answer
    for ρ = 2), policies on information states.
  - Three docstrings that later results had overtaken (`Conflicts.lean`, `Views.lean`,
    `Trial/Mind/Code.lean`); registers for the batches 9 to 13.
  - **For the user's review (plan rule 37):** whether a harmful change is also on the path of L;
    `RoundModel.powerData`, `RoundModel.switchingValue`, `RoundModel.CarriesLevels`,
    `RoundModel.paperIPOf`, `RoundModel.paperPPOf`.
- **Merge batch 14 (25 December, GATE-OK at 07:49 UTC): task 4.5, steerability, complete in its
  narrow scope.** S4C, round 2 (`Trial/Steer/Sequential{Image,Worst,Attain}.lean`): the last
  statements are proved with their text unchanged, so all 28 are. On the image of the layered
  model in the core the optimal prevention capability is `capExact` (`prevCapOpt_toGame`), the
  greedy family of the note has the value `capExactGreedy` (`prevCap_toGame_greedy`), and the
  product along the worst path agrees (`worstPath_toGame`). The optimum is attained by policies
  that read what the overseer can observe (`prevCapOpt_attained`, question D11), by one family
  for all prevention goals at once (`autoOpt_attained`). `SequentialOpen.lean` is deleted; the
  only `sorry` left in the trial is in `GameTheoryBridge.lean` (task 3.9).
- **Merge batch 15 (25 December, GATE-OK at 08:15 UTC): level T under the instant reading.** S3TA,
  round 2: the two first theorems are false (`not_SMFirstTheoremTInst`,
  `not_SMFirstTheoremTInstEnd`). Under their axioms only plays of duration 0 have an instant
  path, and there T stays free where P is negative: `T = min(P, 2P)` meets all axioms
  (`SMInstT.exists_axiomsTInst_not_linear`). Two stricter splits of waits, for the user's
  review, beside the two there were: `heldUnit` and `quietUnit`
  (`Trial/Power/SMInstTCoupled.lean`); an example of duration 1 has a path under the first.
  Open: a path for every play under the second; the first theorem in that reading; whether
  (T8-SC) added to the present axioms suffices. The empty pointer
  `Trial/Mind/InferenceOpen.lean` is deleted.
- **Checkpoint 3 is complete (25 December).** The fifth and last audit pass (`notes/goals.md`,
  `notes/robot-policy-bases.md`; about 205 claims, 19 corrections, 5 of them wrong claims) is
  applied; no Lean statement was in error. Also corrected: `notes/model-design.md`, Section 5.6,
  where boundary values up to the volume are not enough under the weaker landing bound
  (counterexample by hand).
- **Merge batch 16 (25 December, GATE-OK at 09:14 UTC): more of the steerability note.** S4D:
  Propositions 4, 5, 6, 8(b), 8(c), 9(b), 9(c), Observation 1 and Remark 1 are proved, 19 files
  `Trial/Steer/Strategic*.lean`. Stronger than the note: 8(c) holds exactly for exponents up to 1
  (`prop8c_iff`), S_R ≥ S_r for every exponent (`prop9b_all`). False as written: in the
  shared-coin example the joint cells have capability 1 (`not_SharedCoinAllHalf`). F⁺ is covered
  by the characterisation of the fleet aggregate, F is not, since S_r only takes values ≤ 0
  (`fleet_steerR_iff`). Docstrings of ten files corrected, no code. Ruling 118 (versions of the
  robot's rule side by side; a rule that refers to L(s) is an equation at s).

- **Merge batch 17 (25 December, GATE-OK at 09:27 UTC): steerability complete in the scope of
  rulings 51 and 52.** S4E (13 files `Trial/Steer/Strategic*.lean`): the six axioms of F are
  independent (`sixAxioms_independent`); for values at most 0 the forms are F⁰ and the plain sum
  (`fleetZeroForm_iff`); Propositions 1, 14 and 15 in both directions (`prop1a`, `prop1b`,
  `kindForm_iff`, `powerWeight_iff`). False as written: Observation 1 for the standard S_r
  (`not_fleetNonposClaim`); the additivity (sP8) in Proposition 14 leaves no weights
  (`kind_sP8_iff`), repaired by (sP8) up to a constant. S4F (14 files `Trial/Steer/Event*.lean`):
  the goals of ruling 52 with their automaton, optimum and Proposition 3; the agreement with goals
  by single actions needs that every move into a terminal state is a waypoint move
  (`not_agreeAllForms`); an overseer who only observes the states does not attain the optimum
  (`not_attainedByState`). Definitions for review; open: the review.

- **Merge batch 18 (25 December, GATE-OK at 10:16 UTC): groups and ambiguity (tasks 4.7 and 4.6),**
  by the main session. `Trial/Groups/` (3 files; `notes/groups.md`): strategies that read what all
  members know add nothing to the tuples exactly if whoever has a real choice knows what the
  others know (`pooling_adds_nothing_iff`); pooling as a model (`pooledForm`); two exact examples.
  `Trial/Ambiguity/` (5 files; `notes/ambiguity.md`): the least value over all resolutions is the
  recursion with a minimum at each state (`isLeast_worstValue`, `isLeast_worstValue_hist`);
  ambiguity about a whole model as one hidden choice at the start (`hiddenForm`,
  `hidden_pathLaw_sure`, `hidden_isLeast`); exact examples: no policy is best at all states
  (`TwoBoxes.no_policy_best_at_both`), the worst case for a count of many goals has three versions
  (`TwoBoxes.three_versions`: 0, 1/8, 1/4), responsibility and the place of an ambiguity
  (`ForwardEx`). `Trial/Power/AdversaryPlayers.lean`: the worst case over the AI players only.
- **Merge batch 19 (25 December, GATE-OK at 10:29 UTC): rules of the robot constrained by long-term
  power** (S10A, 19 files `Trial/Rules/`; `notes/constrained-rules.md`; rulings 90 and 118). The
  rule of ruling 90 is a family with the reference level as an argument (`Constrained.Par.rule`);
  seven versions of the level (`own`, `ownGreatest`, `ownLeast`, `powerOnly`, `softMaxRef`,
  `softMeanRef`, `stateLevel`); fourteen axioms (K1) to (K14), every verdict proved. For the own
  version a solution exists in every Round model with the paper's metric, `ρ = 1`
  (`round_own_exists`), and there can be several (`door_three_solutions`, `round_three_solutions`).
  Axioms that exclude each other: `exclusion`, `not_K1_K3_K4`, `not_K1_K4_K5`, `not_K4_K6`. Left for
  a second round: whole models, the two versions that read the start state, characterisations
  (statements 5 to 7 of the brief `constrained-rules.md`).
- **Merge batch 20 (25 December, GATE-OK at 10:55 UTC): one list of axioms for the complete weighted
  metric** (plan task 3.12; W-A, W-B and the main session; 42 files `Trial/Power/Whole*.lean`;
  `notes/weighted-metric.md`, rewritten). A power metric on hierarchies meets the list exactly if
  there is exactly one choice of its six numbers for which it is the metric of `Compound*.lean`
  (`metricAxiomsUnit_iff_unique`; with a fixed unit `metricAxioms_iff`). Parts: `countAxioms_iff`,
  `aggHierAxioms_iff`, `longAxioms_iff_real`; within each part every axiom is independent of the
  others (`countAxioms_independent`, `exists_not_split` and four more, `exists_onlyFails`). Rivals
  of the count characterised: `countAxiomsMean_iff`, `countAxiomsCopies_iff`. Round models:
  `metricAxiomsUnit_round`. `Hierarchy.single` was repaired (its exit law was 0) and proved lawful
  and sound. Left: independence from the whole list (in work, `WholeMetricClauses.lean`,
  `WholeMetricIndep.lean`), a cut of quiet waits on hierarchies, SemiMarkov models as hierarchies.
- **Merge batch 21 (25 December, GATE-OK at 11:12 UTC): no axiom on the weighted metric can be left
  out** (plan task 3.12; the main session; `Trial/Power/WholeMetricClauses.lean`,
  `WholeLowSum.lean`, `WholeMetricRival.lean`, `WholeMetricIndep.lean`; `notes/weighted-metric.md`).
  The complete list has 31 axioms (`metricAxioms_iff_clauses`); for each there is a power metric
  that meets the other 30 and not the list, not even with a free unit
  (`WholeMetric.exists_onlyBreaks`). (P0) and (L0), that `P` and `L` are functions of a profile and
  of a move, are not tested in this way. The same batch holds the first part of the claims audit of
  Stage 4: 30 corrections of wording in `checkpoints/CHECKPOINT-4.md`, `notes/steerability.md`,
  `notes/definitions-settled.md`, `plan.md`.
- **Merge batch 22 (25 December, GATE-OK at 12:24 UTC): it does not matter which human lives which
  life, with the numbers of humans; Checkpoint 4 is closed** (the main session;
  `Trial/Power/WeightedLives.lean`, `WeightedLivesOrder.lean`; `notes/weighted-metric.md`, Section
  6.1). A player stands for several humans, so "it does not matter which human lives which life"
  means: only the number of humans with each life counts, which is the same as "a player may be
  split" (`Lives.axiomHumans_iff_split`). The weighted metric has it for whole lives and in each
  situation (`MetricAxiomsUnit.lives`, `.moments`); two players may exchange their powers exactly if
  they stand for the same number of humans (`Lives.aggOf_swap_iff`). The rest of the claims audit of
  Stage 4 is applied (65 pairs of corrections), and `checkpoints/CHECKPOINT-4.md` is complete.
- **Merge batch 23 (25 December, GATE-OK at 12:31 UTC): constrained rules on whole models, the form
  of such a rule, and the repaired axioms on products** (S10B round 1, S3TI round 5; `Trial/Rules/`,
  `Trial/Power/Z2Match*.lean`; `notes/constrained-rules.md`, Sections 8 and 9). Six versions of the
  reference are followed by exactly one behaviour on every whole Round model
  (`Constrained.whole_exactly_one`); two versions that read the start state are defined and have
  solutions; six axioms hold exactly for the exponential form with a separate shortfall term
  (`Constrained.shortfallForm_of_six`). (I7-Z) and (P8-Z) have variants, asked only of products at
  which the capabilities multiply; with them the claims on formula (2) and on `P = μ I` hold with
  content (`tickZ2MatchNonneg`, `smP8ZMatch`).
- **Merge batch 24 (25 December, GATE-OK at 12:45 UTC): long-term power `∞` at the edge of a
  hierarchy; strict priority and continuity** (task 3.12, main session; S10B round 2;
  `Trial/Power/WholeLowTop*.lean`, `WholeMetricTop.lean`, `Trial/Rules/ConstrainedPriority.lean`,
  `ConstrainedShape.lean`). The list of axioms for the complete weighted metric, read with later
  values that may be `∞`, holds exactly for the same metric with `2^(−η ∞) = 0` and leaves no
  further number free (`metricAxiomsTop_iff_unique`). The claim of ruling 90 (c) that strict
  priority of long-term power and continuity exclude each other is false as printed and true under
  conditions that are now stated (`notes/constrained-rules.md`, Section 7); the axioms that the
  version with a given level meets do not force the exponential form.
- **Merge batch 25 (25 December, GATE-OK at 13:02 UTC): births and deaths; beliefs after sharing;
  power under uncertainty** (BD, S5E round 1, main session; `Trial/Power/Births*.lean`,
  `SemiMarkovWay.lean`, `RandTime.lean`, `Trial/Mind/ShareAgree.lean`, `HypothesesMean.lean`,
  `HypothesesEx.lean`). Four versions of aggregate power for a changing population and three rules
  of counting over time stand side by side with verdict tables, every entry proved
  (`notes/weighted-metric.md`, Section 6). Two AI players who share all data hold the same belief
  exactly if their priors are proportional on each set of hypotheses that a record leaves possible.
  The two quantities of question C18 are two applications of one metric, and their order is proved
  for reach goals (`notes/mind.md`, Result section).
- **Merge batch 26 (25 December, GATE-OK at 13:09 UTC): the analyst's model and the AI players'
  models** (S8A, plan tasks 8.2 to 8.4; `Trial/Analyst/`, six files; `notes/analyst.md`). A model is
  exact along an interpretation map if the map commutes with the dynamics: path laws, linear
  metrics, capabilities and the power count agree. If it does not commute, the error of a linear
  metric is given exactly and that of a capability is at most `q ε ∑_{i<n} (q (1 - ε))^i`, attained
  for every `q`, `ε` and `n`. In one example two AI players agree on the power function and disagree
  on its value, and one message changes an action.
- **Merge batch 27 (25 December, GATE-OK at 13:23 UTC): sharing as an event; long-term power for
  random durations.** S5F (plan task 5.5, second round, and a part of 5.6;
  `Trial/Mind/ShareEvent.lean`, `ShareEventEx.lean`, `HypothesesReal.lean`): sharing is an event in
  two variants, a record that is shown and a message that is read under a model of the sender; in an
  exact example an exchange of all data moves two estimates of one person's power apart. The main
  session (task 3.12; `Trial/Power/RandDisc.lean`, `RandLow.lean`): for moves whose duration has any
  law the rule for long-term power is characterised by its axioms and one more, that only the joint
  law of the time and of the later power counts.
- **Merge batch 28 (25 December, GATE-OK at 13:51 UTC): the weighted metric for durations of any
  law; brackets on coarse models.** The main session (plan task 3.12; `Trial/Power/RandCount.lean`,
  `RandCells.lean`, `RandCountIff.lean`, `RandMetric*.lean`, `SemiMarkovMetric.lean`): the axioms
  characterise the complete weighted metric also where every duration has any law, exponential
  clocks included, again for exactly one choice of the six numbers; for SemiMarkov models the four
  levels in recursive form. S6B (tasks 6.4 and 6.5; `Trial/Levels/Bracket*.lean`, `Update*.lean`):
  brackets for optima taken state by state and for γ and μ, nested under refinement; replacing a
  kept input can lower a bound, accumulated inputs only narrow the bracket.
- **Checkpoint 5 is closed (25 December).** The claims audit (AU6; about 525 claims, 51 findings,
  none in a Lean statement; `drafts/audit-5/`) is applied, and the note is written
  (`checkpoints/CHECKPOINT-5.md`). The hypothesis on references between model codes (register HX-4)
  and the reading of beliefs after readings of probability zero (L9) are settled with defaults, for
  objection (ruling 117).
- **Merge batch 29 (25 December, GATE-OK at 14:16 UTC): errors of discretised and truncated models;
  how much long-term power the constrained rule can lose.** S6C (tasks 6.3 and 7.4;
  `Trial/Levels/Discrete*.lean`, `Trial/Measurable/Truncate*.lean`, `notes/error-bounds.md`): one
  event per step with its time rounded up, error at most `n ω δ V`; several clocks drawn at once, at
  most `R T Λ² δ / 2`, and the order `δ` is attained; models cut after `n` events, under a hazard of
  the end and with a horizon. The main session (`Trial/Rules/ConstrainedGuarantee.lean`,
  `ConstrainedDecline.lean`, `ReferenceDecline.lean`; `notes/constrained-rules.md`, Section 10): per
  choice the expected decline is at most a fixed share of the margin above `L_crit`; trades for
  little assistance do not reach `L_crit`; the losses over a whole play; the axioms (K18) and (K19)
  with all verdicts.
- **Merge batch 30 (25 December, GATE-OK at 14:32 UTC): several AI players in one reality; the
  continuous layer; the setting of the axiom pool.** S8B (tasks 8.1 and 8.2;
  `Trial/Analyst/Several.lean`, `Compose.lean`, `Partial.lean`, `BeliefImage.lean`, `RealExp.lean`,
  `SeveralEx.lean`; `notes/analyst.md`, Sections 5 to 9). S7A (tasks 7.1 to 7.3 and 7.5;
  `Trial/Measurable/Agree.lean`, `Occupation*.lean`, `FlowModel.lean`, `Walk*.lean`,
  `LongTerm.lean`; `notes/measurable-layer.md`, Section 12). Both notes parts were audited with
  batch 32. The main session:
  `Trial/AxiomPool/Orders.lean`, the common setting for the candidate axioms (ruling 120, plan task
  3.13), with the proof that its first order of adding up is the recursion of the published note.
- **Merge batch 31 (25 December, GATE-OK at 14:48 UTC): active inference with the real logarithm,
  satisficing; menus and trees for the axiom pool.** S9A (tasks 9.1 and 9.3; nine files
  `Trial/Mind/InferenceReal*.lean` and `Satisfice*.lean`; `notes/active-inference.md`, Section 7;
  `notes/aspiration.md`, Section 9). The main session: `Trial/AxiomPool/Menus.lean` and
  `Trees.lean`, the setting for the axioms on freedom of choice and those without goals, with the
  proof that the count of the published note over several rounds is a count of goals on the menu of
  plans (`Tree.count_eq_goalCount`).
- **Merge batch 32 (25 December, GATE-OK at 15:11 UTC): Checkpoints 6, 7 and 8 closed; axioms on
  births, on a second player and on groups.** AU7's claims audit (69 findings, no error in a Lean
  statement; `drafts/audit-6/`), its corrections in five notes, the plan and the list of settled
  definitions, and the notes `checkpoints/CHECKPOINT-6.md` to `CHECKPOINT-8.md`. The main session,
  `Trial/AxiomPool/`: `Newborn.lean` (who is counted when humans are born, die or trade with those
  who come later), `Volumes.lean` (volumes of goals behind a channel), `Others.lean` and
  `OthersGames.lean` (rounds with a second player; the power of a group).
- **Merge batch 33 (25 December, GATE-OK at 15:29 UTC): the pool of candidate axioms, about fifty
  axioms more, and the note with all verdicts (`notes/axiom-pool.md`).** K1 (twelve files: trades,
  transfers, comparisons across worlds, lives that begin later; `drafts/task-pool/k1/`), K2 (ten
  files: chance, common fates, recursion, time, the future; `drafts/task-pool/k2/`), the main
  session, package K5 (`OthersGoals.lean`, `Rewriting.lean`, `KeepOpen.lean`;
  `drafts/task-pool/k5/`). All verdicts are proved for the metric of the published note.
- **Merge batch 34 (25 December, GATE-OK at 15:47 UTC): freedom of choice in the pool of axioms, and
  rules with several constraints.** K4 (seven files `Trial/AxiomPool/Options*.lean`;
  `drafts/task-pool/k4/`): with it 96 of the 137 entries of the private catalogue are stated in Lean
  and decided for the published note's metric. The main session (five files
  `Trial/Rules/Several*.lean`): the open points of ruling 91 have versions told apart by axioms
  (`notes/constrained-rules.md`, Section 11).
- **Merge batch 35 (25 December, GATE-OK at 16:00 UTC): axioms that name no goal, on one round.** K6
  (eight files `Trial/AxiomPool/Channels*.lean`; `drafts/task-pool/k6/`): with it 121 of the 137
  entries of the private catalogue are stated in Lean and decided for the published note's metric.
  The main session: the three orders of adding up compared (`OrdersCompared.lean`), three open
  points of `notes/axiom-pool.md` closed, and when one constraint can come strictly before another
  (`Trial/Rules/SeveralPriority.lean`).
- **Merge batch 36 (25 December, GATE-OK at 16:15 UTC): the last sixteen candidate axioms, and goals
  that read the own act.** K7 (eight files `Trial/AxiomPool/Rounds*.lean`; `drafts/task-pool/k7/`),
  K4's second round (`OptionsNamed.lean`, `OptionsNamedMore.lean`; `drafts/task-pool/k4/`), the main
  session (`OptionsApart.lean`, `FutureLives.lean`). All 137 entries of the private catalogue are
  now stated in Lean and decided for the published note's metric in the reading given; tables in
  `notes/axiom-pool.md`.
- **Merge batch 37 (25 December, GATE-OK at 16:39 UTC): constrained rules over a whole play.** The
  main session: `Trial/Rules/PlayBounds.lean`, `SeveralPlay.lean`, `SeveralRepeat.lean`,
  `SeveralOrder.lean`, `SeveralOrderForm.lean`; line breaks repaired in ten files (the tool that
  breaks lines had put declarations on the line that closes a docstring; it is repaired).
  `notes/constrained-rules.md`, Sections 10 and 11.
- **Merge batch 38 (25 December, GATE-OK at 17:39 UTC): the pool of candidate axioms, short lists
  and several rounds.** The main session: `Trial/AxiomPool/ShortList.lean`, `ShortListNeeded.lean`,
  `ShortListMenus.lean` (four axioms that hold exactly for the note's formula for one round, three
  without goals that hold exactly for its ranking of menus), `OthersJoined.lean` (coalitions and
  takeovers with numbers of humans), `OptionsPrevent.lean`, `OptionsActsMore.lean`. G2:
  `GeneralRounds*.lean` (twelve axioms for games of any number of rounds). `notes/axiom-pool.md`,
  Sections 1, 5, 6, 8, 9 and 11.
- **Merge batch 39 (25 December, GATE-OK at 17:46 UTC): the pool of candidate axioms, several humans
  with chance.** G1: `Trial/AxiomPool/GeneralLives.lean`, `GeneralTimes.lean`,
  `GeneralStretches.lean` (eleven axioms for worlds with chance), `GeneralBirths.lean` (four axioms
  on births and deaths still to come). Main session: `GeneralRoundsEnds.lean` (the metric that
  counts complete plays, and numbers). `notes/axiom-pool.md`, Sections 3, 4 and 9. With this every
  reading that the audit found narrower than its sentence is stated in general, or listed as open in
  Section 9.
- **Merge batch 40 (25 December, GATE-OK at 17:54 UTC): stretches of time by chance.**
  `Trial/AxiomPool/GeneralStretchLaws.lean` (G1's draft, finished by the main session): a stretch of
  time whose course and duration are random; a sentence in the header of `GeneralLives.lean`
  corrected. `notes/axiom-pool.md`, Sections 3 and 9. The user got the overview of the catalogue at
  17:48 UTC (109 of 137 candidate axioms met by the note's metric for all its other numbers, 15 for
  some, 13 in no reading listed).
- **Merge batch 41 (25 December, GATE-OK at 18:44 UTC): families of models, players for several
  humans, Checkpoint 9.** `Trial/Levels/Family*.lean` (S6A, task 6.1, first round;
  `notes/model-families.md`, Section 9), `Trial/Levels/Entity*.lean` (S6D, task 6.6, first round;
  `notes/entities.md`), corrections of AU9's audit (51 findings, no wrong Lean statement) in 13 Lean
  files and four notes, `checkpoints/CHECKPOINT-9.md`. Reports: `drafts/task-s6a/`,
  `drafts/task-s6d/`, `drafts/audit-8/`.
- **Merge batch 42 (25 December, GATE-OK at 19:40 UTC): five axioms without goals for the individual
  power.** `Trial/GoalFree/` (17 files; the main session and GF1; plan task 3.8 (h), ruling 121;
  `notes/goal-free.md`): five axioms on situations hold exactly for the individual power of the
  published note, also over several rounds; none can be left out; Klyubin's empowerment, defined as
  the channel capacity, meets four and fails the fifth, and so does every metric with the same
  order; axioms on which the two differ. Private: `drafts/task-klyubin/`.
- **Merge batch 43 (25 December, GATE-OK at 21:15 UTC): empowerment, its regularised version, and
  goal predictability.** `Trial/GoalFree/` (27 files; the main session, GF2 and GF3; plan tasks 3.8
  (h) and 3.10, rulings 121 and 122; `notes/goal-free.md`): six axioms hold exactly for Klyubin's
  empowerment; the entropy-regularised version is at most `ζ` times the individual power for every
  `ζ`, also over several rounds and with a discount for each round; two lists of axioms that differ
  in one mean hold exactly for these two metrics; how well the outcome predicts the goal lies
  between a floor and Klyubin's empowerment, and the regularised version has a lower bound by the
  individual power. Private: `drafts/task-klyubin/`.
- **Merge batch 44 (25 December, GATE-OK at 21:54 UTC): a family of metrics between the two of
  batch 43.** `Trial/GoalFree/` (six files: `OrderMeans`, `Orders`, `OrdersChoice`, `Between`,
  `BetweenOrder`, `BetweenEnds`; the main session; plan task 3.8 (h), ruling 122;
  `notes/goal-free.md`, Section 9): for each `β` between 0 and 1 the metric `betweenPower β ζ r`
  meets the five common axioms and takes, after a lot that is seen, the mean of order `β` of the
  numbers of options; it grows with `β`, and its limits are the regularised version of Klyubin's
  empowerment for `β → 0` and `ζ` times the individual power for `β → 1`. The note now cites
  Proposition 3 and Conjecture 1 of the public paper of Heitzig and Potham. Private:
  `drafts/task-klyubin/`.
- **Merge batch 45 (25 December, GATE-OK at 22:06 UTC): the whole family in one definition;
  individual power as Klyubin's empowerment at a price.** `Trial/GoalFree/` (`MeanOrder`, `Family`,
  `Bent`; the main session; plan task 3.8 (h), ruling 122; `notes/goal-free.md`, Section 9): the
  order of the mean after a lot that is seen is at most 1 and unique; `familyPower β ζ r` with both
  ends, fixed by its three numbers; if the number of options does not rise on average when a lot is
  drawn, only `ζ` times the individual power is left; and `ζ` times the individual power is the
  greatest value of the regularised version of Klyubin's empowerment over all changes of the
  chances, if each bit of change costs `ζ` bits. Private: `drafts/task-klyubin/`.
- **Merge batch 46 (25 December, GATE-OK at 22:27 UTC): a price for luck.** `Trial/GoalFree/`
  (`BetweenFirst`, `BetweenBent`; the main session; plan task 3.8 (h), ruling 122;
  `notes/goal-free.md`, Section 9): each metric of the family between the regularised version of
  Klyubin's empowerment and `ζ` times the individual power is the greatest value of the regularised
  version of Klyubin's empowerment over all changes of the chances, if each bit of change costs `ζ
  − 1 + 1/β` bits; and a price gives a metric that meets the shared axioms iff it is at least `ζ`.
  Private: `drafts/task-klyubin/`.
- **Merge batch 47 (25 December, GATE-OK at 22:42 UTC): one list of axioms for the whole family.**
  `Trial/GoalFree/` (plan tasks 3.8 (h) and 3.10; ruling 122; `notes/goal-free.md`, Sections 9 and
  11). GF4 (`Mean*.lean` without `MeanOrder.lean`): with the mean of order `β` the axioms hold for
  no other metric than `betweenPower β ζ r`. So one list of axioms holds exactly for the family
  from the regularised version of Klyubin's empowerment to `ζ` times the individual power
  (`family_iff`). The main session (`RevealingPlay.lean`, `RevealingGame.lean`): the capacity
  `empow` of the copied goal-revelation development is Klyubin's empowerment of the whole play, so
  its chain of inequalities ends in the metrics of this folder. Private: `drafts/task-klyubin/`.
- **Merge batch 48 (25 December, GATE-OK at 23:13 UTC): several persons and power over time without
  goals.** `Trial/GoalFree/` (plan task 3.8 (h); `notes/goal-free.md`, Section 14), main session.
  Four axioms on groups of persons, with the list for one human alone, hold exactly for the power of
  all of the published note (`people_iff`), none can be left out (`PeopleNeeded.lean`), and with the
  axioms on power over time exactly for its complete metric (`complete_iff`). An axiom that treats
  chance for one human and inequality between humans alike excludes "no compensation"
  (`not_veil_of_noComp`); a lot that everybody sees is no gain on average for all if it is none for
  one human (`peoplePower_lotNoGain`). Private: `drafts/task-klyubin/`.
- **Merge batch 49 (25 December, GATE-OK at 23:19 UTC): the eight claims at the end of the event
  with (I7-Zm) and (P8-Zm).** `Trial/Power/Z2MatchEnd*.lean`, `Z2MatchGenMore.lean` (S3TJ, reviewed
  by the main session). Seven of the eight are proved, and for all `λ > 0`, `ζ > 1` a model meets
  all their hypotheses; `TickZ2CDtEndMatch`, formula (2) from (CD-t) on the Tick domain, is false
  (`not_tickZ2CDtEndMatch`), and formula (2) holds there for a changed capability
  (`exists_rescaled_paperForm`). `P = μ I` needs neither the power form nor (I7-Zm)
  (`linear_of_axiomP8ZMatch_mean`). (P8-Zm) and (P8-Zf) are strictly weaker than (P8-Z). With this
  no claim of task 3.8 on (Z2) and (P8-Z) is open. Private: `drafts/task-s3ti/`.
- **Merge batch 50 (25 December, GATE-OK at 23:37 UTC): families of models of partial scope, second
  round (task 6.1).** Thirteen new files `Trial/Levels/Family{Count,Compound,Data,Examples}*.lean`
  (S6E, reviewed by the main session). Goals across a hand-over can be counted in two ways, before
  or after the entry state is known; for `ζ > 1` the first gives at most the second, with a
  criterion for equality. The second is a value of a family of models, and the hierarchy of levels
  is a special case: its count and its metric depend on the finest model and its state only. Models
  that agree in behaviour, landing laws and durations (given option and landing) are consistent at
  every rate. Three statements are false and stand as such, among them one of the note's Section
  7.6, which is corrected. Private: `drafts/task-s6a/REPORT-round2.md`.
- **Merge batch 51 (26 December, GATE-OK at 00:32 UTC): random times and plans that may fail,
  without goals (task 3.8 (h)); a player against its members, second round (task 6.6).** Main
  session: the five axioms, asked of prospects (`Trial/GoalFree/Prospects*.lean`: the time to an
  outcome is random with any law, a plan may come to nothing, any number of plans), hold exactly for
  the metric of the published note with its mean discount. A chance `p` that the plans are carried
  out costs `log₂ (1/p)` bits. With the first four axioms no metric there takes the mean in bits
  after a seen lot, if a choice is worth anything; so the regularised version of Klyubin's measure
  has no counterpart. The axioms on groups and on the long run are now stated for every kind of
  outlook (`Outlook.lean`), and with random times they hold exactly for the complete metric. The
  audit of all texts on task 3.8 (h) (AUG) is applied: about 350 claims, four wrong names and five
  statements that said too much, comments and notes only. S6F (reviewed by the main session): the
  degree of responsibility of a player against that of its members for any number of moves and any
  information, the bridge from two-level models to the trees of the responsibility library, and
  births and deaths inside a group (`Trial/Levels/Entity*.lean`, eleven new files). Private:
  `drafts/task-s6f/REPORT-round1.md`, `drafts/audit-9/`.
- **Merge batch 52 (26 December, GATE-OK at 00:48 UTC): the complete metric on hierarchies of models
  from axioms that name no goal (task 3.8 (h)).** Main session: what a player has before them in a
  situation of a hierarchy of models, with hand-overs and an edge, is a prospect
  (`Hierarchy.outlook`), and its value is the count of the published note
  (`Hierarchy.prospectValue_outlook`). The axioms that name no goal, five for one human, four for
  groups and those on a move with a random time, hold exactly for the complete metric of the note
  with `ζ ≥ 1`, with exactly one choice of its six numbers (`hier_iff_unique`,
  `Trial/GoalFree/HierComplete.lean`). At the edge the prospects of the players are given.
- **Merge batch 53 (26 December, GATE-OK at 01:29 UTC): any number of outcomes, from axioms that
  name no goal (task 3.8 (h)); the reading list of a theorem.** Main session: for outcomes in any
  space with a volume the individual power of the published note is the integral `(1/ζ) log₂ ∫ m^ζ
  dv`, and it is the supremum over all finite descriptions (`WideProspect.Ok.power_eq`); the five
  axioms, asked for finitely many outcomes, together with the axiom that power is what finite
  descriptions show, hold exactly for it (`wideAxioms_iff`, `Trial/GoalFree/WideForm.lean`); a
  change that nobody steers does not raise it (`WideNoise.lean`); an example, placing a marker on a
  line (`WideExample.lean`). `tools/closure/` writes the page with every definition on which the
  meaning of a theorem depends, for the user's review of the definitions.
- **Merge batch 54 (26 December, GATE-OK at 02:11 UTC): axioms on the reference of a constrained
  rule; which axioms are needed for the complete metric on hierarchies; the individual power of the
  goal-revelation paper.** RUL: twenty-six axioms on the reference alone, each version of the
  reference characterised, with all verdicts, exclusions and a bound of the total decline for every
  reference (`Trial/Rules/RefAxioms*.lean`; `notes/constrained-rules.md`, Section 12). IND: of the
  twenty conditions for the complete metric with random times three follow from the others, and each
  of the other seventeen is needed (`hier_needed`, `Trial/GoalFree/HierNeeded.lean`;
  `Trial/Power/RandNeeded*.lean`). Main session: the individual power of the goal-revelation paper,
  for the best way to pursue each goal, is `ζ` times the metric with random times
  (`indPower_of_axioms`, `Trial/GoalFree/RevealingPower.lean`).
- **Merge batch 55 (26 December, GATE-OK at 02:53 UTC): five axioms without goals for any number of
  outcomes; which axioms with goals are needed where durations have any law.** Main session: asked
  of prospects with any number of outcomes, a finite volume and bounded densities, the five axioms
  hold exactly for the metric of the published note, for exactly one pair of numbers (`bounded_iff`,
  `bounded_existsUnique`, `Trial/GoalFree/WideIff.lean`), and neither of the two conditions can be
  dropped (`finiteVol_needed`, `dense_needed`, `WideBeyond.lean`; `notes/goal-free.md`, Section 15).
  IND, second round: of the 28 conditions of the complete list with goals for durations of any law
  three follow from the others, and each of the other 25 is needed, on hierarchies of models too
  (`timeMetricShort_iff_unique`, `time_needed`, `Trial/Power/RandNeededCountHier.lean`;
  `notes/weighted-metric.md`, Section 6).
- **Merge batch 56 (26 December, GATE-OK at 03:43 UTC): the complete metric where plays may never
  end.** Main session: with one axiom more, that the values are the limits of those for plays that
  are cut after more and more steps, the axioms of plan task 3.12 hold exactly for the metric of the
  published note also where a situation can recur, for exactly one choice of the six numbers
  (`endless_iff_unique`, `Trial/Power/Endless*.lean`; `notes/weighted-metric.md`, Section 2). The
  count is the least solution of its recursion that is at least 1 and may be infinite; where time
  runs on, the only bounded solution of the note's recursion gives long-term power; one of `m`
  things of the volume `p₀`, again and again, has a finite count exactly if `ζ ω D > ln m`. Comments
  in ten files of `Trial/GoalFree/` follow the audit of the night's texts (private
  `drafts/audit-11/`); no statement changed.
- **Merge batch 57 (26 December, GATE-OK at 03:57 UTC): the user's proposed rule of the robot as one
  definition, and axioms without goals where plays may never end.** PRO:
  `Constrained.Proposal.Obeys` (`Trial/Rules/Proposal*.lean`, `notes/proposed-rule.md`), the rule
  with soft assistance and with penalties on a loss of long-term human power, of the means to stop
  the robot and on its part in a harm; when exactly one behaviour follows it, how the parts in a
  harm relate to the degrees of responsibility, and bounds over a whole play. BYH: calculations that
  the paper draft had by hand: no axiom of the lists for the two versions of Klyubin's empowerment
  can be left out; metrics that take a mean of an order below 0 after a seen lot; the capacities of
  the orders `α` (nine files in `Trial/GoalFree/`). Main session: the axioms that name no goal hold
  exactly for the metric of the published note also where a situation can recur
  (`hierEndless_iff_unique`; `notes/goal-free.md`, Section 15).
- **Merge batch 58 (26 December, GATE-OK at 04:41 UTC): the robot's rules on hierarchies of models,
  and the metrics between Klyubin's empowerment and individual power for random times.** Main
  session: exactly one policy is consistent with the rule of the published note on a hierarchy of
  models (`OpenHier.consistent_exactly_one`); the user's proposed rule on hierarchies, with exactly
  one policy if the references read later choices only, and with the robot's own present levels
  some policy, of which one more sentence picks exactly one (`HierProposal.own_picked`); the same
  in rounds (`own_picked_exactly_one`, `home_pick`; `notes/proposed-rule.md`, Sections 6 to 8).
  BYH: the axioms of the family between the regularised version of Klyubin's empowerment and `ζ`
  times the individual power, asked of prospects, hold for exactly one metric for each choice of
  its three numbers (`prospectOptionAxioms_existsUnique`; 13 files
  `Trial/GoalFree/Prospects*.lean`; `notes/goal-free.md`, Section 15).
- **Merge batch 59 (26 December, GATE-OK at 05:07 UTC): what the proposed rule can lose over a whole
  play on a hierarchy of models, and an example with two models.** If in every situation where the
  robot chooses some action keeps everything, all weighted losses of a play are together at most `k
  (α U + ln n)` on average: the shortfalls of the present goal, the fall of long-term power, the
  rises of what the overseer cannot prevent, and the avoidable part of the chance of harm
  (`HierProposal.play_all`, `.play_power`, `.play_harm`; `Trial/Rules/HierPlay.lean`). In the
  example the variant of the note's rule that counts how long an action lasts has exactly three
  solutions in each situation where the robot chooses (`HierExample.follows_iff`), and the
  hypotheses of the bound are met (`HierExample.kept`). `notes/proposed-rule.md`, Section 8.
- **Merge batch 60 (26 December, GATE-OK at 05:30 UTC): contributions to harm by what people may do,
  not by what the robot predicts.** A third reading of the robot's own contribution to a harm: by
  how much an action raises `W(s)`, the least chance of harm that the robot can guarantee whatever
  people do (`Proposal.harmWorst`). Whatever people do, the chance of harm is at most `W` at the
  start plus the mean of the sum of these contributions (`Proposal.harmIf_le_sum`); under the
  proposed rule it is at most `W + rank * C / b_R` if at every state some action keeps everything
  (`Proposal.Held.play_worst`). In the tree in which people decide, too, the sum over a play is the
  degree of responsibility in variant 2 (`Proposal.worst_degree_eq_sum`).
  `Trial/Rules/ProposalWorst*.lean`; `notes/proposed-rule.md`, Sections 5 and 6.
- **Merge batch 61 (26 December, GATE-OK at 05:46 UTC): which contribution to harm each degree of
  responsibility adds up where people decide for themselves.** Three more readings of the robot's
  contribution to a harm that ask what people may do: with help (`Proposal.harmHelped`), by risk
  (`.harmRisk`), by negligence (`.harmNegligence`). In the tree in which people decide, their sums
  over a play are the variants 1, 3 and 4 of the library (`Proposal.helped_degree_eq_sum`,
  `.risk_degree_eq_sum`, `.negligence_degree_eq_sum`); variant 2 is the reading of batch 60. The
  first sum bounds the chance of harm from below, whatever people do (`.helped_le_harmIf`); the risk
  bounds the regret against a robot that knows the fixed way in which people answer
  (`.harmIf_le_risk`, `.Held.play_risk`). `Trial/Rules/ProposalKnown*.lean`;
  `notes/proposed-rule.md`, Sections 5 and 6. Also the docstrings that the audit of the batches 56
  to 59 corrected; no statement changed.
- **Merge batch 62 (26 December, GATE-OK at 05:59 UTC): harm by what people may do, on a hierarchy
  of models.** A list says what the humans may do in each situation; what they do may be random and
  depend on the whole past, the durations included, and on the robot's present action (`Reactions`,
  `HierPeople`, `OpenHier.play`). For every number that is read where the play ends: the least mean
  that the robot can guarantee, with bounds of a whole play from above and below, and the regret
  against a robot that knows what the humans do (`OpenHier.play_le_worst`, `.helped_le_play`,
  `.play_le_risk`, `.worst_guaranteed`, `.worst_reached`). The proposed rule with these readings:
  exactly one behaviour as before, and a bound of the chance of harm whatever the humans do
  (`HierProposal.const_exactly_one`, `.own_const_picked`, `.play_worst`).
  `Trial/Rules/HierPeople.lean`, `HierWorst.lean`, `HierWorstRule.lean`; `notes/proposed-rule.md`,
  Section 8.
- **Merge batch 63 (26 December, GATE-OK at 06:10 UTC): degrees of responsibility on a hierarchy of
  models.** From each situation finitely many situations can be reached (`OpenHier.exists_closed`),
  so a play on a hierarchy is also one in rounds, where a hand-over is a round in which nobody has a
  choice (`OpenHier.rounds`, `.rounds_ok`). The guaranteed values and the contributions to harm are
  the same in both. In the tree of the play the sums of the contributions are the degrees of
  responsibility in the variants 1 to 4 of the library `Responsibility` (`.helped_degree`,
  `.worst_degree`, `.risk_degree`, `.negligence_degree`); if the humans behave as the robot
  predicts, the four agree (`HierProposal.predicted_degree`). `Trial/Rules/HierRounds.lean`,
  `HierDegree.lean`; `notes/proposed-rule.md`, Section 8.
- **Merge batch 64 (26 December, GATE-OK at 06:22 UTC): the chance of harm as a sum on a hierarchy
  of models.** For every behaviour of the robot the chance of harm is the least chance that it can
  reach plus the mean sum of its contributions to harm along the play
  (`HierProposal.harmChance_eq_sum`, `Trial/Rules/HierSum.lean`; `notes/proposed-rule.md`, Section
  8). Earlier this held for plays in rounds only. The private paper draft has the results of batches
  62 to 64 (84 pages).
- **Merge batch 65 (26 December, GATE-OK at 06:42 UTC): the note's rule for the robot where
  situations recur.** A policy gives the robot's law in each situation, however often it comes back;
  it is consistent if the rule, computed from the numbers of the metric that belong to it, gives it
  back (`OpenHier.Steady`, `Trial/Rules/EndlessRule.lean`). For each policy there is at most one
  family of such numbers; where plays end this is the known rule (`EndlessRuleEnds.lean`). If a play
  stays in finitely many situations, time goes on, and the weighted numbers of goals are finite
  whatever the robot does, some policy is consistent (`steady_exists`, `EndlessRuleExists.lean`, by
  Brouwer's theorem). There may be several: an example has exactly three
  (`EndlessExample.steady_iff`). A limit of plays that are cut off later and later is consistent
  (`CutRun.limit`); in the example it depends on what is assumed at the cut (`cut_low`, `cut_high`).
  `notes/weighted-metric.md`, Section 7.1.
- **Merge batch 66 (26 December, GATE-OK at 06:51 UTC): plays that are cut off later and later need
  not have a limit.** In a second example a human in a room wants that the robot does them a favour
  and leaves. Cut off after `n` moves, the robot leaves with chance `1/5`, `4/5`, `1/5`, `4/5`, … as
  `n` grows (`EndlessSwing.swing`, `.no_limit`), and still exactly one policy is consistent with the
  note's rule (`EndlessSwing.exactly_one`; `Trial/Rules/EndlessRuleSwing.lean`). Both examples now
  stand on one common form, `Trial/Rules/EndlessRoom.lean`. `notes/weighted-metric.md`, Section 7.1.
- **Merge batch 67 (26 December, GATE-OK at 06:59 UTC): when exactly one policy is consistent with
  the note's rule where situations recur.** One, if `β ≤ η`, if all moves from a situation take the
  same time, and if the robot has no hand in what the humans can reach with the move
  (`steady_exactly_one`, `Trial/Rules/EndlessRuleOne.lean`). For all numbers with `β > η` there are
  data that meet the other two conditions, and three consistent policies
  (`EndlessThree.three_of_lt`, `EndlessRuleThree.lean`). Where the human's power depends on the
  robot's help there may be three with `β = η`, too (`EndlessHelp.three`, `EndlessRuleHelp.lean`).
  `notes/weighted-metric.md`, Section 7.1.
- **Merge batch 68 (26 December, GATE-OK at 07:25 UTC): the rule with several harms.** The robot can
  be charged for the harms one by one (reading 1 for each harm, added up) or together (reading 1 for
  the sum of the strengths of the harms that have occurred). The two differ where not all harms can
  be avoided at once (`Proposal.each_sub_all`). Each is singled out by axioms (`.oneByOne_iff`,
  `.together_iff`); "one by one" excludes that some action is always free, and that the division
  into harms does not matter, in every model in which the robot has some influence
  (`.free_exclusion`, `.same_exclusion`). Reading 1 itself is singled out by two axioms
  (`.least_iff`). In a dilemma the restraint has no effect one by one (`dilemma_oneByOne`). Bounds
  over a play for both. `Trial/Rules/Damage*.lean`, `Solo.lean`; `notes/proposed-rule.md`, Section 9
  (the open points are now Section 10).
- **Merge batch 69 (26 December, GATE-OK at 07:49 UTC): the rule with several overseers, in five
  versions.** Three charge a function of what each overseer loses: each loss for itself, only the
  greatest loss, or the sum of the changes. Each is singled out by one axiom beside four common
  ones, and two of these three axioms hold together only if at most one person counts
  (`Trial/Rules/Losses.lean`: `each_iff`, `greatest_iff`, `net_iff`, `losses_exclude`). Two more
  read another measure: one overseer is enough, or the overseers act as one player
  (`OverseersGroup.lean`). Exactly one behaviour and bounds over a play for each (`Overseers.lean`);
  two overseers and a switch, with a table of what each version notices (`switch_table`). The rule
  with a further cost in general: `ProposalPlus.lean`. `notes/proposed-rule.md`, Section 9.2.
- **Merge batch 70 (26 December, GATE-OK at 08:17 UTC): the rule with several principals, in three
  versions.** At one choice: one sum of all values, the worst off first (the mean over persons of
  the note's metric), or a lottery between the rules of the single persons. Each is singled out by
  axioms (`sum_iff`, `worst_iff`, `lottery_iff`); the idea behind the first two and the idea behind
  the lottery hold together only if one person decides alone (`one_decides_iff`). With the sum and
  with the worst off first everybody can take over by exaggerating; with the lottery nobody's say
  exceeds their weight, and everybody is assured of their share, but a compromise that is nearly the
  best for both of two persons loses all its probability if the robot assists firmly
  (`PrincipalsSay.lean`, `PrincipalsWorst.lean`). In the model of the note: exactly one behaviour
  for each version, and bounds (`PrincipalsRule.lean`). `notes/proposed-rule.md`, Section 9.3.
- **Merge batch 71 (26 December, GATE-OK at 08:26 UTC): several harms, overseers and principals on a
  hierarchy of models.** Of what batches 68 to 70 proved about the rule in rounds, this holds on
  hierarchies, too: exactly one behaviour and bounds over a play with any further cost
  (`Trial/Rules/HierPlus.lean`), so with several overseers; with several harms, charged one by one
  or together, the expected total damage of a play is exactly a number of the start plus the
  expected sum of the charges (`HierDamage.lean`); with several principals, one number for all or a
  lottery (`HierPrincipals.lean`). In rounds only: the axioms for several harms, the two overseer
  versions "one is enough" and "together", and `Held.play_conflict`. `notes/proposed-rule.md`,
  Section 9.4.
- **Merge batch 72 (26 December, GATE-OK at 09:47 UTC): every argument is explained.** The
  docstrings of 4,863 declarations in 545 files of `Trial/` and `SafeAgents/` (without the frozen
  core) name the role of every argument, as ruling 102 asks: 20,606 entries were missing. Where one
  name has one meaning in a whole file the text is that of the declarations beside it; the rest
  comes from lists by name and type that were written for this purpose, so some texts are general.
  Only comments have changed; the code without comments was compared file by file. 182 arguments are
  left, mostly of derived instances without a docstring.
- **Merge batch 73 (26 December, GATE-OK at 11:10 UTC): definitions that stood twice become one.**
  Fourteen groups of definitions had the same body under two or three names, since each topic had
  begun with a copy of its own; now each is defined once (180 Lean files changed, no statement
  changes its meaning). New shared file `Trial/Basics.lean` (`IsLaw`, `players`, `leastOf`); the
  library's `expFactor` takes the place of `discExp`, `limitIHit` that of `hitValue`;
  `WholeAgg.groupPower` serves every kind of situation. The sketch of the core, `Trial/CoreSketch/`,
  is deleted; what was still used of it is in `Trial/Aspiration/Sets.lean`. Old and new names:
  `NAMES.md`; reasons for the groups that stay apart: `[[twice]]` in `tools/map/topics.toml`. Two
  docstrings corrected after the check of the review texts: the laws of the data on a hierarchy ask
  nothing of the moves under an order of the overseer (`HierProposal.Ok`), and "time goes on" says
  that in every loop some move can take time (`OpenHier.TimeRuns`).
- **Merge batch 74 (26 December, GATE-OK at 12:10 UTC): the trial layer sorted, dead files gone.**
  Three agents read the 672 trial modules that no main theorem needs. `tools/map/kinds.tsv` has one
  of nine kinds for each (another version, a link, verdicts, a proof that an axiom is needed, an
  example, tools, covered, outdated, loose), and the map shows it. Only 17 are covered by another
  file or had no content of their own; 14 of them are deleted (listed at the top of
  `Trial/REGISTER.md`), the other three hold definitions or an example that nothing else has. About
  270 files have a title that says what they show instead of a task number. The comments of the
  library no longer say from which trial file something was moved, and no comment calls a proved
  statement open. The readings that stood only in deleted files are in the headers of
  `SafeAgents/Models/GoalSets.lean`, `SafeAgents/Models/Humans.lean` and
  `SafeAgents/Power/Axioms/Objects.lean`. `GoalFree.people_power_needed` takes the place of the
  deleted `Trial/GoalFree/PeopleNeeded.lean`. No statement changes its meaning.
- **Merge batch 75 (26 December, GATE-OK at 13:23 UTC): what the main theorems rest on is in the
  library.** The files with the 58 main theorems and all trial files that they rest on, 348 files
  with 156,000 lines, moved from `Trial/` to `SafeAgents/`, each as a whole and under the same path;
  three have another name (top of `DECISIONS.md`). No declaration changed its name or its statement.
  The folders have layers now, which `scripts/check_sources.py` checks (plan Section 7.3). `MAP.md`
  at the top of the repository replaces `Trial/MAP.md`: all modules of both layers by topic;
  `tools/map/map.py` fails if a main theorem rests on the trial layer. The default build compiles 20
  modules of `Responsibility`, 14 of `RevealingGoals` and Brouwer's theorem from the package
  `fixed-point-theorems`, since files of the library import them. The remarks "for review", "trial"
  and "no `sorry`", and when and by whom something was done, are gone from the comments. The trial
  layer keeps other versions, links, verdicts, counterexamples and examples. New note
  `notes/readings.md`: 170 entries on the definitions behind the main theorems, each with what it
  says, what else could be meant and whether that version is in Lean (80 are, 64 in part, 15 are
  not, 11 name no other version); 67 of them end with a statement or an example that is still open.

## Resume here (22 December 2026)

- **Current working mode (user, 21 December 2026).** Run needed Lean builds with logs redirected
  to files and inspect targeted errors only; do not dump full build traces into the conversation.
  Use lightweight agents for independent triage. After roughly two or three elaboration failures,
  simplify the proof design or inspect exact signatures instead of continuing tactical patches.
  Full gates remain for public Lean migrations, not intermediate development.
- **22 December 2026: session stopped at the user's request; no agents are running.** Public
  `main` is clean and everything validated is pushed. The latest gated code is `0482f18`; this
  handover is the final administrative commit. The user did not choose a stronger semantic
  formulation, so leave `WF` and `SplitOf` unchanged unless a later session asks. Resume either
  with the remaining claims below or, if explicitly requested, the unit-discount capability
  variant or a goal-coupled `SplitOf`. A read-only triage of `beliefValue_eq_mean` found a direct
  rank-induction route; its unresolved step is cancelling tilted reward/factor ratios, including
  the zero-mass case. No Lean WIP from that triage exists.
- **22 December 2026: reviewer qualifications and module-size refactor merged after GATE-OK
  (`0482f18`).** The
  original capability disproof is valid under current `WF`, but its `badWait` has discount above
  1 and would be excluded by a stronger unit-discount domain; whether `WF` should impose that
  bound is a model-design question. Split exposure proves the current existential `SplitOf`
  claim using a universal unit-weight goal record, not a stronger coupling of split and original
  human goals. Both qualifications are explicit in the source and notes (`517762b`). The three
  oversized modules are now import chains whose largest file has 848 lines; root shims preserve
  every existing import and public declaration name. The explicit documented `SplitState`
  equality instance removes all generated-doc gaps. Gate: 13285 `SafeAgents`, 3810 `Trial`
  declarations, standard axioms only; `check_cites` ok (121 citations in 45 documents),
  `check_sources` ok (240 files), split-module argument docs 0 of 2206 missing and 0 misfit.
- **22 December 2026: CIRL `utilValue_eq_pathLaw` merged after GATE-OK (`4b8adf6`).** The utility value is
  the expectation of `histSum` under `pathLawFrom`, by induction on any path-law fuel at least the
  start rank. The statement's `Semiring` assumption was repaired to `CommSemiring`, which the
  Fubini step needs; the trivial semiring is handled separately. The file has no `sorry`, and the
  theorem uses standard axioms only. Gate: 13187 `SafeAgents`, 3810 `Trial` declarations (this
  module is outside the audit because it imports `CIRL/Belief.lean`); `check_cites` ok (121
  citations in 45 documents), `check_sources` ok (230 files), argument docs 0 of 375 missing and
  0 misfit. Private backup `104e641`.
- **22 December 2026: S3SE round 9 split exposure merged after GATE-OK (`0e01418`).**
  `SMSplitExposure.lean` constructs admissible unit-weight splits at every absolute time, proves
  the path-law and start-time projections and `SplitOf`, and lifts every play with deterministic
  second halves after cut waypoints. An old boundary state or constructed midpoint exposes every
  age before the end. Thus `SMSplitExposure.smSplitExposure` and
  `SMSplitExposure.smInstPathStepEndClaim` are proved. The two claims and their equivalence moved
  from `Trial/Power/SMInstClaims.lean` to the library. Gate: 13187 `SafeAgents`, 3810 `Trial`
  declarations, standard axioms only; `check_cites` ok (121 citations in 45 documents),
  `check_sources` ok (230 files); argument docs have 0 mismatches and 6 missing entries of 386,
  all on the two generated `DecidableEq` declarations. Private backup `f969480`.
- **22 December 2026: remaining S3SE/S3SH investigations.** The three first-theorem claims in
  `Trial/Power/SMInstClaims.lean` remain open: exposure does not convert instant axioms to event
  axioms, and the step claim has the positive-duration end-weight mismatch. S3SH I6a proves
  `one_scale_mul` and `one_scale_does_not_force_power`, but no proof or counter-model of
  `FindingI6aPowerWCCDtEndMono`; the strict-mono attempt additionally shows the log-periodic
  candidate satisfies the sure-wait scale law but all-scale order preservation would force a
  power form. Private backups `10dd2d7` and `620bfbe`. SMZ2/TickZ2 have negative-power and
  strict-concavity lemmas, but lack the M13 product sum forms and multiplicative pair profiles;
  private backup `d4580f0`. A possible `SMFirstTheoremTStep` counterexample still needs a
  positive-duration `SMTPAtStep` for the objects of `exists_axiomsLEvAll` (including
  `StepConstant` and the end-value equality); the simpler `SMLeak.zeroI`/`zeroPP` route fails
  `AxiomI2aSM`. Next: one of those three S3SE claims, a counter-model satisfying the I6a
  strict-monotonicity hypothesis, or the separately triaged `beliefValue_eq_mean`.
- **22 December 2026: original capability repair disproved and merged after GATE-OK (`44e8646`).**
  `Trial/Parallel/OriginalCap.lean` proves `not_ParAGacPairGeOfWaypointEnd`: a well-formed
  sub-move wait has discount `4/3 − (2/3)e⁻¹ > 1`, while product GAC is at most 1. The original
  theorem is removed and replaced by the closed false proposition and disproof; the strengthened
  proved variant is unchanged. `Relations.lean` now has no `sorry`. Gate: 12941 `SafeAgents`, 3813
  `Trial` declarations, standard axioms only; `check_cites` ok (121 citations in 45 documents),
  `check_sources` ok (229 files), counterexample argument docs 0 of 9 missing and 0 misfit.
  Private backup `6604d83`. Round 7 is fully settled. Next: S3SE split exposure or S3SH I6a.
- **22 December 2026: synchronous round and GAC merged after GATE-OK (`032381e`).**
  `ParSyncRound.lean` proves `parA_nextWaypointAt_fresh_of_round` and
  `parA_sync_round_of_round` by direct round-block induction. `ParRoundGac.lean` proves generic
  next-waypoint and terminal GAC recurrences, the synchronous landing characterization, and
  `parA_sync_gac_of_round` by rank induction. Both original Trial claims are thin wrappers with
  no `sorry`; only the original capability repair remains open in that file. Gate: 12941
  `SafeAgents`, 3813 `Trial` declarations, standard axioms only; `check_cites` ok (121 citations
  in 45 documents), `check_sources` ok (229 files), argument docs 0 of 725 missing and 0 misfit.
  Private backup `a68f745`. Next: the original capability repair or S3SE/S3SH open rounds.
- **21 December 2026: both parallel sampling repairs merged after GATE-OK (`95121ff`).**
  `ParPathTime.lean` proves the product-time invariant, joint-block and resting-state waypoint
  identities, `parHistPair_lastWaypoint_terminal`, and the single-time and finite-list sampling
  laws. The original Trial claims are proved wrappers. The path-law API now needs only product
  `RankLaw` and `parSGMoveExistence`, not product `WF`; `parSG_exists_move` derives the latter
  from component `WF`. Gate: 12873 `SafeAgents`, 3813 `Trial` declarations, standard axioms only;
  `check_cites` ok (121 citations in 45 documents), `check_sources` ok (227 files), argument docs
  0 of 2208 missing and 0 misfit in the two path modules. Private backup `962d1e0`. Next: round
  7 (c), or the original capability repair.
- **21 December 2026: joint path-law independence merged after GATE-OK (`7c2202a`).**
  `ParPathLaw.lean` now proves the pending-draw frontier recurrence in every phase and the
  finite-fuel induction `parSG_pathLaw_expect_projPair`. `parSG_pathLawFrom_map_projPair` gives
  the complete joint path-law identity, and `parSG_pathLawFrom_map_projPair_fresh` specializes it
  to exactly the product of the two component path laws from fresh starts. The remaining
  `stateAt`/`statesAt` repairs require a separate product-time and last-waypoint invariant; both
  sampling claims remain open. Gate: 12701 `SafeAgents`, 3817 `Trial` declarations, standard
  axioms only; `check_cites` ok (121 citations in 45 documents), `check_sources` ok (226 files),
  argument docs 0 of 1059 missing and 0 misfit. Final private backup `a74bdd1`.
- **21 December 2026: projected path recursion merged after GATE-OK (`b9807c1`).**
  `parPathInv_endState_of_isHistory` and `parPathInv_endState_of_pathLaw_charges` extend the phase
  invariant to all product-history and charged-path endpoints. `parMove₁` and `parHist₁_cons`
  expose the optional component-1 projection of a product move, and
  `parSG_pathLaw_map_proj₁_succ` proves the exact one-step projected path-law recursion. The
  remaining proof is the stuttering/marginal analysis of component-2-only prefixes; both sampling
  claims remain open. Gate: 12595 `SafeAgents`, 3817 `Trial` declarations, standard axioms only;
  `check_cites` ok (121 citations in 45 documents), `check_sources` ok (226 files), argument docs
  0 of 366 missing and 0 misfit. Final private backup `5dcddd6`.
- **21 December 2026: path-invariant preservation merged after GATE-OK (`9cea916`).**
  `ParPathProj.lean` adds `parSG_pre_joint₂_phase`. `ParPathLaw.lean` strengthens `parPathInv`
  with stored-draw charge guards and proves `parPathInv_pre_isEmpty`, both stored-charge
  projections, and `parPathInv_move`. Preservation uses `G₁.TimeInState fixed t₁`, since
  `EventTimes` alone does not keep component 1's state time across a sub-move. This completes the
  phase bookkeeping before the marginal projected path-law induction; both sampling claims remain
  open. Gate: 12578 `SafeAgents`, 3817 `Trial` declarations, standard axioms only; `check_cites`
  ok (121 citations in 45 documents), `check_sources` ok (226 files), argument docs 0 of 269
  missing and 0 misfit. NAMES, DECISIONS, `Trial/README.md`, and the parallel note are updated.
  Final private backup `197d03e`.
- **21 December 2026: path-law helpers merged after GATE-OK (`2c850ad`).**
  `ParPathLaw.lean` proves extra-fuel stabilization for `pathLaw.toFinsupp`, component/product
  rank bounds, the empty-race characterization, and the phase-guard invariant with its fresh
  witness. These are the bookkeeping lemmas for the marginal path-law induction. A first
  terminal-characterization attempt was removed after repeated dependent-type failures; terminal
  handling and both sampling claims remain open. Gate: 12555 `SafeAgents`, 3817 `Trial`
  declarations, standard axioms only; `check_cites` ok (121 citations in 45 documents),
  `check_sources` ok (226 files), argument docs 0 of 69 missing and 0 misfit. Private backup
  `9e87098`.
- **21 December 2026: component history projections merged after GATE-OK (`52fe26e`).**
  `ParPathProj.lean` proves `parHistSrc₁_eq_self`, `parHistSrc₁_eq_new_of_pre_joint₂`,
  `parHist₁_isHistory`, and `parHist₂_isHistory`: the existing product-history projections are
  genuine component histories, including component 1's stored landing in joint phases. This is
  the first reusable step of the single-time path coupling; the projected path-law recurrence and
  both sampling claims remain open. Gate: 12541 `SafeAgents`, 3817 `Trial` declarations,
  standard axioms only; `check_cites` ok (121 citations in 45 documents), `check_sources` ok
  (225 files), argument docs 0 of 92 missing and 0 misfit. Private backup `b987bee`.
- **21 December 2026: economical triage after `ba07c5b`; no new Lean changes.** A lightweight
  read-only agent found no counterexample to `SMSplitExposure` or `SMInstPathStepEndClaim` from
  `SplitOf`'s unconstrained goals: they strengthen the intended claims, but exposure asks only for
  some admissible split, so a refutation must rule out every split. `SMZ2` and `TickZ2` depend on
  the same unsettled product arguments; `FindingI6aPowerWCCDtEndMono` has no short reduction since
  its log-periodic capability blocks the scaling proof used by the other repairs. Current focused
  route: reusable lemmas for the single-time path coupling in S3SG round 7 (b), then the list-time
  version by mapping. Development uses module builds and focused checks; the full gate remains for
  public Lean migrations.
- **21 December 2026: S3SG round 7 (b), strengthened capability repair merged after GATE-OK
  (`6e501e5`).** `parA_gac_pair_ge_of_waypointEnd_of_subNoWait_of_goalAtWaypoint` is proved in
  `ParRelationsCap.lean`. The original capability repair remains open: the variant adds both
  sub-move no-wait and component 2's waypoint-entry hypothesis. The two path-law repairs remain
  open too; no counter-model was found, and the next route is a coupling of product and component
  paths. Gate: 12515 `SafeAgents`, 3817 `Trial` declarations, standard axioms only;
  `check_cites` ok (121 citations in 45 documents), `check_sources` ok (224 files), argument docs
  0 of 40 missing for the new theorem. Private backup `7d6f203`.
- **21 December 2026: S3SG round 7 (a), repaired pair bounds merged after GATE-OK
  (`5ce38f5`).** `parA_pair_ge_of_carrier_of_goalAtWaypoint` and its primed SemiMarkov variant
  are proved in `ParPairCap.lean`; each preserves its still-open original and adds only
  `parSGGoalAtWaypoint` for component 2. The extra hypothesis is needed because persistence alone
  allows a sub-move into that goal while component 1 is already in its goal, where this candidate
  division-free value is not a sub-solution; it is not a counter-model to either original bound.
  Seven modules now carry the division-free values, phase invariant, draw and one-step proofs,
  closed-policy assembly, localized duration multiplicativity, and reachable weight congruence.
  Tick uses integer powers on the integer-cast time domain and `parA_unit_of_history`, not the
  false global `parA_isTick`. The full gate passed (12511 `SafeAgents`, 3820 `Trial`
  declarations, standard axioms only), `check_cites` is ok (121 citations in 45 documents),
  `check_sources` is ok (223 files), and `check_argdocs` reports 0 of 2432 arguments without an
  entry in the pair modules. NAMES, DECISIONS, `Trial/README.md` and the parallel note are
  updated. Final private backup `9061bfd`. Next: round 7 (b), the three
  `…_of_waypointEnd` claims in `Trial/Parallel/Relations.lean`, or (c), `parA_sync_round` and
  `parA_sync_gac`; the two original pair claims remain open.
- **21 December 2026: S3SH round 8 (a) merged after GATE-OK (`bfc2ea7`).** Five new library
  modules, `PaperGAC`, `LevelCSelectionForms`, `LevelCEndClaims`, `SMFirstIPPowClaim` and
  `I6VerdictsClaim`, contain the fully proved closure of the I6 claims; their trial copies are
  removed. All 79 migrated statements and proofs were checked verbatim against the base; only
  status documentation changed. The full gate passed (12198 `SafeAgents`, 3820 `Trial`
  declarations, standard axioms only), `check_cites` is ok (121 citations in 45 documents),
  `check_sources` is ok (216 files), and `check_argdocs` reports 0 of 156 arguments without an
  entry. NAMES, DECISIONS, `Trial/README.md` and the phase note are updated. Final private backup
  `2c1b12c`, `drafts/task-s3sh/wip/round8/migration/`. Only
  `FindingI6aPowerWCCDtEndMono` remains open of these claims. Next: S3SH round 8 (b), then (c),
  or S3SG round 7. The scratch worktree `/tmp/lean-safe-agent-design-s3sh-r8` is clean; the three
  modified browser-output files in the public main checkout predate this session and stay
  untouched.
- **One branch, `main` (ruling 114, 19 December 2026).** Both repositories were merged into
  `main` on 19 December 2026 (`notes/branch-merge-2026-12-19.md`): public `main` is a merge commit
  of `ccr-bf0cd22b-nf1891` and `claude/focused-albattani-qeqytd` with the tree of the first (the
  second's items are all superseded or listed there as candidates to port: task 2.15, model
  revision, and task 2.7, active inference, are not done on `main`); private `main` keeps the
  content of both, with the second's versions of the 17 draft files changed on both sides under
  `lean_safe_agent_design/drafts/from-focused-albattani/`. Work only on `main`: fetch and merge
  before work, commit and push to `main` directly, no other branch. The old branches stay, unused.
  The public repository's default branch on GitHub is still `claude/sweet-gates-o2r9qv` (a
  setting only the user changes).
- **19 December 2026, about 10:35 UTC: the port of task 2.15; committed after GATE-OK.** The agent
  (brief private `drafts/briefs-2026-12-19/brief-port-2.15.md`, result
  `drafts/task-2.15-port/wip/result.md`) wrote `Trial/Levels/Revision.lean` (3061 lines; code
  tokens equal to the branch's file after the rename `LegalAtDraws` to `IsPolicyAtDraws`;
  `check_argdocs` 0 of 1293 arguments without an entry) and `notes/model-revision.md`; the main
  session added D25, D26 to `notes/questions.md`, the Done paragraph of plan task 2.15, the README
  row and the audit import, and runs `scripts/gate.sh` on the whole of `main` (first full build
  of `main` in this container): GATE-OK (12107 `SafeAgents`, 3820 `Trial` declarations),
  `check_cites` ok (120 citations in 44 documents), `check_sources` ok (211 files); committed.
  Finding of the port: four statements of the file take the default `WaitLaw K` though
  `Trial/Models/Inputs.lean` is now generic (ruling 85 (a)); with `D` they elaborate with the same
  proofs; left unchanged (statements are not reworded).
- **19 December 2026, 14:05 UTC: this session stops; the other session continues.** The
  user, asked whether the session of the merge should go on with the Stage 3 tasks on `main`:
  "no, don't continue, the other session will." The session of the merge does no further work;
  the next tasks (Stage 3 Phase A: 3.5, 3.11, 3.8 (g), the SemiMarkov statements) are the other
  session's, on `main` (ruling 114).
- **19 December 2026, 12:53 UTC: the port of task 2.7 (active inference) to the general case;
  committed after GATE-OK (`f5d7bb7`).** The user: "2.7: port it to the general case". One agent
  (brief private `drafts/briefs-2026-12-19/brief-port-2.7.md`, result
  `drafts/task-2.7-port/wip/result.md`): phase 1 the specification `notes/active-inference.md`,
  reviewed by the main session (`ec3afd2`: questions C38, C39; rows N23, N24, C12, C13 of
  `notes/normative-parameters.md`); phase 2 `Trial/Mind/Inference.lean` (2303 lines, 130
  declarations, no `sorry`; every general statement for any `UpdateRule` and the generic law type)
  and `Trial/Mind/InferenceOpen.lean` (two statements). New candidate axiom `BelievesSuccessors`:
  `bayes`, `predictOnly`, `partialBayes` satisfy it, `resetAt`, `noUpdate` fail it. Two
  corrections of the specification, reported by the agent and kept: `sophFixed_eq_linear` is false
  with `IsBeliefAt` alone (kernel counterexample `TwoDoors.fixed_noUpdate_occ`, 3 against 111/64),
  so the open statement also assumes `BelievesSuccessors`; the classical EFE of "look, open the
  door shown" is 1, not 2 (the reading shows the action), registered as question C40 (class C 40,
  total 103). Gate: GATE-OK (12107 `SafeAgents`, 3820 `Trial` declarations; the new files are
  built by `lake build Trial` but not in the audit, since they import `Trial/Mind/Belief.lean`,
  which has `sorry`); `check_cites` ok (120 citations in 45 documents), `check_sources` ok. Also
  added: plan task 2.7 Done, README rows, NAMES rows (with those of task 2.15, missed at its port),
  the merge note's row. The automatic back-up loop is stopped. No agent is running. The hourly
  check-in (`trig_01JV2N5RXe5dEhruy59FE5FU`) was deleted at 14:03 UTC with the user's
  permission; older entries below that call it active are history.
- **Standing rule (ruling 113, 19 December 2026):** during work, commit and push at least every
  15 minutes, with this file current: gated work to the public branch, work in progress to the
  private `drafts/task-*/` (named here by its commit). A push of this file alone will do.
- **No agent is running.** At the user's request the three agents of wave 11 (S3SE, S3SG, S3SH)
  paused on 18 December 2026 at 19:47 UTC, and the user will have another session take over. That
  session cannot resume these agents; it starts new ones from the private briefs
  `drafts/briefs-2026-12-18b/` (`wave11-common.md`, `brief-s3se.md`, `brief-s3sg.md`,
  `brief-s3sh.md`, and `wave11-next-rounds.md` with the open rounds and the rules sent with each
  round) and the private progress files `drafts/task-s3se/`, `task-s3sg/`, `task-s3sh/`
  (`PROGRESS.md`, `wip/roundN/`).
- **Latest gated library commit** `2c850ad`. Every round up to it is merged, through
  `scripts/gate.sh`,
  `python3 scripts/check_cites.py --lib SafeAgents --lib Trial` and
  `python3 scripts/check_sources.py`; the results are in the wave-11 bullet below and in
  `notes/phase-a-g-semimarkov.md`, Section 1.
- **Work in progress outside the public repository:**
  - S3SE: round 9 proved and merged; the three first-theorem claims remain open.
- **The open rounds** (ruling 112; details in `wave11-next-rounds.md`):
  - S3SG, round 7: (a) repaired variants merged (`5ce38f5`), with the original
    `parA_pair_ge_of_carrier(')` still open; (b) the three `…_of_waypointEnd` of
    `Trial/Parallel/Relations.lean` (a strengthened capability repair merged `6e501e5`; the
    original and two path-law claims stay open); (c) `parA_sync_round`, `parA_sync_gac`.
  - S3SH, round 8: (a) done (`bfc2ea7`); (b) `FindingI6aPowerWCCDtEndMono`;
    (c) `SMZ2`, `TickZ2`.
  - S3SE, round 9: split exposure and the end-state path claim are proved and merged; the
    remaining claims are `SMFirstTheoremTStep`, `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd`
    in `Trial/Power/SMInstClaims.lean`. `SplitOf` does not tie the goals of a split's humans to
    the original ones; the construction uses a universal unit-weight goal record.
  - Later: G4 to G6, G3 on models, `SMFirstTheoremGAC` (S4), a design note for `parA`.
- **Merging a round** (the routine of wave 11): copy the agent's files into a second checkout at
  the last commit; check that moved statements are unchanged (private `drafts/merge-tools/`:
  `blocks.py`, `closedcmp.py`, `elig.py`, with a README); add the imports to
  `SafeAgents/Power.lean` and the agent's Status paragraph to the note; remove the trial copies;
  add trial files whose import closure has no `sorry` to `Audit/Sketch.lean`; run the gate and
  both checks, and read their results before committing; write NAMES, `Trial/README.md`,
  DECISIONS (before Section 6), the note's table and this file; commit, push, and reset the main
  checkout to the commit without losing the agents' uncommitted files. Open claims stay in the
  trial until settled; proved ones move verbatim to the library.
- **Pitfalls of wave 11:** `tools/browser/build.py` takes `/tmp/lean.lock` itself (never run it
  under that lock); `check_sources` fails for a library file that `SafeAgents.lean` does not
  reach; in this session auto mode blocked the resumption of agents by a scheduled task, so ask
  the user before resuming agents after a pause.

## State on 17 and 18 December 2026 (before the pause)

- **State.** Branch `ccr-bf0cd22b-nf1891`. Phase A, plan task 3.8 (d) on the Round domain: every
  level has a proved first theorem, standard axioms only, under the named hypotheses Q1 to Q3: C
  (`FirstTheoremGAC`), I (`FirstTheoremIP7S`, `FirstTheoremIPRound`), P (`FirstTheoremPRoundSum`,
  `FirstTheoremPRoundMeanNonneg`), T (`FirstTheoremTRoundSC`, with the new candidate axiom (T8-SC))
  and L (`FirstTheoremLRound`, `…RA`, `…T4`, and with (T8-SC) `…SC`, `…SCRA`, `…SCT4`; `db06c39`).
  False as first stated, with their disproofs in the trial: `FirstTheoremPRoundMean`,
  `FirstTheoremTRound`. Every Lean step W1 to W18, X1 to X10 of `notes/phase-a-ptl-findings.md` is
  done. Task 3.4 is done (the weight theorem). Left in Phase A: tasks 3.5 and 3.11; of task 3.8,
  step (g) (G0 to G6) and the SemiMarkov statements (ruling 82).
- **Wave 11 of Phase A** (18 December 2026; paused at 19:47 UTC; private briefs
  `drafts/briefs-2026-12-18b/wave11-common.md` and `brief-s3sa.md` to `brief-s3se.md`; progress
  private `drafts/task-s3sa/` to `task-s3se/`). S3SA, steps Y6 and Y7 (necessity) on the SemiMarkov
  domain: `SMFirstTheoremIPSep`, `…IP`, `FindingI6aPowerSM`, `FindingI6dPowerSM`, the first theorems
  of level P; S3SB, objects that meet the SemiMarkov hypotheses and the counter-models of
  `SMFirstTheoremPWeighted` and `SMFirstTheoremTEv`; S3SC, the restated claims of level C in
  `Trial/Power/LevelCEnd.lean`, then the 18 restated claims of levels I and P from the old ones;
  S3SD, the open parts of `Trial/Power/LevelCSelection.lean` (failures in the verdicts,
  `FindingCDtrCDtTick`, the operations); S3SE, step (g): J5 to J7 (the claims of
  `Trial/Power/CountTree.lean`, a reading of (CN2) per model beside the present one), then J8 (G1).
  Proved claims stated in a trial file nobody owns are copied verbatim into the library; the main
  session removes the trial copy at merge. After a usage-limit stop (the limit reset at 04:10 UTC,
  18 December 2026) every agent was resumed by message. Done: S3SD, the twelve level-C verdicts
  proved as stated and `FindingCDtrCDtTick` proved (`LevelCVerdict.lean`,
  `LevelCVerdictGadget.lean`); open there: the ten statements on the operations. Added: S3SF, the
  ten statements on the operations in `Trial/Power/LevelCSelection.lean`; S3SG, the open statements
  of `Trial/Parallel/` (private briefs `brief-s3sf.md`, `brief-s3sg.md`). Done: S3SC, the restated
  claims of level C settled (six proved, `TickFirstTheoremGACPowEnd` false given Q1, repaired by
  (CD-tr); `LevelCEndPow.lean`), 14 of the 18 restated claims of levels I and P reduced to the old
  claims on the forms. Done: S3SB, objects that meet the SemiMarkov readings of levels I and P
  (`SMSuffI.lean`, `SMSuffP.lean`, the race product with a static component in `SMSuffStatic.lean`;
  (P4a) for them open), `SMFirstTheoremPWeighted` refuted up to (P4a)
  (`Trial/Power/SMCounter.lean`), and `SMFirstTheoremTEv` now expected to hold
  (`linear_of_shift_logb`). Done: S3SA, step Y6: `SMFirstTheoremIPSep` and `SMFirstTheoremIP` false
  (the level-C axioms bind `C` on the timed part only; `SMFirstIP.lean`), `FindingI6dPowerSM` false
  and `FindingI6aPowerSM` false given a premise (the sum form does not ask `f` increasing;
  `SMFirstIPPow.lean`); repairs with (C01) and with `f` increasing beside them, open. Follow-ups
  (ruling 112, no question to the user): S3SB, done: `AxiomP4aSMWF` (with `SemiMarkovModel.WF`)
  beside `AxiomP4aSM`, met by its objects, so the weighted claim with it is false outright
  (`Trial/Power/SMCounterWF.lean`); plain (P4a) for them open; S3SA, the restated I6 claims: those
  read at the end of the event fall to its counter-model (`Trial/Power/I6Verdicts.lean`), repairs
  beside them; then S3SA stopped. Done: S3SH (private brief `brief-s3sh.md`):
  `SMFirstTheoremIPSepC01` proved, without (I7-S), not empty, moved to `SMIPC01Claim.lean`;
  `SMFirstTheoremIPC01` open, proved with static multiples (`smFirstTheoremIPC01Static`); the (C01)
  variants of the five Y7 claims stated, open. `SMFirstTheoremIPC01` and Y7 need admissible static
  race products (`ParAdm`), not built yet: the next step on the critical path. S3SH resumed on it;
  done: static race products (`SMIPC01Race.lean`: the gadget raced with a static situation is
  admissible, `smStaticMultiples`), so `SMFirstTheoremIPC01` proved and moved to
  `SMIPC01LogClaim.lean`; `SMFirstTheoremPOne` and its (C01) variant proved ((C01) not used;
  `SMFirstPOne.lean`, moved to `SMFirstPOneClaim.lean`); the other four Y7 claims open (they need
  realisations of several humans, and PSum and the weighted claim the (P4a) bystanders). S3SH round
  3, done: several humans realised (`SMMultiGadget.lean`, `SMMultiRace.lean`, `SMMulti.multiPair`);
  `SMFirstTheoremPMean`, `…PMeanNonneg` and their (C01) variants proved ((C01) not used) and moved
  to `SMFirstPMeanClaim.lean`, hypotheses met (`exists_axiomsPMean`); `SMFirstTheoremPSum` and
  `…PWeightedScale` open: (P4a) speaks only of models `SemiMarkovModel` with `addHuman`;
  `SMFirstTheoremPSumWF` beside the sum claim (`Trial/Power/SMFirstPSumWF.lean`, open, hypotheses
  met). S3SE on Y9 (level T per event), done: the analysis proved (`SMFirstTEvCore.lean`,
  `SMFirstTEvForm.lean`, `SMFirstTEv.lean`); `SMFirstTheoremTEv` and `…TEvSC` reduced to one open
  statement, `SMEvRealisationClaim` (`Trial/Power/SMFirstTEv.lean`; a gadget with prescribed
  durations and values of `P` along a play), no P-level form and no (P4a) used; S3SH round 4, done:
  `SMFirstTheoremPSum`, `…PWeightedScale` and their WF and (C01) variants proved and moved
  (`SMFirstPSumClaim.lean`, `SMFirstPWScaleClaim.lean`; models with one terminal state per goal
  realise the profiles of whole goal counts, bystanders by `addHuman`; (C01) not used); open:
  whether plain (P4a) is met with the other hypotheses (else the two hold emptily; the hypotheses of
  the WF variant of PSum are met); S3SG round 4 on the 14 open `parA` statements, done: 10 false by
  one counter-model (`parSGStuckCounter`, `Trial/Parallel/StuckEvent.lean`: a component ends inside
  an event at a terminal state, the product stops), closed claims with disproofs, repairs with
  `WaypointBeforeEnd` of both components beside them (open); `parA_static_cap` (both),
  `parA_sync_round`, `parA_sync_gac` open. A usage-limit stop at about 11:00 UTC; the three running
  agents were resumed after the reset at 11:10 UTC. Done: S3SE, J5 to J7 (G0 proved, the trial
  claims moved to `CountTree{First,Compat,CompatTheta,Examples}.lean`; the note's (CN2) claim for
  the second example false, repaired by `AxiomCN2Cut`); J8 done (S3SE: G1 on acyclic graphs,
  `firstTheoremCountGraph`, `firstTheoremCountGraphN2`; B4, `stateGoalCountFailsREC`; (CN3) and
  continuity read on one model beside the old ones, `CountTreeCutReadings.lean`); J9 and J10 done
  (S3SE: G2 with the shape of (W2) as an axiom, `firstTheoremCountWeighted`; G3 on the rule of a
  state, `firstTheoremCountDuration`; the per-state reading fails the split; open: SemiMarkov models
  with durations). G2 from count axioms (S3SE, ruling 112): false when they are read on triples
  (`not_firstTheoremCountWeightedAx`, counter-object `n2WeightPlusCount`); with the compatibility at
  every mass proved, (CW4) and (CW6) not needed (`firstTheoremCountWeightedAll`,
  `CountWeightedAll.lean`); S3SE stopped. Done: S3SG, the open statements of `Trial/Parallel/`: 3 of
  `Product.lean` and 2 of `Clocks.lean` proved and moved (`Parallel/ProductProof.lean`,
  `ClocksProof.lean`); `parA_waypointBeforeEnd`, `parC_wf` and (PE1) `parC_gac_and_add_or` false,
  repairs beside them (the first two proved, the third open); 2 more proved in the trial, 2 open
  (`parC_gac_pair_ge`, `parC_gac_pair_eq_rate_zero`); the trial files `Relations.lean`,
  `TickProduct.lean`, `SemiMarkovProduct.lean` not attempted. Done: the S3SG follow-up: the three
  open clock statements proved, all five capability statements moved to `ParClockGac.lean`;
  `Trial/Parallel/Clocks.lean` has no `sorry` and is in the audit; `Relations.lean`,
  `TickProduct.lean`, `SemiMarkovProduct.lean` (20 open statements) not attempted, the cheapest
  being `parA_eventPersistent`. Done: S3SG round 3 on them: `parA_eventPersistent`, `parA_timed`,
  `syncProd_isTick`, `syncProd_isSemiMarkov` proved and moved
  (`Parallel/{TickProductProof,SemiMarkovProductProof,SyncProductProof}.lean`); `parA_isTick` and
  `parA_isSemiMarkov` false (closed claims `ParAIsTick`, `ParAIsSemiMarkov`), repaired by
  `parA_isTick_reach` (the clause `unit` along histories from a start state) and
  `parA_isSemiMarkov_of_inverse` (`μ (κ j) = j` for every mover), proved; 14 open (laws of `parA` at
  common times, capabilities of pair goals); S3SG stopped. Done: S3SF, the ten statements on the
  operations: `delay_sureWait` (both domains) proved; `failRisk_failRisk` (both) and
  `randWait_randWait` false (the robot's policy may be zero at `s₀`), now closed claims
  `FailRiskFailRisk`, `RandWaitRandWait` beside their disproofs, repaired by `…_adm` (proved); the
  five `…_sit_adm` open (admissibility is not known to give `M.WF`; with `M.WF` the two delays are
  proved; `LevelCOps.lean`). Done: S3SE, the realisation per event: `SMFirstTheoremTEv` and `…TEvSC`
  proved and moved (`SMFirstTEvClaim.lean`) via the fresh repair `SMEvRealisationFresh` (race
  products read at `parFreshStart`; chains `SMEvChain*.lean`); `SMEvRealisationClaim` open, expected
  false [by hand] (the race product at every start state); `SMFirstTEvCore.lean` split in three;
  next for S3SE: a Lean refutation of `SMEvRealisationClaim`, then Y10 (six `SMFirstTheoremLEv…`,
  likely with the fresh reading). The user asked to slow down, then to go on only when told; S3SH
  and S3SG were paused, their work in progress pushed ungated at the user's request (commit
  `c82e772`, the gate passed afterwards), and both resumed on round 5: S3SH on plain (P4a)
  (`SMSuffP4Plain.lean`), S3SG on `OffMenu.lean` (`parA_static_cap(')` false, repairs
  `…_of_carrier(')` proved; the `…_of_waypointEnd` repairs of the decided capability and the pair
  bound refuted by a goal outside the human's goal set, further repairs stated). Done: S3SH round 5:
  plain (P4a) for `smWLogSumPP` on every model with admissible situations (`smWLogSumPP_axiomP4aSM`,
  `SMSuffP4Plain.lean`); the hypotheses of `SMFirstTheoremPSum` and `…PWeightedScale` met
  (`exists_axiomsPSum`, `exists_axiomsPWScale`), of the PMean (C01) variants too
  (`SMSuffPMeanC01.lean`); `SMFirstTheoremPWeighted` false under Q1 and Q3
  (`Trial/Power/SMCounterP4.lean`); open: the hypotheses of the (C01) variants of the sum forms.
  Pitfall: `tools/browser/build.py` takes `/tmp/lean.lock` itself; never run it under
  `flock /tmp/lean.lock` (it deadlocks and blocks every Lean run). Done: S3SG round 5:
  `parA_static_cap(')`, `parA_decided_cap_of_waypointEnd(')`, `parA_pair_ge_of_waypointEnd(')` false
  (a goal outside the goal set lets the believed policy leave the menu;
  `Trial/Parallel/OffMenu.lean`), repaired with the goals in the goal sets
  (`…_static_cap_of_carrier(')`, `…_decided_cap_of_carrier(')` proved, `ParStaticCap.lean`,
  `ParDecidedCap.lean`); `parA_gac_decided_of_waypointEnd` false (a move inside an event with a
  wait; `SubMoveWait.lean`), repaired by `parA_gac_decided_of_subNoWait` (proved,
  `ParDecidedGac.lean`); open: `parA_pair_ge_of_carrier(')`,
  `…_weak_of_persistent_of_waypointEnd(')`, three `…_of_waypointEnd` of `Relations.lean`,
  `parA_sync_round`, `parA_sync_gac`. Done: S3SH round 6: the hypotheses of `SMFirstTheoremPSumC01`
  and `…PWeightedScaleC01` met (`SMSuffPSumC01.lean`, capability `SMPSumC01.fitC`); the five
  `…_sit_adm`/`…_timedSit_adm` proved without `M.WF` and moved with the operations
  (`LevelCOpsAdm*.lean`); admissibility does not give `M.WF` (`TickModel.not_levelCAdmGivesWF`) but
  gives the laws the image reads. Done: S3SE round 6: `SMEvRealisationClaim` false
  (`not_smEvRealisationClaim`, under Q1 and Q3; no goal holds at a start state of negative
  aggregate, so weak coverage at the junk states `(x₁, x₂, pend₁ p)` fails; `SMParJunk.lean`); Y10
  done: the six `SMFirstTheoremLEv…` proved and moved (`SMFirstLEvClaim.lean`; abstract core
  `FirstLCore.lean`, gadget `SMFirstLGadget.lean`, static race laws `SMStaticLaw.lean`), no fresh
  variant needed, (L4-SC) and (T8-SC) not used; all 16 claims of `Trial/Power/SMLevels.lean`
  settled; open: whether the hypotheses of the six L claims are met together. Done: S3SG round 6:
  `parA_weak_of_persistent_of_waypointEnd(')` proved and moved (`ParWeakCover.lean`, helpers
  `ParWeakReach.lean`, `ParWeakSteps.lean`; an invariant per phase, `parSGPosInv`, kept by one
  charged move, and induction on the rank); still open, no counter-model:
  `parA_pair_ge_of_carrier(')` (needs division-free discounted values), the three `…_of_waypointEnd`
  of `Relations.lean` (need a coupling of the race with independent plays), `parA_sync_round`,
  `parA_sync_gac` (need a simulation through the sub-moves of a round). Done: S3SE round 7: the
  hypotheses of all six L claims met together (`exists_axiomsLEvAll`, `SMExistsL.lean`; T `smEvTP`,
  L `smEvLP`); Y11: the step-path agreement `SMInstStepAgreement` proved (`SMInstStep.lean`), with
  the end weight 1 false; open: the instant forms of T and their first theorem, the link from
  `InstPath` to the step paths of plays. Done: S3SH round 7: the scaled profiles of `levelCEndGAC 1`
  realised on both domains (`SMScaledReal.lean`, `TickScaledReal.lean`), so the (I6a) refutations
  hold outright; eight of the nine `…Mono` repairs proved (`SMPowMono*.lean`, `TickPowMono.lean`),
  `FindingI6aPowerWCCDtEndMono` open; `SMZ2`, `TickZ2` open (the zero power fails (I5a)); the proved
  trial claims wait for `Trial/Power/LevelCEnd.lean` to move. At the user's request all three agents
  paused for 120 minutes (19:47 to 21:47 UTC); S3SE resumed and finished round 8; S3SG and S3SH stay
  paused, and the user will have another session take over (see "Resume here"). Done: S3SE round 8
  (Y11): the instant path is the step path exactly with exposure, constancy and P at the end state
  (`SMInstPath.lean`); the link with the constancy only false; two instant sums (`SMInstSums.lean`);
  the first theorem on step plays with the end weight 1 proved (`SMInstForms.lean`), with
  `1/(1 − γ)` and under the instant readings open (`Trial/Power/SMInstClaims.lean`). Done in
  round 9: explicit splits of waits prove `SMSplitExposure` and `SMInstPathStepEndClaim`; the
  three first-theorem claims stay open.
- **Wave 10 of Phase A** (18 December 2026; done; private briefs
  `drafts/briefs-2026-12-18/wave10-common.md` and `brief-s3ra.md` to `brief-s3re.md`; progress
  private `drafts/task-s3ra/` to `task-s3re/`). S3RA, the SemiMarkov gadgets, Lemmas M and D and
  `SMFirstTheoremGACEnd` (steps Y2 to Y4 of `notes/phase-a-g-semimarkov.md`); S3RB, the restriction
  maps and the SemiMarkov statements of the levels I, P, T, L (Y1, Y5, Y7, Y8, Y11); S3RC, step (g),
  G0 on trees (J1 to J4, statements of J5 to J8); S3RD, the open claims of
  `Trial/Power/LevelCSelection.lean`; S3RE, the claims of `Trial/Power/LevelCEnd.lean` and (T4)
  against the normalised first form (task 3.11 (e)). Done: S3RE, (M3) with the repaired reading
  proved (`LevelCEndFind.lean`), the 18 restated claims of the levels I and P reduced to the claims
  on the forms, (T4a) excludes the normalised first form (`LimitT4.lean`), so task 3.11 is done;
  open: `FindingCRtSMEnd`, `FindingCRtTickEnd`, the restated first theorems. Done: S3RB, the
  restriction maps (`OnRound.lean`, agreement lemmas proved), the readings of the levels I, P, T, L
  on the SemiMarkov domain (`SMLevels.lean`, `SMLevelsT.lean`) and their 16 first theorems
  (`Trial/Power/SMLevels.lean`, all open; `SMFirstTheoremPWeighted` expected to fail, repair
  `…PWeightedScale`; `SMFirstTheoremTEv` not yet disproved, needs Y6). Done: S3RD,
  `FindingCRtOneSM`, `FindingCRtOneTick` proved (`LevelCRt.lean`), the verdicts proved in their
  positive parts (four in full); open: the failures they assert, the operations,
  `FindingCDtrCDtTick`. Done: S3RA, `SMFirstTheoremGACEnd` and `TickFirstTheoremGACEnd` proved
  without Q1 for lotteries and Q3 (`SMFirstGAC.lean`, `TickFirstGAC.lean`; gadgets `SMGadgets.lean`,
  `TickFirstGACGadgets.lean`; Lemmas M and D, `LemmaMD.lean`). Done: S3RC, G0 on trees: J1 to J4
  proved (`CountTree.lean`, `CountTreeModel.lean`, `CountTreeGAC.lean`, `CountTreeIndep.lean`), the
  claims of 4.3 to 4.6 stated (`Trial/Power/CountTree.lean`, open); (CN1) follows from (CN0) and
  (CN2) in these readings. Added: S3RF, `IsRound.prod_nextWaypointAt` (private brief
  `brief-s3rf.md`); done: false over a semiring that is not commutative
  (`IsRound.not_prodNextWaypointAt`), the commutative repair proved (`OperationsProd.lean`), 17
  trial files added to the audit. Wave 10 is done.
- **Wave 9 of Phase A** (17 December 2026; done; private briefs
  `drafts/briefs-2026-12-17/wave9-common.md` and `brief-s3qa.md` to `brief-s3qf.md`; progress
  private `drafts/task-s3qa/` to `task-s3qf/`). Six agents: S3QA, the claims of
  `Trial/Power/LevelCSelection.lean`; S3QB, the open statements of the domain trial files (`Round`,
  `Operations`, `TickModel`, `SemiMarkovModel`, the readings, `Bases`); S3QC, task 3.11 (a) to (c);
  S3QD, task 3.11 (d), (e) and an instance for `firstL_forms_not_selected`; S3QE, task 3.5 (goals),
  specification first; S3QF, the note `notes/phase-a-g-semimarkov.md` (step (g) and the SemiMarkov
  statements); added later, S3QG, the repair of the level-C readings at dead ends (private brief
  `brief-s3qg.md`). Agents do not commit in the public repository; the main session gates, commits
  and updates the registers per report. After a usage-limit stop, resume each agent by message once
  the limit resets. Done: S3QF, the note `notes/phase-a-g-semimarkov.md` (by hand; 21 Lean steps,
  about 6,000 lines; critical path Y2, Y4, Y6, Y7, Y9, Y10; expected to fail: `SMFirstTheoremTEv`
  without (T8-SC-Ev), and the additivity of I over products on 𝒟₀; `SMFirstTheoremPMean` expected to
  hold, unlike on Round). Its two points need no ruling (DECISIONS, after ruling 112). S3QE, task
  3.5: `notes/goals.md`; the special goal types and the landing bound (`Models/GoalTypes.lean`);
  capability at most volume under it at every resolution (`Power/Axioms/GoalLanding.lean`); an
  example attaining the bound (`Trial/Models/GoalExamples.lean`). S3QD: task 3.11 (d), (e) proved
  (`Power/Axioms/LimitPTL.lean`, `Trial/Power/LimitPTL.lean`; with two or more humans P is strictly
  superadditive wherever every `I_h` adds); the gap of wave 8 closed (`firstLNecPaper_hyps`,
  `Trial/Power/Axioms/FirstLNecPaper.lean`). S3QA: on the Tick domain and the timed part of the
  SemiMarkov domain no object meets (C1c), (C2a), (C5a) (`LevelCDead.lean`; `nextLaw` reads an event
  that ends at a terminal non-start state as staying put), so 25 claims of `LevelCSelection.lean`,
  `SMFirstTheoremGAC` and `TickFirstTheoremGAC` hold emptily and `FindingCDtTickNotPow` is false;
  repair beside, without a ruling (DECISIONS, wave 9): agent S3QG. S3QC: task 3.11 (a) to (c) proved
  on `RoundModel.prodStay` (`Power/Axioms/LimitI.lean`, `Trial/Power/LimitI.lean`); one statement of
  (c) false as stated (`limitI_swap`), repaired beside. So task 3.11 is done, except that (T4)
  excludes the normalised first form ([by hand]). S3QG: the repaired level C (`nextLawEnd`,
  `Power/Axioms/LevelCEnd.lean`) is met on both domains (`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`,
  `…_SM`, `LevelCEndSat.lean`); 29 claims restated with it (`Trial/Power/LevelCEnd.lean`, open).
  S3QB: of the domain trial files' open statements 24 are proved and moved to the library,
  `gacMinOver_le_profile` is false (repair beside it, `BasesMin.lean`),
  `IsRound.prod_nextWaypointAt` stays open (expected false over a semiring that is not commutative;
  for a next wave: the disproof and the commutative repair; done in wave 10, S3RF). Wave 9 is done.
- **Wave 8 of Phase A** (17 December 2026; private briefs `drafts/briefs-2026-12-17/wave8-common.md`
  and `brief-s3pj.md`, `brief-s3pk.md`, `brief-s3pl.md`, `brief-s3pw.md`; progress private
  `drafts/task-s3pj/` to `task-s3pw/`). Done: S3PK, X10T (`2512ef7`): the hypotheses on `L` give
  (T8-SC) to `T' = K ∘ T`, `K x = Ψ δ_x`, and the third form of `T'` passes to `T` (`firstLT_third`,
  `FirstLT.lean`). S3PW, task 3.4 (`182bbda`): `weightTheorem` (`Weight.lean`), with necessity,
  independence, the binary reading of (W2), and over ordered fields with integer `ζ`, true exactly
  for Archimedean fields (`WeightField.lean`). S3PJ (`db06c39`): `FirstTheoremTRoundSC` proved
  (`FirstTSCCore.lean`, `FirstTSC.lean`), (T8-SC) independent (`firstTSC_indep_T8SC`); the main
  session then moved the six L claims to `SafeAgents/Power/Axioms/FirstLRound.lean` and proved them
  from it (the trial file is deleted). S3PL (`14792cb`): the necessity of the three forms of
  Proposition 6 in full and that the axioms on `L` select none (`FirstLNec.lean`); the `θ`-model for
  every `θ ∈ (0, 2)`, the independence of (P3a) (`FirstPRoundTheta.lean`); far atoms above
  (`l2bAboveModel`), so with the paper's `T` (L2b) excludes all three forms (`PaperTL2bFormsAll`).
  Gap noted by S3PL: `firstL_forms_not_selected` takes `C`, `I`, `P`, `T` as given; that some
  objects meet all its hypotheses at once is shown in wave 9 (S3QD). Wave 8 is done.
- **Wave 7 of Phase A** (17 December 2026; done; private briefs
  `drafts/briefs-2026-12-17/wave7-common.md` and `brief-s3pf.md` to `brief-s3pi.md`): S3PI, W17
  (`paperL2bFails`; beside it `FindingL2bForms`, `PaperTL2bForms`; `fc2f14a`). S3PG, X8:
  `FirstTheoremTRound` false as stated (`not_firstTheoremTRound`, under Q1 and Q3: (T8-S) fixes the
  scale of `T` only on one-human sequences), with the candidate axiom (T8-SC) and the open claim
  `FirstTheoremTRoundSC` beside it (`6189212`). S3PF, X6: `FirstTheoremPRoundSum` proved (ruling
  111's focus); `FirstTheoremPRoundMean` false as stated ((P7a) holds emptily where powers are
  `≥ 0`), the reading `AxiomP7aNonneg` and `FirstTheoremPRoundMeanNonneg` proved (`e1cdb08`). S3PH,
  X9 and X10 (`e0d63ab`): the lottery model (`Lottery.lean`, `lottery_realised`: every finite
  lottery of values of `T` is realised); from the forms of `I`, `P` and the third form of `T`, the
  axioms on `L` give the three forms of Proposition 6 (`firstL_forms`; the third with `λ > 0` under
  (L-RA), the third under (L-T4); necessity in part; `FirstL.lean`); the claims in trial
  `FirstLRound.lean`, open; X8's counter-model does not refute them [by hand]. Ruling 112's record
  covers X8 and X10.
- **Wave 6 of Phase A** (17 December 2026; private briefs in `drafts/briefs-2026-12-17/`; done,
  `4c41a98` and the commit after it): the Lean steps of `notes/phase-a-ptl-findings.md`, Section 7.
  W1, W9 by the main session; S3PA W4, W7, W14 (`TForms.lean`); S3PB W2, W3, W5, W10 to W12
  (`RestLaw.lean`, trial `PaperP.lean`); S3PC W6, W8, W13, W15, W16 (`Conflicts.lean`,
  `ProdStatic.lean`; new `ConflictL3bRaises`); S3PE X2 (`Translation.lean`), X3 (`addHuman_wf`), X4
  (`ProfileN.lean`), X7 (`Chain.lean`); S3PD X1 (`shift_linear`), X5 (`FirstTheoremPOne`, proved,
  with necessity and independence; `FirstP.lean`), X6 stated (`PPLogSumForm`, `PPLogMeanForm`; the
  two claims open, in trial `FirstPRound.lean`; necessity and the sum form's independence proved,
  library `FirstPRound.lean`); S3PS W18 (`FindingT8bForms` disproved, repairs proved; `T8b.lean`),
  (T8b-h), (L5b-h) (they separate no form), (L-RA), (L-RAw), (L-T4) and their verdicts
  (`LSelect.lean`). Repairs on the way: note 3.6 (the failure of (P8o) for the paper's `P`, computed
  directly), note 6.4 and ruling 112 (the sign of `λ`: risk aversion selects the third form for
  `λ > 0`, which (L2a) forces); the open X6 claims moved by the main session to the trial (claims
  live in the trial until proved). Their progress: private `drafts/task-s3pa/` to `task-s3ps/`.
- **Wave 5 of Phase A** (the user's choice, 17 December 2026: both at once): S3PTL wrote
  `notes/phase-a-ptl-findings.md` (done; notes only: the proofs by hand of the P, T, L statements
  and their first theorems, with Lean steps W1 to W18, X1 to X10). All statements hold as stated
  except `FindingT8bForms`, false (Section 4.3; counter-model checked by the main session against
  `SameHorizon`, `HasHorizon` and `prod_hasHorizon`); three docstring slips (`L = ρ T`) repaired.
  Its three points are settled: rulings 110 (`FindingT8bForms` recorded false, with repaired claims;
  (T8b-h), (L5b-h) on pairs with a common horizon as candidates), 111 (the sum form of P first) and
  112 (variants that make sense are added without asking; only what is hard to reverse goes to the
  user): the first theorem of L as the disjunction, and (L-RA), (L-RAw), (L-T4) beside it as
  candidates (note, 6.4; (L-RA) and (L-T4) select the third form [by hand]). S3U16 proved U16 and
  U17 (standard axioms): `conflictC3I7Absorbing`, the claim moved to
  `SafeAgents/Power/Axioms/Conflicts.lean`, by a transfer to the Round domain instead of restating
  P1 to P9 on the absorbing domain: `absorbModel` makes the goal's states terminal, `absorbExt` and
  `absorbIP` read `C` and `I` through it, so (C2a) to (C5a), (I1a) to (I4a) and (I7-S) carry over
  and the existing `ip7S_separable` applies (new `AbsorbRealise.lean`, `AbsorbIP.lean`; about 1 600
  lines).
- **Browser done** (agent BRW2): each declaration's whole source with names linked (from the
  `.ilean` references), a file view per module, "Arguments and result" with the roles of ruling
  102, docstrings rendered as Markdown; `scripts/check_argdocs.py` (`--counts`, `--file`,
  `--strict`). Coverage of ruling 102 at the start: SafeAgents 14,299 of 14,507 parameters
  without an entry, Trial 15,595 of 15,673. `tools/browser/out/data/` is ignored (large).
- **Wave 3 of Phase A** (17 December 2026; private briefs in `drafts/briefs-2026-12-15/`, with
  `common-rules.md` and `wave3-common.md`): U12 (`FirstIP7S.lean`), U4, U5, U15 (`Steps.lean`),
  U3 (`traj…` in `Realise.lean`) and U7 (`FindingI6eEmpty`, `FindingDelayOpEmpty`) proved,
  standard axioms (`8468a97`, `50903a5`). S3K stated ruling 101 for review
  (`Trial/Power/LevelCSelection.lean`, `notes/phase-a-level-c-selection.md`): on the Tick domain
  (CD-t) does not select the power form (log-periodic counter-model, by hand). The user chose a
  random-duration reading (ruling 104, (CD-tr)); S3K stated it, with `sorry`, for review: the
  log-periodic candidate fails (CD-tr); the four Tick statements are restated with suffix `CDtr`.
  U1 proved (agent S3U1): `RoundModel.prod_wf`, `prod_stepLaw` and `prodJointLaw_isJoint` (for
  U2) in `SafeAgents/Models/Domains/Operations.lean`, standard axioms; the trial copies are
  deleted. Wave 3 is done. Ruling 105: the five SemiMarkov statements are stated a second time
  with (CF-t) (suffix `CFt`), for review. The user is being asked the open review points one by
  one. Rulings 107 (waits and risks stay relations, as in the responsibility library) and 108
  (claims are proved or disproved, not put to the user), 109 (nobody adopts a metric: the theory
  reports its variants, the paper discusses them, society chooses; a focus drops no variant).
  (CR-t) read in one situation added beside the reading with two (`43651dd`).
- **Wave 4 of Phase A, critical path only** (the user's choice, 17 December 2026): agents S3U2 (U2)
  and S3U13 (U13) ran; private briefs `brief-s3u2.md`, `brief-s3u13.md`, `wave4-common.md`. Both
  proved, standard axioms only: U13 (`ip7SPhi_levelOne`, P3; `F₁` defined from `Φ` directly;
  `de6f6ea`) and U2 (the two-state models `A`, `B`, `X` of (I7) and their products, new
  `SafeAgents/Power/Axioms/TwoState.lean`; `339532a`). U8 proved by S3U8 (standard axioms):
  `conflictI7Core` and `ConflictI7Coverage`, `ConflictI7CoverageArch`, `ConflictC3I7`, moved to the
  new `SafeAgents/Power/Axioms/Conflicts.lean`. U14 proved by S3U14 (standard axioms): P6 to P9
  (`ip7SPhi_exchange`, `ip7SPhi_exchange_move`, `ip7SPhi_levels`, `ip7S_separable`),
  `firstTheoremIP7S` and `firstTheoremIPRound`, with the three statements moved to
  `SafeAgents/Power/Axioms/FirstIP7S.lean`; (C1a) and (C6a) unused. U6 proved by S3U6 (standard
  axioms): the sum-form lemma of Section 4.1 for `ldSumIP` in three parts (`ldSumIP_axiomI1aI4a`,
  `ldSumIP_axiomI5a`, `ldSumIP_axiomI7S`), the helpers `sumForm_…` (from `Counters.lean`),
  `gacCurve_paperC`, `gacGap_paperC`, in the new trial file `Trial/Power/Axioms/SumForm.lean`.
  `8b8ffe7`. U9 proved by S3U9 (standard axioms): `findingC1aFromC4a`, by induction on the rank with
  the lemmas of U3; the claim `FindingC1aFromC4a` moved to `SafeAgents/Power/Axioms/Findings.lean`,
  which now imports `Realise.lean`. U11 and U10 proved by S3U11 (standard axioms), in place in
  `Trial/Power/Axioms/Findings.lean` (they name `paperC`, `paperIP`, `counterI`, so they stay in the
  trial, rule 37): `PaperIFails` (U11), `PaperISatisfies`, `FindingIPPowerCounter`,
  `PaperIFailsI6n`, `PaperICorrected` (U10); 20 `sorry` left in that file. Wave 4 is done.
- **The retrofit of ruling 102 is done** (17 December 2026): every declaration of `SafeAgents`
  (the frozen core included, docstrings only) and `Trial` has a docstring that says what it is
  mathematically, one list item per argument with its role, and "The result is …"; every field
  and constructor has its own. Batches 1 to 9 (`3528e4e` … `1ed81e5`), each through the gate;
  `scripts/check_doc_only.py` found no code change in any file. Coverage after batch 9: of 27,997
  arguments, the only 83 without an entry belong to 24 generated declarations (`ext`, `ext_iff`,
  derived `DecidableEq` instances), which cannot carry docstrings; 0 entries name no argument.
  Practice found on the way (private brief `retrofit-common.md`): list exactly what
  `#check @Name` shows (a `def` takes a section instance only if it uses it; a theorem takes those
  whose variables it mentions, unless `omit`); instance entries in source spelling; `∀`-bound
  variables get entries; generated declarations are exempt; an argument without a name is
  described in prose; an `example` gets a docstring without a list. Recorded under ruling 102
  (approved 17 December 2026). Measure with `tools/browser/build.py --out <dir>` (not in a worktree
  that is reset), then `scripts/check_argdocs.py --decls <dir>/decls.json --counts`. New code
  follows ruling 102 at once. Points the agents marked [inferred] in docstrings await a reader.
- **Done:** ruling 103, `FirstTheoremIPRound` stated (trial) with its proof from `FirstTheoremIP7S`;
  both proved in step U14 (17 December 2026), now in `SafeAgents/Power/Axioms/FirstIP7S.lean`.
  The user: do not launch the next wave now (15 December 2026).
- **Not for the user (ruling 108):** `FirstTheoremIPRound` and S3K's claims and verdicts are
  proved or disproved by us; the Q1 hypothesis of `ConflictC3I7Absorbing` stays, as in ruling 106.
  The user confirmed the reading (CD-tr) (17 December 2026). The 12 points marked [inferred] in
  docstrings were checked against the code and are stated as checked (none was wrong).

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

**Second takeover (13 December 2026, about 09:00 UTC).** The session on
`claude/focused-albattani-qeqytd` ran into its usage limit on 12 December at about 19:15 UTC. On
the user's word ("please inspect the state and continue") the earlier session resumed and works
again on `ccr-bf0cd22b-nf1891` in both repositories, which now contains everything of
`claude/focused-albattani-qeqytd` (public: fast-forward to `214e398`; private: a merge). Read
"the working branch" below as `ccr-bf0cd22b-nf1891`. Agents (3) (task 2.3, phase 2) and (4)
(tasks 2.9 and 2.13, phase 2) were restarted at 09:15 UTC from their briefs, their `PROGRESS.md`
and the backups in private `drafts/task-*/wip/`; agent (5) (tasks 2.5, 2.6, 2.10) is still held
back. The agents' commit trailer and branch name in `brief-common.md` are overridden in their
prompts. If you are the session of `claude/focused-albattani-qeqytd`: do not push there; continue
from `ccr-bf0cd22b-nf1891`, or ask the user.

**Done 13 December, about 12:30 UTC: tasks 2.9 and 2.13 (two-level models)** (public
`Trial/Levels/Hierarchy.lean`, `Entity.lean`; result `notes/two-level-models.md`, Section 9; plan
task 2.9 "Result"). Through the gate's steps with `Trial/Mind/` left out (it is being written and
does not compile yet); neither file is in the audit (`Hierarchy.lean` has 2 `sorry`, `Entity.lean`
imports it). Finding: `macroForm_wf` as specified is false; it now has the hypothesis `hlive`.
Since the gate builds every file under `Trial/`, run it only when no agent has an unfinished file
there, or build the modules by name as was done here.

**Rulings 50 to 54 (13 December, about 11:00 to 11:40 UTC; the user answered the open questions
one by one):** 50 no exact module for stationary examples (B3); 51 the unplaced steerability
results into task 4.5 (C30); 52 a trajectory prevention goal is a trajectory of complements over
per-event behaviour cells (C31); 53 in an embedded tree each decision is an event by default, the
modeller may declare simultaneous groups (C33, replaces the flag clause of C6); 54 updating rules
are candidates, studied axiomatically like metrics and decision rules (C32, C34 to C36 withdrawn).
Not yet carried into the plan: task 4.5 (rulings 51, 52), task 4.4 (ruling 53). The agent of
tasks 2.5/2.6/2.10 was told of ruling 54. Open for the user: the review of the statements of task
2.1 (b) to (e) (private `drafts/part-e/spec-e.md`); no question without a default remains.

**13 December, about 19:50 UTC: no agent running.** Tasks 2.5/2.6/2.10 phase 2 (`Trial/Mind/`) and
task 2.19 (b) to (d) phase 2 (`Trial/Parallel/`) are done and committed through the gate (the
container restarted after both finished; Result sections in `notes/mind.md` and
`notes/parallel-evolution.md` Section 10; plan Result lines; Trial README rows). The audit of
`Trial` still covers 2220 declarations: every new file has a `sorry` or imports one. Not started:
tasks 2.4, 2.7, 2.11, 2.15, then 2.18 (later: 2.18 was done on 14 December; the trials of 2.4, 2.7,
2.11 and 2.15 the user put off, "Not now"). **The user's review of the statements of part (e) is
done** (13 December; private `drafts/part-e/REVIEW-2026-12-13.md`, with an "Outcome" list of what
phase 2 compiles): the paper's meaning named for (C2a), (I1a), (P1a), (P4b), (T4a), (T5b), (L3a);
new readings (I6n) (bookkeeping only) and (I7p) ((I7) on `parA`); corrected forms from the private
review of weaker forms beside the readings ((I7-S), (I7-Z), (I6-E), (I-RK), (I6-D), (P5-S), (P8-S),
(P8-Z), (T8-S), (L4-S), (L5-S)) and corrected statements of Proposition 2; weighted versions for
players that stand for groups (levels P, T, L) and duration-weighted versions of levels T and L,
still to be written. **Ruling 56**: the main domain (discrete times with events of duration 0,
products by `parA`) is primary for the framework's results; the paper's claims are checked on the
first domain; new plan task 2.20. **The user's review of parts (b) to (d) is done** (private
`drafts/part-e/REVIEW-bcd-2026-12-13.md`): all fine, with rulings 57 (the discount rule is part of
each general object), 58 (weights of counted players in the modeller's record; first domain
unweighted), 59 (weak coverage on the main domain; goal persistence a named axiom) and 60 (B8: offer
general results to Mathlib). **Task 2.20 phase 1 is done** (`notes/tick-domain.md`, committed; brief
private `drafts/briefs-2026-12-13/brief-main-domain.md`; progress private `drafts/task-2.20/`).
**Ruling 61**: `Profile.Legal` becomes `IsPolicy` in the Checkpoint 2 core batch (a policy is a
weighted list over the menu; "legal" only meant "on the menu"). **Ruling 62**: time refinement in
the instant reading (QM2); no round clauses on the main domain (QM1); ruling 56's wording corrected
to "the first domain is contained in it". **The Class D questions are done** (verdicts in private
`REVIEW-bcd-2026-12-13.md`), with rulings 63 (the robot-policy basis is part of C and of L:
candidates passive, planned, adversarial, switching; the paper's form "planned" in both; replaces
decision 13's "two parameters"), 64 (tie rule weighted by action volume), 65 (optima stated on
information states), 66 (the drafts are current but not fixed), 67 (F(w) and the
value-of-information section of the trajectory-power note are both formalised) and 68
(realisability: (u) in the analyst's finest model, (j) also in coarse models and a robot's finest
model). Ruling 69 (the user, on ruling 63's open points): passive = an arbitrary reference policy;
adversarial per goal in C, minimising L in L; switching at most once and for good. **Stage 3
questions answered** (rulings 70 to 74): B1 the rescaled scales (reading A, 1/η on T); B2 the
robot's policy on that scale derived from axioms, not fixed; C2 Corollary 1 for any initial level x
(bound k ≤ 2^(ξx) − 1, by hand); C3 the examples with η = 1, over ℝ; E1 a typo in Proposition 10's
proof (−2^(αy)); E3 later; E4 the hedge against corruption is the switching basis only. The other
Class C questions are asked when their stage comes (the user). **Done 14 December: part (e) phase 2
and task 2.20 phase 2**, through the gate (GATE-OK; audit unchanged, 1498 and 2220 declarations,
since every new file has a `sorry` or imports one): `Trial/Power/Axioms/` (13 files, 35 `sorry`),
`Trial/Power/Bases.lean` with `notes/robot-policy-bases.md`, `Trial/Power/MainDomain.lean`,
`MainModel.lean`, `MainReadings.lean`, `MainExamples.lean`, `Trial/Parallel/MainProduct.lean` (15
`sorry`); results in the plan (tasks 2.1 (e), 2.20) and `notes/tick-domain.md` Section 8; agents'
progress private `drafts/part-e/phase2/PROGRESS.md`, `drafts/task-2.20/PROGRESS.md`. PE2's six
questions are answered (ruling 75: least values as a predicate with ℝ as an instance; the switch
drawn jointly with the wait; complementary groups in both readings; equal weights only; (T3) at the
same time; durations in L only through T). **Done 14 December, later: the batch move of task 2.18**
(public `a03dcd1`, GATE-OK, audit unchanged): `Metrics/Goals.lean` split into `Models/Goals.lean`
and `Power/Metrics.lean`; ruling 61's rename `Legal` → `IsPolicy` in the core, the examples and the
trials (`NAMES.md`, Section 5.4); `scripts/check_sources.py` checks the layers; progress private
`drafts/task-2.18/PROGRESS.md`. This is the second core batch, which the note of Checkpoint 2
reports. **Done 14 December: the check of Q1 to Q3 against their sources** (report private
`reviews/2026-12-14-q1q3/report.md`; result in plan task 2.1 (e)): the five named hypotheses are
true, but the two forms of Q1 drop uniqueness, `QuasiArithRepLottery` asks an interval that the
first domain's values are not, `InvariantGeneratorScale` is stronger than its sources, and none of
the five is met on the first domain as stated; corrected forms (theorems to prove) are in the
report. **Plan edits**: rulings 51 and 52 in task 4.5, ruling 53 in task 4.4. **Done**: the draft of
the representation tests of the Checkpoint 2 note (private
`drafts/checkpoint-2/representation-tests.md`; verdicts: L15 refuted at 2,440 states, its remedy
untried; L3 holds with `withMemoryFor`; L10 tested on trees only; the main-domain files make the
predicate primary, so question 13 is to be stated again). **Done later on 14 December** (no agent
running at the end): rulings 57 and 58 in the trial files (`3d91782`; brief private
`drafts/briefs-2026-12-14/brief-r5758.md`); the remedy of L15 in `Trial/Examples/EvalRemedy.lean`
(`ee4a3ad`; audit now 2391 declarations in `Trial`), which passes the test, the core change only
proposed; the claims audit of Checkpoint 2 with 22 corrections applied (`ef6c7ce`; private
`drafts/checkpoint-2/claims-audit.md`); an independent count for question 13 on the main domain,
which disagrees with the first (private `drafts/q13-recount/`).
**Checkpoint 2 passed, 14 December** (ruling 96): the user approved the freeze; the core
interface version 0.1 is `SafeAgents` as at `1cf89b5`; note `checkpoints/CHECKPOINT-2.md`.
**Phase A, step 1 done (15 December)**: the move of 914 reviewed declarations of the power strand
into 37 library modules (`Axiomatics/Classical`, `Models/`, `Models/Domains/`, `Power/Axioms/`),
unchanged (checked by the main session: 904 declaration blocks identical to their committed trial
texts); gate 4040 declarations in `SafeAgents.*`, 2316 in `Trial.*`; note `notes/phase-a-move.md`;
plan layout table amended (Section 7.3). Decided after the move: the four named hypotheses in
`Axiomatics/Classical`, implied by their sources but not stated exactly as there (rule 8a), stay
until Phase A replaces them (ruling 99). Next: S3P's findings on the trial
statements: **done** in four rounds (agent S3Q, `a89de42`, `82fe893`, `bb8161e` and the
commit after; `notes/phase-a-gac-ip.md`, Section 12; rulings 100 and the Applied lines after it).
Next: the proofs step by step (`notes/phase-a-gac-ip.md`, Section 9: R0 to R3, then T1 to T7).
**F4 to F6 done (15 December, agent S3L)**: F4 `logOuter_of_multipliers` in
`Axiomatics/Steps.lean`; F5 `lotteryRep_gap` (the map `T` is `gapRetract`) and F6
`replace_common_part`, with the second part of item (G), `lotteryIndep_of_replace`, in the new
`Axiomatics/Lotteries.lean`; standard axioms, the named hypotheses as arguments; the note's
Section 9 updated. All F steps are now proved. **R0 to R3 done (15 December, agent S3R)**: the
closure lemmas `prodStatic_wf`, `gadget_wf` in `Power/Axioms/Gadgets.lean` (beside the
operations; `Models/` cannot import that layer); the models R1 to R4, `GACSim` with five
instances, `gacCurve`, `gacGap` (γ_C), `gacValues` (V₀) and `LemmaV1` to `LemmaV5` in the new
`Power/Axioms/Realise.lean`; the axioms of level C are arguments; gate 4392 declarations in
`SafeAgents.*`. Departures from the note (listed in its Section 9): V4 needs no
`FindingProfileHasOne`; V5 holds for every well-formed second component. Next: T1 to T7.
**T1 done (15 December, agent S3G)**: `FirstTheoremGAC` (Proposition 1 on the Round domain)
is proved as stated, `firstTheoremGAC` in the new `Power/Axioms/FirstGAC.lean`, the claim moved
there unchanged; (C1a) unused; standard axioms. **T3 and the corrected part 2 done (15 December,
agent S3I)**: `logOuter` and `ipLogForm_of_separable` (T3), `firstTheoremIP4SRound`
(ruling 98 proved) in the new `Power/Axioms/FirstIP.lean`, the three statements moved there
unchanged; `FirstTheoremIP4S` stays in the trial (its part 2 is false on the Round domain).
**Statements of T2, T4, T7 done (agent S3S)** in the new `Trial/Power/Axioms/Counters.lean`
(`FindingIPLexCounter`, `FindingIP4SConvexCounter`, `FindingIPZEmpty`, proofs `sorry`), reviewed
by the main session (rule 37; the note's Section 9); `FindingProfileHasOne` and `FindingI6aEmpty`
proved and moved to the library. **T5 done (agent S3T)**: `PaperCSatisfies` proved, in the trial
(`Trial/Power/Axioms/PaperC.lean`; the paper's formulas stay there until Phase B), with the
gadget lemmas for T6; the continuous part of (C5a) needed an estimate of means by the Lévy
distance (`abs_expect_sub_le_of_nearLaw`). **Wave 2 done** (private briefs
`drafts/briefs-2026-12-15/brief-s3{e,x,y,z}.md` with `wave2-common.md`): T2 (agent S3X), T4
(S3Y) and T7 (S3Z) proved as stated in `Trial/Power/Axioms/Counters.lean`, with
`firstTheoremIPZ` (`FirstTheoremIPZ` holds emptily); T6 (S3E) `firstTheoremIP34E` in the new
`Trial/Power/Axioms/FirstIP34E.lean`, without `InvariantGeneratorScale`; standard axioms
throughout; (C1a) and (C6a) are not used in T2, T4, T6. So every step of the note's Section 9 is proved; the
Round candidate `FirstTheoremIP7S` (ruling 97) is still a statement, its proof open (`f610772`).
**S3N done** (private brief `brief-s3n.md`; notes only): `notes/phase-a-ip-findings.md`, the plan
of the proofs of the GAC and IP statements still `sorry` in `Trial/Power/Axioms/Findings.lean`
and of `FirstTheoremIP7S`: all hold as stated [by hand]; `ConflictC3I7Absorbing` needs Q1;
Lean steps U1 to U17 (about 2 100 lines without U16, U17). Its points 1 and 2 applied under the
standing rule (the docstring of `ConflictI7CoverageArch`; Q1 added to `ConflictC3I7Absorbing`).
Rulings 101 (level C on SemiMarkov/Tick: axioms (CD-t), (CF-t) and candidates, the nine statements
restated) and 102 (every argument's role in the docstring, retrofit `SafeAgents` then `Trial`). A proved
claim `X : Prop` gets the theorem `x` (first letter in lower case), e.g.
`firstTheoremGAC : FirstTheoremGAC`.
**Stage 3, Phase A started** (the user: "go on autonomously unless i need to decide anything").
Plan task 3.8 aligned with rulings 82 to 85 (`9a40d9b`). **Running** (private briefs
`drafts/briefs-2026-12-15/`, with `common-rules.md`): agent S3M, step 1 of Phase A, the move of
the reviewed definitions of the power strand into `SafeAgents/Models/`, `Power/Axioms`,
`Axiomatics/Classical` (specification `notes/phase-a-move.md`, then the move; Lean; the core is
frozen; stopped by container restarts on 15 December and resumed from its private
`drafts/task-s3m/PROGRESS.md`). Agent S3P is done (`24a75e8`, notes only,
`notes/phase-a-gac-ip.md`, the plan of the first necessity proofs: `FirstTheoremGAC` holds;
`FirstTheoremIP` parts 1 to 3 fail on the Round domain). Its two points answered: rulings 97
(Proposition 2 part 1 on Round: the finding, and a candidate with (I7-S), open) and 98 (part 2 on
Round: strict convexity on `[0, c]` for each capability `c < 1` that occurs). S3P's findings on
the trial statements (missing Q1 to Q3 hypotheses, level-C hypotheses, `σ.Adm` against
`ParAdm`, the docstring of `FirstTheoremIP`) wait until S3M has moved those files. Then: gate and
commit S3M; the proofs step by step (note Section 9). **Running** also, from 15 December: agent
S3F, the steps F1 to F3 and F7 of the note's Section 9 (Mathlib only), in the new file
`SafeAgents/Axiomatics/Steps.lean`: **done** (`b7d3609`, through the gate, 1628 declarations
in `SafeAgents.*`; imported by the new folder root `SafeAgents/Axiomatics.lean`). **Side project** (the user, 15 December): the project browser,
design `notes/browser-design.md` (`a679ae6`): **done** in `tools/browser/` (seven views; dumps of
`SafeAgents`, `Trial`, `Responsibility`; 17 verdict cells checked by hand; reviewed by the main
session, which fixed the hypothesis list of the declaration panel and gave the claims ledger a
role column (claim, axiom, named hypothesis); `python3 tools/browser/build.py`, output in
`tools/browser/out/`, not committed (rule 18); agent BRW, private
brief `drafts/briefs-2026-12-15/brief-browser.md`, progress `drafts/task-browser/PROGRESS.md`). Open design points: the
exchange between L and the steerability term (ruling 91, open), the CIRL example's hard rule
(ruling 88). History of the checkpoint:
**Checkpoint 2, 14 December: questions asked** (private `drafts/checkpoint-2/questions.md`). K1
to K5, K7 and K8 answered: rulings 76 (withMemoryFor and the L15 remedy into the core; **applied**,
`1f1d161`, gate 1599 / 2232 declarations), 77 (trials of tasks 2.4 and 2.11 before the freeze),
78 (domains as a type), 79 (L9 open until Stage 5), 80 (the review of part (e) stands), B5 (third
part keeps its default), 81 (K8: prove the inclusion in the domain of results for all members,
before the freeze). **Ruling 82 corrects ruling 56**: all framework results are stated on the
general domain (real durations of any law, duration 0 included). **Ruling 83**: the domain of
ruling 56 is generalised; names SemiMarkov (general), Tick (integer times, durations 0 or 1; was
"main domain", `IsMain`), Round (the paper's; was "first domain", `IsSync`); **renames applied**
(`036ee0e`). Specifications committed: `notes/semi-markov-domain.md`, `notes/assistance-games.md`
(`8b5cd29`). Answers: ruling 84 (Round ⊂ SemiMarkov for all; Round ⊂ Tick with a time in the
state; the copying by round count with metric invariance, proved before the freeze), 85 (record
generic in the law type; positive weights on SemiMarkov; both readings of T as candidates), 86
(assistance games: discounts on laws, tilted belief and posterior both candidates, test bars
delegated to the main session). **Applied**: SM2 (`6e004b9`, SemiMarkov domain, the record
generic in `D`, `Trial/Power/RoundCopy.lean`), MS2 (`c9be051`, `Trial/Measurable/`, task 2.11;
ruling 87: the wait law per whole move, κ and O derived; L4 second half passed), AG2 (`cb121ba`,
`Trial/CIRL/`, task 2.4; L1 and L3 halves passed by the bars of ruling 86 (c)); plan lines for
2.4, 2.11, L1, L3, L4. Rulings 88 (no robot optimises; assistance is soft; recorded on the main
session's initiative, the user may ask to remove it), 89 (π⁰_H's marginal on the principal follows
the robot's predictive belief) and 90 (the soft, power-constrained assistance rule: absolute
constraint on L, no passivity baseline, crisis threshold L_crit below which Q is irrelevant,
candidate axioms; agreed after discussion, "this is fine now!"). Ruling 91 (steerability as the secondary constraint: a cap on the
unpreventable mass, D_r per robot and M for the fleet, with the cells of q = 0 first,
lexicographically). **Done**: agent UPD1, `notes/updating-axioms.md` (`556e456`): 30 candidate
axioms on updating rules in six groups, 16 characterisation statements, references checked
(those not checked are marked). Its questions Q1 to Q4 (ruling 88 and updating rules defined by
an optimisation; which zero device task 2.5 formalises first; dynamic consistency for soft
rules; where belief states as PDGs sit) were answered: rulings 92 to 95. Second pass of the claims audit done, 16 corrections applied (`4a42f65`;
private `drafts/checkpoint-2/claims-audit-2.md`). **Then**: the
remaining plan lines for rulings 76 to 90 (task 2.20 and 2.1 (b) SemiMarkov lines, L9 note, the
Q13 result); a sweep of the plan for robot rules that maximise (for the checkpoint note); the
checkpoint note (private `drafts/checkpoint-2/`); last, K6 (approve the freeze). The freeze needs
the user's approval. Not started before it: the proofs of Phase A (Stage 3), by plan Section 7.1,
point 8, except those the user asked before the freeze (rulings 81, 84).

**13 December, about 10:05 UTC: a usage limit (resets 16 December, 23:00 UTC)** stopped the
agents of tasks 2.9/2.13 (phase 2: `Hierarchy.lean` with the example and `Entity.lean` compile,
untracked, copies in private `drafts/task-2.9/wip/Levels/`) and of tasks 2.5/2.6/2.10 (phase 2 had
written nothing; phase 1, `notes/mind.md`, is committed, questions C34 to C36). On the user's word
the session continues on another model; both agents were restarted at once from their briefs and
`PROGRESS.md` files. Agent commit trailers now name that model.

**Done 13 December, about 10:30 UTC: task 2.3 (the responsibility bridge)** (public
`Trial/Resp/Unfold.lean`, `Embed.lean`, `Examples.lean`, through the gate; `Unfold.lean` is in the
audit, the other two are not, since `Embed.lean` has one `sorry`, `roundTrip_renaming`, with a
proof design in private `drafts/task-2.3/PROGRESS.md`; result `notes/responsibility-bridge.md`,
Section 10; plan decision on views and bridges, "Result (task 2.3 …)"). The specification's
`embed_waypointBeforeEnd_iff` was false for a chance node with an outcome successor of probability
zero and is proved in a restricted form (note, Section 10.4). Left to do: remove the superseded
copy `TreeTarget` from `Trial/CoreSketch/Views.lean`; the entries of `NAMES.md`. Agent (4) (tasks
2.9 and 2.13) is still running; `Trial/Levels/` stays untracked until its review.

**Takeover (10 December 2026, 15:40 UTC).** The session that worked on the branch
`ccr-bf0cd22b-nf1891` (in both repositories) ran out of credits and is **not to resume** (the
user, 10 December 2026). A new session took over; it works on the branch
`claude/focused-albattani-qeqytd` in both repositories, which starts at the last commits of
`ccr-bf0cd22b-nf1891` (public `30a497f`, private `1a42023`). Nothing more is pushed to
`ccr-bf0cd22b-nf1891`. If you are the old session: stop; do not push, do not restart agents.

**Method, repeated by the user many times (ruling 46; plan rule 41): no axiom is required, kept,
dropped, wanted or chosen.** The work proves which candidates satisfy which axioms, which axioms
force which functional forms, and which axioms are incompatible. Never ask the user "which axioms
do you want / require / keep", "is this property wanted" or "which one stays", and never write
such questions into notes or briefs: state the result. Variants and readings of an axiom are
axioms of their own. Questions for the user concern models, data, scope, sources and the
definitions of candidates. The user's views on which axioms are more desirable guide the search
for candidates and are recorded as working views when the user states them; the choice of axioms
is ultimately society's, and the theory says which metrics result from each choice. Every brief
for an agent carries this rule (private `drafts/briefs-2026-12-09/brief-common.md`).

Last update: 12 December 2026, about 19:15 UTC. Stage 2 (plan Version 3, approved by the user);
tasks 2.14, 2.2, 2.8, 2.12, 2.16 and 2.1 (a) to (f) are done (2.17 measured, its remedy open); the batch that applies the model design is
complete; rulings 39 to 49 are recorded. No question to the user is open. The gate of Checkpoint
2 is the user's review of the *statements* of task 2.1 (b) to (e).

**Overnight:** a usage limit stopped all agents at about 23:00 UTC on 11 December; it reset at
03:20 UTC on 12 December, and the two check agents were resumed at 03:30 UTC.
A second usage limit stopped the three agents of part (f) and task 2.2 at about 05:00 UTC on 12
December; it reset at 08:20 UTC, and all three were resumed at 08:30 UTC.

**Part (e) of task 2.1: redone (done 11 December, about 23:00 UTC).** The user: "all these findings
should of course be formalised in lean". Private `drafts/part-e/`: every reading of an axiom is a
predicate of its own (87 readings, 9 neighbouring statements, the alternatives of two rules of
reading), no default; `Findings.lean` has 37 statements `def … : Prop` (to be proved in Phase A);
the eight files compile with `./lc.sh` (order: Common, AxiomsC, I, P, T, L, FirstTheorems,
Findings). The main session updated the passages that still called question 2 of Section 11.3 open
(withdrawn by ruling 46; questions 1 and 3 answered by rulings 41 and 43); all eight files compiled
again after that. `spec-e.md` was sent to the user (12 December, about 03:50 UTC) for the review of
the statements.

**Ruling 48 (11 December, about 22:00 UTC):** "the framework must use a fully general type of
duration law. the current world time can easily be assumed part of the state since models are
acyclic anyway." Recorded in `DECISIONS.md`; applied to plan task 2.19, `notes/model-design.md`
Sections 2.3 and 2.14, and `notes/what-belongs-where.md` (entry 48). **In the core since 12
December, about 04:30 UTC (public `da12471`),** as the core batch of Checkpoint 2, after an
independent check (private `reviews/2026-12-11-ruling48/CHECK-ruling48.md`: no statement changed for
the finite family, all 1246 declarations compared; `TimeInState` was wrong, since a fixed duration
on every move excluded every form with a sub-move, and now puts the duration on the moves that end
an event; ten corrections, all applied). The gate passes (1498 / 567 declarations); `Trial`,
`Examples`, `Audit` unchanged; cited lines of `checkpoints/CHECKPOINT-1.md` updated; declaration
browser regenerated.

**Lean (this container):** Lean 4.36.0 via elan; `lake exe cache get` done; `lake build` passes
(about 37 s); `lake build Trial` passes with 10 known `sorry` plus 28 in `Trial/Steer/` (statements of the steerability note) plus 7 in
`Trial/Aspiration/` (statements of the aspiration paper, for task 9.2) (the audit covers 864 `Trial` declarations) (GameTheoryBridge.lean:409;
Power/Sync.lean 805, 810, 817, 828, 848; Power/Operations.lean 313, 454, 463, 1483). Part (e) drafts
compile with `flock /tmp/lean.lock ./lc.sh <file>` in private `drafts/part-e/` (about 22 s). One
Lean process at a time (`flock /tmp/lean.lock`).

**Agents running (if this session is gone, restart each from its brief and its PROGRESS.md):**
(1) tasks 2.12 and 2.17: done, see below; (2) tasks 2.8 and 2.16: done, see below; (3) task 2.3 (the
responsibility bridge, both directions; ruling 49), phase 2 running since about 19:00 UTC
(`Trial/Resp/Unfold.lean`, `Embed.lean`, `Examples.lean`, left untracked for the gate); phase 1,
the specification (done): brief private
`drafts/briefs-2026-12-12/brief-resp.md` (it allows reading and building `Responsibility/`, never
editing it), output public `notes/responsibility-bridge.md` (left untracked for the main session's
review), progress private `drafts/task-2.3/PROGRESS.md`; phase 2 (the trial files `Trial/Resp/`)
is sent after the review. (4) tasks 2.9 and 2.13 (two-level models: hierarchy; an entity as a
player): the specification `notes/two-level-models.md` is reviewed and committed (`c43f8a6`;
questions D22, D23); phase 2 running since about 14:15 UTC (`Trial/Levels/Hierarchy.lean`,
`Entity.lean`, left untracked for the gate), with one change sent: `macroForm` over a class of
laws with mixture and concatenation (ruling 48), the finite family as an instance; brief private
`drafts/briefs-2026-12-12/brief-hierarchy.md`, progress private `drafts/task-2.9/PROGRESS.md`. (5) tasks 2.5, 2.6 and 2.10 (the AI player's
mind: memory and Bayes filter, model codes, an embedded AI player), phase 1, the specification:
brief private `drafts/briefs-2026-12-12/brief-mind.md`, output public `notes/mind.md` (untracked
until reviewed), progress private `drafts/task-2.5/PROGRESS.md`; phase 2 (`Trial/Mind/`) after the
review.

**Ruling 49 (12 December, about 13:20 UTC): task 2.3 with the wrapper.** The user noted that the
worlds of the responsibility library (`Responsibility/Examples/`: `Fig1`, `Climate`, `Hook`,
`Counterexamples`, …) need no rewriting once a wrapper exists, and answered "yes, add the
wrapper". Recorded in `DECISIONS.md` and `notes/what-belongs-where.md`; plan task 2.3 now also
holds the embedding tree → model (Section 5.7; C6 default), its statements (well formed; round
trip up to renaming, D7), one or two embedded library examples, and the degree of a C4 variant
over ℚ; the trial imports the real library in place of the structural copy `TreeTarget` of
`Trial/CoreSketch/Views.lean`. Reading and building `Responsibility/` is allowed (`lake build
Responsibility`, under flock); editing it is not. Under way: the specification first
(`notes/responsibility-bridge.md`, agent (3) below), then the trial (`Trial/Resp/`).

**Usage limit 12 December, about 14:20 UTC, and the weekly limit is near (the user, 18:30 UTC:
"keep pushing and updating HANDOVER very regularly").** All four agents stopped; the limit reset
at 18:20 UTC. Resumed at 18:35 UTC, in this order of priority: (3) task 2.3 spec (the user's own
request), (1) tasks 2.12/2.17, (4) tasks 2.9/2.13 phase 2. **Held back, not resumed:** (5) tasks
2.5, 2.6, 2.10 (spec; it had only read the plan and the questions, no output yet); resume it with
SendMessage when the others are done. If this session is gone: restart each agent from its brief
and its private `PROGRESS.md`; agents commit privately without pushing, so the main session pushes
the private repository after every event, and backs up untracked public outputs to private
`drafts/task-*/wip/` (never commits them publicly before review and the gate).

**Usage limit 12 December, about 09:30 UTC:** the agents of tasks 2.12/2.17 and 2.8/2.16 stopped
right after starting; the limit reset at 13:20 UTC and both were resumed at 13:25 UTC.

**Done 12 December, about 19:10 UTC: tasks 2.12 and 2.17** (public `Trial/Examples/Design.lean`,
`Trial/Examples/Grid.lean`, through the gate, both in the audit; result `notes/design-examples.md`,
Section 8): the counterexamples (a) to (d) and the three pitfalls proved (example (a) is the
step's own, the note's remark not being public); the grid of 2,440 states takes about two minutes
to check, the lookups dominate the table, and `reachableStates` does not evaluate in the kernel
(plan L15 "Result (task 2.17 …)"); the remedy (a table by rank layers or a search tree) is open.

**Task 2.3, phase 1 done (about 19:00 UTC):** the specification `notes/responsibility-bridge.md` is
reviewed and committed (`5b71bbe`); questions C33 (the waypoint flag of an embedded tree, no
default, needed at task 4.4) and D24 (a copy of `GTree.PosProb` in the trial, default);
`DECISIONS.md` Section 6 records the copies under plan rule 28. Phase 2 (`Trial/Resp/`) running.

**Done 12 December, about 13:50 UTC: tasks 2.8 and 2.16 (aspiration)** (public
`Trial/Aspiration/SetValued.lean`, `Trial/Aspiration/Rule.lean`, through the gate; specification
and result `notes/aspiration.md`): the tests of L12 and L6 pass; the test of L3 found that the
core's `GameSig.withMemory` gives every move the memory choice, so that a form with a chance draw
is well formed only with one memory, and the trial's variant restricted to a set of movers serves
(plan L3, "Result (task 2.16 …)"; a change of the core for the second batch, which the checkpoint
note reports); 7 statements left for task 9.2; question C32 (no working default, not blocking).

**Done 12 December, about 10:00 UTC: task 2.2 (steerability)** (public `Trial/Steer/Strategic.lean`,
`Trial/Steer/Sequential.lean`, through the gate; specification and result `notes/steerability.md`):
the tests of L6 and L12 pass without a core change; the strand reads nothing of
`Metrics/Goals.lean` (since task 2.18 `Models/Goals.lean` and `Power/Metrics.lean`); 28
statements of the note left as `sorry` for task 4.5; questions C30, C31.

**Done 12 December, about 08:50 UTC: part (f) of task 2.1, the shape tests** (public
`Trial/Power/Shape.lean`, through the gate; result in `notes/power-axiomatics.md`, Section 6.5):
all five pass against the core as it is; the joint recursion of decision 13 is local under two
hypotheses on the rule, and what depends on the source state is the induced rule. Task 2.1 is
done except for the user's review of the statements of (b) to (e).

**Done 12 December, about 09:00 UTC: the comparison of question 13** (private
`drafts/part-f/COMPARISON-q13.md`; sample `drafts/part-e/PredicateSample.lean`, compiled): applied
as worded, the criterion gives the type (public `notes/power-axiomatics.md`, Section 6.5; plan
Section 10, question 13); not checked independently; for the checkpoint note.

**Done 12 December, about 05:00 UTC: the gap proposals.** The independent check (private
`reviews/2026-12-10-weaker-forms/gaps/check-gaps/CHECK-gaps.md`) found no proposition wrong and
two statements wrong as written (the condition "equally many goals" in (I6-D-SG); N20 at level T,
which holds only for some inner functions), each with an exact counterexample; its 35
corrections are applied to `GAPS.md`, texts R1 to R6 are merged into the report on weaker forms,
and the public register `notes/normative-parameters.md` has the checked wording (N5, N6, N7,
N17 to N20; Section 6).

**Order of work before Checkpoint 2** (plan Section 7.4, Stage 2: "task 2.14 at the start; then task
2.1; then the other trials; task 2.18 last"): part (f) of task 2.1 (the shape tests of Section 6.2
and the report that compares the two representations of the domain; its specification is
`notes/power-axiomatics.md`, Section 6.5, written 12 December; the Lean file `Trial/Power/Shape.lean`
and the comparison are being done by two agents); the other trials of Stage 2,
tasks 2.2 to 2.13 and 2.15 to 2.17, each a step under plan Section 8.7 (specification first; open
points with a working default may start); then the batch move of task 2.18; question 13 (predicate
or type for domains; decided by its criterion, which compares parts (c) to (e)); a claims audit
(rule 34); the checkpoint note (it proposes to move what remains of B3, the optional exact module,
to the examples of Stage 3; `notes/questions.md`, B3, status of 11 December); the user's review of
the statements and approval of the freeze.

**Done since the takeover (10 to 12 December):** ruling 44 (weaker forms of the failed axioms:
private report, checked independently, sent; plan task 3.11; `notes/normative-parameters.md`,
Section 3a); the note on normative parameters; catalogue parts AG, FC and IT, each checked
independently with all corrections applied (private `ca24d01`, `fc0f05a`, `7af1fdf`, `030dd24`;
public registers `6d68bcc`, `e7e6fc9`; Theorem S now has the hypothesis that a free binary choice
differs from no choice; IT-28, IT-6, FC-7, B-27, FC-24, L0, L4, IT-25 corrected); the datum at a cut
in the other orders (private part AG, Section 4.8, Proposition E′; spec Sections 6.6 and 6.7);
**ruling 47** (no sequential composition in the composition axioms; serial product rejected; the
independent parallel evolution; the synchronous product as its sampling at ticks), recorded and
applied, its results (private report on weaker forms, Section 2.10) checked independently with all
16 corrections applied (private `7ff90a5`; public `45c0f46`). All reports and corrected parts were
sent to the user. The hourly scheduled check-in (`trig_01JV2N5RXe5dEhruy59FE5FU`) is still active:
deleting it was refused by the session's permission check, so it is left to the user; when it fires
with nothing to do, the answer is one line. (Times in this file before 20:50 UTC on 10 December were
corrected from the commit times.)

## 1. What this project is

A Lean 4 / Mathlib library (root namespace `SafeAgents`) giving one formal framework for EMPO
human-power metrics, steerability, responsibility, assistance games and world-model updating.
The governing document is `plan.md` (kept up to date; read Sections 1 to 4 first). The register of
decisions is Section 6 of the plan and, from Checkpoint 0 on, `DECISIONS.md`.

## 2. Repositories

| Repository | Visibility | Role | Access needed |
|---|---|---|---|
| `mensch72/lean_safe_agent_design` | public | this repository: the framework | push |
| `mensch72/-claude-sandbox` | private | private storage across sessions: unpublished literature, agents' raw reports | push |
| `mensch72/responsibility_theory` | private | the original of the responsibility library; frozen at `3b9918d` since 3 December 2026, its Lean sources now live here as `Responsibility/` | none (do not touch) |
| `elazarg/GameTheory` | public | external game-theory library (Lean `v4.36.0`), to stay compatible with | read (anonymous clone) |
| `RuizSerra/revealing-goals` | public | source of the copied library `RevealingGoals/` (branch `lean-v2`, commit `56efe0f`; MIT licence) | read (anonymous clone) |
| `mensch72/chatlog` | — | passive chat log, written by a hook; ignore it | none |

Working branch of this repository: `claude/focused-albattani-qeqytd` (since the takeover of 10
December 2026; it continues `ccr-bf0cd22b-nf1891`, which continued `claude/sweet-gates-o2r9qv`).
In the private repository `main` is the storage branch (the user's decision, 3 December 2026).
**It is out of date:** it was last fast-forwarded on 3 December 2026, and since then all private
work is on the session branches of the private repository (`ccr-bf0cd22b-nf1891` until the
takeover, now `claude/focused-albattani-qeqytd`), because a session may push to its assigned
branch only. Whoever takes over reads the private material from the newest of these branches;
bringing `main` up to date is a fast-forward and needs the user's word. A new session may be
assigned another branch name; then start that branch from the latest one (now
`claude/focused-albattani-qeqytd`).

Pull requests: #1 (Checkpoint 0) and #2 (Checkpoint 1; merged by the user on 3 December 2026, at
commit `e9b5356`) are merged into `claude/sweet-gates-o2r9qv`, the default branch. The working
branch was then restarted from the default branch; it holds the commits made since the merge (plan
Version 3, the notes on the axiomatics, the copy `RevealingGoals/`). They are in no pull request:
the next one is opened at Checkpoint 2, from `claude/focused-albattani-qeqytd`.

## 3. Setting up a fresh container

```bash
# Lean toolchain manager (the toolchain itself is fetched on first use)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd lean_safe_agent_design
lake exe cache get      # prebuilt Mathlib, about 7 GB, 10 to 15 minutes
lake build              # the main library
```

Lake also fetches GameTheory (`elazarg/GameTheory`, pinned at the tag `v4.36.0`) and its dependency
on first use; the default build compiles nothing of them. `lake build Trial` compiles the 23 modules
of GameTheory that the trial bridge imports (about 30 s).

Unpublished background material is not in this public repository. Restore it from the private
repository (see `literature/README.md` for what belongs where):

```bash
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The paths are listed in `.gitignore`; never commit them here.

## 4. What the user has decided (beyond the plan as first written)

- Repository: `mensch72/lean_safe_agent_design`, public, Apache 2.0, root namespace `SafeAgents`.
- No continuous integration (too slow and too expensive).
- Pull requests only at checkpoints; frequent automatic reviews must be avoided. Between checkpoints,
  push to the working branch without a pull request.
- `plan.md` is a living document: keep it up to date.
- Goals: both reach-type goals (sets of states, as in the EMPO paper) and waypoint-sequence goals
  are supported from the start.
- Rank: the only condition is r(x′) < r(x) for the state x′ after a move from x; pre-event states
  need no rank. The purpose of the rank is finiteness.
- Ambiguity agent in the finite layer: an ordinary mover with finitely many actions, each selecting
  one distribution.
- Goal weights (the measure on goal labels induced by Ψ): a general weight function into the
  field K from the start, not only the uniform one.
- Time box for Stage 0: 12 hours. Stop at Checkpoint 0 for the user's approval.
- Maturity of the materials: only the responsibility material and the ADT 2026 version of the EMPO
  paper are mature and must not be changed without very good reason. Everything else (plan, design
  document, notes, drafts) must be made to fit together consistently; that is part of this project.
- Proposed amendment of the EMPO scales ("probably"): a factor 1/ζ in front of I_h(s), 1/ξ in
  front of P(s), and 1/(ηρ) in front of L(s_t).
- Decided at or after Checkpoint 0 (3 December 2026): ambiguity is resolved per true state
  (`AmbiguityObservesState`); the responsibility library lives here as the Lake library
  `Responsibility` (never touch the original repository); the notes are public; decision 15 and
  rule 8a (characterisations are a main activity; established theorems that Mathlib lacks enter
  as named hypotheses in Mathlib form, never as `axiom`); `EventGameForm` carries no payoffs
  (`Criteria` is planned); L4: ρ = 1 is the default; the characterisation of the steerability
  aggregate (C14) is to be proved.
- Decided at Checkpoint 1 (3 December 2026), all recorded in the plan and notes:
  - Coarse levels of a hierarchy may be continuous too; for EMPO, humans are modelled only by
    goal-conditioned policies from information states to action distributions; a human's own world
    model is optional (plan Section 5.10).
  - Every single-level model contains all of its level's players (decision 14). Question B4 is
    reformulated: which events enter a trajectory goal's event sequence. No new parameter (such as
    per-human waypoint flags) may be introduced, since trajectory goals were introduced to remove
    one; the answer is to follow from axioms (the user's intuition: recursive computability forces
    every event to enter). The freeze of decision 1 is postponed to Stage 3.
  - All formulas are to be derived via characterisations from axioms; no formula of the count
    (unequal step lengths, weights of states, humans, actions) is fixed before that. The user's
    draft on weighted metrics is in private storage (`drafts/weighted-metrics.md`), a draft, not
    a decision.
  - Workflow for characterisations (plan task 3.8, modelled on the responsibility work; the prompt
    log of that work is in private storage, `drafts/responsibility-session-prompt-log.pdf`): an
    abstract object with named operations; an axiom glossary; a loop driven by the user's
    questions, with prototype checks (p✓/p✗) before Lean; candidate formulas as rows of a verdict
    matrix; the user decides; fallback: impossibilities and a Pareto front.
  - Starting point: the EMPO paper's own setting and characterisations; then, on tree-shaped games
    with singleton goals, derive the trajectory-goal form (the count) from the same axioms, with
    the "greedy human policy" (aiming at the next state on the path) as a hypothesis; generalise
    that form first; the general goal-set version afterwards (`notes/power-axiomatics.md`).
  - Before the bridge step G0: axioms that select the paper's pragmatic GAC choice f = id,
    F = γ_h · id. Candidates (CF), (CR), (CD), and within-step multiplicativity as a replacement
    for (CF) (gives p^a; the user conjectures higher-level axioms fix a = 1).
  - Finding (to become an impossibility theorem): with within-step multiplicativity, (I7) on
    one-shot synchronous products forces γ_h = 1, against (C3). The published proof of the IP
    proposition assumes GAC(g¹ × g²) = GAC(g¹) GAC(g²), which fails for three reasons (question E2
    in `notes/questions.md`). The user's working view: keep (C3) over (I7) (reason: with
    γ_h^ζ > γ_r the robot would commit to everything at time zero); look for a weakened (I7)
    (undiscounted, or over sequential composition; the sequential composition was ruled out on
    11 December 2026, ruling 47).
- Plan Version 3 (3 December 2026; plan Section 1.6), written after a day on which code was begun
  before its design was settled:
  - **Axioms first, formulas later** (decision 16). Stage 3 has Phase A (tasks 3.8, 3.4, 3.5: what
    the axioms imply) and Phase B (tasks 3.1, 3.2, 3.3, 3.6, 3.7, 3.9, 3.10: formulas and their
    consequences). Task 2.1 defines no metric formula: it is the trial of the statements of Phase A
    (the data, the first domain, the abstract objects, the operations, the 35 axioms, the first
    theorem statements). The paper is the source: no restating it in notes.
  - **Domains** (decision 16; the user's idea, from social choice theory): every axiom and every
    characterisation names its class of models. The paper's setting is the first domain, a class of
    event game forms with their goal and policy data, not a type beside the core. Its Lean
    representation (a predicate, or a type with an interpretation map) is written both ways in the
    trial of task 2.1; the user left the choice to the project, which makes it at Checkpoint 2 by
    the criterion of question 13 of plan Section 10 (least code beyond the mathematical statements;
    on a tie the predicate) and reports it in the checkpoint note.
  - **Withdrawn**: the claim that Phase A needs no core and may begin before Stage 2 ends. All of
    Stage 3 starts after Checkpoint 2.
  - **Libraries** (decision 17; the user's answers to questions 11 and 12, 3 December 2026): the
    core `Core/`, which keeps the event game form; `Models/` for every other type of model and the
    model-like data (goals, the humans' policy models, domains, operations on models; planned:
    `Models/Sync`, `Models/EFG`, `Models/Macro`, `Models/Hierarchy`, `Models/Agents`,
    `Models/Flows`); the strand libraries `Power`, `Steerability`, `CIRL` next to
    `Responsibility`, each with `Axioms` and `Metrics`. All are folders of the one Lake library
    `SafeAgents`. Files move only in the batch of task 2.18 (one existing file:
    `Metrics/Goals.lean`, split into `Models/Goals.lean` and `Power/Metrics.lean`).
  - **Step protocol** (plan Section 8.7, rules 35 to 40): specification before code; open points are
    asked, not assumed; statements before proofs; nothing that does not compile enters the
    repository (drafts stay outside it, in private storage if they must survive); one step at a
    time; a change of the plan is one recorded batch.
  - Scalars as decision 15 says: the generic field wherever possible, ℝ only for necessity. Order of
    the levels: GAC, IP, PP, TP, LP. The channel-capacity measure is always `KlyubinEmpowerment`.
  - The goal-revelation development (Ruiz-Serra, Gavenčiak, Heitzig; MIT licence) is copied as the
    Lake library `RevealingGoals/` (plan task 3.10 (a); credit in `RevealingGoals/README.md` and
    `NOTICE`). It builds unchanged, outside the default build; `lake build AuditRevealingGoals`
    audits its axioms.
  - **No Lean work on the axiomatics before Stage 2 has begun**, and then only as task 2.1 with its
    specification agreed (rule 35). A file written too early, `Power/Axioms/Setting.lean`, was
    removed.
- Working mode (revised 3 December 2026, for cost): main session on a mid-priced model at high
  effort; no multi-agent workflows by default; single agents for well-scoped tasks (one per task,
  not panels), cheaper models for reading, merging and consistency checks; workflows only where
  the user asks or an independent check pays. Push often; maintain this file.

## 5. State of the work

**Now.** Stage 2 (trial definitions; plan Section 7.4). Checkpoint 1 is approved (the user merged PR
#2 on 3 December 2026), and so is plan Version 3, with the user's answers to questions 11 to 13 of
plan Section 10 (same day). Commits that change Lean go through `scripts/gate.sh`.

**The batch that applies the user's rulings of 3 to 10 December 2026 is complete** (10 December
2026): the core, the trial library, the plan and the registers follow `notes/model-design.md`. The
paragraphs below up to Section 6 are the log of Stage 2 before the batch and name data that are
gone (`PowerData`, the goal-averaging measure); the entry of 10 December 2026 at the end of this
file says what the batch did, what it found and what waits for the user, and plan Section 1.6 has
the same in short.

Task 2.14 (the trial bridge into GameTheory) is done: `Trial/GameTheoryBridge.lean` compiles a
well-formed real game form into GameTheory's `FOSG.Game`, with every proof field of GameTheory's
structures proved and one statement (the law of the state, `toFOSG_stateLaw`) left as `sorry`.
Result for the core: L3, L4 and L7 need no change. The file's header lists the changes to the sketch
data, the awkward spots (for the note of Checkpoint 2) and the declarations of GameTheory it uses
(for the message to the maintainer, which question B7 postpones until a bridge theorem is planned).
GameTheory is a Lake requirement since this task, pinned at its tag `v4.36.0`.

Task 2.1 (a) (the data that the power metrics read) is done: `Trial/Power/Data.lean`, specified in
Section 6.1 of `notes/power-axiomatics.md`; no `sorry`. It has the record `PowerData` (humans, AI
players, goal labels, goal weights, goal-averaging measure, weight on the states, goal-conditioned
policies), its laws, the flat case, and Assumption A of the trajectory-power note as
`EventGameForm.LandingBound`. Two awkward spots for the note of Checkpoint 2, both in the file's
header: the goal-averaging measure is indexed by the state while a profile reads the information
state (`PowerData.AvgReadsInfo`); and Assumption A at waypoint moves is stronger than the note's
form where an event has several sub-moves (question E12).

Task 2.1 (b) (the first domain in both representations) is done: `Trial/Power/Waypoints.lean` (the
kernel of the waypoint chain, `nextWaypointAt`; no `sorry`) and `Trial/Power/Sync.lean`, specified
in Section 6.2 of `notes/power-axiomatics.md`. As a type: the paper's stochastic game form
`SyncForm`, the model `SyncModel`, and the interpretation `SyncForm.toGame`, `toProfile`,
`SyncModel.toPowerData`. As a predicate: `IsSync G D r stage`. Six statements are `sorry` and
wait for Stage 3 (task 3.1): well-formedness of the image, the image lies in the domain, and the
correspondence of the waypoint chains (`SyncForm.toGame_nextWaypointAt`); tests by evaluation with
one and with two humans support them. Part (a) was corrected in this step: `PowerData.WF` now asks
legality of the human's own part of a goal-conditioned policy (`Profile.IsPolicyFor`). The awkward
spots are in the header of `Trial/Power/Sync.lean`. The user reviews the statements of parts (b) to
(e) before Checkpoint 2.

Task 2.1 (c) (the abstract objects) is done: `Trial/Power/Objects.lean`, specified in Section 6.3 of
`notes/power-axiomatics.md`; types only, no formula, no statement, no `sorry`. Each level (GAC, IP,
PP, TP, LP) and the trajectory count is a structure with one field `val`, twice: on the models of
the first domain as a type (`SyncGACObject` and five more; the paper's arguments), and on event game
forms with the data of part (a) (`GACObject` and five more). The second list is at once the
signatures for event game forms in general and the objects of the first domain as a predicate: an
object is defined on all event game forms with data, and an axiom for a domain speaks about the
members only. `LPObject` takes the policy model and the path-law profile separately (decision 13),
and `CountObject` takes an aiming map; no object takes a rate. Part (b) was amended in this step
(Section 6.3 says why): `SyncForm` carries no time data, and the laws `SyncForm.WF` and
`SyncModel.WF` need no decidable equality (`SyncForm.JointAction` is a proposition;
`SyncForm.okPrefix_iff`, proved, ties it to the Boolean check). For part (e): the predicate needs
the definitions that fix the path-law profile and the aiming map in the first domain; they are
stated there.

**The user's ruling on the discount factor (3 December 2026; recorded in Section 6.3 of the note).**
A discount factor is a parameter that may or may not occur in a power metric; it is neither a datum
of a model nor a parameter of the domain, and the same holds for the occupation mass of one step.
Part (c) had made both parameters of the domain; this is undone. The predicate is `IsSync G D r
stage` and `InSyncDomain G D`, with no clause on discount weights or occupation: these fields of an
event game form are data that the first domain does not constrain. `SyncForm.toGame F factor mass`
keeps its two arguments as the time model that the interpretation gives the image (they matter only
for the embedding theorem of task 3.1). In part (d), `IsSync.prod_nextWaypointAt` is stated for a
rate at which neither component is discounted, and the discount weights and the occupation of
`EventGameForm.syncProd` are those of the first component by an arbitrary choice. `IsSync` now
implies neither `EventGameForm.InstantSubmoves` nor `EventGameForm.WaypointBeforeEnd`. Open for part
(e): how an axiom or candidate with a discount parameter is written on the predicate representation,
where the discount weights are unconstrained (Section 6.3, "Open after the ruling").

Task 2.1 (d) (the operations on models) is done: `Trial/Power/Operations.lean`, specified in Section
6.4 of `notes/power-axiomatics.md`. On a `SyncModel`: `addGoal`, `addHuman` (a bystander), `delay`,
`prod`. On an event game form with data: `PowerData.addGoal` and the product (`GameSig.prod`,
`EventGameForm.syncProd`, `PowerData.prod`). Proved: `SyncModel.addGoal_wf`, `delay_form_wf`, and
`delay_not_wf`, which says that a delay (the example in the footnote of (I6)) leads out of the first
domain, because the new state lies in no goal. Seven statements are `sorry` and wait for Stage 3
(task 3.8 (b)): the closure statements of `addHuman` and of the product in both representations, and
the two independence statements. The product is a partial operation (the user's ruling, 3 December
2026, which answers the added paragraph of question E2: "we only consider products with the same
time horizon"). Its definitions are total and unchanged. A time horizon is a predicate in both
representations, `SyncForm.HasHorizon F T` and `EventGameForm.HasHorizon G stage T`; proved in both:
the product of two models with horizons has the smaller horizon, and equal horizons are kept along a
play (`SyncModel.prod_hasHorizon`, `prod_horizon_eq`, `prod_terminal_eq`; `IsSync.prod_hasHorizon`,
`IsSync.prod_horizon_eq`). The axioms (I7), (P8), (T8), (L5) of part (e) carry the hypothesis that
the horizons agree; "one-shot" in (T8) and (L5) is horizon 1. The other operations of the printed
axioms (transfers, discounting all capabilities alike, prepending, swapping) act on value profiles;
no operation is defined for (T4). The header of the file counts the product in both representations:
2 definitions and 13 lines as a type, 5 definitions and 38 lines as a predicate. **Found, still
open:** `IsSync` does not imply `EventGameForm.WaypointBeforeEnd` (a state inside a round may have
no draw); the sentence of Section 6.2 that said so is corrected, and whether the predicate should
ask it is open (Section 6.4, result).

Stage 1 (the finite core; plan Section 7.4, tasks 1.1 to 1.12) is finished up to Checkpoint 1:
`checkpoints/CHECKPOINT-1.md` maps each task to its Lean declarations, records the claims audit
(rule 34, done by an independent reader; scopes corrected) and the questions for the user.
Checks at the checkpoint: full build, `lake build Trial Audit` (1,334 constants of the `SafeAgents`
modules, standard axioms only), `scripts/audit.sh`, `scripts/check_cites.py` (69 citations).

Open questions at Checkpoint 1: B3 (default: cyclic examples by an event cut with the proved
bounds) and B8 (default: offer game-free lemmas to Mathlib in one batch after the checkpoint) stand
unless the user objects; B4 is reformulated and left to the axiomatics (above).

Left for later stages by the plan: the parts of the trajectory-power note's Propositions 18 and 20
that need the discounted hitting function (Stage 3); the set-valued instance (task 2.8); checkers
for `PerfectRecall`, `TreeShaped`, `InstantSubmoves`, `WaypointBeforeEnd`.

Lean 4.36 / Mathlib notes from Stage 1: `if_pos`/`if_neg` are deprecated (use
`simp only [h, ↓reduceIte]`); `push_neg` is deprecated (use
`simp only [not_exists, not_and, ne_eq, not_not]`); `omit [...] in` goes before the docstring;
`decide +kernel` for examples over ℚ; lists built with `mergeSort` cannot be decided (use the
theorems); lines at most 100 characters (count characters, not bytes).

Stage 0 (set-up and representation choices) is finished; its record follows.

Done (public repository):

- `plan.md` Version 2: corrected from the register of discrepancies, the rulings of the project lead
  and the round-2 core design. Markers in the text: "(default; question …)", "Amendment (approved at
  Checkpoint 0, 3 December 2026; …)" (all 14 approved), "Open (…)". Section 1.5 explains them.
- `DECISIONS.md`: the long form of the representation choices L1 to L7 and L10 to L16.
- `NAMES.md`: terms, symbols and the map from literature names to Lean names.
- `SafeAgents/`: the main library. Since Stage 1 it holds the compiled core sketch of Stage 0
  (`Core/Dist`, `Core/Linear`, `Core/Eval`, `Core/Fin`, `Metrics/Goals`, `Bridges/Mathlib`,
  `Examples/Toy`; since task 2.18 `Metrics/Goals` is split into `Models/Goals` and
  `Power/Metrics`); `lake build`. The tree view stays in `Trial/CoreSketch/Views.lean` until task
  2.3 (`lake build Trial`).
- Tooling: `scripts/check.sh`, `scripts/audit.sh` (textual), `lake build Audit` (semantic axiom
  audit of `SafeAgents` and of the sketch), `scripts/check_sources.py` (import rules,
  reachability), `scripts/check_cites.py`, `tools/browser/`.
- `checkpoints/CHECKPOINT-0.md`: the checkpoint note with the questions for the user.

Done (private repository, `lean_safe_agent_design/stage0/`): the sixteen verified reports, the
draft notes, the design competition (proposals, judges, round 1, carrier experiments, round 2,
independent checks `design/judge3/FINAL-CHECK.md` and `design/final/FINAL-CHECK.md`), the plan
revision (`planrev/`: ten parts, change logs, rulings R1 to R12), all agent transcripts and task
outputs (`agent-logs/`, inventory in `agent-logs/INVENTORY.md`).

The notes (`notes/*.md`) are public since the answer to question A4 (3 December 2026).

Next: the recorded batch of `notes/what-belongs-where.md` (its Section 8). That note is the review
of 3 December 2026, made at the user's request, of what belongs to the world model, to the model of
the agents, to a metric and to a preference model; it records the user's rulings of that day (no
discount weights in an event game form; discount factors are parameters of metrics only; goal
integration with a measure that is not a probability; the behaviour primitives π_{−h}(g_h) and π_H
in place of goal averaging; products only for equal time horizons; no "instance" for a specific
model), the proposed designs for time and for behaviour, and the passages found. The four questions
B9 to B12 of `notes/questions.md` (the goal measure; Ψ and p₀; whether joint policies may be
correlated; who the "non-robot agents" are) are answered (4 December 2026), and the user added
rulings 8 to 11 on that day (the types of goals are common to the strand libraries; goal sets,
relevant humans, beliefs about behaviour and decision procedures are per robot; a metric may read
a whole hierarchy; models of partial scope must be natively possible, which overtakes the working
default of question C22). The batch now waits for the user's review of its specification,
`notes/model-design.md` (Sections 0 to 7 the design, Section 8 the batch file by file and in order,
Section 9 the open technical choices with recommendations and what is not settled). Nothing of the
specification is applied: no Lean file and no decision text is changed. The batch changes the plan,
the registers, `SafeAgents/Core/Fin.lean` with the files that depend on it, and the trial files of
`Trial/Power/`; of the review's batch only one item is applied, the wording ruling on "instance",
which depends on none of the four questions: a specific model is called a model or an example, a
set of models a class of models or a domain (plan Section 4.7), and the planned module
`Models/Instances` is `Models/Flows`. Part (d) of task 2.1 is closed (commit `520b97e`).

After the batch: part (e) of task 2.1 (the paper's 35 axioms as predicates on the abstract objects
and the domain; Q1 to Q3 as named hypotheses; the statements of the first theorems: the form of GAC
from (C1) to (C6), necessity at the IP level, the conflict of (C3) and (I7)), as a step under the
protocol of plan Section 8.7: first its specification in Section 6 of `notes/power-axiomatics.md`,
then its file in `Trial/Power/`. Section 6.4 of that note says which axioms apply an operation to a
model and which speak about value profiles; for the latter, part (e) states the realisation
questions. Then the report that compares the two representations of the domain, part (f), the other
trials of Stage 2, and task 2.18 last. Open axiomatics items are listed in
`notes/power-axiomatics.md`.

## 6. Where intermediate results are

Everything is pushed. A fresh container restores the working state with:

```bash
ln -s "$PWD/../-claude-sandbox/lean_safe_agent_design/stage0" /home/user/stage0
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The notes are in this public repository; the private repository keeps drafts in
`lean_safe_agent_design/drafts/`.

The agents' prompts and paths refer to `/home/user/stage0/`, hence the link.

## 7. Rules that are easy to forget

- No axiom is required, kept, dropped, wanted or chosen (ruling 46; plan rule 41; see the top of
  this file). The user has had to repeat this many times; do not make them repeat it again.
- Defects with a proper repair (the user, 15 December 2026: "in similar cases, always repair
  things properly immediately without asking"): a drafting slip, a statement that holds only
  emptily by mistake, a missing hypothesis that the plan or a ruling already settles, and the like
  are repaired at once and reported afterwards; ask only where the repair is a genuine choice that
  no rule, ruling or the plan settles.
- `notes/normative-parameters.md` (the user, 10 December 2026): whenever a theorem, or a result
  on paper, proves a functional form that leaves a parameter, a function or another normative
  choice free, update its row in the same commit, naming the theorem and its status.
- Never touch `responsibility_theory`; the live copy of the library is `Responsibility/` here
  (plan Section 8.6). Build it with `lake build Responsibility`, one Lean process at a time.
- One Lean build at a time; memory is 15 GB (plan Section 8.2); `LEAN_NUM_THREADS=2`.
- Run the citation check as `python3 scripts/check_cites.py --lib SafeAgents --lib Trial`: the
  notes cite namespaces of trial files (`SafeAgents.CIRL`, `SafeAgents.Mind`, …), which an index
  of `SafeAgents` alone reports as unknown (20 false problems on 14 December 2026).
- Commit Lean changes only through `scripts/gate.sh` (full build, `Trial`, `Audit`, textual
  audit): `scripts/gate.sh && git add … && git commit …`. A pushed commit once broke the build
  because `&&` after a pipeline without `pipefail` always succeeds.
- Single files: `scripts/check.sh <file>` after building its imports.
- Do not fix a formula or a decision the user has left open; write it as "Open" and ask. Private
  material (unpublished papers, the user's drafts) goes only to the private repository.
- Pull requests only at checkpoints, and only when the user asks.
- No model identifiers in repository files; British spelling; brief and precise text.
- The user, 10 December 2026: "when you resume, make sure you always push and keep the HANDOVER.md
  up to date frequently so that a different account can take over at any time." So: commit and push
  after every unit of work, in both repositories, and at least every 15 minutes during work (ruling
  113); write the state of a running task into this file (and, for private work, into a
  `PROGRESS.md` beside it) before starting anything long; never leave results only in a session. A
  background agent of one account cannot be resumed by another: its brief and its progress file must
  suffice to start a new one.

**Addition of 4 December 2026, later: Version 2 of the specification.** `notes/model-design.md` is
now Version 2 and replaces what Section 5 above says about its layout: Sections 0 to 9 are the
design, Section 10 the batch, Section 11 the open technical choices and three questions that only
the user can answer, Section 12 the list of what changed, finding by finding. It follows rulings 1
to 22 of `notes/what-belongs-where.md` and the three independent checks of Version 1 (mathematics,
Lean, conformance; saved in private storage, `reviews/2026-12-04-model-design/`). Every Lean
snippet of Version 2 compiles in the scratch files `lean-scratch-v2/` of that folder, which build
on the Lean reviewer's port in `lean-scratch/` (compile with `lc.sh` there; nothing of it is in
this repository). `notes/model-families.md` has a new Section 6. The batch is not started
(ruling 14): the user reviews Version 2 first.

**Addition of 4 December 2026, later still: Version 2.1 of the specification.**
`notes/model-design.md` is now Version 2.1. It follows rulings 1 to 25 and takes up the two
independent checks of Version 2 (conformance, mathematics; saved in the same private folder).
Section 11 has the open technical choices (items 16 to 20 are new), the readings, what is not
settled, and one question and two readings for the user; Section 12 lists what changed since
Version 1, and the new Section 13 what changed since Version 2. The scratch files gained
`V21Sync` and `V21More`; the scripts of this version are in the private folder `v2-scripts/`.
`notes/model-families.md` has two new sections: two models neither of which contains the other
(Section 7), and "consistent" and "contained" datum by datum (Section 8). Version 2.1 has not
been checked independently. The batch is not started (ruling 14).

**Addition of 5 December 2026: Version 2.2 of the specification, and a summary.**
`notes/model-design.md` is now Version 2.2. It follows rulings 1 to 31 and takes up the check of
Version 2.1 (decisions G1 to G8 of the main session). New are Section 8.7 (the truncation and
refinement axioms, proposed, with the theorem that the candidate metric satisfies truncation
exactly when ρ ∈ {0, 1}, or γ_r = 0), Section 8.8 (where the note fixes how a metric behaves, and
of what kind each place is) and Section 14 (what changed since Version 2.1). Numbers at blind
spots are now the candidates' (ruling 30), discounting is a rule of each metric (ruling 27), and
whom a metric counts is part of each candidate (ruling 28). `notes/model-design-summary.md` is a
short summary for reading first, with the mathematics in LaTeX. The scratch files and the new
scripts `truncation_rho.py` and `splice_flags.py` are in the private folder. Version 2.2 has not
been checked independently. The batch is not started (ruling 14).

**Addition of 5 December 2026: Version 2.3 of the specification.** `notes/model-design.md` is
now Version 2.3; it takes up the independent check of Version 2.2 and of the summary (decisions
K1 to K10 of the main session; Section 15). Across a boundary, equation (1) reads the value
below the target, B, which is now in the continuation datum (the first domain needs only C); the
data at blind spots are given for each human and goal; the humans whose power counts are again
an argument of the aggregating metrics (ruling 12), with the population rules (A), (B), (C)
acting within it as a reading; the rate rule of a metric is the same in all models of a modeller
(ruling 20 (ii)); "uncorrelated at the draws" is asked only for the aims of relevant humans; the
table of Section 8.8 is complete. The summary is rewritten (about 2000 words). Version 2.3 has
not been checked independently. The batch is not started (ruling 14).

**Addition of 6 December 2026: the introduction to the specification.**
`notes/model-design-summary.md` is now an introduction for readers new to the project (ruling 31
(b), superseded as to length and audience), rewritten from scratch and then revised after two
independent checks of it, a test with a newcomer's eyes and a conformance check against the
rulings. It states the principles of ruling 32 (P1, P2, P3 and P8 ruled; the others proposed;
which parts of plan design principles 1, 3, 4 and 7 stand), adds the explanations the test asked
for (event-driven time, correlated choices by hidden sub-moves, the apparent circle between
equations (4) and (5), the convention that goals count at waypoints) and corrects what the
conformance check found; the corrections that concern `notes/model-design.md` are in commit
`471ee31`. A third pass after a second test with a newcomer's eyes opens with what is settled
and what is open, states the principles in plain lines, leaves unmarked what is decided and
gathers the rulings in one table at the end, gives each name and symbol one meaning, completes
the running example and removes duplication. It has about 14 800 words. The batch is not
started (ruling 14).

**Addition of 6 December 2026, later: the introduction as a whitepaper.** At the user's request
("self-contained and well-structured, like a whitepaper"), `notes/model-design-summary.md` was
rewritten from scratch once more: nothing is used before it is explained, results come only in
Section 10 after the concepts they need, the paper's equations (1) to (5) are stated early on the
running example in the paper's own setting, every section ends with a Status paragraph in the
words defined in Section 1.5, and ruling numbers appear only in Appendix C. It was drafted in the
private folder, tested twice by readers who saw only the draft, checked twice for conformance
with the rulings, the specification and the plan (all numbers recomputed independently), and
revised after each round. The checks also corrected `notes/model-design.md` Section 8.7 (the
hypotheses under which the policy (5) fails truncation; commits `e3eb057`, `e4b16dd`) and its
header (the changes of Version 2.3 were checked; later edits were not). The main text has about
11 000 words, the appendices about 4 000. By ruling 33 the abstract and the introduction state no
results. Unlike the other notes, it has one line per paragraph and list item (no wrapping at 100
characters), since some Markdown viewers show every newline as a line break, and display maths
between `$$` lines, as in its earlier versions. The batch started on 9 December 2026 (ruling 37;
see the last addition below).

**Addition of 7 December 2026: continuous laws of motion (ruling 34).** The user asked which
kinds of dynamical laws continuous models should allow. Decided: the core reads continuous
dynamics only through the pre-event kernel κ and an occupation kernel without a rate, on standard
Borel spaces, under named properties; piecewise-deterministic Markov processes (ordinary
differential equations between events, with intensities, guards and jumps) are the only class
built for now; stochastic differential equations are admitted as assumed kernels without a
construction (the pinned Mathlib has no stochastic integral); partial differential equations
enter by spatial discretisation. `notes/model-design.md` Section 2.13 records the design, with the
proposed form of the properties, what is open, and the plan passages the batch changes (one row
in Section 10.2); it has not been checked independently. The introduction has a paragraph on
continuous models at the end of its Section 4.

**Addition of 7 December 2026, later: aspiration-based rules placed (ruling 35).** The user
noticed that the aspiration-based rules (plan test case 2) were missing from the specification
and the introduction. `notes/model-design.md` Section 7.5 now says how they fit: a decision rule
of one robot; evaluation metrics as metrics with their own discounting; the current aspiration
held beside the robot's models, the rule's policy a state policy of the model unfolded into
histories (proposal); sets at blind spots (proposal); open for unknown present state, ambiguity
and continuous models. Active inference is noted as a way of filling the record's behaviour given
a goal. The introduction names both test cases in Section 1.2 and has a paragraph in Section 7.
Not checked independently.

**Addition of 9 December 2026: orders of aggregation (ruling 36).** The user asked for types of
the orders in which each human's power is first aggregated over time and trajectories and only
then across humans, to tell a human trading their own future power for present power from a
trade of a later cohort's power for the present cohort's. `notes/model-design.md` Section 6.7
names the three orders, (h t u) of the paper, (t h u) and (t u h), with the welfare literature
(complete lives against simultaneous segments; ex ante against ex post), shows that the paper's
order cannot tell the two trades apart, that all orders are one double sum when the exponents on
the sums are 1, and that (t u h) tells the trades apart when it treats lives non-linearly
(computed); it answers the user's question on refinement of the time step (more modular, not
more consistent) and notes births and deaths as open. Section 8.1 adds four objects per human
(`ITPObject`, `ILPObject` and their Sync versions), compiled in the private scratch layer
`V3Orders`. The introduction has a paragraph in its Section 8. Not checked independently.

**Addition of 9 December 2026: the batch starts (ruling 37).** The user asked to start the
implementation now, in parallel, "but very carefully so that we don't lock in things we might
later regret". The batch of `notes/model-design.md` Section 10.4 runs in three parts at once:
step 1 (plan and registers) and steps 2 and 3 (time; policies) on worktree branches, each step
one commit through `scripts/gate.sh`, merged into the session branch by the main session; steps
4 to 6 as drafts in the private repository, compiled against the unchanged library and ported
after steps 2 and 3 land. Lean processes are serialised by `flock /tmp/lean.lock`. What is open
stays open in the code (an argument, a hypothesis or a named property); each part lists the
choices that compiling forced, for the user.

**10 December 2026: the usage limit stopped all agents; ruling 38 (no time units).**
- State of the batch. Steps 2 and 3 (time, policies) are merged (`0de3c85`). Step 1 (plan and
  registers) is unfinished: its uncommitted changes are saved as a patch in the private
  repository, `drafts/batch/wip/` (with the start of the port of step 4). Drafts of steps 4 to 7
  and of the objects of step 8 are in the private `drafts/batch/`; `PowerOperations` is missing.
  The independent review of step 2 found no serious deviation; the review of step 3 did not
  finish.
- Build directories. The main checkout's `.lake/build` is now the build of the current library
  (steps 2 and 3 and the change for ruling 38; the gate passed at `0782ec7`). The build of
  commit `cdb0285` is kept as `.lake/build-cdb0285`: the scratch layers and the drafts of the
  batch were compiled against it, and their `lc.sh` scripts must point there
  (`.lake/build-cdb0285/lib/lean`) until they are ported.
- Ruling 38 (see `notes/what-belongs-where.md`): no time units; one time scale for the whole
  project; durations are non-negative real numbers. Done: the introduction; the specification
  (`notes/model-design.md`, whose header lists the sections; restated statements carry the mark
  "restated for ruling 38" until their proofs are redone); the library (`Core/Wait.lean`:
  `fixed d` and `cut Λ d s` with d in the field, `WaitLaw.discount ω χ` with a factor function
  χ; the toy and the first domain use `fixed 1`). Still to do: the drafts of steps 4 to 8 (the
  time unit of a world model and the tie between the factors of two models go; `Discount` gets
  a factor function), and the time passages of step 1.
- State of the batch after step 7 (10 December 2026, later). In the library, each through the
  gate: step 4 (`Trial/Models/Discount.lean`), steps 5 and 6 (`Trial/Models/World.lean`,
  `Goals.lean`, `Humans.lean`, `Inputs.lean`) and step 7 (`Trial/Power/Sync.lean`, with
  `Objects.lean` and `Operations.lean` adapted as far as needed to compile), all in the form of
  ruling 38. What each step chose is listed in `notes/model-design.md`, Section 10.4 ("Met
  while implementing"). Open: step 8 (the abstract objects of Section 8.1 on the new types, with
  `Discount` and `DiscountRule`; the operations on the record, `HumanModel.addGoal` and
  `HumanModel.prod`, with `IsSync.addGoal` and `IsSync.prod`, which step 7 took out; then
  `Trial/Power/Data.lean` goes), step 9 (notes and handover), and step 1 (plan and registers;
  the unfinished patch is in the private repository and predates ruling 38). The private
  drafts of steps 4 to 7 are superseded by the library files.
- Step 8, first half (10 December 2026, later still), through the gate:
  `Trial/Power/Objects.lean` is in the form of Section 8.1 of the specification;
  `Trial/Power/Data.lean` keeps its name, without `PowerData`, and holds the toy model's record
  (`Toy.humanModel`). `GoalSpec`, `GoalPolicy`, `AimPolicy` and the core's
  `capability` are still in the main library, unused; their removal waits for step 1 and the
  user's confirmation (Section 10.4 of the specification).
- Step 8, second half (same day), through the gate: the operations on the record are in
  `Trial/Power/Operations.lean` (`HumanModel.addGoal`, `HumanModel.prod`,
  `WorldModel.syncProd`). `IsSync.addGoal` is proved. **A finding for the user:** the product of
  two members of the first domain as a predicate need not be a member, because the clause
  `hidden` fails for pairs of movers that mix the roles (proved for the example:
  `SyncExample.syncProd_not_hidden`). `IsSync.prod` therefore carries the hypothesis
  `NoOwnRecord`, and Section 11.1 of the specification, item 21, lists three repairs with a
  recommendation. (Repaired since by ruling 39: that product, the example and the hypothesis
  are gone; see "After the batch".)
- Step 9 (same day): `notes/power-axiomatics.md` has a new Section 6.0, which says what the
  batch changed under parts (a) to (d); Sections 6.1 to 6.4 are kept as the record of 3 December
  2026. `Trial/README.md` and this file are in line. Open of the batch: step 1 (plan and
  registers). After it, part (e) of task 2.1, the 35 axioms, can be specified on the new types;
  the axioms about products wait for the user's choice on item 21.
- Step 1 (same day, written last, so that the texts name the library as it is): `plan.md`,
  `DECISIONS.md` (with a new Section 5, rulings 12 to 38), `NAMES.md` and the registers
  `notes/questions.md`, `notes/discrepancies.md` and `notes/materials.md` are in line with rulings 1
  to 38 (commit `75ce4fe`). The registers keep their entries as written at Stage 0, with notes
  "After the rulings" beneath them. **The batch is complete.** Three things wait for the user: (i)
  how the first domain as a predicate is repaired under products (specification Section 11.1, item
  21; plan decision 16; question 15 of plan Section 10); (ii) whether `GoalSpec`, `GoalPolicy`,
  `AimPolicy` and the core's `capability` leave the main library before task 2.18 (plan L6; working
  default: they stay); (iii) the three questions of Section 11.3 of the specification (question 14
  of plan Section 10). Next for the work: part (e) of task 2.1 on the new types, with the axioms
  about products stated on the first domain as a type until (i) is decided. Not done: an independent
  review of step 3 and of step 1.
- Paused at the user's request (10 December 2026: "pause all nonessential agents and focus on
  what should have priority"): the reviews of Sections 2.13, 6.7 and 7.5, the newcomer test, the
  catalogue of candidate axioms, the second toy example, the draft of part (e), the scratch Lean
  tests. Their briefs are kept in the private repository, `drafts/briefs-2026-12-09/`; almost
  nothing had been written when the limit came. Start none of them without the user. (The user
  restarted the drafting of axioms later that day; see the last entry.)
- A rule that was broken and must not be again: never introduce anything that contradicts what
  the user said (here: continuous time), and never let a device that restricts a decision of the
  user ride along inside another question; put it to the user as its own question. The user
  also plans to give large tasks early in the week, since the weekly allowance cannot be spent
  in one session (the session limit comes first): spawn many agents only when asked.
- After the batch (10 December 2026). The user: "1b. 2 keep. continue drafting axioms in
  background. then ask me the other open questions one by one with explanations".
  - Ruling 39 ("1b"): the product of two models is formed along a matching of the movers, the
    robot with the robot and the humans in their listed order. Recorded in
    `notes/what-belongs-where.md`, `DECISIONS.md` and the plan (decision 16). **Applied on 10
    December 2026**, specification first (Sections 8.3 and 8.4; plan rule 35), then
    `Trial/Power/Operations.lean` through the gate.
    - What the file has: `GameSig.prod` with the movers of the first component; a matching as
      two maps μ and κ with the named property `GameSig.IsMatching`; `EventGameForm.syncProd`,
      `InfoPolicy.prod`, `HumanModel.prod` and `WorldModel.syncProd` along it; the named
      property `EventGameForm.OwnersMatch` (the owners of simultaneous draws are matched).
    - Proved there (no `sorry`): `IsSync.prod` (the product of two members of the first domain
      as a predicate is a member), with `IsSync.prod_hidden`, `IsSync.ownersMatch`,
      `IsSync.prod_gameWF`, `IsSync.prod_isPolicyOn`, `IsSync.prod_dataWF`,
      `EventGameForm.liftInfo_syncProd`, the two statements on the time horizon, and
      `SyncForm.toGame_ownersMatch` (the images of `toGame` satisfy the hypothesis on the
      owners). `NoOwnRecord` and the old counterexample are removed; a new example
      (`SyncExample.syncProd_not_hidden_of_not_injective`) shows that the matching must send
      different movers to different movers.
    - Still `sorry` in that file: `SyncModel.addHuman_wf`, `SyncModel.prod_wf`,
      `SyncModel.prod_stepLaw`, `IsSync.prod_nextWaypointAt` (plan task 3.8 (b)).
    - Chosen where the ruling is silent, for the user to correct (specification, Sections 10.4
      and 11.2): the movers of the kind chance are matched as well; that the owners of
      simultaneous chance draws are matched is a hypothesis, because the predicate admits
      several chance movers. Not yet told to the user beyond the end-of-turn summary.
    - The documents are in line: the specification (Sections 8.3 to 8.5, 10.4, 11.1 item 21),
      both registers of rulings, the plan (decision 16; task 2.1 (d) and (e)),
      `notes/power-axiomatics.md` (Section 6.0), `NAMES.md` and the introduction (Section 14,
      Appendix D).
  - Ruling 40 ("2 keep"): `GoalSpec`, `GoalPolicy`, `AimPolicy` and the core's `capability` stay
    in the main library until task 2.18. Nothing to do.
  - Axioms: a private draft of part (e) of task 2.1 is written (private repository,
    `drafts/part-e/`; its brief is in `drafts/briefs-2026-12-10/`): the paper's 35 axioms as
    compiled predicates on the types of the batch, Q1 to Q3 as named hypotheses, the statements
    of the first theorems, and a specification with one entry for each axiom and a ranked list of
    ambiguities. Nothing of it is adopted before the user has reviewed it (plan rule 35), and the
    main session has checked only one of its derivations (that on the first domain (I7) as
    printed fails for the paper's formula also without discounting; a model with two states
    shows it). Its other findings are by hand and unchecked. The draft was sent to the user on
    10 December 2026.
  - The catalogue of candidate axioms follows, one agent at a time: part AG (aggregation, with
    the table of births and deaths that ruling 42 waits for) runs in the background; the parts
    on goal-free axioms and on freedom of choice come after it (briefs of 9 December 2026).
  - Questions: the three questions of Section 11.3 of the specification, and after them the
    proposed principles (question 4 of Section 13 of the introduction), are put to the user one
    at a time, each with an explanation; each answer becomes a ruling. Answered so far: question
    1, "a" (ruling 41): the candidates that are to satisfy the truncation axiom have ρ = 1, and
    ρ ≠ 1 stays a candidate known to fail it. Question 2, "decide later" (ruling 42): which of
    the four proposed axioms on who is counted are required waits until their table is complete
    (missing: the capability of a human who is not alive); the datum of truncation is the
    continuation value for the set of humans of the evaluation, so candidate (C) satisfies
    truncation for ρ = 1; the welfare of the unborn can count indirectly through the goals and
    choices of those alive. Question 3, "a" (ruling 43): a player's information state records
    its own action within a round, as the library has it. Left to ask: question 4 of Section 13
    of the introduction, the proposed principles 4 to 7, 9 and 10.
- State at the restart (10 December 2026, later). The session stopped at the usage limit and was
  restarted; the user asked for frequent pushes and an up-to-date handover (Section 7).
  - **Done: the report on three failures of the paper's axioms.** The user: "a. now
    investigate the failures 1-3 and write a self-contained report with counterexample and what
    steps in the paper's proofs are wrong." ("a" was the answer to question 3, ruling 43.) The
    failures are the first three findings of the private draft of part (e): composition
    additivity, (I7) and (P8); one-shot composition additivity, (T8) and (L5); delay invariance,
    (I6) and (P5). Where: private repository, `reviews/2026-12-10-paper-axioms/`. There
    `PROGRESS.md` holds the findings (the counterexamples, the wrong steps of the appendix with
    line numbers, what still holds, one option for a repair), `model.py` and `check.py` verify
    every numerical claim in exact arithmetic (`python3 check.py` ends with "All checks
    passed"), and `report.md` is the report. It was read once more against the paper and sent to
    the user on 10 December 2026. It quotes the unpublished paper, so it stays in the private
    repository. Nothing of it is adopted: its Section 7 lists options for a repair, and the user
    has not reacted yet. What it changes for this project once the user has decided: the
    statement of the conflict in part (e) of task 2.1 (it needs neither rule (C4) nor
    discounting), the expected results for the composition and delay axioms on the first domain,
    and the proposition numbers of the private draft of part (e), which are off by one from the
    aggregate over humans onwards.
  - **Running again: the catalogue of candidate axioms, part AG (aggregation).** Its agent
    ended at the usage limit and was resumed by the main session afterwards (one agent, in the
    background, told to push after every unit of work and to keep its progress file current).
    If this session is gone, the agent is gone with it; then proceed as described at the end of
    this item. Its state is pushed: private repository, `drafts/axiom-candidates/`, with
    `aggregation.md`, the scripts in `scripts-agg/` and `PROGRESS-agg.md`, which lists what is
    done (the table of births and deaths that ruling 42 waits for: complete, Section 4.4 of
    `aggregation.md`; the main session ran its script, which passes, and recomputed two cells
    by hand; its proofs in Appendix A are unreviewed; not yet shown to the user) and what is
    next, in order. To resume without the agent: start one new agent with the brief
    `drafts/briefs-2026-12-10/brief-axcat-agg.md` and tell it to continue from
    `PROGRESS-agg.md`. After part AG: the parts on goal-free axioms and on freedom of choice
    (briefs of 9 December 2026), one agent at a time.
  - **Asked, waiting for the user's answer:** question 4 (confirm or correct the proposed
    principles 4 to 7, 9 and 10 of Section 3 of the introduction). Record the answer as ruling
    45 in the usual places (the user was told "ruling 44"; that number went to the request
    below, which arrived first).
  - **Waiting for the main session:** after question 4, to put the table of births and deaths
    to the user as the next question (which of the four proposed axioms on who is counted are
    required: ruling 42 waits for this), with the two points the table leaves to the user (the
    reading of candidate (A); whether "no gain from a death" is meant in the bystander or the
    strong form). Ruling 39 is implemented (see "After the batch").
  - **Checked by the main session since (10 December 2026):** of the table of births and
    deaths, the proofs of Appendix A of `aggregation.md` were read once and no error was found,
    and the counterexamples for the dummy human, the absent human, the death in both forms and
    those not alive (the dead, the unborn) were recomputed by hand and agree with the script.
    Not recomputed by hand: the two counterexamples on truncation, and the runs on random
    models. The private draft of part (e) was compiled again after the change for ruling 39:
    all seven files compile.
  - **Waiting for the user:** the review of the private draft of part (e) (plan rule 35); the
    decision of ruling 42 (which of the four proposed axioms on who is counted are required).

**The weaker forms of the failed axioms (ruling 44; started 10 December 2026).**

- *The request.* After the report on the three failures, the user: "find out which plausible
  weaker forms of I7, P8, T8 enforce the paper's formulas or pin down other formulas uniquely.
  similarly for the other failures. if necessary, focus on trajectory goals for now. and plan to
  later prove theorems about when the full versions hold in the limit of gamma_h-->1 under
  special conditions, like under same-length trajectory goals or presistent goals." And, while
  the work ran: "and keep pushing frequently!!"
- *Where the work is.* Private repository, folder `lean_safe_agent_design/reviews/`, subfolder
  `2026-12-10-weaker-forms/`: `PROGRESS.md` (what is settled, what is next, in order), the
  scripts (exact arithmetic) and `report.md`. It builds on the folder beside it,
  `reviews/2026-12-10-paper-axioms/` (the report on the failures, with `model.py` and
  `check.py`). Both quote the unpublished paper and stay private.
- *Deliverables.* (1) The private report: for each failed axiom the weaker forms, and for each
  whether the paper's formulas satisfy it and whether it, with the remaining axioms, singles
  out the paper's formula or another; every number checked by a script. (2) A task in `plan.md`
  with the statements to prove later (the full forms in the limit γ_h → 1; trajectory goals of
  one length; persistent goals). (3) This entry kept current.
- *State.* Done for now (10 December 2026): the report, checked independently and corrected,
  sent to the user; plan task 3.11; Section 3a of `notes/normative-parameters.md` (see "After the
  takeover").

**After the takeover (10 December 2026, from 15:40 UTC).**

- The new session works on `claude/focused-albattani-qeqytd` in both repositories (see the top of
  this file). The note that the old session must not resume is pushed to `ccr-bf0cd22b-nf1891` as
  well, in both repositories, so that it would see it there.
- Question 4 answered (the user: "on 4: those principles are good for now."): ruling 45, recorded
  in `DECISIONS.md`, `notes/what-belongs-where.md`, the introduction (Sections 3 and 13, Appendix
  C, with a row for ruling 44 as well) and the specification (Section 7.5). No plan or library
  change. Next question for the user: the table of births and deaths (ruling 42 waits for it).
- `.gitignore` now lists `/literature/revealing-goals/` (the private draft of the goal-revelation
  paper, restored from the private repository with the rest of `literature-unpublished/`).
- **Running (started about 15:55 UTC), one agent each, in the background of this session:**
  - *Catalogue part AG: complete* (10 December 2026, about 16:10 UTC; private commits `4592950`,
    `c450efc`, `7cec39f`). References listed with marks; sources of ten entries corrected; all
    scripts pass. The main session corrected one venue the agent had written from memory
    (Rabinowicz 2002: *Utilitas*). Not yet started, by choice (one agent at a time, for cost):
    the catalogue's parts on goal-free axioms and on freedom of choice (briefs of 9 December
    2026; check them against rulings 38 to 45 before use).
  - *Ruling 44, the weaker forms: the agent has finished* (10 December 2026, about 17:05 UTC;
    private commits up to `ce07f6c`, folder `reviews/2026-12-10-weaker-forms/`: `report.md` with
    the summary table in Section 0, the limit theorems LT1 to LT5 in Section 5, what is checked
    in Section 6; four scripts, all pass). Most "forces" and incompatibility statements are by
    hand only. Done since: the derivations checked, the report corrected and sent, the plan's
    task 3.11 written (next item).
  - *Independent check of that report: done* (10 December 2026, about 18:10 UTC; private commits
    `e7ae834`, `73ed0e5`: `CHECK.md`, `check_s5_limits.py`, `check_s234_forces.py`, both pass).
    No result reversed; two statements of Section 5 were wrong as written (the plan line of LT1
    needs (G1); "ρ → 0 likewise" in LT5) and several proofs had fillable gaps. The main session
    applied all 15 corrections to `report.md` (private commit `317acce`; the four scripts of the
    report still pass), added task 3.11 to the plan (Stage 3, Phase A: the limit theorems) and
    Section 3a (rows N17 to N20; cells of N3 and N5) to `notes/normative-parameters.md`. The
    corrected report was sent to the user; no question is put (ruling 46).
- **Answered: ruling 46** (10 December 2026, about 16:30 UTC). Put to the user: which of the
  proposed axioms on who is counted are required. The user: goals do not depend on being alive
  and can be attained after death; a dead human has no decision nodes, or one action, "remaining
  dead"; and "we *do not* require axioms, we prove which candidates fulfill which axioms, which
  axioms require which functional forms, and which are incompatible." Recorded in `DECISIONS.md`,
  `notes/what-belongs-where.md`, the plan (Section 5.6; question 14), the specification (Sections
  6.6 and 11.3: the cells "not examined" filled, with the strong form) and the introduction
  (Sections 11 and 13, Appendix C); privately in `aggregation.md` Section 4.5. **Lesson: never
  ask the user which axioms are "required"; put results (which candidate satisfies which axiom,
  what forces which form, what is incompatible) and ask only about candidates, data and scope.**
- Waiting for the user, nothing asked now: the review of the private draft of part (e) (plan rule
  35). (The reaction to Section 7 of the report on the three failures is no longer awaited: after
  ruling 46 its options are axioms of their own, worked out in the report on weaker forms.)
- Ruling 46 applied everywhere a text still put axioms up for choice (10 December 2026, about
  16:45 UTC): plan rule 41 and Section 1.6; Principle 1 of the introduction; privately the
  catalogue part AG (AG-4, Appendix E, the lead on Harsanyi, Section 4.5), the draft of part (e)
  (`spec-e.md` on (I7), `PROGRESS.md`), and the rule in every brief. The agent of ruling 44 was
  told the rule while running.
- **Done (10 December 2026, about 17:30 UTC), at the user's request:**
  `notes/normative-parameters.md`, tables of the normative parameters and other normative choices
  beyond the choice of axioms, with references to similar parameters in other theories (welfare
  economics first); kept current by the rule in Section 7. The forms of the private review of ruling
  44 are entered (Section 3a).
- The follow-up of ruling 44 is done. The placeholder in ruling 46 (c) of `DECISIONS.md` and
  `notes/what-belongs-where.md` (left by a script) is replaced by the user's words.
- **Autonomous mode (10 December 2026, about 20:35 UTC).** The user: "go on autonomously until
  you encounter a blocker that requires my input and you have nothing else you could meaningfully
  do without me. do not stop before that because we want to use the time efficiently and i will
  soon go to sleep. but keep pushing frequently."
- **Running (started about 20:38 UTC), two background agents at once** (the user asked to use the
  time efficiently): catalogue part IT (goal-free axioms; information theory and AI; file
  `goal-free-information.md`, progress `PROGRESS-info.md`) and part FC (freedom of choice and game
  forms; `freedom-and-game-forms.md`, `PROGRESS-freedom.md`), both in the private
  `drafts/axiom-candidates/`, with the briefs `drafts/briefs-2026-12-10/brief-axcat-info.md` and
  `brief-axcat-freedom.md` (checked against rulings 38 to 46; private commit `1baa20b`). To
  resume without them: one new agent per part with its brief, told to continue from its
  `PROGRESS-*.md`. When they finish: check their leads (by rerunning the scripts and recomputing
  the smallest examples), spot-check references, and send the parts to the user.
- **Running (started about 20:39 UTC), a third background agent:** the independent check of
  catalogue part AG (births and deaths first; then Proposition T, Theorem F, the trade
  directions, truncation with one value per human, Appendix D). Brief
  `drafts/briefs-2026-12-10/brief-check-agg.md` (private commit `8ab24ca`); output only in the
  new folder `drafts/axiom-candidates/check-agg/` (`CHECK-agg.md`, `check_*.py`). To resume: a
  new agent with that brief, told to continue from `CHECK-agg.md`. After it: apply its
  corrections to `aggregation.md`, and update ruling 46 in `DECISIONS.md` ("not checked
  independently") and Section 6.6 of the specification if a cell changes.
- Done by the main session meanwhile (10 December 2026, about 20:40 to 20:45 UTC, private
  commits `e57bf25`, `42e5c4c`, `dc7a6e4`): the draft of part (e) states its findings 1 to 3 as
  results (ruling 46; Section 7.1 of `spec-e.md`); the open items of the report on weaker forms
  are settled (Proposition O2: (I7-O) with persistent goals and γ_h < 1 is incompatible with
  (I1), (I2); Remark D2″ and the remark after D4: (I5), (P6) and (P7) leave the periodic factor
  free, (I5) forces ζ > 1; script `u5_open.py`; not checked independently). Row N19 of
  `notes/normative-parameters.md` says so. The draft's claim that the paper's (3) satisfies (P7)
  exactly when x₂ − x₁ ≥ 1/ξ was rechecked by hand and holds.

- Done by the main session while the three agents run (10 December 2026, about 20:45 to 20:50
  UTC; private commits `f59bb6d`, `ef0feb3`, `a12b365`): the references of part AG that were
  still unconfirmed were searched; the findings (pages of Otsuka–Voorhoeve 2009 and Gorman 1968;
  Broome 1991 found in library records; "existence independence" found, in the sense of AG-9, in
  Blackorby, Bossert and Donaldson 2003; "presentism" and "necessitarianism" found in the
  person-affecting literature) are in the private `drafts/axiom-candidates/ref-updates-agg.md`,
  to be applied to `aggregation.md` together with the check's corrections (the check must not
  see a moving file). The draft of part (e) notes, under (L2b), the gap in its sketch and how
  `addGoal` and `addHuman` fill it (marked as added after sending). Proposition O2, Remark D2″ and
  the remark after D4 of the report on weaker forms were derived a second time by hand and
  agree (the same session, so not an independent check; no agent was spent on them, since each
  is a short computation).
- **Usage limit** (10 December 2026, about 21:10 UTC): all three agents stopped at the account's
  usage limit, after committing their first sections (private `0edbdba`, `1d0bbeb`, `2847f2d` for
  the check of AG; `077447b` for FC; `792c93c` for IT). Resumed on 11 December 2026, about 07:25
  UTC, by a message to each (they continue from their transcripts). If they stop again: resume
  them the same way (SendMessage to the agent id, see "Running" above), or start one new agent
  per part with its brief, told to continue from its `PROGRESS-*.md` or `CHECK-agg.md`.
- **The replaced session's notes** (the user, 11 December 2026: "the other session woke and wrote
  a note for you about what it had not saved before you started"). With the user's leave it
  pushed, to the private branch `ccr-bf0cd22b-nf1891` only (commits up to `9342383`),
  `reviews/2026-12-10-weaker-forms/old-session-notes.md` with `old_session_check.py` and its
  output. Taken over into this branch (private `822a9d3`; script rerun, all checks pass; the main
  session re-derived N1 to N3 by hand). Content: the *serial product* (one component moves per
  step) makes the capability of a pair goal the product of the two, for all goals and every γ_h;
  so (2) satisfies (I7) for it, and with (A-I) on (G1) models it forces (2) without a delay axiom
  (report Section 2.9, form (I7-N)); and a bound for LT1 that needs no (G1) and does not grow with
  the number of goals, 0 ≤ Δ_I ≤ ζ min(H₁, H₂) ld(1/γ_h) (report LT1 (v)). Entered publicly in
  plan task 3.11 ((a) and the status paragraph), `notes/power-axiomatics.md` ("Examined") and row
  N17 of `notes/normative-parameters.md` (public `3b76371`). The old session is idle and does
  nothing more; nothing else of it is to be taken over. **Ruling 47 (11 December 2026) rejected
  the serial product:** report Section 2.9 and (I7-N) are removed, and the public entries are
  withdrawn; LT1 (v) stays (re-derived).
- **Hourly check-in** (11 December 2026, 07:29 UTC): nothing woke the session or the agents when
  the usage limit reset at 01:30 UTC; work resumed only with the user's message at 07:22 UTC
  (ten hours lost). A scheduled task now wakes this session every hour at minute 29 (id
  `trig_01JV2N5RXe5dEhruy59FE5FU`) to resume agents that stopped early and to go on; it deletes
  itself when only the user's input remains. A session that takes over should delete it
  (`delete_trigger`) or create its own.
- **Parts FC and IT finished; their independent checks started** (11 December 2026, about 09:00
  UTC). Part IT's agent reported at about 08:35 UTC (41 entries, the lead: the paper's metric with
  singleton end-state goals, ζ = γ_h = 1 and rational aim is Sibson's capacity of order ∞). The
  main session reran all scripts of FC and IT, checked the key proofs by hand, fixed phrasings and
  references, and added the parameters to the public register (row N22, the order α, exactly a
  CARA certainty equivalent; row C11). Two check agents run now, as was done for part AG. If they
  stop: resume each by a message, or start a new agent with its brief, told to continue from
  `check-fc/CHECK-fc.md` or `check-it/CHECK-it.md`. When they report: apply their corrections to
  the parts, mark the public statements "checked independently", send the reports to the user.
- **Checks of FC and IT applied; a third check started** (11 December 2026, about 17:35 UTC).
  Both checks reported; every correction is applied (see the state at the top of this file), and
  the cells of the public register are marked as checked. An independent check of Section 2.10 of
  the report on weaker forms (ruling 47's results) runs now; its brief is
  `drafts/briefs-2026-12-11/brief-check-parallel.md`.
- **Check of Section 2.10 applied** (11 December 2026, about 18:10 UTC): see the state at the top.
  Nothing autonomous is left; the hourly check-in is still active (deleting it was refused; left to
  the user). Waiting for the user: the review of the private draft of part (e).


# Section 8 history and numerical log

This log keeps chronology, computations, older proof constants, and bibliography out of the
answer-first text of Section 8 of `notes/two-rates.md`. Formal claims were checked against the Lean
declarations on main at 2 January 2027.

## Chronology

* **30 December 2026.** The original Section 8 collected binding during a wait, the positive initial
  ban, step-by-step deferral, rarely used options, limits within limits, and fixed policy models.
  
* **2 January 2027.** The repeated soft-rule model and `tools/rates/soft_wait.py` were added. The
  bounded case and exponential scale were initially hand arguments; the old hand proof used
  `C = (1-a)^(-θ) + g`.
* **Merged at this HEAD.** `Trial/Power/Axioms/RoughSoftWaitContraction.lean` derives the explicit
  uniform witness from the long-stay inequality, proves the attained minimum and linear wait tails,
  and refutes eventual exponential lower bounds at each fixed horizon. `notes/soft-wait-contraction.md`
  records that module's scope.
* **Section 8 restructure.** The replacement puts the question, answer and formulas first,
  declaration names last, updates the contraction and limit-order claims, and keeps this log
  separate.

## Verification runs

The cited Lean modules were checked with `scripts/check.sh` and direct `lake env lean`, both
exiting 0 with only standard axioms.

The following existing scripts also exited **0**, with `PYTHONDONTWRITEBYTECODE=1`:

```bash
python3 tools/rates/two_rates.py
python3 tools/rates/soft_wait.py
```

Selected outputs are below. The audit applies the principal Lean declarations to the replacement
claims and reports only `propext`, `Classical.choice`, and `Quot.sound` for the printed principal
axioms.

## Initial-ban computations

For `ζ = η = 2` and `ω_r = 1/100` per year, `two_rates.py` printed:

| `ω_H` | 0.0075 | 0.01 | 0.0217 | 0.05 |
|---|---:|---:|---:|---:|
| approximate `1/ω_H` in years | 133 | 100 | 46 | 20 |
| ban `T₀` in years | 39.2 | 30.5 | 15.0 | 6.7 |
| longest promise weight in years | 200 | 100 | 30 | 11 |
| bits held back | 1.0 | 1.16 | 1.64 | 2.2 |

The old note rounded the bans to `39, 30, 15, 7`. These are script values, not additional Lean
theorems.

## Repeated-soft-rule computations

For `ζ = η = 2`, both rates `1%` per year, and 40000 backward stays, `soft_wait.py` printed the
following selected rows (mean wait in stays for `b = 4, 8, 12, 16`):

| stay `d` (years) | `s = β/η` | 4 bits | 8 bits | 12 bits | 16 bits | printed growth per bit / hand value |
|---|---:|---:|---:|---:|---:|---:|
| 20 | 0.5 | 1.09 | 1.21 | 1.22 | 1.22 | — |
| 20 | 0.9 | 1.17 | 1.44 | 1.48 | 1.48 | — |
| 20 | 1.5 | 1.29 | 2.02 | 2.24 | 2.26 | — |
| 20 | 3 | 1.56 | 6.53 | 31.80 | 118.30 | 0.474 / 0.429 |
| 20 | 10 | 2.34 | 16.35 | 72.12 | 271.98 | 0.479 / 0.476 |
| 5 | 3 | 1.26 | 1.41 | 1.42 | 1.42 | — |
| 5 | 10 | 2.29 | 31.25 | 177.31 | 703.97 | 0.497 / 0.476 |
| 1 | 0.5 | 1.01 | 1.01 | 1.01 | 1.01 | — |
| 1 | 0.9 | 1.01 | 1.02 | 1.02 | 1.02 | — |
| 1 | 3 | 1.05 | 1.06 | 1.06 | 1.06 | — |
| 1 | 10 | 1.18 | 1.25 | 301.11 | 1501.19 | — |

A separate call to the same `mean_wait` function, also with 40000 stays, gave:

| `d` (years) | `s` | `b` | computed wait |
|---:|---:|---:|---:|
| 20 | 0.9 | 100 | 1.483391 |
| 60 | 0.9 | 100 | 4.908248 |
| 120 | 0.9 | 30 | 81.607929 |
| 120 | 0.9 | 60 | 1960.734048 |
| 120 | 0.9 | 100 | 1960.831765 |

All these values use floating-point arithmetic and the script's cutoffs. A finite table is not a
proof of convergence or asymptotic order, and the old phrase “for any number of bits” must not be
read as exact equality of all finite-`b` waits. The formal bounded theorem instead gives one
inequality for all nonnegative real `b` and all finite horizons.

## Older hand constant and related-note wording

The old hand proof in Section 8 displayed `C = (1-a)^(-θ) + g`; the checked recurrence proof uses
`2+g`. Both constants appear in their own arguments, but no comparison between them is needed or
asserted in the replacement.

`notes/soft-wait-obstruction.md` says that it and the recurrence note “cover both sides of the
`s = 1` boundary”. The precise formal scopes are `s < 1` (bounded), `s > 1` with the uniform
long-stay contraction hypothesis (unbounded over bits and finite horizons), and no settled case
`s = 1` in the audited declarations. Thus “both sides” must not be read as all `s > 1` or as a
boundary-case theorem. That related note was outside this one-section task and was not edited.

## Historical bibliography

The original section cited [George Loewenstein (1987), “Anticipation and the Valuation of Delayed
Consumption”](https://doi.org/10.2307/2232929), *The Economic Journal* 97(387), 666–684. Crossref
metadata fetched for this audit confirms the author, title, journal, volume, issue, and September
1987 publication; its publisher resource identifies pages 666–684. The behavioural gloss—postponing
pleasures because anticipation has value—remains a historical interpretation, not a Lean claim;
the full paper text was not audited here.

## Merged-results documentation audit (2 January 2027; HEAD `6c4e92516`)

- Audited `RoughSoftWaitLimits`, `IndependentBitsOneDate`, `WholePlaySelection`,
  `RuleLimitsJoint`, `TeamCoveredWhole`, `FleetOff.DerivedYears` and
  `FleetDominationOneHierarchy` against the fleet report, notes and open-points. Drafted
  question/answer/formula-first corrections for the local one-date theorem, finite recurrent
  selection and fallback, conditional joint soft bounds, hard-account team promises, derived
  yearly formulas and the one-hierarchy blocking scope. No mathematical gap was closed by this
  documentation pass, and no repository file was edited.
- Found stale or missing documentation: the P27/P03 rows were fused; P03 and weighted-metric
  Section 8 predated `WholePlaySelection`; the verification appendix cited HEAD `8ada57e2e` and
  called merged files absent; fleet task 3(a) confused `V` with `V−1`; F04 and several other
  fleet rows were absent. The assigned diffs repair F04/P03 but do not supply the out-of-scope
  F07/F09/F10/F11 rows.
- Verification: `.ultramath/smyeoeb2z/m9/Audit.lean` contains 140 fully qualified `#check`
  commands. Both `bash scripts/check.sh .ultramath/smyeoeb2z/m9/Audit.lean` and
  `lake env lean -DautoImplicit=false .ultramath/smyeoeb2z/m9/Audit.lean` exited 0. All 13
  representative `#print axioms` reports contained only `propext`, `Classical.choice` and
  `Quot.sound`. `python3 tools/rates/bits_portions.py` also exited 0; its output is in
  `.ultramath/smyeoeb2z/m9/bits-portions-output.txt` and is used only as labelled numerical
  evidence, not as a Lean proof. This was a focused audit, not a new full-table or deleted-module
  verification.

## What the swarm answered on 2 January 2027, 15:21 to 18:20 UTC

Moved here word for word from `HANDOVER.md`.

- `Trial/Steer/FleetOversight.lean`: fleet task 7 is merged (`isGreatest_eventGap_totalVariation`, `ruleGap_bestRule`, `sampleHitChance_eq`, `sampled_ruleGap_le`, `not_capturedAlone_and_othersCan_iff`, `oversightQuorum_exists_iff`, `relaySafe_exists_iff`, `team_observedLoss_endMean_le`).
- `Trial/Rules/ChoiceSeeksErrors.lean`: fleet task 11 is merged (`overpayment_bounds`, `playOverpayment_bounds`, `play_account_cover`, `gaussianOverpayment_eq`, `overpayment_two_rademacher`).
- `Trial/Rules/FleetOff.lean`: fleet task 3 is merged (`PublicStop.promise`, `historyStop_play_le_plan`, `endMem_stop_le`, `keepsAccount_stop`, `own_stop_explicit_iff`, `report_three_solutions`, `report_greatest_rarely_obeys`, `doors_toss_factor`, `fleetYears_level_rises`, `offYears_level_falls`, `yearSeries_fill_carriedAccount`); the shared `M × Bool` stopping lemma is available for the remaining task-4 takeover proof.
- `Trial/Rules/FleetSharing.lean`: fleet task 6(a),(b) is merged (`kthLargest_guarantee_iff`, `no_price_rule_of_card_le_two_liars`, `general_byzantine_price_too_low_le`, `false_rejection_le`, `product_counterexample`, `false_rejection_count_le`, `harm_le_greatestRemaining`, `harm_le_paidReportPrices`).
- `notes/open-points.md`: rows shortened to two or three plain sentences with theorem names last; fleet rows F03–F12 added and updated after the merged tasks (F03/F06/F08 closed, F04 partial, F05/F12 open).
- `Trial/Rules/FleetMany.lean`: fleet task 5 is merged (`bounds_of_each_person`, `bounds_of_somebody`, `bounds_of_mean`, `bounds_of_tail` with sharpness; `chance_many_groups_le`, `chance_many_victims_with_common_le`; `common_mean_lt_indep_iff`, `common_tail_lt_indep_iff`, `sharing_tradeoff_two`, `team_endMean_tail_le_div`).
- `Trial/Power/Axioms/RoughSoftWaitContraction.lean`: the uniform contraction witness is derived from the explicit long-stay inequality with explicit `ρ(g,s)` (`strict_contraction_iff_longStayMargin_pos`, `g_phi_le_longStayRho_mul`, `exists_meanWait_gt_of_longStay`), with linear wait tails and the fixed-horizon exponential obstruction; matching exponential long-horizon bounds and the rule-variant table remain open (HANDOVER item 3).
- `Trial/Rules/FleetDomination.lean` task 4(a): one-hierarchy blocking model `SafeAgents.FleetDominationOneHierarchy.blockingDoors` with expected loss `1−(1−p)^ζ`, proportional loss `p` at `ζ=1`, zero at `p=0`, least `realV=1` and worst power zero (`realV_blockChance_one_isLeast`, `realP_blockChance_one_worst_eq_zero`); literal zero `realV` contradicts `OpenHier.Sound`.
- `Trial/Rules/FleetOff.lean` task 3(b): exact multiplicity threshold `slopeThreshold η d < b` for two own-level behaviours (`exists_two_own_iff_threshold_lt`, `exists_two_own_at_iff`) with the explicit three-solution example (`explicit_three_solutions`); task 3(c) real multi-year model remains partly open.
- `Trial/Power/Axioms/RoughSoftWaitLimits.lean`: log-odds floor criterion `meanWaitWithSup_le_exp_of_logOdds_ge` and stationary iff `uniform_const_wait_bound_iff`; counted-on account, present-loss limit, fixed-time-loss limit and portion variants with zero-credit/zero-loss/original failure cases (`countedOnRule_zero_failure`, `presentLimitRule_zero_failure`, `fixedTimeLimitRule_zero_failure`, `portionsRule_original_failure`); concrete account/metric integration remains open (HANDOVER item 3).
- `Trial/Rules/FleetOff.lean` task 3(c): genuine multi-year `Series` model from yearly goals/wait with effort and forgetting recurrences (`fleetGoalYears_level_rises`, `neverOnGoalYears_level_falls`), zero own charge, positive off-gap charge, `Series.Fine`/`fill` with carried account (`goalYearSeries_fill_carriedGoalAccount`, `initial_le_sum_add_carriedGoalAccount`); task 3 is now complete.
- `Trial/Power/Axioms/IndependentBitsOneDate.lean`: local two-stay endpoint bound (`min_twoStayLoss_endpoints_le_of_eta_le_zeta`), finite-prefix concavity (`min_normalizedLossFrom_le`), `θ=1` attainment and `θ=2` counterexample; global one-date reduction remains open (P26 partial).
- `Trial/Rules/WholePlaySelection.lean`: finite recurrent selection existence/uniqueness without `SameTime`, mixed-duration example, Garden no-fitting fallback (`WholeRule.exists_picksLeastHarm_wholePlay`, `existsUnique_selectsWhole_of_policyUnique`, `garden_noFitting_selection`); arbitrary endless existence remains open (P03 partial).
- `Trial/Rules/RuleLimitsJoint.lean` and `Trial/Rules/TeamCoveredWhole.lean`: P20 finite-model joint rule existence/uniqueness/whole-play certificate (`own_picked_joint`), responsibility identity (`picked_responsibility`), covered behaviour promise (`covered_promise`), bad-pick/clearing-action and hard-account non-uniqueness failures (`home_badPick_two_picked`, `pile_covered_not_unique`), and team-vouches corollary (`team_vouches_joint`).
- `Trial/Rules/FleetMissingHarms.lean`: entry 7's unlisted-harm half now has a checked finite `WholeFleet.Delivered` witness (`missing_harm_counterexample`): all listed terms are zero and attained, while the admitted action causes unlisted harm with probability one; post-horizon omission and fleet task 4(d) remain separate.
- `Trial/Analyst/VersionsWeightError.lean`: P13 first half now has an unequal-wait linear-metric error bound (`WeightGapAt`, `linValue_weight_error_le_met`), with mean move-law identity and nonnegativity; capability/power corollaries, sharpness and measurable reality remain open.
- `Trial/Power/Axioms/RoughSoftWaitStationary.lean`: horizon-first stationary continuation equations and scalar two-sided wait-scale bounds (`IsStationary`, `stationary_meanWait_eq`, `exists_waitScale_bounds_of_scalarStationary`) are checked, without identifying `limitE` or claiming convergence.
- `Trial/Levels/BracketInfo.lean`: P05 information-state γ/μ bounds, agreement under `InfoSeparates`, and a finite strict-gap example (`coarseGamma_le_infoValue`, `isLeast_coarseGamma_infoValues`, `isLeast_coarseMu_infoCaps`, `V_root_eq_half`); macro aggregation and spliced models remain open.
- `Trial/Mind/RecallNotEnough.lean`: P10 converse closed negatively: on the route I blind one-move game `PerfectRecall` holds while legal policies differing only at the mover's moves give different normalised filters (`blindRecall_perfectRecall`, `posterior_depends_routeI`, `perfectRecall_not_independence`); `SeesOwnPlay` or an equivalent sensor hypothesis is necessary.
- `Trial/CIRL/HiddenWorldOptimal.lean`: P09 finite-horizon hidden-belief dynamic program (`optRule`, `optV`, `isGreatest_optV`, `sophV_le_optV`, `sophFixed_le_optV`, `optV_succ`); path-law/history optimality, infinite horizon and general different-model exchange remain open.
- `Trial/Levels/BracketInfoGaps.lean` and `Trial/Levels/BracketPath.lean`: P05 non-separating γ/μ gap (`infoGamma_gap_root`, `infoMuCaps_gap_directions`) and fixed-policy `infoValue` as lifted core `linValue` / terminal path-law probability (`infoValue_eq_linValue`, `infoValue_terminal_eq_pathLaw`); tree-view identity, macro counts and splicing remain open.
- `Trial/Mind/InferenceRealHumanModel.lean`: P07 human-model instantiation (`efeHumanModel`, `efeHumanModel_wf`, `efeHumanModel_uncorrelatedAtDraws`, `efeHumanModel_aimed_eq`, `efeHumanModel_aimed_isPolicy`); Bayes `ExactAtDraws`, `MacroSound` and set-valued elimination remain open.
- `Trial/Power/Axioms/IndependentBitsOneDateNonlocal.lean`: P26 nonlocal strengthening false at `θ=1`; the exact infinite-loss witness `nonlocal_endpoint_counterexample` has the split `(5,0,1)` beat both endpoints; the global one-date reduction remains open.
- `Trial/Analyst/VersionsWeightGac.lean`: P13 capability and count corollaries of the unequal-wait bound (`gac_weight_error_le_met`, `gac_weight_error_le_rank`, `capCount_weight_error_le_rank`, `capCountR_weight_error_le_rank`); sharpness and measurable reality remain open.
- `Trial/Levels/BracketInfoBeyond.lean`: P05 conditions beyond `InfoSeparates` (`isLeast_coarseGamma_infoValues_iff`, `ReadsInfo`/`AllReadInfo` forms with `isLeast_coarseMu_infoCaps_of_readsInfo_allReadInfo`); tree-view identity, macro counts and splicing remain open.
- `Trial/Mind/InferenceExactDraws.lean`: P07 exact-own-draw predicate bridge (`exactAtDraws_iff_drawPosterior`, indexed `indexedDrawBelief`/`exactAtDraws_indexedDrawBelief_of_wf`, unindexed counterexample `UnindexedCounter.no_exactBelief`); recursive Bayes fibre identity, `MacroSound` and set-valued elimination remain open.
- `Trial/Power/Axioms/RoughSoftWaitBoundary.lean`: P01 boundary `s=1`: pointwise iff `2g≤1`, uniform iff `2g<1` (`strict_contraction_one_iff`, `uniform_contraction_one_iff`), joint bits/horizon unboundedness (`exists_meanWait_gt_of_boundary_of_two_g_lt`, `exists_meanWait_rate_gt_of_boundary_of_log_lt`); equality case and long-horizon bounds remain open.
- `Trial/Analyst/VersionsWeightSharpness.lean`: P13 one-move sharpness witnesses for unequal-weight linear, capability and count bounds (`linValue_weight_error_sharp`, `gac_weight_error_le_met_instance`, `capCount_weight_error_eq_met_sum_one`, `capCountR_weight_error_eq_rank`, strict exponent-two `capCount_weight_error_lt_rank_two`); measurable reality remains open.
