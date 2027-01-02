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

## From `HANDOVER.md` on 2 January 2027: two-rates session note and Resume here (30 December 2026)

Moved here word for word from `HANDOVER.md`.

## For the session at work: axioms that tie the two rates (30 December 2026, 08:44 UTC)

The user asked today for this proposal and wants the session that is working now to see it: "do we
have axioms that relate to the commitment question discussed in the github pages note on keeping
promises, leading to some inequality between gamma_h and gamma_r? maybe about the robot not having
an incentive to decide everything upfront and thus sacrificing future power for present power? and
some other axiom about the opposite risk where the robot does not allow the usage of any resources
now to preserve them for future power? maybe by a suitable combination of axioms we can pin down the
relationship between the two gammas narrowly?"

**The answer in short.**

- **What there is.** No axiom ties `ω_H` and `ω_r` (`γ_h = e^(−ω_H)`, `γ_r = e^(−ω_r)`); the main
  theorem leaves both free. There is only the user's argument of 3 December
  (`notes/power-axiomatics.md`: for `γ_h^ζ > γ_r` the robot would commit to everything at the
  start), the numbers of the published note, and `bindingGainsNothing` for power under a fixed
  policy model.
- **Axiom A, not every promise pays** (against deciding everything at the start). There is a promise
  that the robot would not make, however early it could make it. This holds exactly if `ζω_H > ω_r`,
  that is **`γ_h^ζ < γ_r`**. Otherwise every promise pays if it is made early enough, also at the
  price of all later power.
- **Axiom B, no waiting without end** (against hoarding). If waiting lowers a person's power now,
  the robot holds a small asset back for a bounded time only. This holds exactly if
  **`γ_h^ζ ≥ γ_r`**. If nothing else changes, exactly one of A and B holds. In the weaker form "the
  price of a promise grows at most in proportion to the wait", A goes together with B exactly at
  `γ_r = γ_h^ζ`. **Added at 10:22 UTC, after a question of the user:** this needs that people's
  other power stands still and that B is asked for assets of every growth rate. If the count of
  their other options grows at the rate `β` by itself, B asks only `ζω_H ≤ ω_r + (1+η/ζ)β`, and A
  and B hold together for `ω_r < ζω_H ≤ ω_r + (1+η/ζ)β`. If B is asked only for assets whose options
  grow at most at the rate `r̄`, both hold for `r̄ < ω_r < ζω_H`. No rates meet B for large assets
  that are gone after one use (Sections 4 and 5 of the note). **Added at 10:39 UTC, after a second
  question:** the user finds it more realistic that a resource opens *independent bits* in
  proportion to its amount, levelling off later. Then options multiply, and for many bits no rates
  meet B: everything is held back and used at the end, after about `(η/ζ) ln 2/(ω_r + ηω_H)` per bit
  (23 years for `ζ = η = 2` and rates of 1 % a year). The rates still decide `ρ = ηω_H/ω_r`: the
  share `ρ/(1+ρ)` of the bits is held back at the start, and promises of up to about `ρ` times the
  other power are not worth all later power. So hoarding needs a limit in the rule, on what people
  can do within a fixed time (last part of Section 4 of the note).
- **Axiom C(β), at most `β` bits are held back** (against hoarding, with a number). For a stock
  whose options are gone when they are used, the least-loss plan leaves people
  `(1/ζ) log₂(1 + (ζ+η) ω_H/ω_r)` bits below what free use would give. So C(β) holds exactly if
  `ω_H/ω_r ≤ (2^(ζβ) − 1)/(ζ+η)`.
- **Together** A and C(β) leave `1/ζ < ω_H/ω_r ≤ (2^(ζβ) − 1)/(ζ+η)`. For `ζ = η = 2` and one bit
  this is **`γ_h² < γ_r ≤ γ_h^(4/3)`**. Equal rates meet A exactly if `ζ > 1`, and for `ζ = η = 2`
  they hold back 1.16 bits.
- **From the side of safety** (a view, not a choice; rulings 46 and 119). A comes first. If it
  fails, the price of a promise has no bound, and the first moment decides everything, when the
  robot's model is worst and nobody could correct it yet. What is left of hoarding under A has a
  limit: the bits of C, and small assets that wait until they have grown. And a margin in A is
  cheap: let a promise count for the time `τ` at most, so `ζω_H = ω_r + 1/τ`; then each doubling of
  the robot's horizon `1/ω_r` costs less than `1/ζ` bits. So one can take `ω_r` from how far the
  robot should look ahead (with B for slow assets: less than `1/r̄`) and `τ` from how long a promise
  may count (say, a generation), and `ω_H` follows.
- **What no rates repair.** The least-loss plan begins with a ban on all use (7 to 39 years in the
  examples of the note, with `1/ω_r = 100` years), because at the start nobody has counted on
  anything yet. This needs a change of the rule: an account of what people have counted on (Section
  9 of the note; on a mere wait it stays bounded exactly if A holds), or one more limit, on the loss
  of present power `P`.
- **Next steps** (Section 10 of the note): (1) A and B for the metric of the main theorem, the sums
  first, B also with other options that grow and with a bound on the growth of the asset; (2) A for
  waits of all laws (exactly if `ζω_H > ω_r` and `ζ ≥ 1`); (3) C in rounds, and the same for
  independent bits; (4) the account as a rule. Then a passage in the paper draft, beside the table
  of the free numbers.

**Where the detail is.**

- Proofs by hand and numbers: `notes/two-rates.md`, `tools/rates/two_rates.py`. The
  own-reference fixed-point and parameter-homotopy work that grew out of Section 11 of that note
  has its own note, `notes/own-reference-homotopy.md`.
- Lean: the own-reference files are in `Trial/Power/OwnReference/` (the stock chain instance
  `StockChain.lean`, `StockOwn*.lean`, the `Par*` and `Switch*` files, the `Round*` candidates,
  `FunctionalRules`, `SoftmaxHomotopy` and the abstract selection and completed-graph tools); the
  two-rates files are in `Trial/Power/Axioms/`.
- What every merged file proves, with its exact values and declaration names, is recorded in
  those two notes and in the commit messages on `main`; the list is not repeated here (removed
  on 31 December 2026 to keep this file short: it had grown to a single 43 000-character line).
- Concrete numbers marked by hand in the paper: `Trial/Power/ByHandChecks*.lean` check the numbers
  behind X273, X265, X109 (corrected from 0.76 to 0.77), X178, X250, X121, X179 and X196, with
  the continuous-stock identities in `ByHandChecksStock.lean`; only the continuous T0 formula
  remains by hand. Variational preliminaries for that plan (value/loss definitions, closed-form
  loss, convexity, first-variation identity) are in `TwoRatesContinuousOptimality.lean` and
  `TwoRatesContinuousOptimalityAnalytic.lean`; plan/loss bridges, triangular-kernel integrability
  and a scaled-plan audit are in `TwoRatesContinuousLeastLoss*.lean`; the least-loss inequality is
  `loss_use_le_loss` / `planLoss_use_le_planLoss` in `TwoRatesContinuousLeastLossFinal.lean`.
- The continuum robot rule whose action value counts the present stay (`widePiMove`):
  `Trial/Power/WideMoveStruct.lean` defines the predicates (`FollowsMove`, `PickedMove`,
  `FollowsOnMove`, `PickedOnMove`), writes them as `StepRule`s and proves the zero-duration
  reduction to `Follows`/`FollowsOn`; `Trial/Power/WideMoveCongr.lean` proves the lower-rank
  congruence (`wideV_congr_now`, `wideVL_congr_now`, `wideQMove_congr_now`, and `_later` versions);
  `Trial/Power/WideMoveAlgebra.lean` writes the rule as `moveRuleFor` and unpacks `PickedMove`
  (`pickedMove_iff_max_movePower`); `Trial/Power/WideMoveExample.lean` is a checked example with a
  following and a picked behaviour (`exists_followsMove_example`); `Trial/Power/WideMoveBridge.lean`
  gives the `WideRule`/`WideOwn` instance for `exists_picksOwn`; `Trial/Power/WideMoveDirect.lean`
  reduces existence to continuity of the action values in the present law
  (`exists_followsMove_of_continuous`, `moveTotalStepRule_ok`); `Trial/Power/WideMoveContinuity.lean`
  gives a trivial `WideRule` with `model = O` (`continuityRule_ok`, `sound_numbers_of_measurable`),
  `Trial/Power/WideMoveGrid.lean` proves positivity on a grid (`gridVL_pos`),
  `Trial/Power/WideMovePicked.lean` gives `exists_pickedMove_of_continuous`,
  `Trial/Power/WideMoveMeasurable.lean` updates the numbers at one state (`wideV_update_eq_countAt`),
  `Trial/Power/WideMoveAudit.lean` shows the bridge rule's score is not globally continuous
  (`not_rule_ok_of_ne_zero`), `Trial/Power/WideMovePick.lean` proves the general conditions for
  the score-zero copy of the bridge rule (`baseRule_ok`) and for `own` (`own_ok`),
  `Trial/Power/WideMovePickedContinuity.lean` proves continuity of the present power
  (`movePower_contOn_of_measurable`), `Trial/Power/WideMoveEmpty.lean` existence with no human
  players (`exists_followsMove_of_empty`), `Trial/Power/WideMoveLocal.lean` the bridge identities
  `mean_true_eq_laterPart`, `scoreMean_eq_integral`, and
  `Trial/Power/WideMoveScoreContinuity.lean` continuity of the stay/later split on sound numbers
  (`continuous_levelL_staySplit_of_sound`), `Trial/Power/WideMoveSound.lean` continuity of the Move
  value in a one-state update for measurable behaviours (`wideQMove_contOn_of_measurable`), and
  `Trial/Power/WideMoveDirectChoice.lean` the degenerate cases `β = 0` and `η = 0`,
  `Trial/Power/WideMoveDurationZero.lean` the case `ωr = 0`, and
  `Trial/Power/WideMoveLocalSound.lean` local continuity on sound numbers
  (`exists_pickedAt_of_sound`), `Trial/Power/WideMoveSufficiency.lean` the bridge numbers and
  local pick step for measurable behaviours (`bridge_pickStep_local`), and
  `WideMoveMeasurableExists.lean` **existence of a measurable following behaviour**
  (`exists_followsMove_measurable`, all `η`), `WideMoveTransport.lean` its transport to
  `FollowsMove`, and `WideMovePickedMeasurable.lean` the picked version
  (`exists_pickedMove_measurable`, `pickedMove_measurable_unique`); tools for arbitrary behaviours
  are `WideMoveNonneg.lean` (nonnegativity of the stay integral without measurability,
  `wideQMove_arg_nonneg_of_fits`), `WideMoveLevelLCriteria.lean` (when the `levelL` of a
  composition vanishes eventually: `continuousOn_levelL_comp_iff`), `WideMoveTopology.lean` (the
  simplex of laws is not discrete and limits of rules: `tendsto_wideQMove_seq_of_continuousOn`)
  and `WideMoveCountContinuity.lean` (the count at a state is continuous in the law:
  `continuous_countAt_of_measurable_bounded`), `WideMoveFiniteState.lean` (finite state space with
  measurable singletons: `wideQMove_contOn_of_finiteState`, `exists_followsMove_of_finiteState`,
  and the discrete-state versions), `WideMoveLawInvariant.lean` (present power independent of the
  present law: `PresentPowerInvariant`, `exists_followsMove_of_presentPowerInvariant`,
  `exists_followsMove_of_xi_eq_zero`, `exists_followsMove_of_aimIf_independent`),
  `WideMoveBoundary.lean` (scalar `moveArg`, `continuousOn_wideQMove_update_iff`,
  `continuousOn_wideQMove_update_of_pos`, `wideQMove_update_eq_of_stayExp_eq_zero`,
  `exists_followsMove_of_stayExp_eq_zero_or_arg_pos`), `WideMoveDegenerateCompare.lean` (uniform
  law and coincidence with `Follows` at `β = 0` or `η = 0`: `followsMove_iff_uniform_of_beta_eq_zero`,
  `followsMove_iff_follows_of_eta_eq_zero`, `followsMove_unique_of_omegaR_eq_zero`), and
  `WideMoveEmptyUnique.lean` (`followsMove_unique_of_empty`,
  `exists_followsMove_and_unique_of_empty`), `WideMoveCounter.lean` (**counterexample to the
  remaining continuity under `O.Fits` alone**: `countAt_faceLaw`, `countAt_law`,
  `presentLack_not_continuous`, `wideQMove_not_continuous`), `WideMoveLinearity.lean` (at `ζ = 1`
  with one way to aim: `densAt_eq_sum_sum`, `densAt_add`, `densAt_smul`,
  `continuous_countAt_of_linear_integrable`), `WideMoveLandingIndependent.lean` (transitions
  constant in the landing: `continuous_countAt_of_next_const`), and `WideMoveLowReduction.lean`
  (`continuousOn_lowFor_of_continuousOn_counts`, `continuousOn_presentLack_of_countAt`,
  `continuousOn_presentLack_of_rank_eq_zero`), `WideMoveLandingIndependentExists.lean`
  (constant landing map: `moveArg_update_eq_stayCoeff_add_laterCoeff`,
  `continuousOn_wideQMove_update_of_next_const`, `exists_followsMove_of_next_const`),
  `WideMoveLinearPresent.lean` (one-aim `ζ = 1` joint integrability:
  `continuousOn_presentLack_of_linear_integrable`, `continuousOn_wideLow_update_of_linear_integrable`),
  and `WideMoveLawInvariantNoZeta.lean` (law-invariant present power without `0 < ζ`:
  `wideVL_congr_now_of_presentPowerInvariant`,
  `wideQMove_congr_now_of_presentPowerInvariant`,
  `exists_followsMove_of_presentPowerInvariant_no_zeta`, `presentPowerInvariant_of_zeta_eq_zero`,
  `exists_followsMove_of_zeta_eq_zero`), `WideMoveMeasurableModification.lean` (terminal reset and
  numbers-preserving modification: `numbers_eq_of_eq_on_nonterminal`,
  `exists_followsMove_of_measurable_offTerminal`, `wideQMove_contOn_of_measurable_offTerminal`),
  and `WideMoveLinearIntegrableExists.lean` (linear-integrable sufficient condition:
  `exists_followsMove_of_linear_integrable`,
  `exists_followsMove_of_continuous_counts_of_integrable_later`), and
  `WideMoveTerminalLanding.lean` (one-step terminal landings: `continuousOn_wideQMove_update_of_next_terminal`,
  `exists_followsMove_of_next_terminal`). Still open: arbitrary
  (non-measurable) behaviours
  (`notes/weighted-metric.md`, Section 7.5); under `O.Fits` alone the continuity of the present
  lack in the law is now refuted by `WideMoveCounter.lean`; what remains is the question under
  boundedness/continuity hypotheses on `Vbar`/`VLbar` (as in `wideQMove_contOn_of_measurable`);
  the note records the reduction to the scalar integral `c q * ∫ A + ∫ B` and the measurability
  dichotomy; two earlier swarms (`smybpt5zg`, `smybq8lwv`) had left neither a proof nor a
  counterexample.
  `Trial/Power/WideGridNoZero.lean` drops zero-uniformity of densities within a cell
  (`WideModel.VariesNoZero`): at `ζ = 1` with one way to aim and `next` constant on cells the grid
  count equals the continuum count (`gridV_eq_wideV`), with the exact cell-mean identity
  `integral_gridDens_mul_eq`. `Trial/Power/WideGridCounter.lean` shows the relative bound fails
  without zero-uniformity (`counter_gap`: for every `T` a finite one-move model with
  `gridV > 2 ^ T * wideV`, `ζ = 1/2`, `counterGridV_false`, `counterWideV_false`).
  `Trial/AxiomPool/OthersRobotBlind.lean`: the three-sided reading in which the robot does not see
  the people's choice, `cautiousBlind β M = max_a min_r ∑_p β_p M a p r`, is characterised by seven
  axioms (`cautiousBlind_iff`), `cautious ≤ cautiousBlind` with the reverse false, and `TrioRobot`
  fails for it (`not_trioRobot_cautiousBlind_uniform`).
  `Trial/Rules/EndlessRoomDifferent.lean` and `EndlessRuleContinuation.lean`: an
  action-dependent-duration room (`normalizedRoomEquation_root_unique` for `0 ≤ β/η ≤ 1`) and the
  zero-exponent base case `steady_exactly_one_of_beta_eq_zero` under `TimeRuns`, with
  `EndlessRoomRoots.lean` (steady policies ↔ positive roots of the one-room equation),
  `EndlessRoomReduction.lean` and `EndlessRuleObstruction.lean` (the equal-time helper lemma fails
  under `TimeRuns` at `β = η`, but uniqueness stays open). `EndlessRoomUnique.lean`: uniqueness in
  the no-waypoint room with positive action-dependent durations for `0 ≤ β ≤ η` without `SameTime`;
  `EndlessChain.lean`: the like for two one-way coupled rooms; `EndlessRuleStrictObstruction.lean`,
  `EndlessRuleGeneralObstruction.lean`: the helper step fails for every `0 < β/η < 1`.
  `EndlessTripleChain.lean`: three-room one-way chain uniqueness; `EndlessConstantBaseline.lean`:
  uniqueness for any finite model with zero power during moves and edge value `1/ωr`
  (`ConstantBaseline.steady_exactly_one`, feedback cycle `numericCycle_open_case`).
  `EndlessMultiRoom.lean`: a room with a stay action and finitely many leave actions of their own
  durations has a unique consistent policy.
  `EndlessSelfReferentialLevel.lean`: the rule whose score reads the long-term power of later
  situations is written as a coupled system and shown equivalent to the steady fixed-point system
  (`exists_coupled_iff_exists_steady`, `coupled_exists`, `LevelRecursion.unique`).
  `EndlessCoupledDirect.lean`: direct long-term-power formulations of coupled uniqueness:
  policy equality determines counts and levels (`coupled_unique_of_policy_eq`), with direct-`L`
  criteria at `β = 0`, under `SameTime` + `NoHand`, common levels (`LevelActionEquations`,
  `MoveLawsIndependent`), the generic transfer `coupled_exactly_one_of_steady_policy_unique`,
  concrete one-room, powered-chain and acyclic-chain instances, and the degenerate cases
  `exists_coupled_level_ne_of_eta_eq_zero` and `not_coupled_of_empty_menu`.
  `EndlessCoupledVaryingCounterexample.lean` (`two_coupled_policies`): two different coupled
  policies in the varying-power room. `EndlessCoupledZeroEta.lean` (`zero_eta_levels_not_unique`):
  level uniqueness fails at `η = 0` while the policy stays uniform.
  `EndlessCoupledEdgeParameter.lean`: explicit root `edgeRoot`, levels `edgeLevel`, policy
  `edgePolicy` and coupled solution `edgeCoupled` for every positive edge value at `β = η`, with
  continuity and strict monotonicity in the edge value (`continuousOn_edgeRoot`,
  `edgeRoot_strictAntiOn`, `continuousOn_edgePolicy_true/false`, `edgePolicy_true_strictMonoOn`,
  `edgePolicy_false_strictAntiOn`, `continuousOn_edgeLevel`).
  `EndlessParametricRoot.lean`: a unique positive root of a strictly monotone scalar equation
  depends continuously on the parameter (`continuousOn_of_unique_root_mono`,
  `continuousOn_uniquePositiveRoot_mono`). `EndlessSelfReferentialMoveLaws.lean`: a finite room
  whose staying move law itself mixes two duration laws with a weight reading `levelL 1 w`, with
  the scalar self-map `selfRoomMap`, existence of a fixed point by the intermediate value theorem
  (`selfRoomMap_exists_fixedPoint`) and uniqueness under contraction or strict monotonicity
  (`fixedPoint_unique_of_contractionOn`, `fixedPoint_unique_of_strictMono_sub`).
  `EndlessLevelReadingKernel.lean`: the level-reading move-law room is tied to its scalar map:
  every coupled solution gives a positive fixed point of `selfRoomMap` at `w = lowValues 1 L home`
  (`moveCoupled_fixedPoint`), a positive fixed point gives the canonical solution
  (`moveCoupled_of_fixedPoint`, `moveCoupled_canonical_iff_fixedPoint`), hence existence
  (`moveCoupled_exists`, `moveCoupled_exists_canonical`) and existence is equivalent to a positive
  scalar fixed point (`moveCoupled_exists_iff_positive_fixedPoint`); contraction or strict
  monotonicity gives level uniqueness on `places` and policy uniqueness at `home`
  (`moveCoupled_unique_on_places_of_contractionOn`, `moveCoupled_unique_of_strictMono_sub`), with
  the explicit constant-half instance `moveCoupled_constantHalf_exactly_one`.
  `EndlessLogisticLevelContraction.lean`: the nonconstant law `levelLogistic x = sigmoid (log 2 * x)`
  at discounts `1/4, 1/2, 1` and `v = 2` reduces the scalar map to
  `1 + (w + 1)/(4w + 6)`, derivative at most `1/50` on `[1,2]`, with unique positive root
  `(√113 − 1)/8` (`existsUnique_positive_selfRoomMap_levelLogistic_fixedPoint`).
  `EndlessLevelReadingIteration.lean`: quantitative fixed-point theory for `selfRoomMap`, with
  contractive value iteration (`selfRoomMap_iterate_tendsto_fixedPoint`) and uniqueness
  (`selfRoomMap_existsUnique_fixedPoint`). `EndlessLevelReadingBoundary.lean`: boundary values
  `v = 1`, `e₀ = 0`, unit discounts and non-positive weights
  (`existsUnique_isFixedPt_selfRoomMap_v_one`, `existsUnique_isFixedPt_selfRoomMap_e₀_zero`,
  `existsUnique_isFixedPt_selfRoomMap_unit_discounts`).
  `EndlessLevelReadingDiscontinuous.lean`: a non-continuous weight in `[0,1]` realisable by
  exponential discounts gives no positive fixed point
  (`not_exists_positive_fixedPoint_boundaryStepΦ`, `boundaryStepΦ_discounts_realizable`).
  `EndlessChainLevelReadingKernel.lean`: the two-room chain with mixed staying laws reading each
  room's long-term level (`mixedChainData`, `chainLevelData`, `MoveCoupledChain`), the bridge
  `moveCoupledChain_fixedPoints`, `mixedChain_steady_of_fixedPoints`,
  `moveCoupledChain_of_fixedPoints`, `moveCoupledChain_canonical_iff_fixedPoints`, existence
  `moveCoupledChain_exists` and `moveCoupledChain_exists_iff_positive_fixedPoints`, uniqueness
  `moveCoupledChain_unique_on_places_of_contractionOn` / `_strictMono_sub`, and the constant-half
  example `halfChainLowerValue_fixed`, `halfChainUpperValue_fixed`.
  `EndlessChainNonunique.lean`: continuous `twoFixedΦ` with two positive fixed counts `4/3` and
  `17/12` realized by positive durations, giving `moveCoupled_twoFixedΦ_not_unique`.
  `EndlessChainComparativeStatics.lean`: constant-half two-room values for arbitrary edge value
  `v` (`halfChainLowerValueAt = 1 + a(v−1)`, `halfChainUpperValueAt = 1 + a²(v−1)`), strict
  monotonicity, continuity and limits (`halfChainValuesAt_strictMono`,
  `continuous_halfChainLowerValueAt`, `tendsto_halfChainLowerValueAt_atTop`).
  `EndlessTwoFixedCompletion.lean`: packaged `ContinuousTwoFixedWitness`, closed-form bounds for
  the two-fixed scalar map and `moveCoupled_twoFixedΦ_home_value_gap` (gap `1/12`).
  `EndlessChainReconstruction.lean`: every two-room coupled solution is reconstructed from its
  home low values (`moveCoupledChain_lowValues_eq_reconstructed_on_places`,
  `moveCoupledChain_level_eq_reconstructed_on_places`,
  `moveCoupledChain_levels_on_places_eq_iff_home_lowValues_eq`,
  `moveCoupledChain_canonical_representative`).
  `EndlessChainTwoRoomNonunique.lean`: φ = `twoFixedΦ` with positive durations and lower fixed
  values `4/3`, `17/12`, upper values `41/36`, `169/144` gives two distinct `MoveCoupledChain`
  solutions differing at both `upHome` and `downHome` (`moveCoupledChain_twoFixedΦ_not_unique`,
  `twoRoom_twoFixedΦ_specification`).
  `EndlessTargetReadingChain.lean`: target-reading variant (`targetLevelData`, `TargetCoupledChain`,
  `targetCoupledChain_fixedPoints`, `targetCoupledChain_of_values`,
  `targetCoupledChain_exists_canonical`, `targetCoupledChain_exists`,
  `targetCoupledChain_canonical_iff`, `targetCoupledChain_unique_on_places`).
  `EndlessFixedPointInversion.lean`: scalar inversion of the one-room fixed-point equation
  (`selfRoomMap_fixed_iff_levelDiscount`, `selfRoomMap_fixed_iff_requiredWeight`,
  `selfRoomMap_fixed_one_iff`, `fixedPoint_weight_difference`, special cases `v = 1`, `e₀ = 0`,
  `e₁ = e₂`).
  `EndlessChainProductContraction.lean`: simultaneous product map with
  `ChainProductLipschitz`, `ChainProductContractionOn`, `chainProductMap_fixedPoint_unique`,
  `chainProductMap_picard`, `moveCoupledChain_of_productFixedPoint`,
  `moveCoupledChain_exists_of_productContraction`,
  `moveCoupledChain_unique_on_places_of_productContraction`, and the constant-half contraction
  `chainProductContraction_constantHalf_unit`, `constantHalf_unit_edge_two_picard`.
  `EndlessChainGeneralProductContraction.lean`: arbitrary finite chain `Fin n` product map
  (`GeneralChainData`, `generalChainProductMap`, `GeneralChainProductContractionOn`,
  `generalChainProductMap_picard`, `generalChainProductMap_exists_unique`).
  `EndlessChainGeneralRecursion.lean`: nested scalar equations for arbitrary `n`
  (`roomMap`, `NestedFixedPoints`, `exists_nestedFixedPoints`, `nestedFixedPoints_unique`,
  `roomUnique_of_contractionOn`, `roomUnique_of_strictMono_sub`).
  `EndlessChainGeneralLadder.lean`: explicit uniform-chain ladder
  `ladderValue n δ v i = 1 + (δ/(2−δ))^(n−i) (v−1)`
  (`ladderValue_nested`, `uniformNestedFixedPoints_unique`, `ladderValue_strictMono`).
  `EndlessChainGeneralStatics.lean`: List-based general chain reconstruction and comparative
  statics (`GeneralChainFixedPoints`, `fixed_eq_constantGeneralChainValues`,
  `constantGeneralChainValues_strictMono`).
  `EndlessTargetReadingLadder.lean`: arbitrary finite target-reading ladder
  (`targetValues`, `TargetLadder.pos`, `targetLadder_unique`, `targetValues_constant_drop`).
  `EndlessChainLevelReadingKernelN.lean`: arbitrary finite `n` `OpenHier`/`Coupled` kernel
  (`Room`, `generalChainData`, `generalChainLevelData`, `MoveCoupledChainN`,
  `moveCoupledChainN_fixedPoints`, `moveCoupledChainN_of_fixedPoints`,
  `moveCoupledChainN_canonical_iff_fixedPoints`, `moveCoupledChainN_exists`,
  `moveCoupledChainN_unique_on_places`, contraction/strictMono uniqueness, counts/policy uniform).
  `EndlessChainGeneralReconstruction.lean`: uniform ladder equivalences and one-/two-room
  reconstruction (`nestedFixedPoints_iff_uniformNestedFixedPoints`,
  `moveCoupledChain_reconstruction_on_places`,
  `moveCoupledChain_constantHalf_unit_canonical_ladder`).
  `EndlessTargetReadingFin.lean`: finite-index target-reading ladder
  (`TargetNestedFixedPoints`, `targetValuesN`, `targetValuesN_constant`,
  `targetNestedFixedPoints_two_iff`).
  `EndlessCyclicLevelReadingKernel.lean`: cyclic rooms on `Fin n` with wrap-around successor,
  the coupled kernel (`CyclicFixedPoints`, `cyclicCoupled_of_fixedPoints`,
  `cyclicCoupled_canonical_iff`, `cyclicCoupled_exists`, `cyclicCoupled_unique_on_places`),
  the product-map Brouwer existence and contraction/Picard theory
  (`cyclicProductMap_exists`, `cyclicProductMap_picard`,
  `cyclicProductMap_fixedPoint_unique`), the constant-vector criterion
  `eq_one_of_constant_cyclicFixedPoints`, and zero-duration non-uniqueness
  `cyclicFixedPoints_zero_nonunique`.
  `EndlessCyclicScalarFixedPoints.lean`: standalone cyclic scalar data (`CyclicScalarData`,
  `CyclicProductContractionOn`, `cyclicProductMap_picard_one`, `cyclicProductMap_existsUnique`,
  `uniformCyclicProductMap_picard`).
  `EndlessCyclicAffine.lean`: constant-weight affine cyclic system
  (`selfRoomMap_uniform_eq_affine`, `uniformCyclicFixedPoints_unique`,
  `uniformCyclicFixedPoints_const_at_one`, `uniformCyclicFixedPoints_not_unique_at_one`).
  `EndlessCyclicCut.lean`: cyclic vectors as one-way cuts with edge repeated room zero
  (`cyclicValues`, `isCyclicCut_cyclicValues_iff`, `cyclicValues_cutRooms_of_isCyclicCut`,
  `cyclicFixedPoints_cutRooms_of_isCyclicCut`), constant-one solution and positivity
  (`cyclicFixedPoints_one`, `exists_positive_cyclicFixedPoints`), explicit forward map
  (`nextValue`, `roomMap_eq_iff_nextValue`, `cutMap`, `cutValues`, `cutValues_forward`).
  `EndlessChainScalarCoherence.lean`: coherence of the scalar nested, product-map and
  list-based finite-chain layers (`toProductData`, `nestedFixedPoints_iff_isFixedPt`, existence
  and uniqueness transfers, `uniformNestedFixedPoints_iff_nestedFixedPoints`,
  `ladderValue_nestedFixedPoints`, `ladderValue_isFixedPt`, `eq_ladderValue_of_nestedFixedPoints`).
  `EndlessBranchingRankedRooms.lean`: finite branching room graphs (`RoomGraph` with
  `next : ι → Option ι` and decreasing rank), `RoomDiscounts`, rank-by-rank existence
  (`exists_layerSolution`, `exists_roomSolution`), interval bounds, uniqueness from contraction or
  strict monotonicity (`roomFixedPoints_unique_of_contractionOn`,
  `roomFixedPoints_unique_of_strictMono_sub`), uniform depth ladder
  (`branchingLadderValue_uniformFixed`, `eq_branchingLadderValue_of_uniformFixed`), chain
  specialisation (`chainRoomGraph`) and star non-uniqueness from `twoFixedΦ`
  (`two_positive_branchingSolutions_twoFixedΦ`).
  `EndlessBranchingSymmetry.lean`: relabelling isomorphisms of room systems, transport of solutions
  and orbit-constancy under uniqueness (`RoomSystemIso.isSolution_comp`,
  `RoomSystem.IsSolution.eq_of_homogeneous`, `star_isSolution_leaf_eq`).
  `EndlessBranchingOptionCoupling.lean`: the `Option ι` branching model and the coupled ↔
  room-local correspondence (`moveCoupledBranching_fixedPoints`,
  `moveCoupledBranching_of_fixedPoints`, `moveCoupledBranching_canonical_iff_fixedPoints`,
  `moveCoupledBranching_exists_iff_positive_fixedPoints`).
  `EndlessBranchingLevelReadingKernel.lean`: model-level branching kernel (`branchModel`,
  `MoveCoupledBranch`, `moveCoupledBranch_fixedPoints`, `moveCoupledBranch_of_fixedPoints`,
  `moveCoupledBranch_canonical_iff_fixedPoints`, policy/counts lemmas).
  `EndlessBranchingDynamics.lean`: affine branching room systems, path slopes and comparative
  statics (`branchValue_isFixed_of_affine`, `branchValue_unique_of_affine`,
  `branchValue_strictMono_edge`, `iterate_branchRoomMap_eq_branchValue_of_rank_lt`).
  `EndlessInfiniteRay.lean`: infinite ray truncations and solutions (`rayTruncValue_tendsto_one`,
  `rayFixedPoints_bounded_unique`, `rayUnbounded_fixed`, `rayFixedPoints_nonunique`).
  `EndlessWeightedBranching.lean`: convex multi-successor branching and Lipschitz estimates
  (`StochasticWeights`, `branchMap_mem_branchBox`, `dist_branchMap_le`).
  `EndlessWellFoundedRooms.lean`: global well-founded branching recursion without finiteness
  (`outsideBelow`, `chosenRoomValue`, `wellFoundedRoomValue`, `wellFoundedRoomValue_spec`,
  `exists_wellFoundedRoomSolution`, uniqueness transfers, binary-tree ladder).
  `EndlessBranchingInfiniteForest.lean`: independent well-founded forest solution, finite-layer
  compatibility, uniqueness on contraction/strict monotonicity, infinite uniform ladder, binary
  tree and infinite ray examples.
  `EndlessBranchingQuantitativeDynamics.lean`: affine error identities, geometric Picard bound
  `abs_iterate_branchRoomMap_sub_branchValue_le`, convergence, canonical `branchDepth`,
  constant-slope and depth-decay formulas.
  `EndlessWeightedBranchingBanach.lean`: Banach fixed point for the weighted multi-successor
  kernel (`WeightedBranchContraction`, `branchMap_fixedPoint_unique`, `branchMap_picard`,
  `branchMap_fixedPoint_exists`, `branchFixed_unique_in_box`, homogeneous affine formula).
  `EndlessBranchingTargetReading.lean`: target-reading branching model, coupled correspondence,
  comparison with level reading and ranked target solutions with uniqueness.
  `EndlessBranchingSymmetryReduction.lean`: inverse relabelling and transport, layered star
  leaf-swap orbit constancy, symmetric scalar reduction and affine two-slope solution.
  `EndlessWeightedBranchingSymmetry.lean`: equivariant weighted systems (`WeightedSystemIso`,
  `branchMap_comp`, fixed-point/box transport, unique-fixed-point transport).
  `EndlessWeightedDeterministicBridge.lean`: deterministic rows (`diracP`, `detP`), operator and
  fixed-point correspondence with ranked rooms, Banach/Picard transfer and deterministic-weight
  ranked extraction.
  `EndlessWeightedBranchingOrderSharpness.lean`: Knaster–Tarski least/greatest fixed points and
  explicit K = 1 non-unique one-room system.
  `EndlessWeightedBranchingPerturbation.lean`: interval-box Lipschitz and fixed-point perturbation
  bounds, edge-value and row-weight sensitivity, homogeneous affine sensitivity.
  `EndlessWeightedBranchingStability.lean`: sharp perturbation bound, stochastic-row outside
  identities and weight/edge-value stability bounds.
  `EndlessCyclicRankedComparison.lean`: `Fin 4` two-cycle nonconstant positive solutions,
  rotation equivariance and two coupled solutions.
  `EndlessWaypointTargetReading.lean`: `WaypointBranchData` (self, target and missing waypoint),
  coupled equivalence, ranked existence/uniqueness and Banach contraction.
  `EndlessMissingWaypointWeightedTarget.lean`: weighted target reading with missing successors,
  contraction existence, deterministic recovery and missing-chain example.
  `RoughCoupledStrict.lean`: exact gap identity, rank-two strict separation of the coupled
  recurrence from the refined recurrence for `β > 0`, propagation to every horizon and
  misplaced-chance consequences (`softMisplacedBoundInf_lt_powerRec_of_two_le`).
  `RoughBoundaryContinuity.lean`: joint continuity of the missing-waypoint and coupled
  recurrences in softness and error inputs (`m9_tendsto_wayBounds`, `m9_tendsto_coupledBounds`).
  `EndlessCoupledSteadyEquivalence.lean`: policy and whole-solution uniqueness equivalences
  between coupled and steady systems on `StaysIn F` for `η ≠ 0`, plus the value-specified
  steady-to-coupled construction.
  `EndlessCoupledReadingBoundary.lean`: coupled boundary regimes at `v = 1` and zero durations
  without continuity, and non-existence for discontinuous positive-duration reading.
  `EndlessIntervalSlopeUniqueness.lean`: interval-only contraction/Lipschitz uniqueness criteria,
  clipped affine slope example and explicit contraction constant.
  `EndlessBranchingAffineCoupling.lean`: coupled branching solutions equal affine `branchValue`
  under equal staying discounts, uniqueness on places and symmetry/constancy consequences.
  `EndlessPolicyFiber.lean`: exact policy fibers for fixed counts/levels, unforced-coordinate
  freedom, soft-rule score/tie lemmas and policy-vs-level separation examples.
  `EndlessBoundarySolutionFiber.lean`: off-history perturbation freedom, boundary fibers at
  `v = 1` and zero durations, agreement on places/counts and fiber equivalences.
  `EndlessReadingTaxonomyStar.lean`: three-room star separating self-reading non-uniqueness from
  target-reading uniqueness, with waypoint-reading implications.
  `EndlessWaypointReadingTaxonomy.lean`: ranked waypoint uniqueness/existence and equivalence
  with self and target reading (`selfReading_not_ranked`).
  `EndlessWeightedCyclicCoupling.lean`: weighted cyclic `CyclicRoom n` coupled model and
  basic move/rule/`lowAfter` lemmas.
  `EndlessCoupledQuantitativeStability.lean`: residual-to-distance and edge-value Lipschitz
  bounds, sharp zero-duration case.
  `EndlessWeightedCyclicTheory.lean`: weighted cyclic scalar/coupled correspondence, canonical
  existence, contraction uniqueness and Picard convergence.
  `EndlessWeightedCyclicKernel.lean`: discounted fixed-point form, canonical coupled solution and
  scalar-uniqueness transfers.
  `EndlessWeightedCyclicOrder.lean`: weighted stochastic equivalence, monotonicity/conservation
  laws, invariant box, constant solution and least/greatest fixed points.
  `EndlessWeightedCyclicSharpness.lean`: Dirac/terminal specializations, zero/one-room examples
  and non-contraction pair example.
  `EndlessWeightedCyclicRotation.lean`: constancy under contraction/affine laws and Dirac
  finRotate rotation fixed points.
  `EndlessCyclicComparativeStatics.lean`: simultaneous least/greatest boxed fixed points for
  ordered monotone updates and weighted cyclic comparative statics.
  `EndlessSymmetryBreakingStar.lean`: explicit symmetric star with asymmetric transported coupled
  solutions (spontaneous symmetry breaking), lifted to `MoveCoupled`.
  `EndlessOpenFiberCardinality.lean`: `readPolicy` preimage description of fibers, infinite
  fibers from unforced coordinates and zero-eta instances.
  `EndlessOpenLevelResidual.lean`: residual-to-distance bounds for coupled home levels and
  iterates.
  `RoughHorizonGrowth.lean`: geometric comparison of paced/even powers, limits and lower-pace
  bounds for every fixed budget K≥3.
  `RoughTripleMenu.lean`: explicit three-action menu beyond the exact two-action cap
  (`not_menuMeanBound_three_exactCap`).
  `LedgerTwoPersonQuadraticEnvelope.lean`: recursive quadratic majorant, origin bounds and
  normalized horizon-four ratio `113/288`.
  `LedgerTwoPersonExtremalLargeOffset.lean`: exact large-offset reduced horizon-three formula,
  upper bound and equality/attaining classifications.
  `EndlessWeightedCyclicInverse.lean`: forced outside value inversion, exact stochastic
  realization criterion and constructive one/two-support rows.
  `EndlessWeightedCyclicOperator.lean`: fundamental-matrix/Neumann identities, discounted harmonic
  functions, occupation flow and leakage.
  `EndlessWeightedCyclicPositiveMaximum.lean`: positive harmonic maximum principle, affine
  slope-one classification and zero-duration examples.
  `EndlessWeightedCyclicFixedLattice.lean`: complete lattice of boxed fixed points, extremal
  post/pre-fixed fixed points and absorbing-pair lattice counterexample.
  `RoughStructuralMenus.lean`: support/powersum comparison laws, menu-embedding invariance and
  support-value separation for `tiltedMean`.
  `RoughMenuNormalize.lean`: normalization/attach lemmas, budget/factor monotonicity, `Fin K`
  reduction and failure of the exact two-action cap for every K≥3.
  `RoughTripleBounds.lean`: power-sum inequality and witness `yStar/2 < 419/319`.
  `RoughExplicitMenuGrowth.lean`: exact-menu growth theorem.
  `LedgerTwoPersonSaturationThree.lean`: saturation vector, strict radial improvement and
  exact threshold classification `radialValue_three_eq_abs_iff`.
  `LedgerTwoPersonReducedGeometry.lean`: valid set as convex vector box, data round trips and
  action-swap invariance/classification.
  `RoughFiniteMenuCap.lean`: `cardFactor`, coefficient/derivative bounds, tilted-mean card
  factor estimates and `menuMeanBound_cardFactor`.
  `RoughMenuDerivative.lean`: raw/coefficient path derivative identity and log-tiltedMean
  derivative lemmas.
  `RoughFiniteBudgetHorizon.lean`: fixed-budget least level/power bounds have supremum equal to
  the unrestricted high-tilt bound at every horizon.
  `EndlessWeightedCyclicResolventStability.lean`: second resolvent identity, perturbation formula
  and residual stability bounds for discounted harmonic/affine cyclic systems.
  `EndlessWeightedCyclicJensen.lean`: Jensen gap signs, exact variance gap and convexity
  propagation for zero-duration weighted cyclic fixed points.
  `EndlessWeightedCyclicDirichlet.lean`: symmetric Dirichlet quadratic form, nonnegativity and
  minimizer/harmonic equivalence.
  `EndlessWeightedCyclicStructured.lean`: equal-discount reduction, harmonic characterization and
  four-room circulant mode decomposition.
  `EndlessWeightedBranchingAffineOperator.lean`: affine branching as discounted harmonic equation,
  fundamental-matrix uniqueness and a non-constant two-room example.
  `EndlessWeightedCyclicAdjointDuality.lean`: transpose adjoint harmonicity, fundamental-matrix
  transpose, occupancy and pairing identities, cycle-product reversal, two-room example.
  `EndlessWeightedCyclicEntropicTropical.lean`: log-sum-exp soft Bellman vs max-plus tropical
  bounds, contraction and fixed-point existence/uniqueness.
  `EndlessWeightedCyclicMonotoneIteration.lean`: monotone bottom/top box iterates, least/greatest
  criteria, contraction convergence and exact one-room example.
  `EndlessWeightedCyclicTropicalConvergence.lean`: soft/tropical Bellman disturbance bound,
  fixed-point error `ρ |log p| / (β (1−ρ))`, uniform `O(log n / β)` bound and convergence.
  `EndlessWeightedCyclicTropicalConvergenceExample.lean`: uniform weights and two-room example at
  `β = log 2` with explicit error bound.
  `EndlessWeightedCyclicOccupancyConservation.lean`: expected visits, lifetime, hitting/killing
  probabilities, conservation identities and two-room example.
  `EndlessWeightedCyclicDiscountAsymptotics.lean`: Neumann partial sums, norm remainders, Taylor
  expansions and two-cycle `λ → 1` average limit.
  `EndlessWeightedCyclicMinimax.lean`: Sion mixed saddle/determinacy, cyclic lower/upper Bellman
  operators, saddle fixed points and matching-pennies mixing example.
  `RoughCapThreeHarmonic.lean`: harmonic-mean form at exponent one, factor-one bound and exact
  classification `MenuMeanBound Ar K 1 c ↔ 1 ≤ c`.
  `RoughCapThreeSecondOrder.lean`: second log-coordinate derivative as a variance difference,
  concavity at exponent one and exact three-action rational curvature witnesses.
  `RoughCapThreeSharpBudget.lean`: sharp universal menu constant as infimum, monotonicity, bounds,
  `K = 1`/exponent-one values, and lower bounds `yStar/2`, `5/4` for `K ≥ 3`.
  `RoughCapThreeCoefficient.lean`: exact exponent-three coefficient ratio, minimum-entry scale
  bound and negative-coefficient bound `32/243`.
  `LedgerTwoPersonRatioStructure.lean`: exact low-horizon ratios, strict oscillation
  `19/50 < originRatio 3 < originRatio 1`, non-monotonicity, rational bounds for
  `leastConstantFromTwo` and later-attainment alternatives.
  `LedgerTwoPersonHorizonFiveIntervals.lean`: square-certified tangent lower bound, explicit
  reduced-offer certificates through horizon five, quadratic upper bound and exact large-offset
  values.
  `EndlessWeightedCyclicInversePositivity.lean`: entrywise positivity of Neumann powers and the
  fundamental matrix, monotonicity, residual comparison and subsolution/supersolution sandwiches.
  `EndlessWeightedCyclicMinimaxDynamics.lean`: finite-horizon determinacy, contraction convergence
  of lower/upper horizon values and perturbation stability.
  `EndlessWeightedCyclicCirculantSpectral.lean`: cycle harmonic space at unit/strict discount,
  constant and alternating modes, explicit numeric eigenchecks.
  `EndlessWeightedCyclicDiscountLimit.lean`: two-sided resolvent Lipschitz bound, continuity at
  unit discount and explicit regular/singular two-cycle limits.
  `RoughCapThreeUpper.lean`: three-action absolute-coefficient bounds and the improved genuine
  menu bound `MenuMeanBound (Fin 3) 3 2 (3 / 2)` (`sharpMenuConstant 3 2 ≤ 3/2`).
  `RoughCapThreeSymmetry.lean`: common-rescaling laws for softmax weights/coefficients and
  normalized/scaled/swapped Fin 3 witnesses.
  `RoughCapThreeStructure.lean`: budget-two vs budget-three separation at exponent two and
  right-continuity of `sharpMenuConstant` at exponent one.
  `RoughCapThreeUpperThree.lean`: exponent-three improved menu bound
  `MenuMeanBound (Fin 3) 3 3 (371 / 243)` and `sharpMenuConstant 3 3 ≤ 371 / 243`.
  `RoughCapThreeBridge.lean`: infinitesimal–finite bridge between coefficient sums and
  `MenuMeanBound`, sharp witness `419/319 ≤ sharpMenuConstant K 3` for `K ≥ 3`, and
  non-admissibility below `419/319`.
  `RoughCapThreeTwoLevelWitness.lean`: two-level rational witnesses `(1,44/15,44/15)` and
  `(1,107/17,107/17)` improving the exponent-three and exponent-two lower bounds.
  `RoughCapThreeTwoLevelBest.lean`: best two-level witnesses `(1,311/106,311/106)` and
  `(1,1026/163,1026/163)` with sharp lower bounds.
  `RoughCapThreeTwoLevelExact.lean`: exact rational two-level coefficient-sum formulas and
  witnesses `44/15`, `44/7`.
  `RoughCapThreeExponentBounds.lean`: increasing rational lower-bound chain at exponents 2–6.
  `RoughCapThreeExponentFourUpper.lean`: exponent-four upper bound `6283/4096`.
  `RoughCapThreeExponentLimit.lean`: budget-two exponent limit `yStar/2` and witnesses.
  `RoughCapThreeExponentRegularity.lean`: derivative of exponential softmax weights in the exponent.
  `EndlessWeightedCyclicSoftVariational.lean`: monotonicity in inverse temperature, residual-energy
  variational certificate and unique minimizer.
  `EndlessWeightedCyclicNonlinearSoft.lean`: monotone-contraction fixed-point comparison and soft
  Bellman derivative identities.
  `EndlessWeightedCyclicCirculantFourier.lean`: complex Fourier roots, basis, eigenvalues and
  harmonic-space classification for arbitrary cycle size.
  `EndlessWeightedCyclicSingularSplitting.lean`, `EndlessWeightedCyclicSingularDiscount.lean`:
  projection/group-inverse splitting and exact pole-plus-transverse singular discount limit.
  `EndlessWeightedCyclicStochasticShapley.lean`, `...Contest.lean`: multi-room Shapley operator
  monotonicity, subsolution/supersolution bounds and contest-value correspondence.
  `RoughCapThreeNegativeBound.lean`: negative coefficient `≤ 1/11` at exponent two, improved
  `MenuMeanBound (Fin 3) 3 2 (15/11)` and `sharpMenuConstant 3 2 ≤ 15/11`.
  `RoughCapThreeTwoLevelClass.lean`: full derivative/critical-root classification of the
  exponent-three two-level sum and unique maximizing interval.
  `RoughCapThreeVariational.lean`: continuity in `q` and `s`, compactness/attainment and
  variational characterization of the sharp constant.
  `RoughCapThreeHigherExponentWitness.lean`: improved rational witnesses at exponents 4–6.
  `RoughCapThreeTwoLevelDerivatives.lean`: derivative formulas for the exponent-two and
  exponent-three two-level sums and their link to `RoughCapThreeTwoLevelExact`.
  `RoughCapThreeSimplexVariational.lean`: continuity and scaling/relabeling invariance plus
  compact-simplex attainment.
  `LedgerTwoPersonOptimalSecondOffer.lean`: centered horizon-three value equals `fourCandidate`
  and `fourOffer` is optimal among all valid second offers.
  `LedgerTwoPersonHorizonFourRadial.lean`: offset-`1/2` bounds `7/9 ≤ radialValue 1 4 (1/2) ≤ 43/48`,
  saturation `|h| ≥ 2` and exact `radialValue 1 4 2 = 2`.
  `LedgerTwoPersonTailAttainment.lean`: tail criterion for finite attainment of the supremum and
  explicit `19/50` horizon-three corollaries.
  `RoughCapThreeTwoLevelMaxTwo.lean`: complete exponent-two two-level maximum classification
  with unique critical root, derivative signs and value bounds.
  `RoughCapThreeBetterLower.lean`: closer rational witnesses `70792/11247` (s=2) and
  `39030/13303` (s=3) with sharper lower bounds.
  `RoughCapThreeSignUpper.lean`: exponent-two sign-region estimate `∑ |menuCoeff| ≤ 13/10` and
  packaged `MenuMeanBound (Fin 3) 3 2 (13/10)`, `sharpMenuConstant 3 2 ≤ 13/10`.
  `RoughCapThreeFourThirds.lean`: compatibility consequence `sharpMenuConstant 3 2 ≤ 4/3`.
  `RoughCapThreeThreeDistinctLower.lean`: three-distinct exponent-three witness improving the
  two-level lower bound.
  `RoughCapThreeTwoLevelFour.lean`: exponent-four two-level maximum classification and improved
  witness `1013/472`.
  `RoughCapThreeBetterLowerTwo.lean`: three-distinct exponent-two witness improving the
  two-level lower bounds.
  `RoughCapThreeSingleNegativeSharp.lean`: exact sign criteria and sharp single-negative bound
  `≤ 4499/50000` at exponent two with witness `21/4`.
  `RoughCapThreeNegativeMassLemmas.lean`: exponent-three negative-mass polynomial, normalized
  coefficient and power-mean estimates.
  `RoughCapThreeThreeTwoNegative.lean`: exponent-three joint negative-mass cap
  `sum_abs_menuCoeff_three_le_33_25`, `MenuMeanBound (Fin 3) 3 3 (33/25)` and
  `sharpMenuConstant 3 3 ≤ 33/25`.
  `RoughCapThreeMediantLower.lean`: mediant and continued-fraction diagonal exponent-three
  witnesses improving the lower bound.
  `RoughCapThreeMaxValueBounds.lean`: width-`10⁻¹⁴` maximizer localization and sharp value bounds
  at exponents two and three.
  `RoughCapThreeBelowThirteenTenths.lean`: exponent-two cap `12901/10000` (pointwise
  `22901/20000`), packaged `MenuMeanBound (Fin 3) 3 2 (12901/10000)`.
  `RoughCapThreeLowerThreeBetter.lean`: closer exponent-three witness `257003/87597` improving the
  lower bound.
  `RoughCapThreeFourEntryLower.lean`: four-entry exponent-three witness establishing budget
  separation above `7/5` and above `371/243`.
  `RoughCapThreeExponentFourSharp.lean`: exponent-four cap `13/9` and `MenuMeanBound (Fin 3) 3 4
  (13/9)`.
  `RoughCapThreeBelow12901.lean`: exponent-two cap `322509/250000` with pointwise certificate
  `572509/500000`.
  `RoughCapThreeExactCaseCap.lean`: exact sign-case cap equals `fTwo`, maximizer localization and
  closeness bounds.
  `RoughCapThreeBelow33_25.lean`, `...Bracket.lean`: exponent-three cap `657/500`, negative mass
  `157/1000` and witness bracket.
  `RoughCapThreeExponentFourTight.lean`: exponent-four cap `10/7` via negative bound `3/28`.
  `RoughCapThreeLowerWitness24.lean`: closer lower witnesses at exponents 3 and 4.
  `RoughCapThreeExponentChain2.lean`: rational exponent and budget ordering chains.
  `RoughCapThreeBelow322509.lean`: exponent-two cap `12900355/10000000` and pointwise
  certificate `114501775/100000000`.
  `RoughCapThreeBelowTenSevenths.lean`: exponent-four cap `357/250` via negative bound `107/1000`.
  `RoughCapThreeTightBrackets.lean`: width-`10⁻⁵`/`10⁻³` sharp-constant brackets and budget
  separators.
  `RoughCapThreeExactCaseFour.lean`: exact exponent-four sign case, `caseCapFour = fFour`, sharp
  maximizer interval and witness gap bounds.
  `RoughCapThreeTightBracketsM3.lean`: width-`10⁻⁶`/`10⁻³` brackets, arithmetic midpoints and
  four-entry budget ordering.
  `RoughCapThreeBelow657_500.lean`: exponent-three cap `328467/250000` with pointwise
  `578467/500000` and negative mass `78467/500000`.
  `RoughCapThreeGlobalFourCap.lean`: exponent-four joint cap `661/500` and `< 4/3`.
  `RoughCapThreeBelow258007.lean`: exponent-two cap `12900353639/10000000000`.
  `RoughCapThreeBelow661.lean`, `...Bracket.lean`: exponent-four caps `66023/50000` and
  `2641/2000` with witness bracket.
  `RoughCapThreeBelowCardSix.lean`: exponent-six cap `7/5`, below `cardFactor 3 6`.
  `RoughCapThreeFourEntryBetter.lean`: improved four-entry exponent-three witness and
  separations.
  `RoughCapThreeBelow328467.lean`: exponent-three cap `3284668193/2500000000` with `<10⁻⁹`
  witness gap.
  `RoughCapThreeBelowCardFive.lean`: exponent-five cap `331/250`, below `cardFactor 3 5`.
  `RoughCapThreeBrackets456.lean`: exponent 4–6 brackets and strict chain two through six.
  `RoughCapThreePowerMeanPropagation.lean`: reusable general power-mean propagation and sign-case
  absolute-sum lemmas.
  `RoughCapThreeExponentSixPositiveSOS.lean`: exponent-six cap `6623/5000` and width-`10⁻⁴`
  witness bracket.
  `RoughCapThreeExactCaseFiveSix.lean`: exponent-five/six sign-case formulas, critical
  polynomials and unique-root intervals.
  `RoughCapThreeBelow66023.lean`: exponent-four cap `6602279/5000000` with `<2×10⁻⁷` witness
  bracket.
  `RoughCapThreeBrackets456M1.lean`: tighter 4–6 brackets and strict chain through six.
  `RoughCapThreeTwoLevelMaxFive.lean`, `RoughCapThreeTwoLevelMaxSix.lean`: complete exponent-five
  and six two-level maximum classifications with value bounds.
  `RoughCapThreeBelow331.lean`: exponent-five cap `827/625`.
  `RoughCapThreeBelow6623.lean`: exponent-six cap `264909/200000`.
  `RoughCapThreeBetterWitness56.lean`: closer exponent-five/six lower witnesses.
  `RoughCapFourAsymmetricTwo.lean`: asymmetric four-entry exponent-two witness `837149/611375`.
  `RoughCapFourThreeCap.lean`: budget-four exponent-three cap `145/81`.
  `RoughCapFourChain.lean`: budget-four monotonicity sandwiches and rational separator chains.
  `RoughCapFourGeneral.lean`: fixed-`Fin 4` budget saturation, exact cardinality values and
  `cardFactor` limit results.
  `RoughCapFourTwoCap.lean`: exponent-two four-entry cap `137/100`.
  `RoughCapFourThreeOrder.lean`: exponent-three four-entry cap `31/19`.
  `RoughCapFourFiveWitness.lean`: five-entry symmetric witnesses and conditional K=5 separation.
  `RoughCapFourSymmetric.lean`: symmetric four-entry values `36/5` (s=2) and `2640/833` (s=3) and
  critical-ratio setup.
  `RoughCapFourSeparateFive.lean`: unconditional separation `sharpMenuConstant 4 2 <
  sharpMenuConstant 5 2`.
  `RoughCapFourTwoTight.lean`: four-action exponent-two cap `68471/50000`.
  `RoughCapFourThreeHighSeparation.lean`: budget-three < budget-four separations at exponents 5/6.
  `RoughCapFourSymmetricMaxTwo.lean`: complete symmetric four-entry exponent-two maximum and
  improved witness beyond `36/5`.
  `RoughCapFourThreeHighRefined.lean`: refined exponent-five/six witnesses and brackets.
  `RoughCapFourTwoCapTighter.lean`: four-action exponent-two cap `54776759/40000000`.
  `RoughCapFourSymmetricTwoSharp.lean`: width-`10⁻¹⁴` symmetric two maximum bounds.
  `RoughCapFourHighSixWitness.lean`: improved exponent-six four-entry witness and separation.
  `RoughCapFourFiveThreeWitness.lean`: improved five-entry exponent-three witness.
  `RoughCapFourFiveCap.lean`: five-entry exponent-two cap `29/20` and unconditional 5 < 6
  separation.
  `RoughCapFourFiveThreeSharp.lean`: refined five-entry exponent-three witness `1352/401`.
  `RoughCapFourSymmetricThreeMax.lean`: tighter symmetric four-entry exponent-three bounds.
  `RoughCapFourTwoCapSharp.lean`: high-precision exponent-two cap
  `6847094873185809/5000000000000000`.
  `RoughCapFourFiveTwoSeparation.lean`: optimized five-entry witness and unconditional 4 < 5 at
  exponent two with gap certificate.
  `RoughCapFourThreeSign.lean`: four-entry exponent-three cap `27/19` via three-negative case.
  `RoughCapFourTwoCapFromSymmetric.lean`: exponent-two cap tied to exact symmetric maximum
  `twoMaxUpper`.
  `RoughCapFourThree27_19.lean`: packaged `MenuMeanBound (Fin 4) 4 3 (27/19)` and witness
  sandwich.
  `RoughCapFourTwoBracketSharp.lean`: width-`<10⁻¹²` bracket for `sharpMenuConstant 4 2` and
  five-entry separation.
  `RoughCapFourFiveTwoTight.lean`: five-entry exponent-two cap `35881/25000`, below 29/20.
  `RoughCapFourThreeBelow27.lean`: four-entry exponent-three cap `351/250` and packaged
  `MenuMeanBound (Fin 4) 4 3 (351/250)`.
  `RoughCapFourTwoBracketUltra.lean`: width-`10⁻¹⁶` symmetric exponent-two maximizer interval and
  ultra/clean caps.
  `RoughCapFourThreeBelow877.lean`: four-entry exponent-three cap `877/625`, strictly below
  `351/250`, with packaged `MenuMeanBound (Fin 4) 4 3 (877/625)`.
  `RoughCapFourSeparateFiveThree.lean`: unconditional four/five separation at exponent three with
  gap `7/100`.
  `RoughCapFourFiveTwoBelow17939.lean`: five-entry exponent-two cap `17939/12500`.
  `RoughCapFourFiveSixTwoOptimized.lean`: optimized six-entry exponent-two witness
  `25747357/17372607` and stronger five/six separation.
  `RoughCapFourSixThreeWitness.lean`: six-entry exponent-three witness `379597425899/247608909589`,
  conditional five/six separation.
  `RoughCapFourThreeBracket.lean`: decimal-grid bracket for the former `351/250` four-entry cap.
  `RoughCapFourFiveThreeBelow.lean`: exponent-three sign threshold and sign-location, five-entry
  exponent-three cap `3/2`, `MenuMeanBound (Fin 5) 5 3 (3/2)`, unconditional `5 < K` for `K ≥ 6`
  with gap `16368123031/495217819178`.
  `RoughCapFourThreeNearOptimal.lean`: four-entry exponent-three cap
  `35079820031/25000000000` and width-`≈1.22e-11` symmetric bracket.
  `RoughCapFourFiveThreeTight.lean`: five-entry exponent-three cap tightened to `59/40`,
  packaged `MenuMeanBound (Fin 5) 5 3 (59/40)` and improved five/six gap
  `574971370209/9904356383560`.
  `RoughCapFourFiveThreeNearOptimal.lean`: five-entry exponent-three cap
  `737067799121/500000000000` and width-`≈1.98e-12` bracket.
  `RoughCapFourThreeUltra2.lean`: four-entry exponent-three cap
  `7942149297303281/5660055617696637` and width-`≈3.92e-32` symmetric bracket.
  `RoughCapFourSixTwoWitness.lean`: unique symmetric six-entry exponent-two maximizer,
  width-`<10⁻¹⁹` value bracket and improved five/six exponent-two gap.
  `RoughCapFourFiveTwoMerged.lean`: five-entry exponent-two cap tightened to `7157/5000`
  (bracket width `≈2.56e-5`) and improved five/six exponent-two gap.
  `RoughCapFourSixTwoMerged.lean`: six-entry exponent-two cap `741033200587/500000000000` and
  width-`≈1.2e-12` bracket against `sharpWitnessValue`.
  `RoughCapFourFiveTwoNearOptimal.lean`: five-entry exponent-two cap
  `11182612598799/7812500000000` and width-`≈2.12e-9` bracket.
  `RoughCapFourThreeUltra3.lean`: four-entry exponent-three bracket width `≈3.34e-62`.
  `RoughCapFourSixTwoNearOptimal.lean`: six-entry exponent-two cap and bracket width below
  `6e-41` against `sharpWitnessValue`.
  `RoughCapFourSixThreeBelow.lean`: six-entry exponent-three cap `766526187/500000000`,
  `MenuMeanBound (Fin 6) 6 3`, bracket width `≈3.11e-9` against the six-entry witness.
  `RoughCapFourFiveSymmetricThreeMax.lean`: unique symmetric five-entry exponent-three maximizer,
  width-`<10⁻¹⁹` value bracket and improved witness lower bound.
  `RoughCapFourThreeActionExact.lean`: near-exact three-action exponent-two and exponent-three
  caps with brackets below `10⁻¹⁶` / `2·10⁻¹⁶`.
  `RoughCapFourFiveThreeTighter.lean`: five-entry exponent-three cap `73706779912003/50000000000000`
  and width-`≈3.86e-14` bracket.
  `RoughCapFourSixThreeNearOptimal.lean`: six-entry exponent-three width-`≈1.54e-19` bracket.
  `RoughCapFourFiveTwoSymmetricMax.lean`: unique symmetric five-entry exponent-two maximizer,
  value bracket `<10⁻¹⁹` and sharp-constant bracket `<2·10⁻¹⁵`.
  `LedgerTwoPersonWalkEightScaled.lean`: improved two-person no-lot lower bound
  `1284200049/8192000000 > 3/20`.
  `RoughCapFourTwoActionFixed.lean`: `sharpMenuConstant 2 s = sSup (fixedPairValueSet s)` and
  fixed-exponent two-action MenuMeanBound characterization.
  `RoughCapFourFiveThreeUltra.lean`: five-entry exponent-three cap
  `36853389956000931849/25000000000000000000` and width-below-`10⁻¹⁹` bracket.
  `RoughCapFourTwoBracketNew.lean`: four-entry exponent-two bracket width `≈2.07e-30`
  and expanded cap/witness bounds.
  `RoughCapFourSevenTwoMerge.lean`: general-cardinality merge and K=7 exponent-two cap
  `1524876071/1000000000`, bracket width `≈5.58e-17`.
  `RoughCapFourThreeActionFiveSix.lean`: near-exact three-action exponent-five/six caps.
  `RoughCapFourRootUltra.lean`: ultra-tight rational enclosures for `yStar` and two-action
  constants.
  `RoughCapFourTwoUltra4.lean`: four-entry exponent-two bracket width `≈3.44e-81`.
  `RoughCapFourThreeActionUltraFiveSix.lean`: three-action exponent-five/six brackets below
  `10⁻⁴⁰`.
  `RoughCapFourTwoActionExpThree.lean`: two-action exponent-three bracket width `≈1.73e-12`.
  `RoughCapFourEightTwoMerge.lean`: K=8 exponent-two cap `1952327058793263/1250000000000000` and
  bracket width below `10⁻¹⁵`.
  `LedgerTwoPersonWalkEightOptimized.lean`: optimized scale `219/200`, new walk constant
  `1643836175452440081/2621440000000000000`.
  `RoughCapFourSixSymmetricThreeUltra.lean`: six-entry exponent-three symmetric classification
  and tighter universal cap.
  `RoughCapFourTwoActionThreeTight.lean`: unique two-action exponent-three maximizer and
  bracket width below `10⁻¹⁵`.
  `RoughCapFourEightTwoMergeTight.lean`: K=8 exponent-two bracket width below `10⁻²⁰`.
  `RoughCapThreeFourTighter.lean`: three-action exponent-four cap `264091133/200000000` and
  bracket width below `10⁻⁹`.
  `LedgerTwoPersonWalkEight3423.lean`: walk scale `3423/3125` and further improved no-lot
  lower bound.
  `RoughCapThreeFourUltra.lean`: three-action exponent-four bracket below `10⁻³⁸`.
  `RoughCapFourNineTwoMerge.lean`: K=9 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourTenTwoMerge.lean`: K=10 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourTwoActionExpFour.lean`: two-action exponent-four bracket width `≈1.56e-10`.
  `RoughCapFourTwoActionFourTight.lean`: unique two-action exponent-four maximizer and bracket
  width below `10⁻²²`.
  `RoughCapFourTwoActionSixTight.lean`: unique two-action exponent-six maximizer and bracket
  width below `10⁻¹²`.
  `LedgerTwoPersonWalkEight118235.lean`: refined walk scale `118235/107942` and improved no-lot
  lower bound.
  `LedgerTwoPersonWalkEight1946702.lean`: further refined walk scale `1946702/1777231` and
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight4011639.lean`: closer walk scale `4011639/3662404` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight6076576.lean`: next walk scale `6076576/5547577` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight16164791.lean`: walk scale `16164791/14757558` and further improved
  no-lot lower bound.
  `LedgerTwoPersonWalkEight38406158.lean`: walk scale `38406158/35062693` and further improved
  no-lot lower bound.
  `LedgerTwoPersonWalkEight54570949.lean`: walk scale `54570949/49820251` and further improved
  no-lot lower bound.
  `LedgerTwoPersonWalkEight1184396087.lean`: walk scale `1184396087/1081287964` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight1238967036.lean`: walk scale `1238967036/1131108215` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight2423363123.lean`: walk scale `2423363123/2212396179` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight3662330159.lean`: walk scale `3662330159/3343504394` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight9748023441.lean`: walk scale `9748023441/8899404967` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight62150470805.lean`: walk scale `62150470805/56739934196` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight134048965051.lean`: walk scale `134048965051/122379273359` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight464297365958.lean`: walk scale `464297365958/423877754273` and further
  improved no-lot lower bound.
  `LedgerTwoPersonWalkEight2455535794841.lean`: walk scale `2455535794841/2241768044724` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight2919833160799.lean`: walk scale `2919833160799/2665645798997` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight81291031136414.lean`: walk scale `81291031136414/74214204617643` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight165501895433627.lean`: walk scale `165501895433627/151094055034283` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight246792926570041.lean`: walk scale `246792926570041/225308259651926` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight412294822003668.lean`: walk scale `412294822003668/376402314686209` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight1071382570577377.lean`: walk scale `1071382570577377/978112889024344` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight1483677392581045.lean`: walk scale `1483677392581045/1354515203710553` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight2555059963158422.lean`: walk scale `2555059963158422/2332628092734897` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight6593797318897889.lean`: walk scale `6593797318897889/6019771389180347` and
  further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight154212398297809869.lean`: walk scale `154212398297809869/140787370043882878`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight160806195616707758.lean`: walk scale `160806195616707758/146807141433063225`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight93904224442838432783.lean`: walk scale `93904224442838432783/85729350825519743053`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight187969255081293573324.lean`: walk scale `187969255081293573324/171605508792472549331`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight281873479524132006107.lean`: walk scale `281873479524132006107/257334859617992292384`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight751716214129557585538.lean`: walk scale `751716214129557585538/686275228028457134099`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight27343657188188205085475.lean`: walk scale `27343657188188205085475/24963243068642449119948`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight28095373402317762671013.lean`: walk scale `28095373402317762671013/25649518296670906254047`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight55439030590505967756488.lean`: walk scale `55439030590505967756488/50612761365313355373995`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight83534403992823730427501.lean`: walk scale `83534403992823730427501/76262279661984261628042`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight1726127110446980576306508.lean`: walk scale `1726127110446980576306508/1575858354604998587934835`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight6988042845780746035653533.lean`: walk scale `6988042845780746035653533/6379695698081978613367382`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight15702212802008472647613574.lean`: walk scale `15702212802008472647613574/14335249750768955814669599`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEight69796894053814636626107829.lean`: walk scale `69796894053814636626107829/63720694701157801872045778`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkNine155296000909637745899829232.lean`: walk scale `155296000909637745899829232/141776639153084559558761155`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkTen380388895873090128425766293.lean`: walk scale `380388895873090128425766293/347273973007326920989568088`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkEleven916073792655818002751361818.lean`: walk scale `916073792655818002751361818/836324585167738401537897331`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkTwelve1296462688528908131177128111.lean`: walk scale `1296462688528908131177128111/1183598558175065322527465419`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkThirteen2212536481184726133928489929.lean`: walk scale `2212536481184726133928489929/2019923143342803724065362750`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkFourteen3508999169713634265105618040.lean`: walk scale `3508999169713634265105618040/3203521701517869046592828169`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkFifteen16248533160039263194350962089.lean`: walk scale `16248533160039263194350962089/14834009949414279910436675426`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkSixteen68503131809870687042509466396.lean`: walk scale `68503131809870687042509466396/62539561499174988688339529873`
  and further improved no-lot lower bound.
  `LedgerTwoPersonWalkSeventeen84751664969909950236860428485.lean`: walk scale `84751664969909950236860428485/77373571448589268598776205299`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkEighteen238006461749690587516230323366.lean`: walk scale `238006461749690587516230323366/217286704396353525885891940471`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkNineteen322758126719600537753090751851.lean`: walk scale `322758126719600537753090751851/294660275844942794484668145770`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwenty560764588469291125269321075217.lean`: walk scale `560764588469291125269321075217/511946980241296320370560086241`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentyOne883522715188891663022411827068.lean`: walk scale `883522715188891663022411827068/806607256086239114855228232011`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentyTwo1444287303658182788291732902285.lean`: walk scale `1444287303658182788291732902285/1318554236327535435225788318252`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentyThree2327810018847074451314144729353.lean`: walk scale `2327810018847074451314144729353/2125161492413774550081016550263`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentyFour3772097322505257239605877631638.lean`: walk scale `3772097322505257239605877631638/3443715728741309985306804868515`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentyFive9872004663857588930525899992629.lean`: walk scale `9872004663857588930525899992629/9012592949896394520694626287293`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentySix33388111314078024031183577609525.lean`: walk scale `33388111314078024031183577609525/30481494578430493547390683730394`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentySeven43260115977935612961709477602154.lean`: walk scale `43260115977935612961709477602154/39494087528326888068085310017687`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentyEight119908343269949249954602532813833.lean`: walk scale `119908343269949249954602532813833/109469669635084269683561303765768`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkTwentyNine163168459247884862916312010415987.lean`: walk scale `163168459247884862916312010415987/148963757163411157751646613783455`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirty772582180261488701619850574477781.lean`: walk scale `772582180261488701619850574477781/705324698288728900690147758899588`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtyOne935750639509373564536162584893768.lean`: walk scale `935750639509373564536162584893768/854288455452140058441794372683043`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtyTwo2644083459280235830692175744265317.lean`: walk scale `2644083459280235830692175744265317/2413901609193009017573736504265674`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtyThree6223917558069845225920514073424402.lean`: walk scale `6223917558069845225920514073424402/5682091673838158093589267381214391`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtyFour8868001017350081056612689817689719.lean`: walk scale `8868001017350081056612689817689719/8095993283031167111163003885480065`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtyFive23959919592770007339145893708803840.lean`: walk scale `23959919592770007339145893708803840/21874078239900492315915275152174521`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtySix32827920610120088395758583526493559.lean`: walk scale `32827920610120088395758583526493559/29970071522931659427078279037654586`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtySeven56787840202890095734904477235297399.lean`: walk scale `56787840202890095734904477235297399/51844149762832151742993554189829107`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtyEight316767121624570567070280969702980554.lean`: walk scale `316767121624570567070280969702980554/289190820337092418142046049986800121`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkThirtyNine1007089205076601796945747386344239061.lean`: walk scale `1007089205076601796945747386344239061/919416610774109406169131704150229470`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkForty1323856326701172364016028356047219615.lean`: walk scale `1323856326701172364016028356047219615/1208607431111201824311177754137029591`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortyOne6302514511881291253009860810533117521.lean`: walk scale `6302514511881291253009860810533117521/5753846335218916703413842720698347834`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortyTwo7626370838582463617025889166580337136.lean`: walk scale `7626370838582463617025889166580337136/6962453766330118527725020474835377425`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortyThree13928885350463754870035749977113454657.lean`: walk scale `13928885350463754870035749977113454657/12716300101549035231138863195533725259`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortyFour49413026889973728227133139097920701107.lean`: walk scale `49413026889973728227133139097920701107/45111354070977224221141610061436553202`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortyFive63341912240437483097168889075034155764.lean`: walk scale `63341912240437483097168889075034155764/57827654172526259452280473256970278461`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortySix556148324813473593004484251698193947219.lean`: walk scale `556148324813473593004484251698193947219/507732587451187299839385396117198780890`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortySeven11186308408509909343186853923038913100144.lean`: walk scale `11186308408509909343186853923038913100144/10212479403196272256239988395600945896261`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortyEight67673998775872929652125607789931672548083.lean`: walk scale `67673998775872929652125607789931672548083/61782609006628820837279315769722874158456`
  and further improved no-lot lower bound.
  `RoughCapFourLedgerWalkFortyNine281882303512001627951689285082765603292476.lean`: walk scale `281882303512001627951689285082765603292476/257342915429711555605357251474492442530085`
  and further improved no-lot lower bound.
  `RoughCapFourTwoActionFiveTight.lean`: unique two-action exponent-five maximizer and bracket
  width below `10⁻¹²`.
  `RoughCapFourTwoActionSevenTight.lean`: unique two-action exponent-seven maximizer and bracket
  width below `10⁻¹²`.
  `RoughCapFourTwoActionEightTight.lean`: unique two-action exponent-eight maximizer and bracket
  width below `10⁻¹²`.
  `RoughCapFourTwoActionNineTight.lean`: unique two-action exponent-nine maximizer and bracket
  width below `10⁻²⁰`.
  `RoughCapFourTwoActionTenTight.lean`: unique two-action exponent-ten maximizer and bracket
  width below `10⁻²⁰`.
  `RoughCapFourTwoActionElevenTight.lean`: unique two-action exponent-eleven maximizer and
  bracket width below `10⁻¹⁴`.
  `RoughCapFourTwoActionTwelveTight.lean`: unique two-action exponent-twelve maximizer and
  bracket width below `10⁻¹⁴`.
  `RoughCapFourTwoActionThirteenTight.lean`: unique two-action exponent-thirteen maximizer and
  bracket width below `10⁻¹⁴`.
  `RoughCapFourTwoActionFourteenTight.lean`: unique two-action exponent-fourteen maximizer and
  bracket width below `10⁻¹⁹`.
  `RoughCapFourTwoActionFifteenTight.lean`: unique two-action exponent-fifteen maximizer and
  bracket width below `10⁻²⁰`.
  `RoughCapFourTwoActionSixteenTight.lean`: unique two-action exponent-sixteen maximizer and
  bracket width below `10⁻²⁰`.
  `RoughCapFourTwoActionSeventeenTight.lean`: unique two-action exponent-seventeen maximizer and
  bracket width below `10⁻²⁰`.
  `RoughCapFourTwoActionEighteenTight.lean`: unique two-action exponent-eighteen maximizer and
  bracket width below `10⁻²⁰`.
  `RoughCapFourTwoActionNineteenTight.lean`: unique two-action exponent-nineteen maximizer and
  bracket width below `10⁻²⁰`.
  `RoughCapFourTwoActionTwentyTight.lean`: unique two-action exponent-twenty maximizer and
  bracket width below `10⁻²⁰`.
  `RoughCapFourTwoActionTwentyOneTight.lean`: unique two-action exponent-twenty-one maximizer and
  bracket width below `10⁻²¹`.
  `RoughCapFourTwoActionTwentyTwoTight.lean`: unique two-action exponent-twenty-two maximizer and
  bracket width below `10⁻²³`.
  `RoughCapFourTwoActionTwentyThreeTight.lean`: unique two-action exponent-twenty-three maximizer
  and bracket width below `10⁻²³`.
  `RoughCapFourTwoActionTwentyFourTight.lean`: unique two-action exponent-twenty-four maximizer
  and bracket width below `10⁻²⁴`.
  `RoughCapFourTwoActionTwentyFiveTight.lean`: unique two-action exponent-twenty-five maximizer
  and bracket width below `10⁻²⁴`.
  `RoughCapFourTwoActionTwentySixTight.lean`: unique two-action exponent-twenty-six maximizer
  and bracket width below `10⁻²⁵`.
  `RoughCapFourTwoActionTwentySevenTight.lean`: unique two-action exponent-twenty-seven maximizer
  and bracket width below `10⁻²⁶`.
  `RoughCapFourTwoActionTwentyEightTight.lean`: unique two-action exponent-twenty-eight maximizer
  and bracket width below `10⁻²⁸`.
  `RoughCapFourTwoActionTwentyNineTight.lean`: unique two-action exponent-twenty-nine maximizer
  and bracket width below `10⁻²⁹`.
  `RoughCapFourTwoActionThirtyTight.lean`: unique two-action exponent-thirty maximizer
  and bracket width below `10⁻³⁰`.
  `RoughCapFourTwoActionThirtyOneTight.lean`: unique two-action exponent-thirty-one maximizer
  and bracket width below `10⁻³⁰`.
  `RoughCapFourTwoActionThirtyTwoTight.lean`: unique two-action exponent-thirty-two maximizer
  and bracket width below `10⁻³²`.
  `RoughCapFourTwoActionThirtyThreeTight.lean`: unique two-action exponent-thirty-three maximizer
  and bracket width below `10⁻³³`.
  `RoughCapFourTwoActionThirtyFourTight.lean`: unique two-action exponent-thirty-four maximizer
  and bracket width below `10⁻³⁴`.
  `RoughCapFourTwoActionThirtyFiveTight.lean`: unique two-action exponent-thirty-five maximizer
  and compact bracket width below `10⁻³⁵`.
  `RoughCapFourTwoActionThirtySixM2.lean`: unique two-action exponent-thirty-six maximizer
  and compact bracket width below `10⁻³⁶`.
  `RoughCapFourTwoActionThirtySevenM5.lean`: unique two-action exponent-thirty-seven maximizer
  and compact bracket width below `10⁻³⁷`.
  `RoughCapFourTwoActionThirtyEightM5.lean`: unique two-action exponent-thirty-eight maximizer
  and compact bracket width below `10⁻³⁸`.
  `RoughCapFourTwoActionThirtyNineM5.lean`: unique two-action exponent-thirty-nine maximizer
  and compact bracket width below `10⁻³⁹`.
  `RoughCapFourTwoActionFortyM9.lean`: unique two-action exponent-forty maximizer
  and compact bracket width below `10⁻⁴⁰`.
  `RoughCapFourTwoActionFortyOneM10.lean`: unique two-action exponent-forty-one maximizer
  and compact bracket width `10⁻⁴⁶`.
  `RoughCapFourTwoActionFortyTwoM7.lean`: unique two-action exponent-forty-two maximizer
  and compact bracket width `10⁻⁴⁸`.
  `RoughCapFourTwoActionFortyThreeM6.lean`: unique two-action exponent-forty-three maximizer
  and compact bracket width `10⁻⁴⁸`.
  `RoughCapFourTwoActionFortyFourM6.lean`: unique two-action exponent-forty-four maximizer
  and compact bracket width `10⁻⁴⁸`.
  `RoughCapFourTwoActionFortyFiveM6.lean`: unique two-action exponent-forty-five maximizer
  and compact bracket width `10⁻⁵⁰`.
  `RoughCapFourTwoActionFortySixM10.lean`: unique two-action exponent-forty-six maximizer
  and compact bracket width `10⁻⁵⁰`.
  `RoughCapFourTwoActionFortySevenM7.lean`: unique two-action exponent-forty-seven maximizer
  and compact bracket width `10⁻⁵⁰`.
  `RoughCapFourTwoActionFortySevenM6.lean`: unique two-action exponent-forty-seven maximizer
  and compact bracket width `10⁻⁵⁴`.
  `RoughCapFourTwoActionFortyEightM1.lean`: unique two-action exponent-forty-eight maximizer
  and compact bracket width `10⁻⁵⁴`.
  `RoughCapFourTwoActionFortyNineM2.lean`: unique two-action exponent-forty-nine maximizer
  and compact bracket width `3 * 10⁻⁵⁵`.
  `RoughCapFourTwoActionFiftyM4.lean`: unique two-action exponent-fifty maximizer
  and compact bracket width `3 * 10⁻⁵⁵`.
  `RoughCapFourTwoActionFiftyOneM1.lean`: unique two-action exponent-fifty-one maximizer
  and compact bracket width `2 * 10⁻⁵⁹`.
  `RoughCapFourTwoActionFiftyTwoM1.lean`: unique two-action exponent-fifty-two maximizer
  and compact bracket width `3 * 10⁻⁶³`.
  `RoughCapFourTwoActionFiftyThreeM7.lean`: unique two-action exponent-fifty-three maximizer
  and compact bracket width `3 * 10⁻⁶⁷`.
  `RoughCapFourTwoActionFiftyFourM4.lean`: unique two-action exponent-fifty-four maximizer
  and compact bracket width `21 * 10⁻⁷⁵`.
  `RoughCapFourTwoActionFiftyFiveM7.lean`: unique two-action exponent-fifty-five maximizer
  and compact bracket width `21 * 10⁻⁸⁰`.
  `RoughCapFourTwoActionFiftySixM3.lean`: unique two-action exponent-fifty-six maximizer
  and compact bracket width `22 * 10⁻⁸⁵`.
  `RoughCapFourTwoActionFiftySevenM9.lean`: unique two-action exponent-fifty-seven maximizer
  and compact bracket width `22 * 10⁻⁹⁰`.
  `RoughCapFourTwoActionFiftyEightM6.lean`: unique two-action exponent-fifty-eight maximizer
  and compact bracket width `23 * 10⁻⁹²`.
  `RoughCapFourTwoActionFiftyNineM7.lean`: unique two-action exponent-fifty-nine maximizer
  and compact bracket width `23 * 10⁻⁹²`.
  `RoughCapFourTwoActionSixtyM7.lean`: unique two-action exponent-sixty maximizer
  and compact bracket width `23 * 10⁻⁹²`.
  `RoughCapFourTwoActionSixtyOneM7.lean`: unique two-action exponent-sixty-one maximizer
  and compact bracket width `24 * 10⁻⁹²`.
  `RoughCapFourTwoActionSixtyTwoM3.lean`: unique two-action exponent-sixty-two maximizer
  and compact bracket width `24 * 10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSixtyThreeM3.lean`: unique two-action exponent-sixty-three maximizer
  and compact bracket width `25 * 10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSixtyFourM9.lean`: unique two-action exponent-sixty-four maximizer
  and compact bracket width `25 * 10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSixtyFiveM5.lean`: unique two-action exponent-sixty-five maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSixtySixM1.lean`: unique two-action exponent-sixty-six maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSixtySevenM8.lean`: unique two-action exponent-sixty-seven maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSixtyEightM8.lean`: unique two-action exponent-sixty-eight maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSixtyNineM4.lean`: unique two-action exponent-sixty-nine maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyM8.lean`: unique two-action exponent-seventy maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyOneM8.lean`: unique two-action exponent-seventy-one maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyTwoM6.lean`: unique two-action exponent-seventy-two maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyThreeM2.lean`: unique two-action exponent-seventy-three maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyFourM6.lean`: unique two-action exponent-seventy-four maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyFiveM6.lean`: unique two-action exponent-seventy-five maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventySixM6.lean`: unique two-action exponent-seventy-six maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventySevenM4.lean`: unique two-action exponent-seventy-seven maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyEightM10.lean`: unique two-action exponent-seventy-eight maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionSeventyNineM7.lean`: unique two-action exponent-seventy-nine maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionEightyM9.lean`: unique two-action exponent-eighty maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionEightyOneM9.lean`: unique two-action exponent-eighty-one maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourTwoActionEightyTwoM9.lean`: unique two-action exponent-eighty-two maximizer
  and compact bracket width `10⁻¹⁰⁰`.
  `RoughCapFourElevenTwoMerge.lean`: K=11 exponent-two cap and bracket below `10⁻⁴⁰`.
  `RoughCapFourTwelveTwoMerge.lean`: K=12 exponent-two cap and bracket below `10⁻²⁶`.
  `RoughCapFourThirteenTwoMerge.lean`: K=13 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourFourteenTwoMerge.lean`: K=14 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourFifteenTwoMerge.lean`: K=15 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourSixteenTwoMerge.lean`: K=16 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapSeventeenTwoMerge.lean`: K=17 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourEighteenTwoMerge.lean`: K=18 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourNineteenTwoMerge.lean`: K=19 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourTwentyTwoMerge.lean`: K=20 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourTwentyOneTwoMerge.lean`: K=21 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourK22TwoMerge.lean`: K=22 exponent-two cap and bracket below `10⁻³⁰`.
  `RoughCapFourTwentyThreeTwoMerge.lean`: K=23 exponent-two cap and bracket below `10⁻³⁴`.
  `RoughCapFourK24TwoMerge.lean`: K=24 exponent-two cap and bracket below `10⁻³⁴`.
  `RoughCapFourK25TwoMerge.lean`: K=25 exponent-two cap and bracket below `10⁻³⁴`.
  `RoughCapFourK26TwoMerge.lean`: K=26 exponent-two cap and bracket below `10⁻³⁸`.
  `RoughCapFourK27TwoMerge.lean`: K=27 exponent-two cap and bracket below `10⁻³⁴`.
  `RoughCapFourK28TwoMerge.lean`: K=28 exponent-two cap and bracket below `10⁻³⁴`.
  `RoughCapFourK29TwoMerge.lean`: K=29 exponent-two cap and bracket below `10⁻⁴³`.
  `RoughCapFourK30TwoMerge.lean`: K=30 exponent-two cap and bracket below `10⁻⁴³`.
  `RoughCapFourK31TwoMerge.lean`: K=31 exponent-two cap and bracket below `10⁻⁴³`.
  `RoughCapFourK32TwoMerge.lean`: K=32 exponent-two cap and bracket below `10⁻⁴³`.
  `RoughCapFourK33TwoMerge.lean`: K=33 exponent-two cap and bracket below `10⁻⁴³`.
  `RoughCapFourK34TwoMerge.lean`: K=34 exponent-two cap and bracket below `10⁻⁴³`.
  `RoughCapFourK35TwoMerge.lean`: K=35 exponent-two cap and bracket below `10⁻⁴³`.
  `RoughCapFourK36TwoMerge.lean`: K=36 exponent-two cap and bracket below `10⁻⁴⁶`.
  `RoughCapFourK37TwoMerge.lean`: K=37 exponent-two cap and bracket below `10⁻⁴⁷`.
  `RoughCapFourK38TwoMerge.lean`: K=38 exponent-two cap and bracket below `10⁻⁴⁹`.
  `RoughCapFourK39TwoMerge.lean`: K=39 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK40TwoMerge.lean`: K=40 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK41TwoMerge.lean`: K=41 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK42TwoMerge.lean`: K=42 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK43TwoMerge.lean`: K=43 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK44TwoMerge.lean`: K=44 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK45TwoMerge.lean`: K=45 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK46TwoMerge.lean`: K=46 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK47TwoMerge.lean`: K=47 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK48TwoMerge.lean`: K=48 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK49TwoMerge.lean`: K=49 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK50TwoMerge.lean`: K=50 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK51TwoMerge.lean`: K=51 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK52TwoMerge.lean`: K=52 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK53TwoMerge.lean`: K=53 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK54TwoMerge.lean`: K=54 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK55TwoMerge.lean`: K=55 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK56TwoMerge.lean`: K=56 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK56TwoMergeM10.lean`: independent K=56 exponent-two centered certificate, bracket below `10⁻⁵⁰` (about `3.14e-56`; wider than `RoughCapFourK56TwoMerge.lean`).
  `RoughCapFourK57TwoMerge.lean`: K=57 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK58TwoMerge.lean`: K=58 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK59TwoMerge.lean`: K=59 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK60TwoMergeM5.lean`: K=60 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK61TwoMergeM1.lean`: K=61 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK62TwoMergeM1.lean`: K=62 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK63TwoMergeM9.lean`: K=63 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK64TwoMergeM9.lean`: K=64 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK65TwoMergeM3.lean`: K=65 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK66TwoMergeM1.lean`: K=66 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK67TwoMergeM1.lean`: K=67 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK68TwoMergeM10.lean`: K=68 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK69TwoMergeM10.lean`: K=69 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK70TwoMergeM1.lean`: K=70 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK71TwoMergeM1.lean`: K=71 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK72TwoMergeM1.lean`: K=72 exponent-two cap and bracket below `10⁻⁵⁰`.
  `RoughCapFourK73TwoMergeM1.lean`: K=73 exponent-two cap and bracket below `10⁻⁵⁹`.
  `RoughCapFourK74TwoMergeM8.lean`: K=74 exponent-two cap and bracket below `10⁻⁵⁹`.
  `RoughCapFourK75TwoMergeM4.lean`: K=75 exponent-two cap and bracket below `10⁻⁵⁹`.
  `RoughCapFourK76TwoMergeM6.lean`: K=76 exponent-two cap and bracket below `10⁻⁶⁰`.
  `RoughCapFourK77TwoMergeM6.lean`: K=77 exponent-two cap and bracket below `10⁻⁶⁰`.
  `RoughCapFourK78TwoMergeM1.lean`: K=78 exponent-two cap and bracket below `10⁻⁶⁰`.
  `RoughCapFourK79TwoMergeM1.lean`: K=79 exponent-two cap and bracket below `10⁻⁶⁰`.
  `RoughCapFourK80TwoMergeM1.lean`: K=80 exponent-two cap and bracket below `10⁻⁶¹`.
  `RoughCapFourK81TwoMergeM4.lean`: K=81 exponent-two cap and bracket below `10⁻⁶¹`.
  `RoughCapFourK82TwoMergeM10.lean`: K=82 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK83TwoMergeM10.lean`: K=83 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK84TwoMergeM11.lean`: K=84 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK85TwoMergeM1.lean`: K=85 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK86TwoMergeM7.lean`: K=86 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK87TwoMergeM5.lean`: K=87 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK88TwoMergeM2.lean`: K=88 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK89TwoMergeM5.lean`: K=89 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK90TwoMergeM6.lean`: K=90 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK91TwoMergeM1.lean`: K=91 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK92TwoMergeM2.lean`: K=92 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFourK93TwoMergeM4.lean`: K=93 exponent-two cap and bracket below `10⁻⁶²`.
  `RoughCapFiveFourCap.lean`: five-action exponent-four cap `8/5` from a four-ratio power-mean
  scalar certificate; symmetric witness and classification in `RoughCapFiveFourSymmetricMax.lean`.
  `RoughCapFiveFourTighter.lean`: five-action exponent-four cap `77/50` via the improved
  two-smaller-entry negative bound `9/100`.
  `RoughCapFiveFourThreeHalves.lean`: five-action exponent-four cap tightened to `3/2` via
  ordered two/three/four-smaller negative bounds `9/100`, `83/1000`, `77/1000`.
  `RoughCapFiveFourSharperCap.lean`: five-action exponent-four cap tightened to `749/500` via
  positive cap `311/250` and ordered negative bounds `56/625`, `413/5000`, `48/625`.
  `RoughCapFiveFourTighterM2.lean`: five-action exponent-four cap tightened to `936/625`.
  `RoughCapFiveFourTighterM9.lean`: five-action exponent-four cap tightened to `859619/574000`.
  `RoughCapFiveFourTighterM9Refined.lean`: five-action exponent-four cap tightened to
  `442703211/295610000`.
  `RoughCapFiveFourFurtherM9.lean`: five-action exponent-four cap tightened to
  `262183057/175070000`.
  `RoughCapFiveFourM4Tight.lean`: five-action exponent-four cap tightened to `107451801/71750000`.
  `RoughCapFiveFourM4TightenM3.lean`: five-action exponent-four cap tightened to `93599/62500`.
  `RoughCapFiveFourM3MoreTight.lean`: five-action exponent-four cap tightened to `7487907/5000000`.
  `RoughCapFiveFourCrossReuseM9.lean`: five-action exponent-four cap tightened to `149757677/100000000`.
  `RoughCapFiveFourTightenM10.lean`: five-action exponent-four cap tightened to `7487883849/5000000000`.
  `RoughCapFiveFourTightenM11.lean`: five-action exponent-four cap tightened to `7487883799/5000000000`.
  `RoughCapFiveFourTightenM12M2.lean`: five-action exponent-four cap tightened to `74878837/50000000`.
  `RoughCapFiveFourTightenM4.lean`: five-action exponent-four cap tightened to `74878836929/50000000000`.
  `RoughCapFiveFourTightenM13.lean`: five-action exponent-four cap tightened to
  `748788369263/500000000000`.
  `RoughCapFiveFourTightenM14.lean`: five-action exponent-four cap tightened to
  `7487883692629/5000000000000`.
  `RoughCapFiveFourTightenM15.lean`: five-action exponent-four cap tightened to
  `74878836926287/50000000000000`.
  `RoughCapFiveFourTightenM16M10.lean`: five-action exponent-four cap tightened to
  `74878836926120/50000000000000`.
  `RoughCapFiveFourTightenM17M8.lean`: five-action exponent-four cap tightened to
  `748788369261199/500000000000000`.
  `RoughCapFiveFourTightenM18M7.lean`: five-action exponent-four cap tightened to
  `748788369261196/500000000000000`.
  `RoughCapFiveFourTightenM19M9.lean`: five-action exponent-four cap tightened to
  `467992730788247/312500000000000`.
  `RoughCapFiveFourTightenM20M8.lean`: five-action exponent-four cap tightened to
  `14975767385223903/10000000000000000`.
  `RoughCapFiveFourTightenM21M7.lean`: five-action exponent-four cap tightened to
  `149757673852239029/100000000000000000`.
  `RoughCapFiveFourTightenM22M5.lean`: five-action exponent-four cap tightened to
  `1497576738522380963/1000000000000000000`.
  `RoughCapFiveFourTightenM23M5.lean`: five-action exponent-four cap tightened to
  `37439418463059522411/25000000000000000000`.
  `RoughCapFiveFourTightenM5Cap.lean`: five-action exponent-four cap tightened to
  `374394184630595224109/250000000000000000000`.
  `RoughCapFiveFourTightenM5Precision30.lean`: five-action exponent-four cap tightened to
  `14975767385223808964133015087/10000000000000000000000000000`.
  `RoughCapFiveFourTightenM9Precision31.lean`: five-action exponent-four cap tightened to
  `7487883692611904482066507543499/5000000000000000000000000000000`.
  `RoughCapFiveFourTightenM9Precision32.lean`: five-action exponent-four cap tightened to
  `3743941846305952241033253771749/2500000000000000000000000000000`.
  `RoughCapFiveFourTightenM9Precision33.lean`: five-action exponent-four cap tightened to
  `7487883692611904482066507543497/5000000000000000000000000000000`.
  `RoughCapFiveFourTightenM9Precision34Exact.lean`: five-action exponent-four cap tightened to
  `74878836926119044820665075434947/50000000000000000000000000000000`.
  `RoughCapFiveFourTightenM6Precision35.lean`: five-action exponent-four cap tightened to
  `74878836926119044820665075434864607/50000000000000000000000000000000000`.
  `RoughCapFiveFourTightenM1Precision50.lean`: five-action exponent-four cap tightened to
  `74878836926119044820665075434864605495548913676839/50000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourTightenM3Precision60.lean`: five-action exponent-four cap tightened to
  `748788369261190448206650754348646054955489136768379489284246/500000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourTightenM3Precision80.lean`: five-action exponent-four cap tightened to
  `74878836926119044820665075434864605495548913676837948928424430294245590213095691/50000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourTightenM3Precision100.lean`: five-action exponent-four cap tightened to
  `3743941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourPrecision101M10.lean`: five-action exponent-four cap tightened to
  `37439418463059522410332537717432302747774456838418974464212215147122795106547844921310237731833199589/25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourPrecision102M9.lean`: five-action exponent-four cap tightened to
  `29951534770447617928266030173945842198219565470735179571369772117698236085238275937048190185466559671/20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourPrecision120M1.lean`: five-action exponent-four cap tightened to
  `748788369261190448206650754348646054955489136768379489284244302942455902130956898426204754636663991774243900266410900207/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourAnalyticOptimizationM1.lean`: five-action exponent-four cap tightened to
  `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917742439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourAnalyticTightenedM9.lean`: five-action exponent-four cap tightened to
  `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917542439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourAnalyticTightenedM3.lean`: five-action exponent-four cap tightened to
  `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourAnalyticTightenedM8.lean`: five-action exponent-four cap tightened to
  `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002048999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourAnalyticTightenedNextM8.lean`: five-action exponent-four cap tightened to
  `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002047999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFourTightenM9R1.lean`: five-action exponent-four cap tightened to `467992731/312500000`.
  `RoughCapFiveFiveEightFifths.lean`: first five-action exponent-five cap `8/5`, bracket width
  below `3/10`.
  `RoughCapFiveFiveRefined.lean`: five-action exponent-five cap tightened to `151/100` via
  positive cap `5/4` and ordered negative mass `255/1000`.
  `RoughCapFiveFiveTightened.lean`: five-action exponent-five cap tightened further to
  `3771/2500` via ordered negative mass `1271/5000`.
  `RoughCapFiveFiveShrink.lean`: five-action exponent-five cap tightened to `1507/1000` via
  ordered negative mass `507/2000`.
  `RoughCapFiveFiveShrinkFloor.lean`: five-action exponent-five cap tightened to `1883/1250`
  via ordered negative mass `633/2500`.
  `RoughCapFiveFiveShrinkRefined.lean`: five-action exponent-five cap tightened to `23537/15625`.
  `RoughCapFiveFiveFurther.lean`: five-action exponent-five cap tightened to `1506367/1000000`.
  `RoughCapFiveFiveFurtherM9.lean`: five-action exponent-five cap tightened to `753183/500000`.
  `RoughCapFiveFiveFurtherTight.lean`: five-action exponent-five cap tightened to
  `1882957/1250000`.
  `RoughCapFiveFiveM9Next.lean`: five-action exponent-five cap tightened to `3012731/2000000`.
  `RoughCapFiveFiveM9Tighten.lean`: five-action exponent-five cap tightened to `75318273/50000000`.
  `RoughCapFiveFiveScalarTightenM9.lean`: five-action exponent-five cap tightened to
  `9414783/6250000`.
  `RoughCapFiveFiveScalarNextM6.lean`: five-action exponent-five cap tightened to `75318239/50000000`.
  `RoughCapFiveFiveScalarSwarmM9.lean`: five-action exponent-five cap tightened to `1882955971/1250000000`.
  `RoughCapFiveFiveScalarDualM9.lean`: five-action exponent-five cap tightened to `376591173/250000000`.
  `RoughCapFiveFiveScalarDualM2.lean`: five-action exponent-five cap tightened to `1506364689/1000000000`.
  `RoughCapFiveFiveScalarDualM3.lean`: five-action exponent-five cap tightened to `1506364687/1000000000`.
  `RoughCapFiveFiveScalarDualM10K2.lean`: five-action exponent-five cap tightened to `15063646851/10000000000`.
  `RoughCapFiveFiveScalarDualM9K3Tighten.lean`: five-action exponent-five cap tightened to `15063646831/10000000000`.
  `RoughCapFiveFiveScalarDualM2Tighten.lean`: five-action exponent-five cap tightened to `2353694817/1562500000`.
  `RoughCapFiveFiveScalarDualRefineM2.lean`: five-action exponent-five cap tightened to `376591170653/250000000000`.
  `RoughCapFiveFiveScalarDualRefineM2Next.lean`: five-action exponent-five cap tightened to `1506364682611/1000000000000`.
  `RoughCapFiveFiveScalarDualRefineM4.lean`: five-action exponent-five cap tightened to `753182341305439/500000000000000`.
  `RoughCapFiveFiveScalarDualRefineM7.lean`: five-action exponent-five cap tightened to `753182341305339/500000000000000`.
  `RoughCapFiveFiveScalarDualTightenM2.lean`: five-action exponent-five cap tightened to `753182341305089/500000000000000`.
  `RoughCapFiveFiveScalarDualTightenM2Next.lean`: five-action exponent-five cap tightened to `753182341304889/500000000000000`.
  `RoughCapFiveFiveVariationalM8.lean`: five-action exponent-five cap tightened to `753182341304888/500000000000000`.
  `RoughCapFiveFiveDualPotentialM8.lean`: five-action exponent-five cap tightened to `753182341304887/500000000000000`.
  `RoughCapFiveFiveDualPotentialM8RefineM2.lean`: five-action exponent-five cap tightened to `753182341304847/500000000000000`.
  `RoughCapFiveFiveDualPotentialM8RefineM3.lean`: five-action exponent-five cap tightened to `753182341304842/500000000000000`.
  `RoughCapFiveFiveDualPotentialM8RefineM5.lean`: five-action exponent-five cap tightened to `753182341304752/500000000000000`.
  `RoughCapFiveFiveDualPotentialTightenM6.lean`: five-action exponent-five cap tightened to `917473321522450994375051/609064545999021901987055`.
  `RoughCapFiveFiveDualPotentialTightenM8.lean`: five-action exponent-five cap tightened to `22936833038061270352298634607237925295793/15226613649975547549676375000000000000000`.
  `RoughCapFiveFiveDualPotentialTightenM4.lean`: five-action exponent-five cap tightened to `75318234130469483/50000000000000000`.
  `RoughCapFiveFiveDualPotentialTightenM4M3.lean`: five-action exponent-five cap tightened to `753182341304694821/500000000000000000`.
  `RoughCapFiveFiveDualPotentialTightenM9M9.lean`: five-action exponent-five cap tightened to `7531823413046948207/5000000000000000000`.
  `RoughCapFiveFiveDualPotentialCertificateM9.lean`: five-action exponent-five cap tightened to `7531823413046948127/5000000000000000000`.
  `RoughCapFiveFiveDualPotentialCertificateM9Tighten.lean`: five-action exponent-five cap tightened to `37659117065234740621/25000000000000000000`.
  `RoughCapFiveFiveCrossReusePrecisionM10.lean`: five-action exponent-five cap tightened to `753182341304694809325059366678064856359120576165663727469857/500000000000000000000000000000000000000000000000000000000000`.
  `RoughCapFiveFiveAllPrecisionReuseM10.lean`: five-action exponent-five cap tightened to `7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFiveFirst.lean`: first six-action exponent-five cap `9/5` with symmetric witness
  `1207/777` and bracket width below `1/4`.
  `RoughCapSixFiveOrdered.lean`: six-action exponent-five cap tightened to `1033477/625000`,
  bracket width below `1/8`.
  `RoughCapSixFiveFurther.lean`: six-action exponent-five cap tightened to `41339021/25000000`.
  `RoughCapSixFiveTightM10.lean`: six-action exponent-five cap tightened to `2066951/1250000`.
  `RoughCapSixFiveTightM12.lean`: six-action exponent-five cap tightened to `413390179/250000000`.
  `RoughCapSixFiveTightM13.lean`: six-action exponent-five cap tightened to `82678035799/50000000000`.
  `RoughCapSixFiveTightM14.lean`: six-action exponent-five cap tightened to `4133901781/2500000000`.
  `RoughCapSixFiveTightM15.lean`: six-action exponent-five cap tightened to `8267803561/5000000000`.
  `RoughCapSixFiveScalarCertificateM7.lean`: six-action exponent-five cap tightened to
  `82678035609/50000000000`.
  `RoughCapSixFiveScalarCertificateM8.lean`: six-action exponent-five cap tightened to
  `82678035608/50000000000`.
  `RoughCapSixFiveRootIsolationM9.lean`: six-action exponent-five cap tightened to `82678035603/50000000000`.
  `RoughCapSixFiveRefinedM4.lean`: six-action exponent-five cap tightened to `82678035589/50000000000`.
  `RoughCapSixFiveJointM16.lean`: six-action exponent-five cap tightened to
  `826780355887/500000000000`.
  `RoughCapSixFiveK2TightenM17.lean`: six-action exponent-five cap tightened to
  `8267803558869/5000000000000`.
  `RoughCapSixFiveK2TightenM19.lean`: six-action exponent-five cap tightened to
  `8267803558844/5000000000000`.
  `RoughCapSixFiveK2TightenM20M9.lean`: six-action exponent-five cap tightened to
  `826780355884399/500000000000000`.
  `RoughCapSixFiveTightenM6.lean`: six-action exponent-five cap tightened to
  `826780355854399/500000000000000`.
  `RoughCapSixFiveTightenM22M3.lean`: six-action exponent-five cap tightened to
  `826780355828599/500000000000000`.
  `RoughCapSixFiveTightenM4.lean`: six-action exponent-five cap tightened to
  `826780355828489/500000000000000`.
  `RoughCapSixFiveTightenM10.lean`: six-action exponent-five cap tightened to
  `826780355828488/500000000000000`.
  `RoughCapSixFiveTightenM11.lean`: six-action exponent-five cap tightened to
  `826780355828487/500000000000000`.
  `RoughCapSixFiveProfileM7.lean`: six-action exponent-five cap tightened to
  `826780355828486/500000000000000`.
  `RoughCapSixFiveProfileM9.lean`: six-action exponent-five cap tightened to
  `826780355828485/500000000000000`.
  `RoughCapSixFiveCrossProfileM7.lean`: six-action exponent-five cap tightened to
  `1653560711656969/1000000000000000`.
  `RoughCapSixFiveCrossProfileM8.lean`: six-action exponent-five cap tightened to
  `2066950889571211/1250000000000000`.
  `RoughCapSixFiveTightenM3.lean`: six-action exponent-five cap tightened to
  `82678035582848439/50000000000000000`.
  `RoughCapSixFiveTightenM4Next.lean`: six-action exponent-five cap tightened to
  `4133901779142237/2500000000000000`.
  `RoughCapSixFiveCrossReuseM8.lean`: six-action exponent-five cap tightened to
  `4133901779142207/2500000000000000`.
  `RoughCapSixFiveScalarTightenM1.lean`: six-action exponent-five cap tightened to
  `826780355828379/500000000000000`.
  `RoughCapSixFiveOrderedSlackM10.lean`: six-action exponent-five cap tightened to
  `826780355828378/500000000000000`.
  `RoughCapSixFiveOrderedSlackNextM10.lean`: six-action exponent-five cap tightened to
  `826780355828377999999/500000000000000000000`.
  `RoughCapSixFiveOrderedSlackM1Tighten.lean`: six-action exponent-five cap tightened to
  `8267803558283739/5000000000000000`.
  `RoughCapSixFiveOrderedSlackM1Refine.lean`: six-action exponent-five cap tightened to
  `41339017791418670321/25000000000000000000`.
  `RoughCapSixFiveOrderedSlackM10Root.lean`: six-action exponent-five cap tightened to
  `826780355828373406419/500000000000000000000`.
  `RoughCapSixFiveOrderedSharpM2.lean`: six-action exponent-five cap tightened to
  `8267803558283734063856659/5000000000000000000000000`.
  `RoughCapSixFiveOrderedPrecisionM8.lean`: six-action exponent-five cap tightened to
  `826780355828373406385665899/500000000000000000000000000`.
  `RoughCapSixFiveK1TightenM7.lean`: six-action exponent-five cap tightened to
  `8267803558283734063856658989/5000000000000000000000000000`.
  `RoughCapSixFiveOrderedUltraM5.lean`: six-action exponent-five cap tightened to
  `4133901779141867031928328642559223731679/2500000000000000000000000000000000000000`.
  `RoughCapSixFiveIntervalSplitM10.lean`: six-action exponent-five cap tightened to
  `826780355828373406385665728511844746335720576165663727469857/500000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFiveAllPrecM11.lean`: six-action exponent-five cap tightened to
  `4133901779141867031928328642559223731677937114611172307110074751774452940609761726832997436726876239/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFourCap.lean`: six-action exponent-four cap `43/25`, symmetric witness
  `6161023702/3981291587`, strict 5<6 separation.
  `RoughCapSixFourOrdered.lean`: six-action exponent-four cap tightened to `169/100`.
  `RoughCapSixFourThirtyThreeTwentieth.lean`: six-action exponent-four cap tightened further
  to `33/20` via ordered two/three/four/five-smaller negative bounds.
  `RoughCapSixFourCap411250.lean`: six-action exponent-four cap tightened to `411/250`.
  `RoughCapSixFourCap8219.lean`: six-action exponent-four cap tightened to `8219/5000`.
  `RoughCapSixFourTighter.lean`: six-action exponent-four cap tightened to `8205127/5000000`.
  `RoughCapSixFourFurther.lean`: six-action exponent-four cap tightened to `82051253/50000000`.
  `RoughCapSixFourSymOrderedM7.lean`: six-action exponent-four cap tightened to `82051251/50000000`.
  `RoughCapSixFourSymOrderedM8.lean`: six-action exponent-four cap tightened to `164102501/100000000`.
  `RoughCapSixFourTightenM8.lean`: six-action exponent-four cap tightened to `102564063/62500000`.
  `RoughCapSixFourTightenM10.lean`: six-action exponent-four cap tightened to
  `820512503/500000000`.
  `RoughCapSixFourTightenM11.lean`: six-action exponent-four cap tightened to
  `820512481343/500000000000`.
  `RoughCapSixFourTightenM3.lean`: six-action exponent-four cap tightened to
  `8205124813429/5000000000000`.
  `RoughCapSixFourPolyCertificateM7.lean`: six-action exponent-four cap tightened to
  `82051248134289/50000000000000`.
  `RoughCapSixFourCrossReuseM10.lean`: six-action exponent-four cap tightened to
  `164102496268217029/100000000000000000`.
  `RoughCapSixFourCrossReuseM11.lean`: six-action exponent-four cap tightened to
  `164102496268139029/100000000000000000`.
  `RoughCapSixFourCrossReuseM12.lean`: six-action exponent-four cap tightened to
  `164102496268125829/100000000000000000`.
  `RoughCapSixFourCrossReuseM13.lean`: six-action exponent-four cap tightened to
  `164102496268125729/100000000000000000`.
  `RoughCapSixFourCrossReuseM14.lean`: six-action exponent-four cap tightened to
  `164102496268124775/100000000000000000`.
  `RoughCapSixFourCrossReuseM15.lean`: six-action exponent-four cap tightened to
  `41025624067031192911/25000000000000000000`.
  `RoughCapSixFourCrossReuseM16.lean`: six-action exponent-four cap tightened to
  `82051248134062385141/50000000000000000000`.
  `RoughCapSixFourCrossReuseM17M10.lean`: six-action exponent-four cap tightened to
  `820512481340623851409/500000000000000000000`.
  `RoughCapSixFourCrossReusePrecision60M10.lean`: six-action exponent-four cap tightened to
  `410256240670311925697825377174323027477744568384189744642123/250000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFourCrossReusePrecision100M10.lean`: six-action exponent-four cap tightened to
  `4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFourPrecisionTightenB3.lean`: six-action exponent-four cap tightened to
  `4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFourPrecisionTightenC1.lean`: six-action exponent-four cap tightened to
  `8205124813406238513916507543486460549554891367683794892842443029424559021309568984262047546366639917742439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFourPrecisionTightenC2M4.lean`: six-action exponent-four cap tightened to
  `8205124813406238513916507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002048999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
  `RoughCapSixFourSymmetricMax.lean`: unique symmetric six-action exponent-four maximizer on
  `r ≥ 2`, value bracket below `10⁻²⁰`, strictly improved witness.
  `RoughCapThreeSeven.lean`: three-action exponent-seven cap `1325335033/1000000000`, unique
  two-level maximizer and bracket width `10⁻⁹`.
  `RoughCapThreeEight.lean`: three-action exponent-eight cap `132583122143609/100000000000000`,
  unique two-level maximizer and bracket width `2·10⁻¹⁴`.
  `RoughCapThreeNine.lean`: three-action exponent-nine cap `132616286271975/100000000000000`,
  unique two-level maximizer and bracket width `2·10⁻¹⁴`.
  `RoughCapThreeTen.lean`: three-action exponent-ten cap `132639541686272/100000000000000`,
  unique two-level maximizer and bracket width `2·10⁻¹⁴`.
  `RoughCapThreeEleven.lean`: three-action exponent-eleven cap `1326564757240972/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwelve.lean`: three-action exponent-twelve cap `1326691878818528/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeThirteen.lean`: three-action exponent-thirteen cap `1326789732560054/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeFourteen.lean`: three-action exponent-fourteen cap `1326866659109868/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeFifteen.lean`: three-action exponent-fifteen cap `1326928226642521/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeSixteen.lean`: three-action exponent-sixteen cap `1326978267481830/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeSeventeen.lean`: three-action exponent-seventeen cap `1327019489181929/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeEighteen.lean`: three-action exponent-eighteen cap `1327053848603393/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeNineteen.lean`: three-action exponent-nineteen cap `1327082788499089/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwenty.lean`: three-action exponent-twenty cap `1327107391470230/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentyOne.lean`: three-action exponent-twenty-one cap `1327128482701167/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentyTwo.lean`: three-action exponent-twenty-two cap `1327146700061821/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentyThree.lean`: three-action exponent-twenty-three cap `1327162542907731/1000000000000000`,
  unique two-level maximizer and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentyFour.lean`: three-action exponent-twenty-four cap `1327176406666891/1000000000000000`,
  unique two-level maximizer on `[10/9,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentyFive.lean`: three-action exponent-twenty-five cap `1327188607754804/1000000000000000`,
  unique two-level maximizer on `[10/9,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentySix.lean`: three-action exponent-twenty-six cap `1327199401789620/1000000000000000`,
  unique two-level maximizer on `[11/10,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentySevenM8.lean`: three-action exponent-twenty-seven cap `1327208997089989/1000000000000000`,
  unique two-level maximizer on `[11/10,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentyEightM10.lean`: three-action exponent-twenty-eight cap `1327217564801889/1000000000000000`,
  unique two-level maximizer on `[11/10,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeTwentyNineM7.lean`: three-action exponent-twenty-nine cap `1327225246583320/1000000000000000`,
  unique two-level maximizer on `[12/11,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeThirtyM10.lean`: three-action exponent-thirty cap `1327232160497492/1000000000000000`,
  unique two-level maximizer on `[12/11,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeThirtyOneM7.lean`: three-action exponent-thirty-one cap `1327238405576360/1000000000000000`,
  unique two-level maximizer on `[12/11,∞)` and bracket width `10⁻¹⁵`.
  `RoughCapThreeThirtyTwoM3.lean`: three-action exponent-thirty-two cap `132724406538665193/100000000000000000`,
  unique two-level maximizer on `[13/12,∞)` and bracket width `10⁻¹⁷`.
  `RoughCapThreeThirtyThreeM3.lean`: three-action exponent-thirty-three cap `1327249210840007403/1000000000000000000`,
  unique two-level maximizer on `[13/12,∞)` and bracket width `6 * 10⁻¹⁸`.
  `RoughCapThreeThirtyFourM9.lean`: three-action exponent-thirty-four cap `1327253902424941506/1000000000000000000`,
  unique two-level maximizer on `[27/25,∞)` and bracket width `6 * 10⁻¹⁸`.
  `RoughCapThreeThirtyFiveM10.lean`: three-action exponent-thirty-five cap `1327258191992699415/1000000000000000000`,
  unique two-level maximizer on `[1079/1000,∞)` and bracket width `6 * 10⁻¹⁸`.
  `RoughCapThreeThirtySixM10.lean`: three-action exponent-thirty-six cap `1327262124196066364/1000000000000000000`,
  unique two-level maximizer on `[1077/1000,∞)` and bracket width `6 * 10⁻¹⁸`.
  `RoughCapThreeThirtySevenTightM2.lean`: three-action exponent-thirty-seven cap `13272657376561228634/10000000000000000000`,
  unique two-level maximizer on `[43/40,∞)` and bracket width `57 * 10⁻¹⁹`.
  `RoughCapThreeThirtyEightTightM4.lean`: three-action exponent-thirty-eight cap `13272690659141849138/10000000000000000000`,
  unique two-level maximizer on `[107/100,∞)` and bracket width `58 * 10⁻¹⁹`.
  `RoughCapThreeThirtyNineTightM3.lean`: three-action exponent-thirty-nine cap `13272721382129687941/10000000000000000000`,
  unique two-level maximizer on `[107/100,∞)` and bracket width `59 * 10⁻¹⁹`.
  `RoughCapThreeFortyTightM8.lean`: three-action exponent-forty cap `13272749801411168944/10000000000000000000`,
  unique two-level maximizer on `[53/50,∞)` and bracket width `17 * 10⁻¹⁹`.
  `RoughCapThreeFortyOneM4.lean`: three-action exponent-forty-one cap `13272776141677321766258690/10000000000000000000000000`,
  unique two-level maximizer on `[53/50,∞)` and bracket width `5 * 10⁻²⁵`.
  `RoughCapThreeFortyTwoM8Precision30.lean`: three-action exponent-forty-two cap `1327280060087861743191993465763/1000000000000000000000000000000`,
  unique two-level maximizer on `[53/50,∞)` and bracket width `4 * 10⁻³⁰`.
  `RoughCapThreeFortyThreeM8Precision40.lean`: three-action exponent-forty-three cap `13272823353954894177760986634431532966035/10000000000000000000000000000000000000000`,
  unique two-level maximizer on `[53/50,∞)` and bracket width `2 * 10⁻⁴⁰`.
  `RoughCapThreeFortyFourM8Precision40.lean`: three-action exponent-forty-four cap `13272844555972116820678098117352826734417/10000000000000000000000000000000000000000`,
  unique two-level maximizer on `[53/50,∞)` and bracket width `10⁻⁴⁰`.
  `RoughCapThreeFortyFiveM10Precision40.lean`: three-action exponent-forty-five cap `13272864344771376789994372750647410630270/10000000000000000000000000000000000000000`,
  unique two-level maximizer on `[53/50,∞)` and bracket width `10⁻⁴⁰`.
  `RoughCapThreeFortySixFreshM7.lean`: three-action exponent-forty-six cap `13272882843214926355931516624948101351769/10000000000000000000000000000000000000000`,
  unique two-level maximizer on `[53/50,∞)` and bracket width `10⁻⁴⁰`.
  `RoughCapThreeFortySevenFreshM6.lean`: three-action exponent-forty-seven cap `13272900161097810494174686371142599179190/10000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁴⁰`.
  `RoughCapThreeFortyEightFreshM2.lean`: three-action exponent-forty-eight cap `132729163967808095335090381927109211774498336689480/100000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁵⁰`.
  `RoughCapThreeFortyNineM7.lean`: three-action exponent-forty-nine cap `1327293163859017677519133054180402950574711802482683/1000000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁵¹`.
  `RoughCapThreeFiftyM5.lean`: three-action exponent-fifty cap `13272945966021471238473428343382768042442733418681567/10000000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁵²`.
  `RoughCapThreeFiftyOneM6.lean`: three-action exponent-fifty-one cap `1327295945077820571243415105859007925838452277377682900/1000000000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁵³`.
  `RoughCapThreeFiftyTwoM1.lean`: three-action exponent-fifty-two cap `1327297215767071520576187323592559699923016168475729152/1000000000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁵⁴`.
  `RoughCapThreeFiftyThreeM2.lean`: three-action exponent-fifty-three cap `132729841453963382684885698183854836697127986357116094672/100000000000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁵⁶`.
  `RoughCapThreeFiftyFourM4.lean`: three-action exponent-fifty-four cap `1327299546721848938705572317455783315678056986946222308653/1000000000000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁵⁷`.
  `RoughCapThreeFiftyFiveM10.lean`: three-action exponent-fifty-five cap `1327300617155932511854244402351068596366195316485892415703887/1000000000000000000000000000000000000000000000000000000000000`,
  unique two-level maximizer on `[21/20,∞)` and bracket width `10⁻⁶⁰`.
  `RoughCapFiveFourSymmetricMax.lean`: unique symmetric five-action exponent-four maximizer on
  `r ≥ 2`, value and maximizer bracket below `10⁻⁸`, rational milestone `743083/500000`.
  `RoughCapFiveFourSymmetricTight.lean`: symmetric five-action exponent-four maximizer and
  value bracket refined below `10⁻³⁰`, with a strictly improved rational witness.
  `RoughCapFourFourOrdered.lean`: four-action exponent-four cap `883/625`, symmetric witness
  bracket below `1/5000`, strict 3<4 separation at exponent four.
  `RoughCapFourFourSharpen.lean`: four-action exponent-four cap sharpened to `882887/625000`,
  bracket width below `10⁻⁷`.
  `RoughCapFourFourRefine.lean`: four-action exponent-four cap refined to
  `706309567156737/500000000000000`, bracket width below `10⁻¹⁵`.
  `RoughCapFourFourFiveCap.lean`: first four-action exponent-five cap `71/50`.
  `RoughCapFourFourFiveRefined.lean`: four-action exponent-five cap refined to `1417/1000`,
  bracket width below `1/1000`.
  `RoughCapFourFourFiveTighter.lean`: four-action exponent-five cap refined to `35413/25000`,
  bracket width below `1/100000`.
  `RoughCapFourFourFivePositiveRefined.lean`: four-action exponent-five cap refined to
  `14165137/10000000`, bracket width below `1/5000000`.
  `RoughCapFourFourFiveNextM11.lean`: four-action exponent-five cap refined to
  `35412841/25000000`, bracket width below `1/5000000`.
  `RoughCapFourFourFiveStandaloneM8.lean`: four-action exponent-five cap refined to
  `354128409/250000000`, bracket width below `1/5000000`.
  `RoughCapFourFourFiveTighterM8.lean`: four-action exponent-five cap refined to
  `44266051/31250000`, bracket width below `1/5000000`.
  `RoughCapFourFourFiveTighterM9.lean`: four-action exponent-five cap refined to
  `20055/14158`, bracket width below `1/5000000`.
  `RoughCapFourFourFiveTighterM12.lean`: four-action exponent-five cap refined to
  `259943/183509`, bracket width below `1/5000000`.
  `RoughCapFourFourFiveTighterM13.lean`: four-action exponent-five cap refined to
  `239888/169351`, bracket width below `1/5000000`.
  `RoughCapFourFourFiveTighterM14.lean`: four-action exponent-five cap refined to
  `28330272629/20000000000`, bracket width below `10⁻¹⁰`.
  `RoughCapFourFourFiveConvergentM10.lean`: four-action exponent-five cap refined to
  `2618713/1848703`, bracket width below `10⁻¹²`.
  `RoughCapFourFourFiveConvergentM15.lean`: four-action exponent-five cap refined to
  `7376363/5207407`, bracket width below `10⁻¹³`.
  `RoughCapFourFourFiveConvergentM16.lean`: four-action exponent-five cap refined to
  `17131551/12094166`, bracket width below `10⁻¹³`.
  `RoughCapFourFourFiveConvergentM17.lean`: four-action exponent-five cap refined to
  `95412943/67357589`, bracket width below `10⁻¹³`.
  `RoughCapFourFourFiveConvergentM18.lean`: four-action exponent-five cap refined to
  `78281392/55263423`, bracket width below `10⁻¹³`.
  `RoughCapFourFourFiveConvergentM19.lean`: four-action exponent-five cap refined to
  `139431233/98432680`, bracket width below `10⁻¹³`.
  `RoughCapFourFourFiveMediantM10.lean`: four-action exponent-five cap refined to
  `1176599705/830630697`, bracket width below `10⁻¹³`.
  `RoughCapFourFourFiveTighterM20.lean`: four-action exponent-five cap refined to
  `897737239/633765337`.
  `RoughCapFourFourFiveNextM3.lean`: four-action exponent-five cap refined to
  `7800772685/5507022673`.
  `RoughCapFourFourFiveTighterM4Next.lean`: four-action exponent-five cap refined to
  `11252290408/7943651341`.
  `RoughCapFourFourFiveTighterM3Next.lean`: four-action exponent-five cap refined to
  `217245035475/153366004147`.
  `RoughCapFourFourFiveTighterM3NextNext.lean`: four-action exponent-five cap refined to
  `1453201505877/1025900120983`.
  `RoughCapFourFourFiveTighterM5NextNext.lean`: four-action exponent-five cap refined to
  `12644323481943/8926369080553`.
  `RoughCapFourFourFiveTighterM6NextNext.lean`: four-action exponent-five cap refined to
  `291231425574823/205597333558331`.
  `RoughCapFourFourFiveTighterM6NextNextNextM1.lean`: four-action exponent-five cap refined to
  `3402536468532253/2402049929482911`.
  `RoughCapFourFourFiveScalarDualM9.lean`: four-action exponent-five cap refined to
  `11452131422779731/8084730826818565`.
  `RoughCapFourFourFiveMarginM8.lean`: four-action exponent-five cap refined to
  `11452131422779730999999999999999998383053834636287/8084730826818565000000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM1Next.lean`: four-action exponent-five cap refined to
  `1431516427847466374999999999999985447484511726583/1010591353352320625000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM7Tighten.lean`: four-action exponent-five cap refined to
  `28630328556949327499999999999999707/20211827067046412500000000000000000`.
  `RoughCapFourFourFiveMarginM3Next.lean`: four-action exponent-five cap refined to
  `229042628455594619999999999999997652179/161694616536371300000000000000000000000`.
  `RoughCapFourFourFiveMarginM4Refine.lean`: four-action exponent-five cap refined to
  `5726065711389865499999999999999941304474541/4042365413409282500000000000000000000000000`.
  `RoughCapFourFourFiveMarginM5Tighten.lean`: four-action exponent-five cap refined to
  `57260657113898654999999999999999413/40423654134092825000000000000000000`.
  `RoughCapFourFourFiveMarginM5Further.lean`: four-action exponent-five cap refined to
  `1431516427847466374999999999999985323/1010591353352320625000000000000000000`.
  `RoughCapFourFourFiveMarginM9InnerSlack.lean`: four-action exponent-five cap refined to
  `5726065711389865499999999999999941291/4042365413409282500000000000000000000`.
  `RoughCapFourFourFiveMarginM10Precision.lean`: four-action exponent-five cap refined to
  `2863032855694932749999999999999970645313/2021182706704641250000000000000000000000`.
  `RoughCapFourFourFiveMarginM11Precision.lean`: four-action exponent-five cap refined to
  `143151642784746637499999999999998532265639993/101059135335232062500000000000000000000000000`.
  `RoughCapFourFourFiveMarginM12Precision.lean`: four-action exponent-five cap refined to
  `715758213923733187499999999999992661325126601/505295676676160312500000000000000000000000000`.
  `RoughCapFourFourFiveMarginM13Precision.lean`: four-action exponent-five cap refined to
  `1431516427847466374999999999999985322650100739/1010591353352320625000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM14Precision.lean`: four-action exponent-five cap refined to
  `2863032855694932749999999999999970645298795021/2021182706704641250000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM15Precision36.lean`: four-action exponent-five cap refined to
  `2863032855694932749999999999999970645298795020971251/2021182706704641250000000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM16ExactC.lean`: four-action exponent-five cap refined to
  `286303285569493274999999999999997064529879502097111821/202118270670464125000000000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM17Narrow.lean`: four-action exponent-five cap refined to
  `28630328556949327499999999999999706452987950209151436169/20211827067046412500000000000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM19ImprovedM3.lean`: four-action exponent-five cap refined to
  `28630328556949327499999999999999706452987950209067260263/20211827067046412500000000000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM20M5.lean`: four-action exponent-five cap refined to
  `14315164278474663749999999999999853226493975104533581093/10105913533523206250000000000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM3Tighten.lean`: four-action exponent-five cap refined to
  `572606571138986549999999999999994129059759004181343239/404236541340928250000000000000000000000000000000000000`.
  `RoughCapFourFourFiveMarginM3TightenNext.lean`: four-action exponent-five cap refined to
  `5726065711389865499999999999999941290597590041813432389/4042365413409282500000000000000000000000000000000000000`.
  `RoughCapFourFourSixCap.lean`: first four-action exponent-six cap `77/50`.
  `RoughCapFourFourSixGlobalMajorantM8.lean`: four-action exponent-six cap tightened to
  `38459/25000`.
  `RoughCapFourFourSixExactNegativeM8.lean`: four-action exponent-six cap tightened to
  `139527389/90699264`.
  `RoughCapFourFourSixJointNegativeM8.lean`: four-action exponent-six cap tightened to `3/2`.
  `RoughCapFourFourSixTightenM6.lean`: four-action exponent-six cap tightened to `29/20`.
  `RoughCapFourFourSixNextM2.lean`: four-action exponent-six cap tightened to `7241/5000`.
  `RoughCapFourFourSixJointTightenM7.lean`: four-action exponent-six cap tightened to `362043/250000`.
  `RoughCapFourFourSixJointTightenM15.lean`: four-action exponent-six cap tightened to
  `36204299/25000000`.
  `RoughCapFourFourSixJointTightenM9.lean`: four-action exponent-six cap tightened to
  `36204298/25000000`.
  `RoughCapFourFourSixJointRefineM6.lean`: four-action exponent-six cap tightened to
  `7240859531/5000000000`.
  `RoughCapFourFourSixJointRefineNext.lean`: four-action exponent-six cap tightened to
  `28963438123/20000000000`.
  `RoughCapFourFourSixJointRefineNextM1.lean`: four-action exponent-six cap tightened to
  `72408595307499/50000000000000`.
  `RoughCapFourFourSixJointRefineNextM8.lean`: four-action exponent-six cap tightened to
  `144817190614997/100000000000000`.
  `RoughCapFourFourSixJointRefineTightenM5.lean`: four-action exponent-six cap tightened to
  `1448171906149957/1000000000000000`.
  `RoughCapFourFourSixExactScalarM8.lean`: four-action exponent-six cap tightened to
  `3620429765374891/2500000000000000`.
  `RoughCapFourFourSixCentredScalarM8.lean`: four-action exponent-six cap tightened to
  `3055798912369637735868320578076800402671219437467/2110107853489331409116070202397253891198472095897`.
  `RoughCapFourFourSixTighterM2.lean`: four-action exponent-six cap tightened to
  `3008668655327499032977868366225795773018695859450203151/2077563197124993384625301805448999794302196239459970000`.
  `RoughCapFourFourSixCF18M9.lean`: four-action exponent-six cap tightened to
  `2100366041936350843164844675188573794693132308971609917/1450356848532083544909783015535170900165828476816178512`.
  `RoughCapFourFourSixFourthEntryM9.lean`: four-action exponent-six cap tightened to
  `3620387/2500000`.
  `RoughCapFourFourSixDenominatorRebalanceM9.lean`: four-action exponent-six cap tightened to
  `72407737/50000000`.
  `RoughCapFourFourSixThresholdM10.lean`: four-action exponent-six cap tightened to
  `72407736463/50000000000`.
  `RoughCapFourFourSixRatio2405M10.lean`: four-action exponent-six cap tightened to
  `28963/20000`.
  `RoughCapFourFourSixRatio2405TightenM9.lean`: four-action exponent-six cap tightened to
  `72407499/50000000`.
  `RoughCapFourFourSixFourthRatioM6.lean`: four-action exponent-six cap tightened to
  `716363/500000`.
  `RoughCapFourFourSixFourthRatioRebalanceM7.lean`: four-action exponent-six cap tightened to
  `3581813601/2500000000`.
  `RoughCapFourFourSixFourthRatioRebalanceM7Tighten.lean`: four-action exponent-six cap tightened to
  `35818136009/25000000000`.
  `RoughCapFourFourSixFourthRatioPrecisionM8.lean`: four-action exponent-six cap tightened to
  `143272544031/100000000000`.
  `RoughCapFourFourSixFourthRatioPrecisionTightenM9.lean`: four-action exponent-six cap tightened to
  `1432725440309035667/1000000000000000000`.
  `RoughCapFourFourSixSharpScalarM2.lean`: four-action exponent-six cap tightened to `107/75`.
  `RoughCapFourFourSixPerturbM9.lean`: four-action exponent-six cap tightened to `2139997/1500000`.
  `RoughCapFourFourSixPerturbTightenM10.lean`: four-action exponent-six cap tightened to `42799661/30000000`.
  `RoughCapFourFourSixPerturbOptimalM4.lean`: four-action exponent-six cap tightened to `35665969/25000000`.
  `RoughCapFourFourSixPerturbRootM10.lean`: four-action exponent-six cap tightened to `7133193737/5000000000`.
  `RoughCapFourFourSixPerturbRootPrecisionM7.lean`: four-action exponent-six cap tightened to `7133193736887240176796481136082571422737/5000000000000000000000000000000000000000`.
  `RoughCapFourFourSixRatio31TwentyM7.lean`: four-action exponent-six cap tightened to `889/625`.
  `RoughCapFourFourSixRatio42239M7.lean`: four-action exponent-six cap tightened to `142239/100000`.
  `RoughCapFourFourSixRatio422384PrecisionM7.lean`: four-action exponent-six cap tightened to `17779799964947/12500000000000`.
  `RoughCapFourFourSixRatio7667M7.lean`: four-action exponent-six cap tightened to `142077/100000`.
  `RoughCapFourFourSixRatio3807BootstrapM9.lean`: four-action exponent-six cap tightened to `14197/10000`.
  `RoughCapFourFourSixRatio3807ExactTightenM8.lean`: four-action exponent-six cap tightened to `3549201/2500000`.
  `RoughCapFourFourSixScalarSlackM10.lean`: four-action exponent-six cap tightened to `709840159/500000000`.
  `RoughCapFourFourSixBootstrapM10.lean`: four-action exponent-six cap tightened to `2839/2000`.
  `RoughCapFourFourSixScalarRebalanceM11.lean`: four-action exponent-six cap tightened to `709749/500000`.
  `RoughCapFourFourSixRatioHalfScalarM12.lean`: four-action exponent-six cap tightened to `7093/5000`.
  `RoughCapFourFourSixShiftedCertificateM9.lean`: four-action exponent-six cap tightened to `2837/2000`.
  `RoughCapFourFourSixStrictM7.lean`: four-action exponent-six cap tightened to `141849/100000`.
  `RoughCapFourFourSixStrictM8.lean`: four-action exponent-six cap tightened to `7092449/5000000`.
  `RoughCapFourFourSixStrictM12.lean`: four-action exponent-six cap tightened to `70924423/50000000`.
  `RoughCapFourFourSixSymmetric.lean`: symmetric four-action exponent-six witness and bracket
  against `77/50` of width below `0.1215116`.
  `RoughCapFourFourSixSymmetricMax.lean`: unique symmetric four-action exponent-six maximizer on
  `r ≥ 3/2`, value bracket below `10⁻²⁰`, improved witness and bracket width below `0.1215116`.
  `RoughCapFourFourFiveSymmetric.lean`: symmetric four-action exponent-five witness
  `66444817211904072064391723303/46907293665085520064391723303` and bracket width below `7/2000`.
  `RoughCapFourSeparateFourFour.lean`: unconditional four/five separation at exponent four with
  gap `7/100`.
  `EndlessConstantPower.lean`: uniqueness for constant power `P` at every situation (not only
  `P = 0`).
  `EndlessCommonValue.lean`: if one `W₀` solves `LowsOn` for every policy and count solution, the
  consistent policy is unique under `TimeRuns`.
  `EndlessPoweredChain.lean`, `EndlessPoweredUnique.lean`: a one-way chain with two different fixed
  powers and its backward uniqueness (`steady_exactly_one_of_positiveDurations`).
  `Trial/GoalFree/RevealCherry.lean`, `RevealCompare.lean`: the RevealingGoals power equals `log₂`
  of the path count on the stochastic cherry, and the optimized power is `ζ` times the prospect
  power without disjointness.
  `Trial/GoalFree/RevealTrajEmbedding.lean`, `RevealTrajCherry.lean`, `RevealTrajVariational.lean`:
  comparisons with `HumanModel.trajCount` (embedding bound, cherry, variational).
  `Trial/Power/Axioms/TwoRatesStepAccount.lean`, `TwoRatesInitialAccount.lean`: the step-by-step
  account of two-rates §9 (bounded iff Axiom A; initial account).
  `Trial/Rules/ProposalSoftAssistJoint.lean`, `ProposalSoftAssistAxioms.lean`, `TeamJoint.lean`,
  `ProposalResponsibilityIndependence.lean`: question 9 — joint soft bounds for power, steerability
  and harm responsibility, and the independence of responsibility from power data.
  `TwoRatesVaryingAccount.lean`, `TwoRatesRequiredFloor.lean`, `TwoRatesStatePath.lean`,
  `TwoRatesStoppingChoice.lean`, `TwoRatesStepRule.lean`: varying factors, required floor,
  state-versus-path, Bellman stopping and the telescoping rule.
  `Trial/Rules/LedgerTwoPersonOffers.lean`, `LedgerFairOwn.lean`: the exact one-step two-person
  value `G/2`, offer classes separated, and a `cosh` bound for fair offers.
  `Trial/Rules/ProposalBoundsSteer.lean`, `ProposalDegreeCorridor.lean`: tail bound and prevention
  bound from the rule's steer budget; a corridor where the harm readings separate.
  `ProposalHarmReadings.lean`, `ProposalNetLoss.lean`, `ProposalBoundsTail.lean`: degree bounds
  for one harm, a zero-charge net loss transfer and the prevention tail.
  `ProposalBoundary.lean`, `ProposalJump.lean`, `ProposalInvarianceRelabel.lean`: zero/one
  boundary of the strict degree, a zero-to-one jump family, relabelling and dummy-agent invariance.
  `ProposalBoundsStatics.lean`, `ProposalInvarianceReach.lean`: comparative statics of the
  certificates; reachability and contribution sums under relabelling.
  `ProposalMultiHarmBounds.lean`, `ProposalMultiHarmInvariance.lean`: sums and maxima over a family
  of harms, and their invariance.
  `Trial/GoalFree/OnlyPossibleMixedEndpoint.lean`, `OnlyPossibleWeightAxioms.lean`,
  `OnlyPossibleDouble.lean`, `OnlyPossibleBoundary.lean`, `OnlyPossiblePlanBlock.lean`: the
  only-possible metrics — endpoint collapse, weight axioms, outcome doubling, boundary and plans.
  `OnlyPossibleUpward.lean`, `OnlyPossibleBinary.lean`, `OnlyPossibleTimeScale.lean`: upward
  closure, binary rigidity and delay normalisation.
  `OnlyPossibleMono.lean`, `OnlyPossibleBlocks.lean`: monotonicity of the mixed family; blocks of
  the three-outcome three-plan example.
  `OnlyPossibleComparisons.lean`: on `threeWays` the two families reach opposite endpoints.
  `Trial/Power/BirthsCountedAgg.lean`: aggregate-power axiom lists for situation-dependent
  effective weights (`Counted.axioms_iff`, `numbersAxioms_iff`, bridge to `countedLow`).
  `BirthsCountedMean.lean`, `BirthsCountedLevel.lean`, `BirthsCountedDemands.lean`,
  `BirthsCountedTime.lean`: the mean, level, divisor and over-time lists for `countedLow`.
  `BirthsCountedTimeDivisor.lean`, `BirthsCountedAggTime.lean`, `BirthsCountedExtension.lean`:
  divisor steps over time, aggregate over time, zero-weight extension.
  `Trial/Power/UncertainModelDiscount.lean`: long-term power on beliefs when the discount of the
  wait depends on the model (`beliefs_timeRule_modelDiscount`, masses `sum_waitChance`,
  `survivalMass_eq`, reduction `beliefs_timeRule_modelDiscount_constant`); the old common-discount
  form fails for every common discount (`ModelDiscountCounterexample.old_rule_fails`).
  `UncertainLookLoss.lean`: a look never makes up for an observation-dependent loss
  (`levelP_look_never_pays`, `modelsLast_look_never_pays`, strict forms).
  `UncertainSequentialLooks.lean`: successive observations compose (`beliefAfter_seq`,
  `seenChance_seq`, `seqLikelihood_law`). `UncertainHierarchies.lean`:
  `beliefs_hierarchy_timeRule` applies the belief rule to a finite family of whole hierarchies of
  the same shape, from a per-hierarchy `TimeRule` assumed there. `UncertainSupport.lean`:
  arbitrary model types with a belief supported on a finite set (`IsLawOn`, `levelPFin`,
  `modelsLastFin`, `beliefs_timeRule_fin`, `beliefs_timeRule_support`, reductions to the finite
  case).
  `Trial/Power/UncertainHierarchyModelDiscount.lean`: model-dependent waits across hierarchies
  (`beliefs_hierarchy_timeRule_modelDiscount`). `UncertainTimeRuleFixedPoint.lean`: unique fixed
  point of the factorized `TimeRule` (`bellman_contracting`, `exists_unique_timeRule`).
  `UncertainCorrelatedWait.lean`: mean-discount `TimeRule` fails for a correlated wait and landing
  (`correlated_meanDiscount_not_timeRule`). `UncertainRandomCountBridge.lean`: finite multiset
  laws and independent random-wait moves (`independentRandMove`, `expect_independentRandMove`).
  `UncertainIndependentWait.lean`: product-law count step gives `TimeRule` (`timeRule_of_independentCountStep`,
  `exists_unique_independentCountStep`, `beliefs_timeRule_modelDiscount_of_independentCountStep`).
  `UncertainIndependentHierarchy.lean`: product next law gives `TimeRule` for the random-duration
  hierarchy (`timeRule_randomL_of_independent`). `UncertainIndependentWaitCap.lean`: event/cap
  route (`lowOf_lowRuleUnit_independentRandMove_eq_eventRule`).
  `UncertainDegenerateWait.lean`: constant discount on the joint support gives `TimeRule`
  without independence (`timeRule_of_jointCountStep_of_const`, `timeRule_of_jointCountStep_zero_rate`).
  `UncertainRandomWaitObserved.lean`: the situation-only rule at an off-edge observation holds
  iff discount and continuation powerlessness are uncorrelated
  (`timeRuleAt_randomL_observed_iff`, `timeRule_randomL_of_observedUncorrelated`).
  `UncertainAggregateRandom.lean`: independent waits aggregate to the integral rule
  (`timeRule_aggregateRandomL_of_independent`, `beliefs_timeRule_aggregateRandomL_of_independent`).
  `UncertainGeneralizedFixedPoint.lean`: non-factorized `JointTimeRule` fixed point
  (`affineBellman_contracting`, `exists_unique_jointTimeRule`, `dist_fixedPoint_fixedPoint_le`).
  `Trial/Power/UncertainMeasure.lean`: measure-theoretic posterior `posteriorIntegral`, Bayes
  identity `integral_posteriorIntegral`, sequential composition `posteriorIntegral_seq`.
  `UncertainMeasureMetric.lean`: integral level `levelPMeasure` and weighted distance
  `weightedDist`. `UncertainAtomicMeasure.lean`: atomic prior bridge `atomicMeasure`.
  `UncertainMeasureCounterexample.lean`: null-evidence and non-integrability counterexamples
  (`naive_bayes_identity_counterexample`).
  `Trial/Power/UncertainAggregateMeasure.lean`: aggregate `TimeRule` over a measure space
  (`timeRule_aggregateLevel_of_ae`). `UncertainPosteriorTime.lean`: rule after a Bayesian update
  (`timeRule_posteriorIntegral`). `UncertainMeasureModelDiscount.lean`: survival masses and
  posteriors (`beliefs_timeRule_modelDiscount_integral`). `UncertainAtomicTimeRule.lean`: atomic
  bridge (`timeRule_levelPMeasure_atomicMeasure_common`). `UncertainMeasureSharpness.lean`: failure
  without integrability (`aggregate_timeRule_failure`).
  `Trial/Rules/WideOwnNearTie.lean`: a one-state near-tie reverses the own-levels pick
  (`exists_near_tie_pick_flip`: level error at most `δ` but the picks at distance `1/4`).
  `WideOwnHelped.lean`: some people's answer attains the finite helped harm minimum
  (`exists_helpedResponse`).
  `Trial/Rules/WideOwnGrid.lean`: own-level rule on a `SimpleFunc` grid with congruence lemmas and
  uniqueness of the grid pick (`pickedAtOn_unique`, `picksOwnOn_unique`). `WideOwnLevelGap.lean`:
  scalar gap bounds for the near-tie equation (`high_root_error_of_perturbed`,
  `picked_continuum_high_and_perturbed_solution_close`). `WideOwnGridSharp.lean`: explicit `1/4`
  near-tie family with vanishing level error (`gridPick_not_tendsto_continuumPick`,
  `no_vanishing_level_error_bound`). `WideOwnHelpedResponse.lean`: whole-play harm bound for a
  helped response with own levels (`ObeysOwn.play_helped_response`).
  `Trial/Rules/WideOwnRisk.lean`: finite risk table with negligence (`harmNegligence_le_harmRisk`).
  `WideOwnPathReadings.lean`: response-dependent wide risk and negligence
  (`responseAfter_eq_add_responseRise`, `harmNegligence_le_harmRiskAfter`).
  `WideOwnCountableRisk.lean`: countable response families measurable and integrable
  (`integrable_supReading`, `integral_negReading_eq`). `WideOwnRiskGrid.lean` and
  `WideOwnGridRiskError.lean`: grid errors for risk and negligence (`negligence_grid_error`,
  `abs_negligence_sub_grid_le`). `WideOwnPlayRisk.lean`: fixed-response risk play bound under the
  charge comparison (`ObeysOwn_play_risk_of_charge`). `WideOwnNegligencePath.lean`: telescoping
  `response_play_harm_eq_responseHarm_add_along_responseRise`. `WideOwnPathGridError.lean`: path
  risk/negligence grid errors (`pathNegligence_grid_error_of_lipschitz`).
  `WideOwnCountableApprox.lean`: partial maxima converge (`tendsto_integral_partialSups_harmRisk`).
  `Trial/Power/BirthsCountedScaled.lean`: `CutOwn` and `SameOrder` from evaluation-scaled
  normalised coefficients (`cutOwn_and_sameOrder_of_evalScaled`, separated divisors), strictly
  weaker than evaluation-independence. `BirthsCountedMeanDivisor.lean`: the mean list for a
  total-weight divisor and its failure for the fork divisor. `BirthsCountedExtensionDivisor.lean`:
  the edge-only criterion for dummy invariance after a zero-weight extension
  (`dummyInvarianceStays_iff`) and the reachable-divisor sufficient condition.
  `Trial/Rules/EndlessVaryingPowerCounterexample.lean`: a varying-power room with two steady
  policies (`two_steady_policies_and_values`, `power_varies`). `EndlessVaryingPowerCommon.lean`:
  a varying-power chain with a common `W₀` (`common_lowsOn`) and unique steady policy without
  `SameTime` or `β ≤ η` (`steady_exactly_one`). `EndlessPoweredSeparation.lean`: unique steady
  policy without a common `W₀` (`steady_unique_varyingPower_without_common`).
  `EndlessCountPowerInvariance.lean`: counts and present power depend on the policy only through
  the waypoint terms (`powerOf_eq_of_wayTermsOn`, `powerOf_eq_of_noHand`).
  `Trial/Rules/EndlessVaryingPowerCriterion.lean`: common-value criterion for `VaryingPowerChain`
  with arbitrary positive `ζ`, `p₀` (`commonValue_iff`: upper factor one or equal upper
  durations; `commonValue_iff_upper_durations_eq`). `EndlessPoweredCommonCharacterization.lean`:
  criterion for the self-loop/exit chain (`commonValue_iff_factors`, `commonValue_iff`: for `ζ > 0`
  exactly `η = 0` and `v = 1 / ωr`; `no_common_of_eta_ne_zero`). `EndlessPoweredRoomConstant.lean`:
  exact criterion when durations agree within each room (`common_low_iff_of_room_constant`).
  `EndlessCommonValueAction.lean`: policy-free action-wise fixed-point criterion
  (`common_iff_actionEquations`).
  `Trial/Rules/TeamContinuum.lean`: existence of a following team behaviour on an arbitrary state
  type (`exists_follows_of_rank`) and its ℝ instance with compact local solution sets
  (`continuum_local_and_global_existence`). `TeamPresentWeak.lean`: weak interplay with
  references reading the present choice (`once_unique_of_presentRefs`,
  `TeamRule.exactly_one_of_presentRefs`). `TeamTieBreak.lean`: least-total-payment tie-break for
  the complete team rule (`PlansLeast`, `exists_plansAheadLeast`).
  `Trial/Rules/TeamContinuumUnique.lean`: uniqueness of following team behaviours on any state
  type (`follows_unique_of_unique_solves`, `continuum_exactly_one_of_weak`).
  `TeamPlansAheadObeys.lean`: a plans-ahead behaviour reads as a one-shot team behaviour at one
  account vector (`obeys_of_plansAhead_of_all_affordable`), and uniqueness transfers both ways
  (`lotteryAt_unique_of_obeys_unique`, `obeys_unique_of_plansAhead_lotteryAt_unique`).
  `TeamPlansAheadUnique.lean`: uniqueness on moves from unique best pairs, and from convex
  affordable sets plus unique payment (`plansAhead_unique_on_moves_of_convex`,
  `existsUnique_plansAhead_of_all_moves`). `TeamPlansAheadTie.lean`: two plans-ahead behaviours
  with different payments (`exists_two_plansAhead_zero`).
  `Trial/AxiomPool/OthersTrioPlay.lean`: three-sided whole plays (`sureIn_guaranteed`, `gap_main`:
  greatest independent guarantee 1/2, no saddle value). `OthersThreeSides.lean`: one move with
  three independent sides (`independent_minimax_eq_three_quarters`, `no_three_sided_value`).
  `OthersVoteWholePlay.lean`: the vote example over whole plays (`tallyTree`, `votePlay`).
  `OthersInfiniteOptions.lean`: infinite table with unattained supremum
  (`infinite_shown_counterexample`); `OthersInfiniteOptionsCompact.lean`: compact option spaces
  (`sureShownInf_spec`, `sureSeeingInf_spec`). `OthersDiscountedContest.lean`: discounted infinite
  contest (`exists_unique_value`, `bellman_contracting`, `constantLoop_one_zero_not_unique`).
  `OthersInfiniteReach.lean`: reachability arena attractor (`winning_iff_forcing_strategy`).
  `Trial/AxiomPool/OthersManyPlay.lean`: `ManyContest k Ω` and `sureIn_guaranteed` for arbitrary
  finite sides. `OthersInfiniteOptionsMany.lean`: no greatest independent guarantee with
  infinitely many options (`no_greatest_independent_guarantee`). `OthersManyInfiniteReach.lean`:
  many-sided reachability arena (`winning_iff_forcing_strategy`,
  `not_winning_iff_independent_avoidance`). `OthersManyVotePlay.lean`: `VoteContestK` for `k`
  sides.
  `Trial/AxiomPool/OthersInfiniteSafety.lean`: safety greatest fixed point
  (`safeWinning_iff_pre`, `safeWinning_iff_forcing_strategy`). `OthersAbsorbingTotalReward.lean`:
  proper total-reward value and optimal memoryless strategy (`exists_unique_value`,
  `value_isGreatest_totalReward`). `OthersDiscountedLimit.lean`: discounted limit examples
  (`value_absorbingContest`, `not_exists_finite_limit_loopSeqValue`). `OthersOnePlayerBuchi.lean`:
  one-player Büchi (`buchi_iff_reachable_return`). `OthersMeanPayoff.lean`: deterministic discounted
  arena (`bellman_contracting`).
  `Trial/AxiomPool/OthersFourSides.lean`: four independent binary sides on the all-agree table
  (`table4`, `mix4`), greatest independent guarantee `1/2`, independent dual bound `7/8`, no
  four-sided value, correlated value `1/2`. `OthersTernarySides.lean`: ternary three- and
  four-sided tables, guarantee `2/3`, duals `8/9` and `26/27`, no saddle. `OthersMajority.lean`:
  strict-majority table with `2 * m + 1` opponents has independent value `1/2`. `OthersDummySides.lean`:
  dummy sides sum out (`mix_eq_twoMix`), independent value `1/2` with saddle. `OthersFourVotePlay.lean`:
  four-voter whole-play vote game (three voters force either result); `OthersFourVoteAtOnce.lean`:
  correlated joint plan gives `1/2` for both results (`four_vote_atOnce`). `OthersCorrelatedMany.lean`:
  correlated joint opponent value `1/2` for `k` sides (`correlated_sureHidden_eq_half`); independent
  dual `1 − (1/2)^k` (`independent_minimax_eq`).
  `Trial/AxiomPool/OthersIndependentVertex.lean`: pure-profile vertex principle for arbitrary finite
  tables (`guarantee_iff_pure`, `independent_greatest_guarantee`). `OthersParityTables.lean`:
  general-`k` binary parity table, value `1/2` with explicit saddle (`parity_main`). `OthersGeneralDummy.lean`:
  arbitrary finite dummy sides (`dummy_projection_main`). `OthersVoteMajorityK.lean`: `k`-voter
  whole-play vote game, majority coalitions force either result (`majority_force_either`), correlated
  `1/2` plan (`many_vote_atOnce`). `OthersEnergyGames.lean`: finite-orbit energy criterion
  (`exists_credit_orbitSafe_iff`).
  `Trial/AxiomPool/OthersManySides.lean`: general `k` all-agree table, greatest guarantee `1/2`,
  dual `1 − (1/2)^k`, no prevention or saddle for `k ≥ 2`. `OthersTwoStateMeanPayoff.lean`: two-state
  mean-payoff arena, discounted limit `1/2` and Cesàro `liminf`/`limsup` bounds under `maxCycle` /
  `minCycle` (`meanPayoff_main`).
  `Trial/AxiomPool/OthersPotentialMeanPayoff.lean`: potential certificates and mean-payoff
  determinacy (`meanPayoff_determinacy_of_potentials`, `twoState_meanPayoff_determinacy`).
  `OthersOnePlayerMeanPayoff.lean`: one-player mean payoff, maximum reachable cycle mean attained
  (`exists_policy_tendsto_cesaro_eq_maxReachableCycleMean`). `OthersOnePlayerEnergy.lean`:
  one-player energy criterion (`exists_safe_memoryless_iff`) and energy-to-mean-payoff bound
  (`le_liminf_cesaro_of_safe_shiftReward`). `OthersProfileEnergy.lean`: uniform credit against
  memoryless Min responses (`exists_uniform_credit_safe_iff`). `OthersEnergyPotential.lean`: Max
  potential gives credit and memoryless strategy (`exists_credit_energySafe_of_maxPotential`).
  `OthersHistoryMeanPayoff.lean`: periodic and non-convergent Cesàro examples
  (`tendsto_cesaro_periodic`, `not_tendsto_cesaro_switch`). `OthersFiniteHorizonMeanPayoff.lean`:
  finite-horizon backward induction (`finite_horizon_determinacy`).
  `Trial/AxiomPool/OthersHistoryEnergy.lean`: energy against all history-dependent Min responses
  (`exists_credit_historySafe_iff`). `OthersUniformCycleMean.lean`: determinacy when all simple
  cycles share a mean (`meanPayoff_determinacy_of_allCyclesMean`).
  `OthersRewardOnlyMeanPayoff.lean`: successor-independent arenas
  (`meanPayoff_determinacy_of_successorIndependent`). `OthersMemorylessMeanPayoff.lean`: finite
  memoryless strategy enumeration (`maxMinValue`, `minMaxValue`).
  `OthersTwoStateFiniteEnumeration.lean`: two-state finite minimax `1/2`
  (`finite_memoryless_minimax`). `OthersOneControllerMeanPayoff.lean`:
  `maxMinValue_eq_minMaxValue_of_allMax`, `memorylessDetermined_of_allMin`. `OthersOneOwnerMeanPayoff.lean`:
  `finite_memoryless_minimax_of_single_owner`, `maxMinValue_eq_of_single_owner`.
  `OthersTwoStateGeneral.lean`: `profileValue_eq_cycleMeanOf`. `OthersDiscountedDeterminacy.lean`:
  `tendsto_normalized_discountedValue_periodic`. `OthersTwoStateDeterminacy.lean`:
  `maxMinValue_eq_minMaxValue`, `memorylessDetermined`, `finite_memoryless_minimax` for every
  finite two-state arena with arbitrary transitions and rewards. `OthersTwoStateSaddle.lean`:
  independent saddle proof `exists_false_saddle`. `OthersBlockSaddle.lean`: explicit block formula
  (`BlockGame.falseValue`, `BlockGame.trueValue`, `exists_determined_of_finite`).
  `OthersTwoStateExamples.lean`: checked arenas of values `7/2` and `3`, `−2`.
  `OthersFiniteMatrixObstruction.lean`: `matchingPayoff_no_pureSaddle`.
  `OthersMeanPayoffDeterminacy.lean`: general finite memoryless determinacy
  (`maxMinValue_eq_minMaxValue`, `memorylessDetermined`, `finite_memoryless_minimax`).
  `OthersDiscountedSaddle.lean`: discounted greedy strategies and frozen subsequence
  (`value_le_profileDiscounted_greedyMax`, `tendsto_normalized_profileDiscounted`,
  `exists_frozen_subsequence`). `OthersVanishingDiscount.lean`:
  `normalizedValue_eq_normalizedProfileDiscounted_greedy`. `OthersOneExceptionalMeanPayoff.lean`:
  `maxMinValue_eq_minMaxValue_of_selfLoopsExcept`. `OthersIrrelevantOpponentMeanPayoff.lean`:
  `maxMinValue_eq_minMaxValue_of_minEdgeIrrelevant`, `maxMinValue_eq_minMaxValue_of_maxEdgeIrrelevant`.
  `OthersPathPotential.lean`: one-sided path potentials and closed-walk certificates
  (`maxLowerCertificate_of_closedWalks`, `meanPayoff_determinacy_of_potentials_of_allCyclesMean`).
  `OthersJointProfile.lean`: `exists_optimal_memoryless_profile_cesaro`.
  `OthersPotentialDomainAudit.lean`: `m8SCC_no_matching_certificates`.
  `OthersRestrictedArena.lean`: `meanPayoff_determinacy_of_restricted_potentials`.
  `OthersHistoryOptimality.lean`: `exists_compatibleNegativeCycle`.
  `OthersClosedWalkOptimality.lean`: `m8allReachableClosedWalksNonNeg_shift_of_le_profileValue`.
  `OthersFixedReachable.lean`: `fixedMaxReachableArena`,
  `liminf_cesaro_ge_of_fixedMaxReachable_maxCertificate`. `OthersCesaroDual.lean`:
  `profileValue_swapNegArena`. `OthersReachableDomainAudit.lean`:
  `m9SCC_max_optimality_against_history`. `OthersMeanPayoffHistoryOptimality.lean`:
  `exists_max_strategy_history_optimal`, `exists_min_strategy_history_optimal`.
  `OthersEnergyHistoryDeterminacy.lean`: `memoryless_energy_determinacy`,
  `historyMinWinning_iff_memorylessMinWinning`. `OthersEnergyHistoryMax.lean`:
  `exists_memoryless_historySafe_of_historySafe`. `OthersEnergyPotentialHistory.lean`:
  `exists_maxPotential_iff_exists_global_historySafe`. `OthersHistoryStrategySemantics.lean`:
  `residualHistory_append`.
  `Trial/Rules/LedgerTwoPersonValue.lean`: finite-horizon two-person shortfall value
  (`value_one_origin`, `value_mono`, `value_sqrt`). `LedgerTwoPersonSynthesis.lean`: explicit
  two-person lower bounds (`two_person_no_lot_lower_bound_sharp_constant`) and the one-step upper
  bound. `LedgerTwoPersonHalf.lean`: all-horizon upper bound `(G / 2) √n` (`value_sqrt_half`).
  `LedgerTwoPersonSmallHorizons.lean`: exact two-step value `(4 − 2 √3) G`
  (`value_two_origin_pos`). `LedgerTwoPersonWalkEight.lean`: lower bound `(3/20) G √n`
  (`two_person_no_lot_lower_bound_three_twentieths`). `LedgerManyPersonValue.lean`: many-person
  value with two-sided bounds (`value_sqrt`, `value_two_sided`, `three_person_two_sided`).
  `LedgerTwoPersonUniformConstant.lean`: literal all-horizons constant is `1/2`
  (`isLeast_uniformConstant`). `LedgerTwoPersonThreeStep.lean`: horizon-three lower bound
  `(7/2 − 2√2) G` (`value_three_origin_lower`). `LedgerTwoPersonMetric.lean`: 1-Lipschitz metric
  and 1D radial reduction (`value_eq_mid_add_radialValue`, `value_le_constant_iff_unit`).
  `LedgerTwoPersonStructure.lean`: swap/translation/scaling symmetries (`value_swap`,
  `value_add_const`, `value_scale`). `LedgerManyPersonComparison.lean`: surjection comparison
  (`twoPersonValue_le_value`, `value_one_origin_of_two_le_card`).
  `LedgerManyPersonCompare.lean`: three-person constant strictly above `1/2`
  (`threePersonConstant_gt_half`). `LedgerTwoPersonLimsup.lean`: least `n ≥ 2` constant as
  supremum/limsup of normalized origin values (`isLeast_uniformConstantFromTwo`,
  `leastConstantFromTwo_eq_asymptotic_or_exists`). `LedgerTwoPersonRadialTwo.lean`: shift offers
  and quadratic centred-line certificate (`min_oneValue_center_le_of_certificate`).
  `LedgerTwoPersonNormalForm.lean`: exhaustive shift normal form of offers, compactness and
  attainment of the one-step supremum (`exists_optimal_offer`, `lipschitz_value`,
  `continuous_value`). `LedgerTwoPersonRadialExact.lean`: exact two-step value on every nonzero
  centred state (`value_two_center_eq_of_ne`, `radialValue_two_eq_of_ne`).
  `LedgerTwoPersonSlack.lean`: slack upper bound (`value_le_of_slack`), exact radial saturation
  `radialValue_eq_abs_of_slack` and `radialValue_le_max_abs_horizon`.
  `LedgerTwoPersonThreeExact.lean`: exact horizon-three origin value
  `value_three_origin_eq_explicit` (`(7/2 − 2√2) G`) and `value_three_origin_eq_extreme`.
  `LedgerTwoPersonHorizonTwoGeneral.lean`: exact horizon-two value at every state
  (`value_two_eq`, `radialValue_two_eq`) and attaining offers (`exists_attaining_offer_two`).
  `LedgerTwoPersonSlackSharpness.lean`: positive deficit below `G` for `n ≥ 2`
  (`radialValue_deficit_pos_of_two_le`, `le_abs_of_radialValue_eq_abs_of_two_le`,
  `radialValue_two_eq_abs_iff`). `LedgerTwoPersonStructuralSeparation.lean`: restricted first
  offers capped at `G / 2` at horizon two (`fair_first_two_step_strictly_suboptimal`,
  `personSymmetric_first_three_step_strictly_suboptimal`). `LedgerTwoPersonDeficitBound.lean`:
  additive improvement `value 1 n (0,0) ≤ √n/2 − 1/32` for `n ≥ 2`
  (`value_le_deficitBound`, `value_origin_le_sqrt_sub`).
  `LedgerTwoPersonCenteredThree.lean`: `(7 − √31)/2 ≤ value 1 3 (1/2, −1/2)`
  (`centeredThreeConstant_le_value_three_half_unit`). `LedgerTwoPersonHorizonFourLower.lean`:
  `fourCandidate_le_value_four_origin`. `LedgerTwoPersonLargeOffset.lean`:
  `value_three_largeOffset_lower` (`55/54`). `LedgerTwoPersonCenteredScaling.lean`:
  `value_three_half_scale`, `unit_upper_iff_scaled_upper`. `LedgerTwoPersonLargeOffsetExact.lean`:
  `radialValue_three_eq_of_largeOffset`. `LedgerTwoPersonDeficitThree.lean`:
  `radialValue_three_le_deficit_3_32`, `radialValue_three_half_bounds_3_32`.
  `LedgerTwoPersonReducedNormalForm.lean`: `exists_maximal_radialThreeFormula`.
  `LedgerTwoPersonQuadraticThree.lean`: `radialValue_three_half_bounds_113_144`.
  `LedgerTwoPersonQuarticHalf.lean`: `radialValue_three_half_le_47_60` (sharp for the quartic certificate).
  `LedgerTwoPersonCenteredThreeUpper.lean`: oriented reduction `obj_oriented_bound` toward the sharp bound `(7 - sqrt 31)/2` at `h = 1/2` (last two-variable inequality open).
  `LedgerTwoPersonCenteredThreeBranch.lean`, `LedgerTwoPersonCenteredThreeCases.lean`,
  `LedgerTwoPersonCenteredThreeExact.lean`: the exact value `radialValue 1 3 (1/2) = (7 - sqrt 31)/2`
  (`radialValue_three_half_eq_centeredThreeConstant`, with `oriented_two_var_bound`).
  `LedgerTwoPersonJoinLower.lean`: `thirteen_sixteenths_le_radialValue_three_eleven_sixteenths`.
  `LedgerTwoPersonShiftFamilyLower.lean`: `unitOffset_lower`, `one_lt_radialValue_three_one`.
  `LedgerWalkExact.lean`: exact mean distance of the fair ledger walk (`walk_exact`,
  `walk_sqrt_two`) and the `1/(4√2)` two-person no-lot lower bound
  (`two_person_no_lot_lower_bound_sqrt_two`).
  `EndlessHarm.lean`: policy-dependent harm where a situation recurs
  (`limitHarm`, `policyHarm`, `three_policyHarm_fits_and_unique_least_pick`).
  `EndlessHarmSelection.lean`: general least-value selection (`PicksLeastFitting`,
  `existsUnique_picksLeastFittingIndex_of_injective`). `EndlessHarmCompact.lean`: compact
  least-harm selection (`exists_picksLeastHarm_of_isCompact`). `EndlessHarmFamily.lean`:
  `3 + k` fitting behaviours with unique least pick (`extended_policyHarm_fits_and_unique_least_pick`).
  `EndlessHarmBoundary.lean`: failures without compactness or continuity. `TeamLeastPaymentSelection.lean`:
  least payment with plans-ahead uniqueness (`existsUnique_plansAheadLeast_of_all_moves_of_convex`).
  `EndlessHarmLeastValue.lean`: finite least-value API (`leastValueSet`, `exists_unique_picksLeastValue`).
  `EndlessHarmSymmetry.lean`: equivariance and tie symmetry obstructions
  (`not_existsUnique_picksLeast_of_tie_symmetry`). `EndlessHarmChoice.lean`: rational choice rules
  and lexicographic tie-break (`harmLeastChoice_rational`, `leastTieChoice_rational`).
  `Trial/Rules/RoughPowerTables.lean`: common-table bound for long-term power (`power_tables`).
  `RoughOwnTablesLinear.lean`: own tables defeat the linear error bound
  (`Pile.own_tables_linear_bound_fail`). `RoughContinuumTables.lean`: common tables along a
  continuum play (`common_table_along_le`).
  `Trial/Rules/RoughOverseerTables.lean`: common-table bound for a terminal value in `[0, D]`
  (`Team.common_tables_range`); `RoughOverseerSteering.lean`: one-step move bound for the shifted
  overseer deficit; `RoughOverseerDeficit.lean`: plan-wise characterisation of the deficit;
  `RoughOverseerCounterexample.lean`: the reverse inequality fails (`overseer_reverse_bound_fails`).
  `Trial/Rules/RoughPersonPowerTables.lean`: common tables for a bounded quantity with small drift
  (`bounded_shortfall_tables`) and for a person's count `V_h` (`person_count_tables`);
  `RoughPersonPowerAdapter.lean`: terminal-risk adapter (`value_tables_of_start_eq`).
  `RoughPersonLevelTables.lean`: level tables with explicit drift (`person_level_tables`) and
  zero-drift convex count-power tables (`person_rpow_tables`, `rpow_eq_two_rpow_levelI`).
  `RoughPersonLevelJensen.lean`: strict Jensen gap at a nonconstant hand-over
  (`expect_levelI_lt_levelI_expect`, `not_levelI_hand_le_expect`,
  `TwoPointWitness.zero_drift_hand_over_fails`).
  `RoughPersonLevelRange.lean`: unconditional range corollaries (`person_level_tables_range`,
  `person_level_tables_count_range`); `RoughPersonLevelSharp.lean`: sharp two-point Jensen gap
  (`weighted_log_gap_le_optimal`, `weighted_log_gap_optimalWeight`).
  `Trial/Rules/RoughSharpJensenUniversal.lean`: sharp universal finite-support Jensen gap
  `SharpUniversal.expect_log_gap_le_optimal`, level form
  `SharpUniversal.expect_levelI_gap_le_optimal`, sharpness
  `SharpUniversal.optimalWeight_attains`, one-step estimates
  `OpenHier.levelI_hand_le_expect_add_optimal` / `after_levelI_gap_le_optimal`, and the sharp
  person-level table `Team.person_level_tables_count_range_optimal`.
  `Trial/Rules/RoughSharpJensenRatio.lean`: ratio form `SharpRatio.ratioOptimalLogGap`, scale
  invariance, strict monotonicity in the endpoint ratio and both signs of `ζ`.
  `Trial/Rules/RoughSharpJensenEquality.lean`: equality characterisation
  `SharpEquality.log_gap_eq_optimal_iff` (support in `{m, M}` and logarithmic-mean mean).
  `Trial/Rules/RoughPersonLevelJensenTables.lean`: generic `UniformLogGap`/`UniformLevelIGap`
  interfaces with `Team.person_level_tables_of_uniformGap` and
  `Team.person_level_tables_count_range_of_uniformLogGap`.
  `Trial/Rules/RoughSharpJensenFixedMean.lean`: fixed-mean chord bound
  `SharpFixedMean.expect_log_gap_le_chord`, equality iff
  `expect_log_gap_eq_chord_iff`, endpoint-law sharpness `endpointLaw_attains`, level-`I` and
  finite-sum forms.
  `Trial/Rules/RoughSharpJensenMinimality.lean`: least uniform constants
  `SharpTable.uniformLogGap_iff_optimalLogGap_le`,
  `uniformLevelIGap_iff_sharpLevelDrift_le`, and strict improvement over the range
  `sharpLevelDrift_lt_levelI_range`.
  `Trial/Rules/RoughSharpJensenMeasure.lean`: Mathlib measure bridge
  `SharpMeasureBridge.integral_log_gap_le_optimal_finitePushforward` and
  `optimalEndpointDiracMeasure_attains`.
  `Trial/Rules/RoughSharpJensenFunctional.lean`: scaling, swap, derivative and limit lemmas in
  `SafeAgents.SharpFunctional` (`optimalLogGap_swap`, `hasDerivAt_ratioGapParameter`).
  `Trial/Rules/RoughSharpJensenArbitraryMeasure.lean`: arbitrary Mathlib probability measures on
  `ℝ` (`SharpMeasure.integral_log_gap_le_chord_of_ae`,
  `integral_log_gap_le_optimal_of_ae`, `integral_log_gap_eq_chord_iff`,
  `endpointDiracMixture_attains`, `optimalDiracMixture_attains`, level-`I` and finite
  pushforward corollaries). `Trial/Rules/RoughSharpJensenAdapter.lean`: finite
  `SafeAgents.Meas` measure adapters. `Trial/Rules/RoughSharpJensenScalar.lean`: scalar
  chord-gap toolkit in `SafeAgents.SharpMeasureScalar`.
  `Trial/Rules/RoughSharpJensenApproximation.lean`: independent simple-function approximation
  proof of the arbitrary-measure bounds (`SharpMeasureApprox.integral_log_gap_le_optimal_of_ae_mem_Icc`,
  `integral_log_gap_le_chord_of_ae_mem_Icc`).
  `Trial/Rules/RoughSharpJensenStability.lean`: interior-band mass gives strict slack below the
  chord bound and refutes a lower-bound reading (`SharpMeasureStability.integral_log_gap_add_interior_mass_le_chord`,
  `dirac_interiorBand_proposed_lower_bound_false`).
  `Trial/Rules/RoughSharpJensenMeasureEquality.lean`: equality case
  `SharpMeasureEquality.integral_log_gap_eq_zero_iff` and strict positivity off constants.
  `Trial/Rules/RoughSharpJensenTwoPointStability.lean`: endpoint gap/variance formulas and
  `SharpStabilityTwoPoint.expect_log_gap_pos_of_variance_pos`.
  `Trial/Rules/RoughSharpJensenMixtureStability.lean`: mixture gap decomposition and
  `not_universal_interior_mass_lower_bound`.
  `Trial/Rules/RoughSharpJensenLevelITransfer.lean`: `levelI` gap scaling for all `ζ` signs and
  conditional variance-shaped level bounds.
  `Trial/Rules/RoughSharpJensenVariance.lean`: pointwise quadratic supports and unconditional
  variance bounds `SharpVariance.expect_log_gap_variance_bounds`
  (`v / (2 M²) ≤ gap ≤ v / (2 m²)`), level-`I` variance bounds for both signs, strict positivity
  and zero-gap iff variance-zero iff support-constant.
  `Trial/Rules/RoughSharpJensenRemainder.lean`: Padé remainder bounds and
  `SafeAgents.SharpVariance.pointwise_quadratic_bounds`.
  `Trial/Rules/RoughSharpJensenEndpointRatio.lean`: endpoint gap/variance scaling and limit
  `1/(2m²)` (`tendsto_endpointGap_div_endpointVariance`).
  `Trial/Rules/RoughSharpJensenMeasureVariance.lean`: arbitrary-measure variance bounds
  `SharpMeasureVariance.integral_log_gap_variance_bounds_of_ae`, equality iff a.e. constant,
  level-`I` variance bounds (`integral_levelI_variance_bounds_of_pos/neg`).
  `Trial/Rules/RoughSharpJensenVarianceAudit.lean`: Dirac-mixture variance/gap audit.
  `Trial/Rules/RoughSharpJensenVarianceBridge.lean`: finite pushforward variance bridge.
  `Trial/Rules/RoughSharpJensenVarianceApprox.lean`: independent approximation proof of
  arbitrary-measure variance bounds.
  `Trial/Rules/RoughSharpJensenOneSided.lean`: one-sided variance bounds
  `logGap_le_variance_div_of_ae_lower`, `variance_div_le_logGap_of_ae_upper`.
  `Trial/Rules/RoughSharpJensenOneSidedEquality.lean`: equality/strictness and measurable
  pushforward `Map` interface. `Trial/Rules/RoughSharpJensenZeroEndpoint.lean`: zero-endpoint
  counterexamples. `Trial/Rules/RoughSharpJensenUniformSharpness.lean`: uniform-law
  gap/variance ratio limit `1/(2m²)`.
  `Trial/Rules/RoughSharpCurvatureGeneral.lean`: abstract curvature Jensen variance bounds
  `SharpCurvature.jensen_gap_variance_bounds_of_integrable` / `_of_ae` and log specialization;
  `RoughSharpCurvatureConvex.lean`, `CurvatureVariance.lean`, `CurvatureHypotheses.lean`,
  `CurvatureSharpness.lean`: convexity, variance identity, integrability hypotheses, sharpness
  limits.
  `Trial/Rules/RoughSharpCurvatureConverse.lean`: necessity
  `curvature_bounds_of_forall_probability`, log constants
  `one_div_sq_le_of_forall_probability_log_upper`,
  `le_one_div_sq_of_forall_probability_log_lower`, quadratic rigidity.
  `RoughSharpCurvatureLogConverse.lean`: `log_upper_constant_necessary`,
  `log_lower_constant_necessary`. `RoughSharpCurvatureTwoPoint.lean`: two-point convexity
  equivalences and `curvature_bounds_of_contDiffOn_twoPoint`.
  `Trial/Rules/RoughSharpCurvaturePeano.lean`: interval Taylor identity and averaged Jensen
  representation (`jensen_gap_eq_neg_integral_secondOrderRemainder_of_ae`).
  `RoughSharpCurvatureIntegrability.lean`: integrability/Fubini swap; `RoughSharpCurvaturePeanoKernel.lean`:
  Peano kernel nonnegativity and total mass `variance/2`. `RoughSharpCurvaturePeanoConverse.lean`:
  quadratic rigidity and symmetric-measure recovery limits.
  `Trial/Rules/RoughDependency.lean`: bounded-degree correlation bound (`Dependency.square_sum`,
  `Dependency.rare_sum`). `RoughHistoryErrors.lean`: conditionally mean-right increments with
  history dependence still have the `n c²` mean-square bound (`ConditionalErrors.square_accumulated`,
  `rare_accumulated`). `RoughLatentApart.lean`: finite mixture of independent conditional models
  (`LatentApart.square_drawn`, `rare_drawn`). `RoughCommonShock.lean`: `n`-step common shock with
  mean square `n²/4` and exceedance chance `1/2` (`mean_square`, `rare_beats_independent`).
  `RoughRangeVariance.lean`: dependence-robust range bound `(∑ c_j)²/4`
  (`drawMean_variance_le_sum_coordinateInfluence`, `apart_square_drawn_range`).
  `RoughSharpVariance.lean`: sharp `1/4` on independent fair coordinates
  (`fairSignedSum_variance`, `oneBernoulli_variance`).
  `Trial/Rules/RoughBoundedDifferences.lean`: sharp Efron–Stein bound
  (`drawMean_variance_le_sum_sq`, `drawMean_rare_le_sum_sq`) and independent block coordinates
  (`blockDrawMean_variance_le_card_mul`, endpoint theorems). `RoughBlockCombinatorics.lean`: block
  combinatorics (`sum_card_blockParts_sq_le`, `square_sum_sameBlock`). `RoughAdaptiveBlocks.lean`:
  history-dependent block errors (`BlockErrors.square_blockAccumulated`, `rare_blockAccumulated`).
  `RoughRandomBlocks.lean`: latent random partitions (`randomBlock_variance_decomposition`).
  `RoughAdditiveBlocks.lean`: additive blocks (`blockTotal_square_le`).
  `Trial/Rules/RoughOverlappingShocks.lean`: overlapping shocks (`overlapTotal_variance_le_sum_sq`,
  `path_overlap_lt_partition_of_maxDegree_two`). `RoughBernstein.lean`: exponential moment bound
  (`drawMean_exp_independentSum_le`). `RoughAzuma.lean`: conditional Azuma bounds
  (`rare_accumulated_azuma`). `RoughHigherMoments.lean`: fourth moments
  (`drawMean_coordinateSum_fourth_le_bounds`, `fairSignedSum_fourthMoment_le_three_variance_sq`).
  `Trial/Rules/RoughMcDiarmid.lean`: direct McDiarmid bound and finite-law Hoeffding lemma
  (`drawMean_exp_le_sum_sq`, `weighted_exp_le_range`). `RoughMcDiarmidDirect.lean`: direct bound
  with Chernoff and optimised tails (`drawMean_exp_le_sum_sq_div_eight`,
  `drawMean_rare_le_exp_neg_two_sq_div_sum_sq`). `RoughSymmetrisation.lean`: independent-copy
  variance identity and MGF reduction (`drawMean_variance_eq_half_independentCopyMean_sq_sub`,
  `drawMean_centered_exp_le_of_independentCopyMean_exp_le`). `RoughEqualityCases.lean`:
  Popoviciu equality characterization and Efron–Stein insertion criterion
  (`expect_variance_eq_range_iff`, `drawMean_variance_eq_sum_sq_insert_iff`).
  `RoughMcDiarmidSharpness.lean`: sharpness of `1/8` (`one_eighth_sharp`).
  `RoughHigherMomentsRefined.lean`: refined fourth-moment bounds
  (`drawMean_coordinateSum_fourth_le_bounds_refined`).
  `Trial/Power/WideGridErrorSources.lean`: at `β = 0` the own-rule grid errors equal the
  fixed-behaviour bounds and are strictly below the general `gap` when variation is positive
  (`gridI_zeroSoftRule_lt_gap`). `WideMoveOneActionError.lean`: one robot action gives the fixed
  grid bound independently of `β` (`follows_I_error_of_subsingleton`).
  `WideGridZeroBeta.lean`: terminal-choice congruence and uniform law at `β = 0`.
  `WideGridSharpCell.lean`: explicit one-cell two-density model
  (`model_varies`, `model_keeps`). `WideGridActionIndependent.lean`: constant law off terminal
  states gives the fixed-behaviour bounds for every `β`
  (`follows_I_error_of_constant_on_nonterminal`, `follows_P_error_of_constant_on_nonterminal`).
  `WideGridNearConstant.lean`: a common near-constant law off terminal states gives the
  fixed-grid bounds for every `β` (`follows_I_error_of_nearConstant`,
  `follows_P_error_of_nearConstant`, `follows_L_error_of_nearConstant`). `WideGridLError.lean`:
  the long-term channel (`follows_L_error_of_constant_on_nonterminal`,
  `follows_L_error_of_subsingleton`). `WideGridProbabilityBand.lean`: probability floor and odds
  cap (`ratioCap`, `upto_log_ratioCap`). `WideGridFeedComparison.lean`: `feed 1` strictly below
  `feed θ` from horizon two (`feed_one_lt_feed_of_one_lt_of_two_le`).
  `Trial/Rules/RoughPowerLeast.lean`: the least power bound with chances and times wrong is
  `ruleP`, strictly below `powerSharp` from horizon two when `β, ε > 0`
  (`ruleP_lt_powerSharp_add_two`, `powerBounds_iff`). `RoughNearPowerSharpness.lean`:
  `nearPowerBounds_iff`, `near_power_not_least`. `RoughPowerLeastStrict.lean`:
  `ruleP_lt_powerSharp`, `gap_succ`. `RoughPowerSharpAudit.lean` and `RoughPowerSharpCompare.lean`:
  successor gap identities (`powerSharp_succ_sub_ruleP_succ`, `powerSharp_sub_ruleP`).
  `RoughPowerZeroBeta.lean`: for `β = 0` the least bound is `powerSharp`
  (`powerSharp_least_of_beta_eq_zero`). `RoughTightRecurrence.lean`: refined transfer recurrences
  strictly improve `ruleBound` at one move for `β > 0`
  (`missing_power_one_lt_ruleBound`). `RoughMissingSoft.lean`: one-sided soft-rule recurrence
  (`steps_rule_way`). `RoughZeroBetaMissing.lean`, `RoughSoftMissingZeroBeta.lean`: `β = 0` least
  bounds for missing waypoints and misplaced chance (`softMissingBound_iff_of_beta_eq_zero`,
  `softMisplacedBound_iff_of_beta_eq_zero`). `RoughRecurrenceStrict.lean`: refined recurrences
  strictly below `ruleBound` at every positive horizon (`missing_power_lt_ruleBound_of_pos`,
  `longRec_lt_ruleBound_of_pos`). `RoughRecurrenceCompare.lean`: one-sided recurrence sharper from
  two moves (`way_lt_tight_of_two_le`). `RoughRecurrenceGap.lean`: one- and two-move closed forms,
  strict two-move gap and `powerRec_two_valid_but_not_least`. `RoughUnitSoftBounds.lean`:
  one-action soft bounds equal fixed-model least bounds (`softMissingBound_unit_iff`).
  `RoughSoftRuleSharp.lean`: exact uniform `2β` soft-rule bound (`universalSoftRuleBound_iff`).
  `RoughSoftPolicyBounds.lean`: sharp additive policy error `1 − 2^(−E)`
  (`policy_abs_le_of_upto`, `missing_policy_additive_one_lt_ruleBound`).
  `RoughEvenBoundary.lean`: critical line `tilt_eq_boundary`, `evenPace_boundary_eq`.
  `RoughActionBudget.lean`: menu-size budget `MenuCardLe`, `EvenBoundsAtMost`,
  `evenBoundsAtMost_two_iff`, `copying_menuCardLe_iff`. `RoughTwoActionTilted.lean`:
  `abs_pair_coeff_le_of_ordered`, `twoCoeff_bound`, `hasDerivAt_pairLogPath_raw`.
  `RoughPairTilted.lean`: `pairU_lower`, `pairU_upper`, `gradFst_eq_pairU`.
  `RoughOneActionBounds.lean`: `evenBoundsAtMost_one_iff`. `RoughMenuCoeff.lean`:
  `sum_abs_menuCoeff_le`. `RoughTwoActionScalar.lean`: `m10_tiltedMean_upto_of_card_le_two`,
  `m10Pace_lt_evenPace`, `m10_evenBoundsAtMost_lower_bound`. `RoughPacedEven.lean`:
  `pacedCore`, `evenBoundsAtMost_paced`. `RoughActionBudgetGap.lean`:
  `evenBoundsAtMost_high_sandwich`, `high_lowerPace_lt_upperPace`. `RoughPacedTwoAction.lean`:
  `evenBoundsAtMost_m10Pace`, `evenBoundsAtMost_high_m10_upper`. `RoughUniformTwoAction.lean`:
  `evenBoundsAtMost_two_uniform`, `evenBoundsAtMost_two_high_uniform`. `RoughDualScalar.lean`:
  `dualScalarCap`, `dualScalar_evenBoundsAtMost_two`,
  `dualScalarPace_lt_m10Pace_of_cap_lt`. `RoughSoftStructural.lean`:
  `leastSoftMissingBoundAt_one`, `leastSoftMissingBoundAt_of_beta_eq_zero`.
  `RoughMisplacedCoupled.lean`: `steps_rule_coupled`, `coupled_le_tight`.
  `RoughSoftMissingInfimum.lean`: `leastSoftMissingBoundAt_two_powerRec_iff`.
  `RoughNormalization.lean`: `m7_leastSoftMissingBoundAt_zero_delta`. `RoughScaling.lean`:
  `m7_wayBounds_homogeneous`. `RoughMisplacedFixedHorizon.lean`:
  `leastSoftMisplacedBoundAt_of_beta_eq_zero`, `powerRec_two_valid_but_not_least_misplaced`.
  `RoughCoupledWay.lean`: `coupled_eq_way`.
  `RoughMisplacedInfimum.lean`: `leastSoftMisplacedBoundAt_two_powerRec_iff`.
  `RoughMisplacedGrove.lean`: `m8_share_swap_abs_le`.
  `RoughRationalTwoAction.lean`: rational scalar cap `rationalCap = 39/25` from a degree-five
  exponential truncation (`rational_exponential_bound`, `twoCoeff_bound_rational`), factor
  `rationalFactor s = min (min s 2) rationalCap`, pace `rationalPace`, and two-action bounds
  `rational_evenBoundsAtMost_two`, `rational_evenBoundsAtMost_two_of_high`.
  `RoughCopyingBudgetObstruction.lean`: exact least menu budgets of the copying worlds
  (`copying_isLeast_menuCard`, `copyAt_isLeast_menuCard`) and that the copying approximants
  outgrow every fixed budget (`copies_grow_beyond_budget`, `copies_grow_beyond_two`).
  `RoughTiltOnlyHigh.lean`: the least tilt-only high-regime pace is `2s−1`
  (`tiltOnlyHighBound_iff`, `strictTiltOnlyHighBound_iff`, `isLeast_tiltOnlyHighBound`).
  `RoughLeastInfimum.lean`: pointwise least two-action sequences `leastLevelBound`,
  `leastPowerBound` via infima (`isLeastEvenBoundsAtMost_inf`, `evenBoundsAtMost_iff_leastInf`,
  `leastInf_mono_budget`), high-β sandwich `leastInf_two_sandwich_of_high`, and exact horizon-one
  power `leastPowerBound_two_one_of_high` = `(1 + 2β) ε₀`.
  `RoughSharpCap.lean`: sharpened rational cap `sharpCap = 9/7` for the two-action coefficient
  sum from a quartic Taylor bound and the logarithmic-mean inequality
  (`pairU_sub_one_le_seventh`, `abs_pairU_add_abs_one_sub_pairU_le_ninths`,
  `twoCoeff_bound_ninths`, `sharpCap_lt_rationalCap`).
  `RoughPaceCollapse.lean`: if a certified menu-mean factor `c ≤ 1 + 2β`, both pointwise least
  two-action sequences collapse to `(1 + 2β)^n ε₀` (`isLeastEvenBoundsAtMost_two_of_meanFactor_le`,
  `leastInf_two_eq_selfPace_of_meanFactor_le`), with rational corollaries when `β/η ≤ 1 + 2β` or
  `β ≥ 7/25` (`leastInf_two_eq_selfPace_of_high_of_ratio_le`,
  `leastInf_two_eq_selfPace_of_high_of_seven_div_25_le`).
  `RoughCoordinateBridge.lean`: exact coordinate bridge between `pairValue` and `twoCoeffValue`
  (`pairValue_eq_twoCoeffValue`, `pairValueSet_eq_twoCoeffValueSet`,
  `sSup_pairValueSet_eq_sSup_twoCoeffValueSet`) and bound transfers.
  `RoughHorizonOne.lean`: exact horizon-one least two-action bounds — level and power in the
  low-softness regime (`leastInf_two_one_of_low`, `leastLevelBound_two_one_of_low`) and power in
  every regime (`leastPowerBound_two_one_all_regimes`), with rational pace comparisons and the
  high-regime level sandwich (`leastLevelBound_two_one_high_sandwich_of_factor_lt`).
  `RoughSharpCollapse.lean`: the 9/7 sharp cap transferred to a menu-mean bound
  (`sharpFactor`, `sharpPace`, `sharp_menuMeanBound`, `sharp_evenBoundsAtMost_two`), exact
  least level and power sequences for β ≥ 1/7 in the high regime
  (`leastInf_two_eq_selfPace_of_high_of_one_div_seven_le`,
  `leastInf_two_two_of_high_of_one_div_seven_le`), exact horizon-two value `49/25 ε₀` at
  β = 1/5, η = 1/100 (`leastLevelBound_two_eq_49_div_25_example`), and the β = 1/10 sandwich
  with strict improvement over the rational upper bound (`leastLevelBound_two_sharp_sandwich_example`,
  `leastLevelBound_two_lt_1521_div_625_example`).
  `RoughExactSupremum.lean`: the root `yStar` in `(2, 12/5)` of `exp y * (y − 2) = y + 2`
  (`exists_rootEq_eq_zero`, `rootEq_eq_zero_unique`, `yStar_half_lt_six_div_five`), the boundary
  path `t_n → ∞, w_n = 1 − yStar/t_n` with `pairValue → yStar/2` (`tendsto_pairValue_seq`), and
  the lower bound `yStar/2 ≤ sSup PairValueSet` (`yStar_half_le_sSup_pairValueSet`,
  `yStar_half_le_sSup_twoCoeffValueSet`).
  `RoughRootArithmetic.lean`: certified rational enclosures around the root
  (`yStar_tight_rational_enclosure`: 47987/20000 < yStar < 11997/5000;
  `yStar_half_tight_rational_enclosure`; `collapseThreshold_tight_rational_enclosure`:
  7987/80000 < (yStar − 2)/4 < 1997/20000; `exp_neg_yStar_tight_rational_enclosure`) and rootEq
  sign tests (`lt_yStar_of_rootEq_neg`, `yStar_lt_of_rootEq_pos`, `rootEq_neg_of_exp_upper`,
  `rootEq_pos_of_exp_lower`).
  `RoughExponentialLib.lean`: equality-aware exponential and AM–GM lemmas
  (`exp_tangent_le`, `exp_tangent_lt`, `exp_combo_le`, `exp_combo_lt`,
  `mul_exp_neg_lt_exp_neg_one`, `rpow_mul_rpow_le_weighted`, `rpow_mul_rpow_lt_weighted`,
  `two_mul_one_sub_lt_one_add_mul_neg_log`).
  `RoughBoundaryLayer.lean`: boundary and piecewise lemmas for `pairValue`
  (`pairValue_eq_one_of_pairU_bounds`, `pairValue_eq_two_mul_pairU_sub_one_of_one_le`,
  `pairValue_le_yStar_half_iff`, `pairValue_lt_yStar_half_iff_boundaryU`,
  `pairValue_boundary`, `pairU_zero_eq`, `twoCoeffValue_diag`).
  `RoughBoundaryProfile.lean`: derivative and unique maximum of the boundary profile
  (`hasDerivAt_boundaryU`, `strictMonoOn_boundaryU_left`, `strictAntiOn_boundaryU_right`,
  `boundaryU_le_max`, `boundaryValue_le_yStar_half`, strict versions away from `yStar`).
  `RoughExactCollapse.lean`: conditional exact-cap transfer with `ExactCap` as hypothesis:
  `exactFactor`, `exactPace`, `exact_menuMeanBound`, `exact_evenBoundsAtMost_two`,
  `leastInf_two_eq_selfPace_of_exactFactor_le`,
  `leastInf_two_eq_selfPace_of_high_of_root_threshold_le`, and the conditional
  `leastInf_two_two_eq_36_div_25_example_of_exactCap`.
  `RoughSupremumAssembly.lean`: conditional supremum assembly (`sSup_pairValueSet_eq_of_cap`,
  `sSup_twoCoeffValueSet_eq_of_cap`, `isLUB_pairValueSet_of_cap`,
  `strict_cap_iff_notMem_of_cap`).
  `RoughReductionCounterexamples.lean`, `RoughRelaxationCounterexample.lean`: certified failures
  of naive reductions (`pairU_not_le_max_one_boundaryU_same_y`,
  `pairValue_not_le_max_one_boundaryValue_same_y`, relaxed quotient above `yStar/2`).
  `RoughGenericCollapse.lean`: generic cap `ScalarCap C` with `capFactor`, `capPace`,
  `cap_menuMeanBound`, `cap_evenBoundsAtMost_two`, `leastInf_two_eq_selfPace_of_threshold_le`
  and the conditional `leastInf_two_two_eq_36_div_25_example_of_sixFifthsCap`.
  `RoughGenericCapTransfer.lean`: pairU-cap form `CapUAt M`, `capAt_iff_capUAt`,
  `capU_leastInf_two_eq_selfPace_of_high`,
  `cap_leastInf_two_two_eq_36_div_25_example_of_capAt_le`.
  `RoughRootCertificates.lean`: `boundaryU_yStar_lt_eleven_div_ten`, `boundaryValue_le_six_div_five`,
  conditional supremum equalities `sSup_pairValueSet_eq_yStar_half_of_upper`.
  `RoughExpInterval.lean`: Taylor interval kit for `Real.exp` (`taylorLower_le_exp`,
  `exp_le_taylorUpper`, `exp_mem_scaled_taylor_Icc_of_mem_Icc`).
  `RoughPathDerivativeReduction.lean`: every path-derivative cap implies the scalar cap
  (`pairValue_cap_of_pathDerivCap`).
  `RoughSharpnessLowerBound.lean`: explicit rational lower bounds `599839/500000 < sSup PairValueSet`
  (`veryNear_lt_sSup_pairValueSet`, and the twoCoeff analogue).
  `RoughCubicCap.lean`: cubic logarithmic-mean bound `cubicBound w` with
  `one_sub_le_cubicBound_mul_neg_log`, Bernstein-basis quartic certificates, and the strict cap
  `pairU_sub_one_le_eighth`, `pairValue_le_five_fourths`, `cubicCap = 5/4 < 9/7`.
  `RoughCubicCapCollapse.lean`: the cap as `CapAt 5/4` (`capAt_cubicCap`) and exact least
  two-action level and power sequences for `β ≥ 1/8` in the high regime
  (`cubicCap_leastInf_two_eq_selfPace_of_high_of_threshold_le`).
  `RoughLogMeanBound.lean`: the sharp logarithmic-mean bound `logMeanUpper` and the reduction
  of the `6/5` cap to the bounded-strip quadratic certificate
  (`three_mul_one_sub_le_logMeanUpper_mul_neg_log`, `quadraticCertificate`,
  `quadraticCertificate_nonneg_of_twelve_div_five_le`,
  `pairU_sub_one_le_tenth_of_quadraticCertificate`, `pairValue_le_six_div_five_of_bounded_strip`).
  `RoughStripCertificate.lean`: discharges the bounded-strip quadratic certificate by a rational
  tangent/Bernstein decomposition (`strip_certificate`, `quadraticCertificate_nonneg_global`) and
  therefore proves unconditionally `pairU_le_eleven_div_ten`, `pairValue_le_six_div_five`,
  `capAt_six_div_five`, `scalarCap_six_div_five`, exact least two-action sequences for `β ≥ 1/10`
  (`leastInf_two_eq_selfPace_of_high_of_one_div_ten_le`) and the exact value `36/25 ε₀` at
  `β = 1/10, η = 1/100` (`leastInf_two_two_eq_36_div_25_example`).
  `RoughStrictCap.lean`: strict logarithmic-mean bound (`sum_range_lt_log_div`,
  `three_mul_one_sub_lt_logMeanUpper_mul_neg_log`), strict one-sided cap `pairU_lt_eleven_div_ten`
  and strict scalar cap `pairValue_lt_six_div_five`.
  `RoughExactCap.lean`: exact two-action supremum; sharp certificate `cert`, discriminator `pP`,
  its second derivative `pP2_nonneg` (polynomial `qStar`, `qT_sub_qT0`, `qR_nonneg`, `q0_nonneg`),
  `pairU_le_sharp`, `pairValue_le_yStar_half`, `sSup_pairValueSet_eq`, `sSup_twoCoeffValueSet_eq`,
  `exactCap`, and unconditional `leastInf_two_eq_selfPace_of_high_of_root_threshold_le`.
  Also strict non-attainment (`pairValue_lt_yStar_half_exact`, `yStar_half_notMem_pairValueSet`).
  Two-coefficient corollaries: `twoCoeffValue_le_yStar_half`, `yStar_half_notMem_twoCoeffValueSet`.
  `RoughMenuGeneralLeast.lean`: the pace `max (1 + 2β) (sharpMenuConstant K (β/η))` is a valid
  budget-`K` upper bound (`sharpMenu_evenBoundsAtMost`), sandwiches the least sequences
  (`leastInf_sharpMenu_sandwich`), and equals the exact least sequences when the menu constant is
  at most `1 + 2β` (`leastInf_eq_selfPace_of_sharpMenuConstant_le`).
  `RoughMenuProfileLower.lean`: the one-plus-`N` profile has coefficient sum `1 + 2M` when
  `M ≥ 0`, and its supremum is at most `sharpMenuConstant`
  (`one_add_two_mul_profileSup_le_sharpMenuConstant_of_two_le`).
  `RoughMenuMismatch.lean`: `NearOtherActions`, `MenuMismatch`,
  `near_iff_nearOtherActions_and_menu`, lawful `model`/`world` with different menus.
  `RoughMatchedMenus.lean`: `OpenHier.relabelActions`, `OpenHier.V_relabelActions`.
  `RoughRelabel.lean`: `OpenHier.relabel`, `OpenHier.relabel.V`, `relabelPolicy_symm`.
  `RoughMenuReachable.lean`: `menuVariant`, `near_rule_menuVariant`.
  `RoughMenuMismatchQuantitative.lean`: `menuMismatch_unbounded_L`, `no_L_bound_from_errors_alone`.
  `RoughFiniteMenu.lean`: `model_L_start`, `world_L_start`. `RoughMenuScaleSeparation.lean`:
  `Scale`, `NearOtherActions.scale`, `L_scale_edge`. `RoughMenuLeastBounds.lean`:
  `ruleP_scale`, `ruleP_lower_linear`, `matchedOtherActionsBounds_iff_bothBounds`.
  `RoughApproxMenu.lean`: `ApproxMenuCorrespondence`, `near`. `RoughApproximateMenuCertificate.lean`:
  `menuMatch_eq_true_iff_near`, `ApproximateCertificate.near`. `RoughErrorCalculus.lean`:
  `near_trans`, `near_rule_trans`. `RoughMenuConditions.lean`: `model_wide_not_near`,
  `oneSided_unbounded_L`. `RoughDeltaLowerBounds.lean`: `bothBounds_delta_lower`,
  `no_delta_independent_bothBounds`.
  `Trial/Power/BirthsCountedDivisorScale.lean`: evaluation-only divisor scaling preserves CutOwn
  and SameOrder in both directions (`cutOwn_and_sameOrder_scaleDivisor_iff`).
  `BirthsCountedComparison.lean`: cross-multiplication criteria for counted lacks
  (`present_le_iff_cross_mul`, `lowAt_le_lowAt_of_cross_mul_on_reach`).
  `BirthsCountedLifeVerdicts.lean`: absent, dead and unborn verdicts under a zero-weight added
  coordinate (`absent_dead_unborn_of_reachable_zero_divisor_eq`). `BirthsCountedSeenDeath.lean`:
  population form and the `deathSame` line with a divisor (`populationLowAt_deathSame_of_table`).
  `Trial/Power/BirthsCountedDummyClassification.lean`: exact dummy-invariance divisor condition
  (`dummyInvariance_iff`, `forall_evalIndependent_dummyInvariance_iff`).
  `BirthsCountedLifeClassification.lean`: absent invariance `iff` `CompatibleAt`
  (`absentInvariance_iff_compatibleAt`, `absentInvariance_zeroWeight_situationOnly_iff`).
  `BirthsCountedDivisorClassification.lean`: separated divisors satisfy `CutOwn` and `SameOrder`
  (`cutOwn_and_sameOrder_of_separated_evalIndependent`), off-diagonal separability suffices for
  `SameOrder` (`sameOrder_offDiagonal_iff`). `BirthsCountedAggTimeDivisor.lean`: situated divisor in
  the aggregate recursion (`lowFrom_dividedSituated`,
  `situationOnly_scaling_changes_recursion_not_present_now`).
  `BirthsCountedSeenDeathVarying.lean`: varying-divisor death-same classification
  (`populationDeathSame_iff_table_of_positive`). `BirthsCountedGeneralWeight.lean`:
  evaluation-proportional weights (`cutOwn_and_sameOrder_of_separated_evalProportional`).
  `BirthsCountedCutOwnClassification.lean`: `CutOwn` forces chain minors and separated divisors
  (`cutOwn_tripleFlow_cross`, `separatedDivisor_of_tripleCross`). `BirthsCountedDiagonalCut.lean`:
  `sameOrder_but_not_cutOwn_nowDiagonalDivisor`.
  `Trial/Power/UncertainCountable.lean`: countable Bayes update with `tsum` (`beliefAfterTsum_law`,
  `seen_mul_afterTsum_of_pos`); `UncertainCountableExample.lean`: geometric example;
  `UncertainCountableObstruction.lean`: non-summability collapses the normalisation.
  `Trial/Power/UncertainCountableTime.lean`: the countable belief time rule (`levelPCount`,
  `beliefs_timeRule_tsum`). `UncertainCountableZero.lean`: the `η = 0` boundary
  (`beliefs_timeRule_tsum_zero`, `etaZero_aggregate_iff`, finite analogues).
  `UncertainCountableModelDiscount.lean`: countable model-dependent discount
  (`beliefs_timeRule_modelDiscount_tsum`). `UncertainCountableSummability.lean`: counterexample
  to dropping weighted summability (`seen_mul_lowOf_levelPCount_fails_without_weighted_summability`).
  `UncertainCountableTimeCounterexample.lean`: the time rule itself fails without summability
  (`beliefs_timeRule_tsum_fails_without_weighted_summability`).
  `Trial/AxiomPool/OthersUniformPotential.lean`: uniform finite memoryless determinacy from one
  frozen discounted greedy strategy pair (`exists_uniformMemorylessOptimal`), and global path
  potential certificates on constant-value finite arenas
  (`exists_global_pathPotential_certificates_of_constant_maxMinValue`,
  `exists_history_determinacy_of_constant_maxMinValue`).
  `Trial/AxiomPool/OthersGaugePotential.lean`: state-dependent gauge transformations preserve
  one-sided certificates (`maxLowerCertificate_gaugeArena`,
  `exists_maxLowerCertificate_gaugeArena_iff`, and Min dual) and boundedness
  (`bddBelow_pathValues_shiftGaugeArena_iff`), cannot create matching certificates on
  `m8SCCArena` (`m8SCC_no_matching_certificates_gaugeArena`), and one-sided certificates exist at
  the extreme reward-bound normalization for every finite arena (`exists_oneSidedCertificates_of_finite`).
  `Trial/AxiomPool/OthersReachablePathPotential.lean`: one-sided profile-value bounds supply the
  closed-walk signs (`allReachableClosedWalksNonNeg_shift_of_profileValue_ge`, and Min dual) and
  per-start bounded potentials on the fixed-Max and fixed-Min reachable domains
  (`exists_maxLowerPotential_fixedMaxReachable`, `exists_minUpperPotential_fixedMinReachable`).
  `Trial/AxiomPool/OthersLocalReachablePotentials.lean`: exact infimum/supremum duality under
  reward negation (`lowerPotential_negArena`, `maxMinValue_swapNegArena`) and explicit per-start
  certificates on strategy-reachable domains (`exists_maxLowerCertificate_fixedMaxReachable`,
  `exists_minUpperCertificate_fixedMinReachable`, `exists_maxLocalPotential_and_history_optimal`).
  `Trial/AxiomPool/OthersGlobalCertificateCharacterization.lean`: matching global certificates at
  `μ` exist exactly when `maxMinValue` is constant `μ` on all states
  (`exists_matching_certificates_iff_constant_maxMinValue`), and different state values exclude
  any single mean (`not_exists_matching_certificates_of_value_ne`).
  `Trial/AxiomPool/OthersOneSidedCertificateCharacterization.lean`: a global Max lower certificate
  at `μ` exists iff `μ ≤ maxMinValue G s` for every state
  (`exists_maxLowerCertificate_iff_le_maxMinValue`), and a global Min upper certificate iff
  `maxMinValue G s ≤ μ` for every state (`exists_minUpperCertificate_iff_maxMinValue_le`).
  `Trial/AxiomPool/OthersValueTightGlobal.lean`: value-tight state-dependent certificates with
  mean `maxMinValue G s` exist on every finite arena (`exists_valueTight_global_certificates`,
  with explicit `valueLowerPotential`, `valueUpperPotential` and finite-horizon telescoping).
  `Trial/AxiomPool/OthersValueTightSemantics.lean`: telescoping with the visited-state value sum,
  subsingleton start-value guarantees, and a two-state obstruction showing a value-tight
  certificate need not give the start value's liminf/limsup guarantee
  (`exists_valueTightMaxCertificate_without_startValue_guarantee`,
  `exists_valueTightMinCertificate_without_startValue_guarantee`).

**The two-rates and own-reference files in Lean (as written on 30 December 2026).**

The two-rates files began in `Trial/Power/Axioms/TwoRates.lean`: the sums of a mere wait (`geomSum`, `waitWeight`),
their closed forms, the loss-sum bounds behind Axioms A and B, the bounded/unbounded
dichotomy (`promiseSum_bounded_iff`, `waitB_iff`), the equality case at `a = g`
(`promiseSum_at_eq_bounds`, `geomSum_max_eq_iff`), the bound on the growth of assets
(`waitB_restricted_iff`, `waitB_restricted_exp_iff`), the witness of B's failure (`waitB_fails_witness`), the rates that break B (`waitB_rate_breaks`) and those below `ω_r` (`waitB_rate_below`), Axiom B on the mere wait (`waitHier_axiomB_bound`, `waitHier_axiomB_strict`, also for general `p₀`), the numbers of Axiom C(β) (`bits_held_iff`, `range_nonempty_iff`, `bits_held_margin`, `bits_held_margin_doubling`; `theoremC_T0_pos`, `bits_held_pos`; `rounds_share`, `rounds_share_gamma`), the ranges in which A and B hold together
(`waitA_and_waitB_growth_iff`, `waitA_and_waitB_restricted_iff`) and the first case of choices
during the wait (`choices_course_A_iff`); and the mere wait in the metric of the main theorem
(`Trial/Power/Axioms/TwoRatesWait.lean`: `waitHier_metricV`, `waitHier_metricVL`,
`waitHier_metricVL_sub`, and for one promise `waitHier_promise_not_pays` (`a < g`) and
`waitHier_promise_pays_eventually` (`g ≤ a < 1`), also in terms of the rates, and the witness
`waitHier_axiomA_witness`, `waitHier_axiomA_witness_gen`, `waitHier_axiomA_witness_L` and
`waitHier_axiomA_witness_L_gen` for Axiom A; `waitHier_metricL_lt_of_metricVL_lt`: lower `V_L` is
higher `L`; `waitHier_metricVL_sub_le` and `waitHier_metricVL_sub_ge`: the value of an asset released at the
edge is bounded above and below by multiples of `waitWeight a g K − g^K`; `waitHier_asset_value_tendsto_zero`:
for `g ≤ a < 1` and `a R < 1` it tends to 0, `waitHier_asset_value_tendsto_zero_fixed`: for
`a < 1` and fixed `δ`, and `waitHier_asset_value_tendsto_zero_lt`: for `a < g` and `R g < 1`;
`waitHier_metricVL_sub_const_sum`: the value of an asset at the edge as a sum over the moments
before it; `waitHier_axiomB_fails`: for `ω_r < ζ ω_H` Axiom B fails on the mere wait at the
growth rate `R = e^((ζω_H + ω_r)d/2)` (also for general `p₀`: `waitHier_axiomB_fails_gen`); and
`waitHier_metricV_gen`, `waitHier_metricVL_gen`:
the count, the powerlessness count, the `V_L` difference, the two promise criteria and the `L`
comparisons, and the bounds and vanishing of the value of an asset at the edge, for a general
unit of volume `p₀`). Waits of all laws are begun in
`Trial/Power/Axioms/TwoRatesLaws.lean` (`disc_rpow_le`: Jensen's inequality
`(disc ω_H d)^ζ ≤ disc (ζ ω_H) d` for `ζ ≥ 1`; `disc_lt_disc`: the discount falls strictly with
the rate on a stay that is not sure zero; `disc_rpow_lt_disc`: `a < g` for every law if
`ω_r < ζ ω_H`; `not_disc_rpow_lt_disc_sure` and `exists_twoPoint_not_lt`: A fails for a law if
`ζ ω_H ≤ ω_r` or `ζ < 1`; `disc_rpow_lt_disc_all_iff`: the factor condition `a < g` for all
non-zero laws holds exactly if `ζ ≥ 1` and `ω_r < ζ ω_H`). Choices during the wait are in `Trial/Power/Axioms/TwoRatesChoices.lean`:
with `A = m a > 1` the loss sum is bounded exactly if `A^θ g > 1`
(`promiseSum_waitCount_bounded_iff`), and the weaker demand A′
(`promiseSum_linear_iff`, also in terms of the rates: `promiseSum_linear_exp_iff`), and A′ and B
hold together exactly at `a = g`, i.e. `ζ ω_H = ω_r` (`waitAprime_and_waitB_exp_iff`). The wait
with `m` choices at every stay is in `Trial/Power/Axioms/TwoRatesChoiceWait.lean`: goals as
courses of events give `waitCount (m a)` (`choiceWaitHier_count`), goals as states give
`waitCount a` (`stateWaitHier_count`). The account of Section 9 is in
`Trial/Power/Axioms/TwoRatesAccount.lean`: on a mere wait it is bounded exactly if `a < g`
(`account_bounded_iff`); along a finite play and on a finite hierarchy of height at most `N` the
account is at most `horizonBound M R N = M ∑_{i<N+1} R^i` (`FinitePlay.account_le_horizonBound`,
`FinitePlay.account_le_horizonBound_of_height_le`), and `M/(1 − R)` if `R < 1`
(`FinitePlay.account_le_inv`) in `Trial/Power/Axioms/TwoRatesAccountFinite.lean`; general play:
`TwoRatesPlayAccount.lean` (`playAccount_closed`, `playAccount_closed_prefProd`,
`playAccount_const`, `playAccount_bounded_of_contracting`, `playAccount_unbounded_of_eventually_one_le`,
`periodic_prod_eq`) and `TwoRatesGeneralAccount.lean` (`accountAlong`, `accountWeight`,
`accountAlong_closed`, `accountAlong_prefix_formula_not_valid`, `accountAlong_le_of_periodic`,
`accountAlong_unbounded_of_periodic_one_le`, `twoCycleAccount_bounded`); finite acyclic graphs:
`TwoRatesAccountAcyclic.lean` (`pathAccount_bound`, `follows_length_le_card_of_acyclic`,
`pathAccount_bound_of_acyclic`, `pathAccount_bound_of_acyclic_simple`, `acyclic_of_rank`). With
cycles: `TwoRatesCycleAccount.lean` and `TwoRatesCycleAccountUnbounded.lean` (unboundedness from a
reachable cycle of product above one, or product one with positive gain), `TwoRatesCycleErasure.lean`
(cycle-erasure decomposition, uniform simple-cycle maximum), `TwoRatesCycleAccountBellman.lean`
(Bellman potential and finite-horizon values) and `TwoRatesCycleAccountBounded.lean`
(`account_bounded_of_reachable_simpleCycles_lt_one`: every reachable simple cycle of product below
one bounds all accounts), with `TwoRatesCycleAccountBoundedAux.lean`,
`TwoRatesCycleAccountBoundedPaths.lean`, `TwoRatesCycleAccountCritical.lean`,
`TwoRatesCycleAccountCriticalAux.lean` and `TwoRatesCriticalContribution.lean`; the critical case
is `TwoRatesCycleAccountCriticalBounded.lean`
(`account_bounded_of_reachable_simpleCycles_le_one_of_cycleGain_eq_zero`: reachable cycle products
at most one and zero gain on product-one cycles bound all accounts). Theorem C in rounds is in `Trial/Power/Axioms/TwoRatesRounds.lean`: the
exchange bracket under shifting use between neighbouring dates (`roundExchange_nonneg`,
`roundExchange_nonpos`), the ban at the first date (`roundBan_first`:
`1 ≤ a + g a^(θ+1)`, i.e. `γ_h^ζ + γ_r γ_h^(ζ+η) ≥ 1`), the geometric counts
`V_(t+1) = k V_t` with `k = g^(1/(θ+1))` (`roundGeom_of_exchange`, `roundGeom_tail`,
`roundStock_tail_geom`, `roundFirstRatio`), also in the discount factors (`roundBan_first_gamma`,
`roundGeom_of_exchange_gamma`), and the least-loss plan when there is no ban at the start
(`roundCandV_leastLoss`, `exists_leastLossRoundPlan_of_noBan`: `V_0 = C`, `V_t = c0 C k^(t−1)` with
`c0 = (g/(1 − a))^(1/(θ+1))`, every date uses something `roundCandV_use_pos`, and the stock
left from date 1 is `roundCandV_stock_tail`, and its share tends to `(1 − k)/(1 − a k)` as the
horizon grows `roundCandV_share_tendsto`; the two-round ban criterion `roundBanV2_leastLoss_iff` and
the one-round case `roundCandV_leastLoss_one`). The ban regime is complete: its dual certificate
and crossing sequence are in `Trial/Power/Axioms/TwoRatesBanned.lean` (`roundMarginal`,
`roundLeastLoss_of_roundMarginal_le`, `roundLeastLoss_of_initialBan_brackets`, `roundBanD`,
`exists_roundBanD_crossing`), and the candidate plan with an initial ban is in
`Trial/Power/Axioms/TwoRatesBanPlan.lean` (`roundBanCandV`, `roundBanCandV_plan`,
`roundBanCandV_totalUse`, `roundBan_step_iff`, `roundBanCandV_leastLoss`,
`exists_leastLossRoundPlan_ban`). These least-loss plans are the variational comparison objects of
the metric, not robot policies; the robot's rules decide step by step and never optimize.
What the candidate rules themselves do on the stock is in
`Trial/Power/Axioms/TwoRatesPolicy.lean` (`obey_pos`: the soft rule `Proposal.Obeys` gives every
menu action a positive probability and so never bans; `obey_odds`, `obey_lt_one`,
`obey_power_pref`: with the other parts of the score equal the rule never prefers the lower
long-term power; `roundL` = `−logb 2 (roundLoss)`, the long-term power of a plan in bits,
`roundL_le_iff`, `exists_roundL_max`, `roundCandV_roundL`, `roundBanV2_roundL`; `roundTailL`,
`roundTailL_shiftUse_lt`: shifting use to date 0 lowers the power from date 1 on; the two-round
choice point `twoRoundChoice` with `twoRoundChoice_net_sub`, `twoRoundChoice_odds`,
`twoRoundChoice_ban_le`, `twoRoundChoice_use_le`),
`Trial/Power/Axioms/TwoRatesChoice.lean` (`roundTwoV a R x`: a two-round plan using `x` at date 0,
feasible, closed-form loss `roundLoss_roundTwoV`; `roundChoice`, `roundSoftPolicy`,
`roundChoice_law_use_expanded`, the strictly mixed probabilities, `roundCandV_two_eq_roundTwoV`,
`roundChoice_net_sub` (the exchange rate between assistance and long-term power),
`roundSoftPolicy_odds` at the soft-maximum reference, `roundSoftPolicy_ban_le`,
`roundSoftPolicy_noBan_le`; worked numbers `workedPar`, `worked_ban_contrast`,
`worked_noBan_contrast`) and `Trial/Power/Axioms/TwoRatesMetric.lean`
(`twoRatesCount`, `twoRates_presentCost`, `paperLP_eq_neg_logb_discSum_of_restLaw_pure`: the
paper's `paperLP` on a pure trajectory is `roundL` for `ξ = 1/ζ`, `ρ = 1`).
  `RoughIndependentBitSoftWait.lean`: mean wait under the one-shot soft rule for independent bits,
  strictly between `T(b)/2` and `T(b)` and unbounded in `b`
  (`independentBitSoftMeanWait_eq_sigmoid_mul`, `independentBitSoftMeanWait_strict_bounds`,
  `independentBitSoftMeanWait_unbounded`).
  `RoughIndependentBitRepeatedWait.lean`: stationary hold-then-rechoose recurrence
  `E_{n+1} = q(T + E_n)` and limit `qT/(1−q)` (`repeatedHoldMeanWait_eq_geomSum`,
  `tendsto_repeatedHoldMeanWait`), and finite-stock depletion with strict `S_n/2 < W_n < S_n`
  and quadratic bounds (`sequentialBitMeanWait_quadratic_bounds`, `sequentialBitMeanWait_unbounded`);
  both reduced models are documented in `notes/independent-bits-repeated-wait.md`.
  `RoughSoftWaitRecurrence.lean`: the exact five-field backward recurrence of the repeated soft
  rule (`tools/rates/soft_wait.py`), its invariant and ratio step
  `R' ≥ (g/(2+g))(R+R^s)/(1+R^s)`, and the uniform `β < η` bound `meanWait_n ≤ 1/L^s`
  (`meanWait_independentBits_bounded`, `meanWait_rate_independentBits_bounded`); also documented in
  `notes/soft-wait-recurrence.md`.
  `RoughSoftWaitObstruction.lean`: the long-stay obstruction `exists_meanWait_gt_of_uniform_long`,
  with the iterated large-bit limit `tendsto_state_E` and geometric decay
  `tendsto_limitR_of_uniform_long`; documented in `notes/soft-wait-obstruction.md`.
  `Trial/CIRL/RoughJoinedStrands.lean`: the assistance-game model with beliefs about a robot
  learning a wish, power before/after learning, arbitrary-belief range bounds and the rule within
  limits with steerability and responsibility (`estimatedPower_bounds`, `limitedProb_danger_eq`,
  `law_le_law_clean`); documented in `notes/example-mind.md`.
  `RoughMenuLeastPace.lean`: the least uniform pace over all edge error sizes is exactly
  `sharpMenuPace m K = max (1 + 2β) (sharpMenuConstant K (β/η))`
  (`uniformLevelPace_iff_sharpMenuPace_le`, `sharpMenuPace_evenBoundsAtMost_self`), with the
  zero-duration one-step menu realization (`vl_root`, `l_root`); documented in
  `notes/menu-least-pace.md`.
  `RoughMenuFixedError.lean`: a fixed-small-error obstruction showing there is `δ > 0` with
  `(1 + 2β) ε₀ < leastLevelBound m K ε₀ 1` for every `ε₀ ∈ (0, δ)` in the opposite regime
  (`exists_threshold_fixedError_level_one_gt_selfPace`), refuting all-horizon self-pace equality
  (`not_leastInf_eq_selfPace_threshold_of_opposite`); documented in `notes/menu-fixed-error.md`.
`TwoRatesCandFeasibility.lean`: `roundCandV_plan_iff_threshold_le` (the no-ban candidate is
feasible iff `a + g a^(θ+1) ≤ 1` for `K ≥ 2`), `not_roundCandV_plan_of_strict_ban`,
`roundCandV_plan_one_of_strict_ban`, boundary and strict-ban examples;
`TwoRatesHoldFirst.lean`: `roundHoldSucc`, `roundLoss_roundHoldSucc`, `roundHoldSucc_plan`,
`roundHoldCandV`, `roundHoldCandV_plan`, `roundLoss_roundHoldCandV_succ`,
`roundHoldCandV_two`, `roundHoldCandV_two_eq_roundTwoV`.
`TwoRatesRoundClosedForms.lean`: `roundLoss_roundCandV`, `roundLoss_roundCandV_eq_rpow`,
`roundLoss_roundCandV_closed`, `roundL_roundCandV`, `roundLoss_roundBanCandV`,
`roundLoss_roundBanCandV_closed`, `roundL_roundBanCandV`, `geomSum_eq_div`.
`TwoRatesRoundKChoice.lean`: `roundPlanChoice`, `roundPlanChoice_net_sub`,
`roundPlanChoice_law_false_le_true_iff`/`_lt_true_iff`, `roundCandV_choice_le`/`_lt`,
`roundBanCandV_choice_le`/`_lt`, `exists_roundPlanChoice_max`, the soft-maximum Boltzmann
probabilities `roundPlanChoice_softPolicy_true`/`_false`, and the `K = 2` identifications
`roundChoice_law_use_eq_roundPlanChoice`. Numbers:
`tools/rates/rule_on_stock.py`; `notes/two-rates.md` Section 11. The paper draft in the private
sandbox (`lean_safe_agent_design/drafts/paper-power/`) has this as its Section 15, "Two rates, and
what a rule does with them": `parts/10z-two-rates.tex`, claims N1--N9, rows in the index of the
formal statements, an open item, and two numbers in `check_numbers.py`; committed and pushed to its
`main` as `ea7a5fa0a`, followed by `55968de37` (the own-reference fixed point and the strict
preference) `a94ad893f` (the strict no-ban preference) and `5bb5e5910` (own-reference bounds and the two
explicit fixed points; all three check scripts pass, draft 184 pages). A full `Proposal` instance on a
five-state stock chain is `Trial/Power/OwnReference/StockChain.lean` (`stockModel`, `stock_wf`,
`stockData`, `stockData_ok`, `stockVersions` with `stockLP = paperLP γh ζ (1/ζ) γr η 1` and the
soft-maximum reference, `stock_obeys_exactly_one`, `stock_count_s0` = `1 + γh^ζ`,
`stock_count_s1use` = `1`, `stock_lp_s1hold`, `stock_lp_s1use`, `stock_obeys_s0_hold`,
`stock_obeys_s0_use`, `stock_loss_s1hold_lt_s1use`, `stock_obeys_s0_use_lt_hold`: the rule
strictly prefers holding at the start; `stockVersionsOwn`, `stock_obeys_own_exists`,
`stockVersionsOwnMeasure`, `stock_own_picked_exactly_one`: the own reference `r(s) = L(s)` has a
behaviour, and exactly one picked one; `StockOwn.lean`: `stock_refOwn_s0`,
`stockOwnFixedPoint`, `stockOwnNext`, `stock_obeys_own_iff_fixedPoint`: the own-reference fixed
point at `s0` is the scalar equation `x = stockOwnNext γh ζ γr η β x`, whose solutions lie in
`(0,1)` and, for `β ≥ 0`, give `x ≥ 1/2` (`stockOwnFixedPoint_bounds`,
`stockOwnFixedPoint_ge_half`, `stockHoldAfter_gt_stockUseAfter`, `exists_stockOwnFixedPoint`,
`stockOwnFixedPoint_le`, `stockOwnFixedPoint_range`, `stockOwnFixedPoint_half`,
`stockOwnFixedPoint_soft`; numbers in `tools/rates/rule_own_stock.py`);
`StockOwnNoDiscount.lean` solves the no-discount case `γr = 0` in closed form
(`stockOwnNext_zero_discount`: the map is constant in `x` and equal to
`stockLogistic (β * stockHoldAfter …)`, `stockOwnFixedPoint_zero_discount_unique`,
below the soft-maximum value for `β < 1` and above for `β > 1`
(`stockOwnFixedPoint_zero_discount_lt_soft`, `soft_lt_stockOwnFixedPoint_zero_discount`), equal
at `β = 1` (`stock_obeys_own_hold_eq_soft_zero_discount`), so no global order
(`own_soft_ordering_depends_on_beta`), tending to `1` as `β → ∞`
(`stockOwnNext_zero_discount_tendsto_one`), and the own reference is strictly below the
soft-maximum reference (`stock_refOwn_lt_softMax_zero_discount`));
`StockOwnRegularity.lean`: positivity and (strict) antitonicity of the own loss,
monotonicity of the own reference on `[0,1]`, continuity of `stockOwnNext` in `x` and in `β`
(`continuousOn_stockOwnNext_unit`, `continuous_stockOwnNext_beta`), the score-gap clamp identity
`stockPowerScore_gap_eq_min`, and the monotonicity of the map (`stockOwnNext_monotoneOn_unit`,
`stockOwnNext_monotone_beta`); `StockOwnOrder.lean`: least and greatest own-reference
fixed points (`stockOwnLeast`, `stockOwnGreatest`, `exists_least_stockOwnFixedPoint`,
`exists_greatest_stockOwnFixedPoint`), as limits of the iteration from `1/2` and from `1`
(`stockOwnIterHalf_tendsto`, `stockOwnIterOne_tendsto`), `stockOwnFixedPoint_unique_iff`,
monotonicity in `β` (`stockOwnLeast_mono_beta`, `stockOwnGreatest_mono_beta`), and
convergence of every orbit from `[1/2, 1]` to a fixed point (`stockOwnIterFrom`,
`exists_stockOwnIterFrom_tendsto`);
`StockOwnComparativeStatics.lean`: pointwise monotonicity in the parameters
(`stockOwnNext_le_of_gammah_le`, `stockOwnNext_le_of_eta_le`, `stockOwnNext_le_of_zeta_le`,
`stockOwnNext_le_of_gammar_le`) and the eight extreme-fixed-point comparative statics
(`stockOwnLeast_le_of_gammah_le` etc.); `StockOwnContinuation.lean`:
`exists_local_continuous_branch_of_hasDerivAt`, `exists_local_stockOwnFixedPoint_branch_zero_discount`;
`StockOwnGammaR.lean`: `stockOwnLeast_zero_discount`, `stockOwnGreatest_zero_discount`,
`stockOwnLeast_eq_half_of_ref_one_le`, the threshold `stockOwnRef_one_le_useAfter_of_threshold`,
`stockOwnFixedPoint_iff_half_of_threshold`, `stockOwnFixedPoint_iff_half_of_sixteen_le`,
and the counterexample `not_isConnected_closure_monotoneStepGraph`;
`StockOwnSaddleNode.lean`: `saddle_least_critical`, `saddle_not_fixed_of_beta_gt`,
`saddle_least_gt_three_quarters`, `saddle_least_jump_bound`,
`not_continuousAt_stockOwnLeast_saddle`;
`StockOwnJumps.lean`: one-sided jump limits are fixed points
(`stockOwnFixedPoint_rightLim_stockOwnLeast`, `stockOwnFixedPoint_leftLim_stockOwnGreatest`),
jump implies two fixed points (`exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast`),
countable discontinuities (`countable_not_continuousWithinAt_stockOwnLeast`);
`StockOwnFilledGraph.lean`: `saddle_completedGraph_membership`,
`saddle_completedGraph_not_subset_stockOwnS`; `StockOwnCrossing.lean`:
`stockOwnNext_sign_between_consecutive_fixedPoints`,
`stockOwnNext_alternates_between_three_intermediate_fixedPoints`;
`StockOwnParameterEndpoints.lean`: `stockOwnRef_one_le_useAfter_of_power_bound`,
`stockOwnFixedPoint_iff_half_of_power_bound`, `stockOwnFixedPoint_iff_half_of_small_gammah`,
`stockOwnFixedPoint_iff_half_of_large_zeta`, `tendsto_stockOwnExtremes_small_gammah`,
`tendsto_stockOwnExtremes_small_eta`, `tendsto_stockOwnExtremes_large_zeta`;
`StockOwnCompletedClosure.lean`: `isClosed_stockOwnS`,
`leftLimitOn_mem_closure_graphOn`, `saddle_completedGraph_not_subset_closure_stockOwnS`;
`StockOwnConnectedBranch.lean`: `fixedPointBranch`,
`ici_zero_subset_fst_connectedComponentIn_stockOwnS`, `fst_connectedComponentIn_stockOwnS`
(`Prod.fst '' connectedComponentIn (stockOwnS γh ζ γr η) (0, 1/2) = Ici 0`), and the
saddle-node instance;
`StockOwnCompletedConnected.lean`: `isPreconnected_completedGraphOn_univ`,
`isConnected_completedGraphOn_univ`, `isConnected_completedGraphOn_Ici_of_monotoneOn`;
`StockOwnCompletedLimitPoints.lean`: `closure_graph_subset_completedGraphOn_univ`,
`completedGraphOn_univ_not_mem_closure_graph_of_jump`, `saddle_mem_closure_stockOwnS_slice_iff`,
`saddle_stockOwnS_slice_iff`;
`FunctionalRules.lean`: `obeys_power_apply_strengthLogistic`, `steerStrengths`,
`steerVersions`, `steerCharge`, `score_steerStrengths`, `switch_steer_rule`;
`SoftmaxHomotopy.lean`: `continuous_policy`, `odds`, `apply_zero`,
`apply_smul_monotone`, `apply_smul_strictMono`;
`SwitchSteerOwn.lean`: the steerability own reference on the switch example (`capability`,
`measure`, `scalarShortfall`, `scalarNext`, `ScalarFixedPoint`, `obeys_changeStop_start`,
`exists_scalarFixedPoint`, `least`, `greatest`, `least_mono_strength`, `scalarFixedPoint_iff_log`);
`SwitchOwnTopological.lean`: `fst_connectedComponentIn_graph`,
`fst_connectedComponentIn_graph_example`;
`SwitchSteerBranch.lean`: `delta_changeStop_eq`, `next_changeStop_eq`,
`fixedPoint_changeStop_iff`, `switch_steer_fst_connectedComponentIn_graph`;
`SwitchOwnMirror.lean`: `fst_connectedComponentIn_lowerGraph`,
`reverseChangeStop_fst_connectedComponentIn_lowerGraph`; `SwitchSteerOwnLimits.lean`:
`tendsto_leastTotal_atTop_of_half_pos`, `least_antitone_floor`, `least_mono_kappa`,
`continuousWithinAt_leastTotal_left`; `SwitchOwnDynamics.lean`: `iterHalf_tendsto`,
`iterOne_tendsto`, `iterFrom_tendsto_of_le`, `iterFrom_tendsto_of_ge`; `ParHomotopy.lean`:
`law_eq_boltz`, `law_odds`, `weight_monotone`, `weight_strictMonoOn`; `ParMonotonicity.lean`:
`net_sub_of_after_eq`, `law_monotone_of_after_eq_of_assist_max`,
`law_strictMonoOn_of_after_eq_of_assist_max`, `counter_law_not_monotone`; `RoundChoiceLimits.lean`:
`roundChoice_law_use_of_low`, `roundChoice_law_use_tendsto_atBot`,
`roundChoice_law_use_tendsto_atTop`;
`ParContinuity.lean`: `continuous_law_betaA_betaP`, `continuous_law_crit`,
`continuousAt_law_ref`, `continuous_law_ref_of_floor_pos`; `ParLimits.lean`:
`tendsto_boltz_affine_atTop`, `tendsto_law_betaA_atTop`, `tendsto_law_betaP_atTop`,
`tendsto_law_atTop`, `tendsto_law_atBot`, `tendsto_softMax_atTop`,
`tendsto_law_betaP_atTop_tie_uniform`;
`ParOwnBranch.lean`: `high_own_iff`, `low_own_iff`, `isConnected_highGraph`, `fst_highGraph`
(the own-reference fixed point of `Par` in two explicit regimes);
`SwitchGeneral.lean`: `generalNext`, `GeneralFixedPoint`, `obeys_general_start`,
`exists_generalFixedPoint`, `generalLeast`, `generalGreatest`, `general_connectedBranch`
(general `stop` predicate for the steerability own reference); `SwitchGeneralStop.lean`:
`delta_stop_eq`, `obeys_stop_start`, `exists_stopFixedPoint`, `stopLeast`, `stopGreatest`;
`SwitchAnyAudit.lean`: `anyPrevents_held`, `anyPrevents_start` (the `unpreventedAny` start
capability is the maximum of the two expected individual capabilities, not the expectation of
the held maximum), `transfer_any_start`, `transfer_expected_held_any`,
`transfer_unpreventedAny_start_ne_expected_held_deficit`;
`SwitchAggregations.lean`: `obeys_reference_fixedPoint`, `obeys_first_start`, `obeys_second_start`,
`obeys_together_start`, `obeys_any_start`, `SecondFixedPoint`, `TogetherFixedPoint`,
`AnyFixedPoint`, `secondFixedPoint_iff_general`, `togetherFixedPoint_iff_general`,
`exists_secondFixedPoint`, `exists_togetherFixedPoint`, `second_connectedBranch`,
`together_connectedBranch`, `exists_anyFixedPoint`, `canPrevent_start_by`, `groupPrevents_start`;
`ParameterHomotopyEngine.lean`: `isClosed_completedGraphOn_univ`, `fst_completedGraphOn_univ`,
`connectedComponentIn_completedGraphOn_univ`, `fst_connectedComponentIn_completedGraphOn_univ`,
`fst_completedGraphOn_Ici`, `fst_connectedComponentIn_completedGraphOn_Ici`,
`zero_not_mem_fst_completedGraphOn_Ici_constant_neg`;
`CandidatePolicyHomotopy.lean`: `strengthGraph`, `isConnected_strengthGraph`,
`isPathConnected_strengthGraph`, `fst_connectedComponentIn_strengthGraph`, `softmaxPolicy`,
`continuous_softmaxPolicy`, `softmaxPolicy_zero`, `tendsto_softmaxPolicy_atTop_of_strict`,
`fst_connectedComponentIn_softmaxStrengthGraph_Ici`;
`ParScaledOwnBranch.lean`: `branchScaledPar`, `high_branchScaled_own_iff`,
`low_branchScaled_own_iff`, `highBranchScaledGraph_eq`, `fst_connectedComponentIn_highBranchScaledGraph`,
`tendsto_highBranchScaledRef_atTop`, `tendsto_highBranchScaled_law_true_atTop`;
`ParThresholdOwnBranch.lean`: `low_own_iff_of_nonneg_crit`, `lowGraphOn_eq`,
`isConnected_lowGraphOn`, `isConnected_lowCritGraph`, `fst_lowCritGraph`,
`isConnected_lowBandGraph`;
`AbstractFixedPointSelection.lean`: `continuous_uniqueFixedPointSelection`,
`fixedPointGraph`, `isClosed_fixedPointGraph`, `isConnected_fixedPointGraph`,
`isPathConnected_fixedPointGraph`, `not_exists_continuous_jumpMap_selection`;
`ParGeneralOwnHomotopy.lean`: `parScale`, `parOwnGraph`, `isClosed_parOwnGraph`,
`fst_parOwnGraph`, `ownLeast_exists_of_beta_floor_pos`, `jumpPar`, `jumpPoint`,
`jumpGraph_isolation`;
`RoundChoiceStrengthHomotopy.lean`: `Par.withStrengthScale`, `Par.withStrengthScale_net`,
`roundSoftScalePolicy_eq_softmaxPolicy`, `continuous_roundSoftScalePolicy`,
`roundSoftScalePolicy_monotone_of_max`, `tendsto_roundSoftScalePolicy_roundChoice_ban`,
`roundSoftScalePolicy_roundChoice_ban_hold_strictMono`, `continuous_roundJointLaw`,
`isConnected_roundJointGraph`;
`RoundSoftStrengthHomotopy.lean`: `roundSoftScalePar`, `roundSoftScalePar_net`,
`continuous_roundSoftStrengthPolicy`, `tendsto_roundSoftStrengthPolicy_atTop`,
`fst_connectedComponentIn_roundSoftStrengthGraph_Ici`;
`StockOwnMultiplicity.lean`: `stockMiddleCubic`, `stockOwnPhi_two_log_eq_log`,
`stockOwnFixedPoint_two_log_iff_middleCubic`, `stockMiddleCubic_monic_eq_zero`,
`eq_or_eq_or_eq_of_stockMiddleFixedPoint`;
`StockOwnGammaRSmallStrength.lean`: `stockLossS`, `stockLossC`, `stockHoldLoss_eq_formula`,
`stockUseLoss_sub_stockHoldLoss_eq`, `stockUseLoss_sub_stockHoldLoss_le_planned`,
`stockUseLoss_sub_stockHoldLoss_le_sharp`;
`StockOwnParameterInfrastructure.lean`: `GammaRParameter`, `StockOwnFibre`, `gammaRMap`,
`stockOwnSγr`, `continuous_gammaRMap`, `image_fixedPointGraph_gammaRMap`,
`isConnected_stockOwnSγr_of_unique`, `fst_connectedComponentIn_stockOwnSγr_of_unique`;
`StockOwnSmallStrengthHomotopy.lean`: `stockOwnFixedPoint_existsUnique_of_gammaR_small_beta`,
`gammaRMap_existsUnique_of_small_beta`, `fst_connectedComponentIn_stockOwnSγr_of_small_beta`;
`StockOwnGammahSlice.lean`: `gammahOwnNext`, `existsUnique_gammahOwnNext`,
`exists_continuous_gammah_fixedPointSelection`, `stockOwnSγh`, `isConnected_stockOwnSγh`,
`fst_connectedComponentIn_stockOwnSγh`;
`StockOwnEtaZetaSmallStrength.lean`: `stockLossRatio_le_of_powers_le`,
`existsUnique_stockOwnFixedPoint_of_eta_le`, `existsUnique_stockOwnFixedPoint_of_zeta_le`;
`GeneralContinuation.lean`: `hasDerivAt_stockOwnPhi_x_of_between`,
`hasDerivAt_stockOwnPhi_beta`;
`StockOwnEtaSlice.lean`: `etaOwnNext`, `continuous_etaOwnNext`, `existsUnique_etaOwnNext`,
`isConnected_stockOwnSη`, `fst_connectedComponentIn_stockOwnSη`,
`isConnected_stockOwnSηIoc`, `fst_connectedComponentIn_stockOwnSηIoc`;
`StockOwnJointContinuity.lean`: `continuous_stockOwnNext_joint`, `continuousOn_stockOwnJointNext`;
`StockOwnGeneralBetaCompactness.lean`: `stockOwnSβIcc`, `isCompact_stockOwnSβIcc`,
`fst_connectedComponentIn_stockOwnSβIcc_eq_Icc`, `stockOwnSγrIcc`,
`fst_connectedComponentIn_stockOwnSγrIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSγrIcc_of_endpoints`;
`StockOwnEtaMultiplicity.lean`: `continuousAt_stockOwnPhi_eta`,
`existsUnique_stockOwnFixedPoint_eta_le_one_example`,
`eventually_exists_three_stockOwnFixedPoint_eta`;
`StockOwnZetaSlice.lean`: `zetaOwnNext`, `continuous_zetaOwnNext`, `existsUnique_zetaOwnNext`,
`isConnected_stockOwnSζ`, `fst_connectedComponentIn_stockOwnSζ`,
`isConnected_stockOwnSζIci`, `fst_connectedComponentIn_stockOwnSζIci`;
`StockOwnBetaSlice.lean`: `betaOwnNext`, `existsUnique_betaOwnNext`,
`exists_continuous_stockOwnFixedPointSelection_beta`, `isConnected_stockOwnSβIcc_of_small_beta`,
`fst_connectedComponentIn_stockOwnSβIcc_zero_of_small_beta`;
`StockOwnEtaZetaGeneralBetaCompactness.lean`: `stockOwnSηIcc`, `isCompact_stockOwnSηIcc`,
`fst_connectedComponentIn_stockOwnSηIcc_eq_Icc`, `stockOwnSζIcc`,
`fst_connectedComponentIn_stockOwnSζIcc_eq_Icc`;
`StockOwnBranchContinuity.lean`: `continuousWithinAt_stockOwnLeast_eta_left`,
`continuousWithinAt_stockOwnGreatest_eta_right`, `stockOwnFixedPoint_of_tendsto_eta`,
`continuousWithinAt_stockOwnLeast_zeta_right`,
`eventually_stockOwnLeast_lt_stockOwnGreatest_eta_example`;
`StockOwnGammahGeneralBetaCompactness.lean`: `stockOwnSγhIcc`, `isCompact_stockOwnSγhIcc`,
`fst_stockOwnSγhIcc`, `fst_connectedComponentIn_stockOwnSγhIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSγhIcc_of_endpoints`;
`StockOwnGammahBranchContinuity.lean`: `stockOwnFixedPoint_of_tendsto_gammah`,
`continuousWithinAt_stockOwnLeast_gammah_left`,
`continuousWithinAt_stockOwnGreatest_gammah_right`;
`StockOwnJointSlice.lean`: `stockOwnSJointPath`, `stockOwnSηζBox`, `stockLossRatio_le_joint_corner`,
`existsUnique_stockOwnFixedPoint_of_joint_small`, `isConnected_stockOwnSηζBox_of_small`,
`fst_connectedComponentIn_stockOwnSJointPath_of_endpoints`;
`StockOwnContinuity.lean`: closed graph of the fixed-point relation
(`stockOwnFixedPoint_of_tendsto_of_tendsto`), left-continuity of the least and right-continuity
of the greatest fixed point (`continuousWithinAt_stockOwnLeast_left`,
`continuousWithinAt_stockOwnGreatest_right`), continuity at uniqueness parameters
(`continuousWithinAt_stockOwnLeast_of_unique`, `continuousWithinAt_stockOwnGreatest_of_unique`,
`…_of_small_beta`);
`StockOwnIntermediate.lean`: signs of `φ` at the endpoints and interior existence
(`stockOwnPhi_half_neg`, `stockOwnPhi_soft_pos`, `exists_stockOwnFixedPoint_between_half_soft`),
three fixed points from alternating signs (`exists_three_stockOwnFixedPoint_of_phi_signs`);
`StockOwnIntermediateExample.lean`: `exists_stockOwnFixedPoint_of_intermediate_endpoint_signs`,
the explicit three-fixed-point example at `γh = 3, ζ = 1, γr = 9/5, η = 3, β = 2 log 2`
(`exists_three_stockOwnFixedPoint_intermediate_example`, `intermediateCubic`,
`intermediateCubic_eq_zero_of_stockOwnFixedPoint`,
`eq_or_eq_or_eq_stockOwnFixedPoint_intermediate_example`: exactly three fixed points there);
`StockOwnSoftComparison.lean`: clipped shortfall `stockRefGap`, soft benchmark
`stockSoftBenchmark`, `stockOwnNext_eq_stockLogistic_gap`, the exact endpoint tests
`stockOwnFixedPoint_half_iff` and `stockOwnFixedPoint_soft_iff`, `stockOwnFixedPoint_strict_interior`,
the unique regimes `stockOwnFixedPoint_half_unique_of_soft_ref_le_use` and
`stockOwnFixedPoint_soft_unique_of_half_ref_ge_hold`, the bracket
`stockOwnFixedPoint_endpoint_gap_bracket`, and three explicit examples;
`StockOwnLimit.lean`: `stockOwnDelta`, the logistic form `stockOwnNext_eq_exp`, the
root form `stockOwnFixedPoint_iff_log`, cluster points of fixed points as `β → ∞`
(`stockOwnFixedPoint_cluster`), `stockOwnFixedPoint_half_isolated`, the lower bound
`stockOwnFixedPoint_ge_logistic`, `stockOwnFixedPoint_tendsto_one_of_ref_half_gt`, and
`stockOwnFixedPoint_iff_half_of_ref_one_le`; `StockOwnSmallBeta.lean`: uniqueness for
small strength (`stockOwnFixedPoint_unique_of_small_beta`, `existsUnique_stockOwnFixedPoint_of_small_beta`,
`stockOwnFixedPoint_unique_of_small_beta_soft`, `stockOwnFixedPoint_eq_half_of_small_beta`,
`stockOwnFixedPoint_eq_soft_of_small_beta`);
`StockOwnContraction.lean`: quarter-Lipschitz logistic, Lipschitz constant
`stockOwnContractionConstant = β (U − H)/(4 log 2 H)`, `dist_stockOwnNext_fixedPoint_le`,
`dist_stockOwnIterHalf_le_half_mul_pow`, `dist_stockOwnIterOne_le_half_mul_pow`,
`stockOwnContractionConstant_lt_one_iff`, explicit example; `StockOwnRoot.lean`:
`exists_stockOwnRef_eq_useAfter_half_one`, `stockOwnRef_eq_useAfter_unique_on_unit`,
`stockOwnFixedPoint_eq_half_or_root_lt`, `stockOwnFixedPoint_cluster_eq_root`,
`stockOwnFixedPoint_cluster_eq_root_or_one_of_ne_half`, `explicit_reference_root_example`;
`StockOwnBetaStatics.lean`: at `β = 0` the map is `1/2` (`stockOwnNext_zero_beta`),
`stockOwnLeast_eq_half_of_ref_half_le`/`_iff`, strict monotonicity in `β` when `r(1/2) > ℓ_use`
(`stockOwnLeast_strictMonoOn_beta_of_ref_half_gt`, `stockOwnGreatest_strictMonoOn_beta_of_ref_half_gt`),
the limits `tendsto_stockOwnLeast_atTop_one_of_ref_half_gt`,
`tendsto_stockOwnGreatest_atTop_one_of_ref_half_gt`, `stockOwnGreatest_tendsto_one_of_ref_one_gt`,
`stockOwnGreatest_tendsto_one_of_ref_half_eq`, and at least two fixed points for large `β`
(`exists_two_stockOwnFixedPoint_of_ref_half_le_of_ref_one_gt`,
`exists_two_stockOwnFixedPoint_of_ref_half_eq`);
`StockOwnConstants.lean`:
closed forms `stockOwnHoldLoss`, `stockOwnUseLoss`, `stockOwnStartHoldLoss`, `stockOwnStartUseLoss`
and `stockOwn_holdLoss_lt_useLoss`), with the general evaluation
lemmas `Trial/Rules/ProposalEval.lean` (`obeys_power_apply`, `obeys_power_strict_pref`,
`afterPower_le_refOf_softMax`, `refOf_softMax_later`) and `Trial/Rules/ProposalZero.lean`
(`unprevented_eq_zero_of_cells_nil`, `leastHarm_eq_zero_of_harmful_false`,
`score_eq_power_of_zero_terms`, `standardVersions`). An independent audit of these
statements and of the Axiom B failure lemmas found no mismatch in the formal statements (examples
in `.ultramath/` only; edge cases checked: `t + 1 < K` in `roundTotalUse_shiftUse`, `ω_r = 0`,
`K = 0`, non-vacuity on small plans); two docstring wordings were corrected. No axiom is stated on
a model yet.

The session that wrote this begins nothing new before its week resets (1 January, 10:00 UTC).
Two sessions work on `main` at the moment, so fetch and merge before each batch.

## Resume here (30 December 2026, 10:25 UTC)

- **State.** `main` includes merge batch 156 of wave 12, the two-rates commits `cd34490e5` and
  `67f1e4a66`, and the commits after it described below (GATE-OK, standard axioms only). They close
  the open point of `notes/population-axioms.md` §8 for a critical level with `η ≠ ξ`
  (`Trial/Power/BirthsSignedBound.lean`, `Trial/Rules/HierBirthsSigned.lean`), prove (T7d) for all
  three forms of Proposition 5 and (T7a) for the second and third
  (`SafeAgents/Power/Axioms/TForms.lean`, `Trial/Power/Axioms/TFormsAxiomT7a.lean`), and commit the
  three wording fixes in `notes/readings.md` and the independent review notes of 24, 27 and 29
  December. The Stages 3
  to 5, 7 and 8 have closed checkpoints (`checkpoints/CHECKPOINT-3.md` to `CHECKPOINT-5.md`, `-7`,
  `-8`), and so have the Stages 6 and 9 on their criteria (`CHECKPOINT-6.md`, `-9`; of task 9.2
  set-valued elimination is not stated); the tasks 6.1 and 6.6 have two rounds each; of Stage 4 task
  4.2 is done for the variants 0 to 4 and 4.4 for metrics that read a model at its waypoints. The 58
  main theorems and all that they rest on are in the library `SafeAgents/`; `Trial/` holds other
  versions, links, verdicts and examples (batch 75). Definitions do not wait for the user (ruling
  123, 26 December): the main session checks them against their sources. `MAP.md` says which module
  holds what and which definitions a main theorem rests on; `notes/readings.md` says what these
  definitions mean and what else could be meant.
- **Running**: nothing. The week reached 95 % on 29 December, 00:15 UTC; the work after batch 156
  was done on 30 December and is committed and pushed to `main` (GATE-OK); a patch copy is also in
  `mensch72/-claude-sandbox` on branch `work-after-156`. The paper draft (178 pages) is at batch
  156, the generated files (browser, MAP) are at batch 156, the short documents at batch 153
  (`drafts/assist-rule/`) and 148 (`drafts/power-variant/`).
- **Next, in this order.** (1) Open points of the notes: `notes/weighted-metric.md` Section 8,
  `notes/goal-free.md` Section 18, `notes/proposed-rule.md` Section 10,
  `notes/population-axioms.md` Section 8 (only thresholds over time is left there); the rule in
  units of the present lack on endless plays, on a continuum and with rough models; further marks
  "by hand" in Lean headers and in the notes on power (`notes/power-axiomatics.md`,
  `notes/phase-b-*.md`); perhaps the bound of batch 124 without its second part `2 ω_H ℓ'/ln 2`,
  which does not fall with the rate. (2) Ideas not begun: a robot that learns (`harm_unknown` with
  `δ = 0`); an account in the states of any hierarchy; default plans on a continuum; the failure of
  `ex:pile` in the paper for robots that take turns; thresholds over time. When this list is done,
  the session looks for the next useful work itself (ruling 124). After each two or three batches
  the generated files. The private reference page for the user ("What the definitions say", state
  of batch 88) belongs to another account and cannot be reached from here; it needs no change,
  because no definition behind a main theorem has changed since (compared on 27 December).
- **Questions to the user**: only decisions that lock the project in (ruling 123: "only ask me
  decisions that cause lock ins. remember, we don't settle on any candidates, just characterize them
  and might recommend some in papers"). Axioms, metrics, rules and readings are versions side by
  side and are not asked. If there is a question: one at a time, in a question box, clear and
  self-contained, with pros, cons and a recommendation (ruling 115). None is open. Not asked, but
  only to be mentioned: a section on axioms without goals for the published note is drafted (private
  `drafts/note-goalfree/`) and goes online only at the user's word; the paper stays one draft until
  a submission is near (private `drafts/paper-power/SPLIT.md`).
- **How the work is organised.** All work goes to `main` (ruling 114). One session works alone, in
  the one checkout `/home/user/lean_safe_agent_design`: it writes and tries Lean files there, builds
  the new modules, runs `scripts/gate.sh`, commits the files of the batch by name and pushes. Until
  the gate is done, the new files are kept in the private folder `drafts/merge-tools/b<n>/`. The
  scripts in the private folder `drafts/merge-tools/` (read `README.md` there first) were made for
  two checkouts and several agents: a worktree `/home/user/lsad-gate`, in which `w12assemble` and
  `w12chain` assemble a batch, gate and commit it. They also move the public branch
  `ccr-bf0cd22b-nf1891` along with `main`; this session leaves that branch as it is. The briefs of
  the agents are in the private `drafts/briefs-2026-12-24/` (standing rules: `wave12-common.md`),
  their reports in `drafts/task-<name>/`.
- **Usage limits and automatic resumption.** The limits are a window of five hours, which starts
  with the first use after a reset, and a week. A session reads both from its own newest
  `rate_limit_event`: `list_events` of the session itself with `kinds: ["rate_limit_event"]`,
  `limit: 100`; fields `unifiedWindows.five_hour` and `.seven_day`. At 95 % of the week nothing new
  is begun: what is finished is committed and pushed, and this file is made true. The user's
  instructions on resumption: "make sure to always automatically resume all sessions when the limit
  resets!", "and keep autoresuming", "when a 5-hour limit lifts, always resume automatically (set a
  trigger!)" (ruling 125). A scheduled task wakes this session every three hours at minute 13
  ("Safe agents: recommendations for the swarm, and resume after a limit",
  `trig_01TvLHsH1b5ZxQPoZGtpZiZ6`; since 27 December, every hour until 2 January 2027). Since
  2 January it has two purposes: to go on with work that a limit has cut off, and, as the user asked
  on that day, to look at what the swarm has done and to rewrite the section at the top of this
  file. At 95 % of the week the session switches it off (`update_trigger`, `enabled: false`); after
  a new week begins it is switched on again. It was switched off on 29 December, when the week reached 95 %, and switched on again on
  1 January 2027, 10:15 UTC, in the new week (next reset: 8 January, 10:00 UTC). The three scheduled tasks of wave 12 are switched off since 27
  December, 13:59 UTC, but not deleted, because each of them wakes a session that has stopped: the
  hourly "Wave 12 watchdog" (`trig_015Bnc1RdwxrDKMjox8xkmjx`, minute 3) the former main session, two
  more the helper sessions A and B. An agent whose context has grown beyond about 250 000 tokens is
  retired after its round, and a fresh one continues from its report. The machine is stopped during
  a pause and started again afterwards: files stay, processes are gone.
- **Wave 12 so far.** Launched on 24 December at 10:04 UTC by the session of waves 1 to 11. What
  each step has given is in the entries of the merge batches 1 to 156 below. (The entries before
  batch 76 are in `HISTORY.md`; the results are described in the notes, see `notes/README.md`.)
- **Merge batch 76 (26 December, GATE-OK at 13:43 UTC): helping well enough.** A level for the
  present goal of the principal can be promised: numbers for the states that some action hands on
  from choice to choice. The proposed rule keeps a promise up to `(α·U + log N + e)/b_G` for each
  choice that is left, in rounds (`Trial/Rules/Promise.lean`) and on hierarchies of models
  (`HierPromise.lean`); every fraction of the best chance that listed actions give is a promise, and
  no promise is above the best chance (`PromiseBest.lean`). Three ways to hand a level on after
  luck, each singled out by axioms: the same fraction of what is possible, the same level where it
  is possible, the same shortfall where something is promised (`PromiseLuck.lean`,
  `PromiseLuckLevel.lean`). The form of the rule with a cost for too little and one for too much,
  each with a strength of its own, follows from axioms, too (`SafeAgents/Rules/SeveralExact.lean`);
  the theorem on several constraints is now the special case without such levels.
  `notes/proposed-rule.md`, Section 9.5. Two definitions of the library that stood there twice are
  one each now, with their lemmas (`evW`, `ticks`), and `MAP.md` says of the other pairs with the
  same words why there are two.
- **Merge batch 77 (26 December, GATE-OK at 14:41 UTC): births and deaths by axioms, and other
  versions of the definitions behind the main theorems.** 50 new files in `Trial/`, no Lean file
  changed. *Births and deaths at one moment* (`Trial/Power/BirthsMeans*.lean`,
  `BirthsNumbers*.lean`, `BirthsCritical.lean`): the axioms that do not compare different numbers of
  humans leave exactly the metric of the note divided inside by a function `u(N)` of the number of
  humans (`Births.numbers_iff`); each further axiom on births is a condition on `u`; the total, the
  mean and the versions with a critical level each have a list of axioms. *Power*: single plans in
  the place of lots of plans leave the same metrics; what is left if more is only never worse, or
  without the axiom on compensation; own numbers in each situation. *Rules of the robot*: the
  overseer's capability is the best of all behaviours (`OverseerPlans*.lean`); the least harm that
  can be promised if people do not see what the robot draws; some behaviour fits the proposed rule
  where situations recur, and there may be three; the decision rules that may leave an action out.
  *Aspirations, beliefs, options, models*: aspirations met in every play, preferences about states,
  options that are left early, a law on model states in the place of one. `notes/readings.md` has
  now 92 other versions in Lean, 57 in part, 10 not, and 55 open statements.
- **Merge batch 78 (26 December, GATE-OK at 15:35 UTC): births and deaths over time by axioms, and
  the second round on other versions of the definitions behind the main theorems.** 53 new files in
  `Trial/`, no Lean file changed. *Births and deaths over time* (`Trial/Power/BirthsKinds.lean`,
  `BirthsSeen*.lean`, `BirthsWhole*.lean`): a metric that sees of each human whether it lives now
  and there has exactly one weight for each of the four cases (`Births.seenAxioms_iff`); of the
  axioms *absent*, *death* and *own values* each two leave exactly one of the three rules
  (`all_iff`, `there_iff`, `now_iff`), and all three contradict each other; the same for metrics
  that may look at whole lives, where no axiom of the lists can be left out (`whole_needed`), with
  the verdicts on eight rules (`who_table`). *Versions of the metric*
  (`Trial/Power/VersionsDeadline*.lean`, `VersionsEndWeight.lean`,
  `Trial/GoalFree/VersionsHandOver.lean`): the count without "some wait leaves something", the power
  at the end of a move, a fixed factor for what comes later. *The robot's rules*
  (`Trial/Rules/Versions{Habit,Stopped,Hint,Copies,Signs,Seen}*.lean`): from any habit the rule ends
  at the policy that fits; stopping the robot; free hints; copies of an action, with the finding
  that (K14) holds for no rule in which every action keeps a chance (`axiomK14_excl`); numbers of
  any sign; humans who see the action first. *Models and beliefs*
  (`Trial/Analyst/VersionsError*.lean`, `Trial/Levels/VersionsRounding*.lean`,
  `Trial/Measurable/VersionsCut*.lean`, `Trial/CIRL/VersionsBelief*.lean`,
  `Trial/Mind/VersionsSensor*.lean`, `VersionsAgree*.lean`): errors with a number for each state,
  times rounded to the nearest multiple, cuts with a mean number of events, when values read from
  the plain belief are right, sensors with errors, beliefs that merge in the long run. In
  `notes/readings.md` 108 of 170 entries now have their other version in Lean and 44 a part of it;
  39 statements are open. The states in `NAMES.md` say again what is in the library and what is in
  `Trial/`, and no row waits for a review.
- **Merge batch 79 (26 December, GATE-OK at 16:03 UTC): explanations for the last arguments that had
  none.** Docstrings only, in 53 files (8 in `SafeAgents/`, 45 in `Trial/`): entries for the 398
  arguments, in 194 declarations, that `scripts/check_argdocs.py` listed after batch 78. The only
  change besides: the five hypotheses of the constructor `RoundModel.Reaches.step`
  (`SafeAgents/Power/Axioms/LimitI.lean`) have names now, so that the explanation can refer to them.
  No statement and no proof changed.
- **Merge batch 80 (26 December, GATE-OK at 19:12 UTC): one axiom less, known measures, births and
  deaths for any metric, and the open statements on other versions.** 113 new files in `Trial/`. (1)
  *On prospects (random times, plans that may fail) the axiom on seen lots is not needed*: it
  follows from the other five axioms of the list, which leave exactly the metrics with the three
  numbers β, ζ and r (`noLotAxioms_iff`, `noLotAxioms_existsUnique`); each of the five is needed
  (`noLotAxioms_needed`; `Trial/GoalFree/NoLots*.lean`; `notes/goal-free.md`, Section 15). (2) *Ten
  known measures against the five goal-free axioms* (`Trial/GoalFree/Known*.lean`; Section 17). (3)
  *Births and deaths over time for every metric of one moment in which a common gain counts in
  full*, the mean included: of three demands any two leave exactly one rule, and all three
  contradict (`Trial/Power/BirthsAny*.lean`; `notes/weighted-metric.md`, Section 6.1); also for
  kinds of persons with a divisor (`BirthsKindsNumbers*.lean`) and for a critical power
  (`BirthsCriticalTime.lean`). (4) *Other versions of the definitions* (`Versions*.lean`, 84 files):
  the metrics without goals, the count, long-term power, the rules, responsibility, steerability,
  beliefs, assistance games, coarse models, continuous actions; the results are in eleven notes, in
  passages of 26 December. In `notes/readings.md` 144 of 170 entries now have their other version in
  Lean and 13 a part of it; 3 statements are open (39 before). Every argument is explained.
- **Merge batch 81 (26 December, GATE-OK at 21:47 UTC): when some policy fits the note's rule
  although plays may go on for ever and infinitely many situations are possible.** Each move takes
  time in all of this. (1) *Some policy fits if the numbers of goals grow slowly*: at most `C_k`
  after `k` moves, whatever the robot does, with `∑ 1/C_k = ∞`; for example at most linearly
  (`OpenHier.steady_slow`, `Trial/Rules/VersionsManySlow.lean`). (2) *If `ζ < 1`, a ceiling is
  enough*: a number for each situation that no step of the recursion raises, whatever the robot does
  (`OpenHier.steady_ceiling`, `VersionsManyCeiling.lean`). (3) *For every `ζ ≥ 1` and `ω_H ≥ 0` a
  ceiling is not enough* (`OpenHier.Garden.ceiling_not_enough`, `VersionsManyGarden.lean`,
  `VersionsManyGardenNumbers.lean`): there is a world with one human and a robot in which no policy
  fits. The robot always leaves it to a later stretch of an endless road to open the gardens beside
  it, and later never comes. Nobody can be in the same place twice there. (4) New and of use
  elsewhere: a world with one human and a robot from which all data of the rule are read off
  (`OneHumanWorld`, `VersionsManyWorld.lean`). This answers one of the three open statements of
  `notes/readings.md` (145 of 170 entries have their other version in Lean, 12 a part of it; 2
  statements are open); `notes/weighted-metric.md`, Section 7.1.
- **Merge batch 82 (26 December, GATE-OK at 22:04 UTC): goals that are partly alike.**
  `Trial/Power/VersionsLikenessPartly.lean`: goals have shares in features, and in each feature only
  the goal counts that adds most there. Five of the nine axioms on the count hold for all shares.
  Each of the others holds exactly under a condition on the shares: goals are counted one by one if
  they share no feature (`Likeness.oneByOne_iff`); laws that count alike may be exchanged, and a
  larger chance counts more, if the goal has a feature of its own (`.exchange_iff`,
  `.likelier_iff`); a state may be split in two if its halves share no feature and its shares are
  the mixture of theirs (`.split_iff`); and a goal is a path if the paths through it are as alike as
  the goals after it and unlike everything else in the list (`.path_iff`). The conditions are
  nested. This answers another open statement of `notes/readings.md`; one is left.
  `notes/weighted-metric.md`, Section 3.
- **Merge batch 83 (26 December, GATE-OK at 23:16 UTC): menus alone, with any scale after a seen
  lot.** `Trial/GoalFree/AllOrders.lean` (`menuAxioms_iff`): take the list for Klyubin's
  empowerment, and let power after a seen lot be a mean on *some* increasing scale instead of the
  mean of the bits. The metrics that are left are the capacities of all orders `0 < α < ∞` and, as
  the case `α = ∞`, individual power with `ζ = 1` and without a discount. Each belongs to exactly
  one order (`menuAxioms_iff_menuPower`). If a fair lot in the place of a choice always costs one
  bit, individual power alone is left; that options add up over a choice holds for all of them. New
  are the two bounds for a mean of a negative order (six files `AllOrders*.lean`); for the other
  orders the proofs in the library apply, since two of their devices, `SureForm` and `HasCount`, now
  ask only for free choices among sure outcomes. This answers the last open statement of
  `notes/readings.md`. `notes/goal-free.md`, Sections 7, 16, 17 and 18.
- **Merge batch 84 (27 December, GATE-OK at 00:23 UTC): one list of axioms for the metrics of all
  orders up to 1.** `Trial/GoalFree/EveryOrderIff.lean` (`everyOrder_iff`, `everyOrder_numbers`):
  the five axioms on options, a mean on any increasing scale after a seen lot, and that the chances
  of the outcomes matter, hold exactly for the metrics `powerOfOrder β ζ r` with `β ≤ 1`, `ζ ≥ 1`,
  `r ≥ 0` and `1 + (ζ − 1) β > 0`, each with exactly one triple of numbers. New are the orders `β <
  0`: with volumes and delays `lowPower` is the only metric for each of them
  (`SureForm.eq_lowPower`, `LowPowerUnique.lean`). The metrics for which only counts which outcomes
  are possible (`AxiomOnlyPossible`) are those with `1 + (ζ − 1) β = 0` (`onlyPossible_iff`); by
  hand there are at least two of them for each `β < 0`. The five files
  `AllOrders{Slots,Below,Parts,Tilt,Above}.lean` of batch 83 are gone: they were the special case
  without volumes and delays. `notes/goal-free.md`, Sections 1, 9, 16 and 18.
- **Merge batch 85 (27 December, GATE-OK at 01:02 UTC): the metrics for which only counts which
  outcomes are possible lie between two.** This is the case that `everyOrder_iff` leaves out. For
  each order `β < 0` of the mean after a seen lot and each rate `s ≥ 0` of the delays these metrics
  have a least and a greatest one, `leastPossible β s` and `mostPossible β s` (`onlyPossible_range`,
  `Trial/GoalFree/OnlyPossibleIff.lean`), and the two differ (`two_onlyPossible`). The least one is
  the limit of `powerOfOrder β ζ r` as `ζ` tends to `1 − 1/β` (`leastPossible_limit`). So every
  metric that meets the five axioms on options and takes some mean after a seen lot is
  `powerOfOrder` with three numbers, or lies between these two (`optionMetrics_cases`). Open: how
  many metrics lie strictly between them. New files `Trial/GoalFree/OnlyPossible*.lean` (seven);
  `PartialReads` in `LowPowerUnused.lean`. `notes/goal-free.md`, Sections 9, 16 and 18.
- **Merge batch 86 (27 December, GATE-OK at 01:37 UTC): between the least and the greatest metric
  for which only counts what is possible all values are taken.** For each order `β < 0` and each
  rate there is a family of such metrics, `betweenPossible p` with `p ≥ 1`, that starts with
  `leastPossible` and tends to `mostPossible`; so in each situation the powers of all metrics of
  this kind are exactly the numbers between the two bounds (`onlyPossible_values`,
  `Trial/GoalFree/OnlyPossibleValues.lean`), and there are infinitely many of these metrics
  (`onlyPossible_infinite`). The family does not contain all of them: `mixedPossible (3/2)` is
  another one, and the metrics of this kind are not ordered (`onlyPossible_others`,
  `onlyPossible_incomparable`, `OnlyPossibleOther.lean`). New files: `OnlyPossibleCosts`,
  `OnlyPossibleValues`, `OnlyPossibleMixed`, `OnlyPossibleOther`. Notes: `notes/goal-free.md`,
  Sections 9, 16 and 18. Open: a list of all these metrics, and an axiom that singles one out.
- **Merge batch 87 (27 December, GATE-OK at 02:13 UTC): power when it is uncertain which of several
  models holds.** Three versions: average the chance of each goal over the models first
  (`Uncertain.chancesFirst`), take the power of all in each model and then a mean over the models
  (`.modelsLast`), or a mean for each person first (`.personsLast`). For two or more persons exactly
  one version meets both "what gives all at least as much in each model gives them at least as much"
  and "only the prospects of each person, taken alone, count": lack of power is added up over the
  models with the exponent `ξ` of the persons (`.eachModel_eachPerson_iff`,
  `Trial/Power/UncertainModels.lean`). "Only the averaged chances of the goals count" leaves exactly
  "chances first" (`.onlyChances_iff`), and excludes "if it is `x` whichever model holds, it is
  `x`", but for a single person and `ζ = 1` (`.sameInEach_onlyChances_iff`, `UncertainClash.lean`).
  What an observation changes, how far the versions are apart, long-term power on beliefs:
  `UncertainLearning.lean`. New files: `UncertainMean`, `UncertainModels`, `UncertainGoals`,
  `UncertainClash`, `UncertainLearning`. Notes: `notes/weighted-metric.md`, Sections 7.2 and 8.
- **Merge batch 88 (27 December, GATE-OK at 03:10 UTC): looks, and several principals over a whole
  play.** (a) It is uncertain which of several models holds, and an observation tells something
  about it and changes nothing for the persons: for each known metric `f` exactly one version leaves
  `2^(−η U)` unchanged on average, `U = −(1/η) log₂ ∑ p 2^(−η f)` (`Uncertain.look_iff`); for the
  power of all this is "the models last" (`.modelsLast_look_iff`), never "the chances first"
  (`.chancesFirst_not_look`). With the models last a look never makes up for a loss
  (`.look_never_pays`, `_strict`); with the chances first it can if `ζ > 1` (`.look_pays`), and if
  `ζ < 1` a mere look lowers the count (`.look_costs`). (b) The robot serves several persons over a
  whole play (`Constrained.Course`): one lot before the play, a new lot in every choice, or one sum.
  One idea, only what the robot would do for each person alone counts, leaves exactly the first if
  it is asked for the whole play (`.lotOnce_iff`), and exactly the second if it is asked in every
  choice of a robot that only looks ahead (`.lotEach_iff`). One lot before the play gives everybody
  the share of their weight (`.once_share`), and a report changes no probability by more than the
  weight (`.once_say`) and gains at most the weight times what the softness of the robot costs
  (`.once_gain`, sharp by `.once_exaggerate`); but it has to remember whom it serves. No way to help
  that only looks ahead gives everybody their share in every play (`.ahead_no_share`), and with a
  new lot in every choice a person with a small weight can get almost everything by a threat
  (`.each_threat`, `.each_not_smallSay`). Files `Trial/Power/UncertainLook.lean`,
  `Trial/Rules/PrincipalsPlay.lean`, `PrincipalsPlayGain.lean`, `PrincipalsPlayShare.lean`,
  `PrincipalsPlayOwn.lean`; notes `weighted-metric.md` (7.2), `proposed-rule.md` (9.3, 10).
- **Merge batch 89 (27 December, GATE-OK at 03:47 UTC): what the robot does if it is uncertain what
  its principal wants.** The principal is of one of finitely many types, and the robot has a belief
  about it. Two versions for one choice: the mean of the values over the belief
  (`Constrained.Wishes.meanRule`; this is how the proposed rule helps), or a type is drawn by the
  belief and helped as if it was sure (`.drawRule`). Both are singled out by axioms. The mean: a
  sure type is helped softly, types that find the same count as one, and for each belief (D3), (D4),
  `AllAgree`, `NoZero` (`.mean_iff`). The drawn type: the first two and `ReadsOwn` (`.draw_iff`), or
  the first one and "a hint changes no probability on average" (`.draw_iff_hint`). With the mean a
  type with a small probability can take over by great numbers (`.mean_takeOver`); on a common scale
  of the length `D` its say is at most `α p D/2` (`.mean_say_bounded`); with a drawn type it is
  never more than `p` (`.draw_smallSay`). Whole plays with signs (`Quest`): the mean stays at most
  `S/α` below the best, `S` the greatest sum of `ln N` on a way (`Quest.mean_near_most`), so a hint
  costs at most this (`.hint_loss_le`); it can cost something even if all types agree on the better
  action (`.hint_can_hurt`), but never if a choice is worth its soft maximum (`.softMax_hint`). A
  robot that draws a type sees no use in asking (`.draw_no_ask`); in an example the mean asks with a
  probability of at least `1 − e^(−α/4)`, the drawn type with 1/2 (`.mean_asks_surely`,
  `.draw_asks`). Files `Trial/Rules/Wishes*.lean` (six); `notes/proposed-rule.md`, Section 9.6. No
  `sorry`.
- **Merge batch 90 (27 December, GATE-OK at 04:27 UTC): several principals who take turns, and one
  lot before the play from agreement.** For the ways to help several persons over a whole play
  (batch 88). (1) `PrincipalsPlaySay.lean`: a way that gives probabilities, that does what it would
  do for each person alone where this is the same for all, and in which a report counts for at most
  the weight times what it would change for the person alone, is one lot before the play, and only
  this (`lotOnce_iff_say`; for one choice `lottery_iff_say`; for a type drawn by the belief
  `Wishes.draw_iff_say`). Neither three ends nor one function for all plays are needed, but the
  weights are given. (2) `PrincipalsTurns*.lean`: the robot serves the persons by a schedule. In
  plays with `K` choices the most that a report of a person can change is exactly the chance to be
  served at least once, and the share that is guaranteed is exactly the chance to be served in every
  choice (`turns_say`, `turns_share`, both sharp). So for weights that add up to 1 only one lot
  before the play has a small say, and only it gives shares (`turns_iff`). For a lot that is drawn
  again before each choice with probability `θ` both numbers are calculated; in long plays they tend
  to 1 and 0. In plays of separate choices all schedules with the same chances are equally good on
  average, and one lot has the greatest mean square distance (`turns_spread_le`, `inTurn_spread`).
  Note: `notes/proposed-rule.md`, Sections 9.3, 9.6 and 10.
- **Merge batch 91 (27 December, GATE-OK at 05:13 UTC): what a person can reach while others act,
  too.** For one goal, with options of the person and options of all others together
  (`Trial/AxiomPool/Others*.lean`, nine files; `notes/weighted-metric.md`, Section 7.3). Four ways
  to turn the table of chances into one number, each fixed by axioms: a belief about the others
  (`Others.believed_iff`: the belief follows from "chances of exclusive goals add up"), and the
  chance that is sure when the others see the person's choice (`shown_iff`), with secret lots
  (`hidden_iff`), and when the person sees the others (`seeing_iff`). "Chances add up" and "fewer
  options of the others never hurt" exclude each other (`not_adds_of_others`). The number with
  secret lots is the only one that counts what can be made sure of and that both sides can get at
  once (`atOnce_iff`). If the goal names the own action, as a waypoint of the note does, the three
  sure chances agree (`named_goal`). Also a set of beliefs (`beliefs_iff`), and a belief about the
  people with caution about the robot (`cautious_iff`, the way in which equation (1) of
  arXiv:2508.00159 assesses an option). Whole plays: the sure chance of a path is the product of the
  sure chances of its moves (`Contest.sureAlong_isGreatest`), so the count of the metric keeps its
  form, and new options of others never raise it (`Contest.total_fewer`). No axiom in the lists can
  be left out (`OthersNeeded.lean`); a table of fifteen axioms and four readings is in
  `OthersTable.lean`.
- **Merge batch 92 (27 December, GATE-OK at 05:55 UTC): a model that is only roughly right.** How
  far off are the metric and the robot's behaviour if the chances in the model are not quite right?
  (`notes/weighted-metric.md`, Section 7.4; `Trial/Power/RoughNumbers.lean`, `RoughShift.lean`,
  `Trial/Rules/RoughHier.lean`, `RoughRule.lean`.) If each discounted chance of a single step is
  right up to the factor `2^ε` and the robot does the same in both hierarchies, every `I_h` and `P`
  are right up to `ε₀ + n ε` bits with `n` steps left, for all `ζ` and `ξ` (`Rough.near_fixed`). If
  the robot follows the soft rule of the note in each of them, the bound is `λ^n (ε₀ + n ε)` with `λ
  = 1 + 2β(1 + 1/η)`, for the levels and for its probabilities (`near_rule`), and with the errors
  going to 0 the behaviour converges (`rule_tendsto`). Chance in the wrong place, at the last choice
  of a play: a bound in the amount alone exists for any volumes just for `ζ = 1` (`steady_any`), for
  volumes of at least 1 just for `ζ ≥ 1`, for a total volume of at most 1 just for `ζ ≤ 1`.
  **Metrics without goals** (`Trial/GoalFree/Rough*.lean`; `notes/goal-free.md`, Section 13): the
  metric of order `β ≠ 0` is wrong by at most `((1 + (ζ−1)β)/|β|) ε` bits, and this is the least
  bound for every `ε` (`errors_isLUB`); Klyubin's empowerment and its regularised versions have none
  (`errors_not_bdd`); so the metrics with the axioms on options and on seen lots that have such a
  bound, and for which not only what is possible counts, are exactly those with `β ≠ 0`
  (`roughOrder_iff`). Errors in the chances of a seen lot alone give one more list for `ζ` times the
  individual power (`lotRough_family_iff`). For misplaced chance no metric with these axioms has a
  bound (`shift_not_bdd`).
- **Merge batch 93 (27 December, GATE-OK at 06:41 UTC): with the soft rule, small errors of the
  model grow by a factor with every move.** The open point of batch 92 is settled for `η ≥ 1`
  (`notes/weighted-metric.md`, Section 7.4; `Trial/Rules/RoughSharp.lean`, `RoughGrows.lean`,
  `RoughGrowsWorld.lean`, `RoughGrowsRule.lean`, `RoughGrowsFactor.lean`). A sharper bound: if the
  robot follows the soft rule in two hierarchies whose chances are right up to `2^ε` and whose
  values at the edge are right up to `ε₀` bits, all `I_h`, `P`, `L` and the bits of its
  probabilities are right up to `λ^n (ε₀ + n (1 + 1/η) ε)`, with `λ = 1 + 2β max(1, 1/η)`
  (`Rough.near_rule_sharp`). An example with one person, one model and two actions, in which all
  chances are right and only the values at the edge are a little wrong: the error of `P` and of `L`
  comes as near to `(1 + 2β)^n ε₀` as one likes (`error_grows`). So for `η ≥ 1` the least bounds are
  exactly `(1 + 2β)^n ε₀` (`bound_iff`). For `η < 1` the least factor lies between `1 + 2β` and `1 +
  2β/η`; which one it is is open.
- **Merge batch 94 (27 December, GATE-OK at 07:08 UTC): help for several persons that keeps a record
  of what each has got.** An open point of `notes/proposed-rule.md`, Section 10 (new part of Section
  9.3; `Trial/Rules/Ledger.lean`, `LedgerLimits.lean`, `LedgerSoft.lean`, `LedgerEven.lean`). A play
  is a row of choices; in each there is a lot over the actions, and each action gives each person a
  gain between 0 and `G`. Without any lot drawn, the robot can give each of `N` persons in every
  play at least `θ` times the mean of the lots minus `G ln N/(2(1 − θ))`, and in `n` choices the
  mean minus `G √(2 n ln N)` (`Ledger.ledger_share`, `.ledger_loss`). For every way without a lot
  there are plays of at most `n` choices in which somebody lacks at least a constant times `G √n`
  (`.loss_needed`). With probabilities that stay within a factor of those of the lot the same holds
  with great probability (`.soft_loss`). Always helping the one who has got least keeps the totals
  close (`.leastFirst_iff` says which ways do), but then who reports small gains is helped in nearly
  all choices, and no way keeps the totals close and gives shares (`.close_takeOver`,
  `.not_close_and_shares`). Ways that ignore the gains, such as fixed turns, do neither
  (`.blind_not_close`, `.blind_no_shares`).
- **Merge batch 95 (27 December, GATE-OK at 07:39 UTC): several harms if it is left open what the
  humans do.** An open point of `notes/proposed-rule.md`, Section 10 (new part of Section 9.1). Six
  files `Trial/Rules/Appraisal*.lean`: one theory for all readings of the contribution to harm that
  rate the next state by the mean over the prediction, by the worst or by the best that the humans
  may do (`Appraisal`). The axioms that single out reading 1 also single out reading 3 and the
  reading with help (`.addsUp_iff`, `.least_iff`). In the worst case "the charges add up" says that
  the greatest expected value of the damage less all charges, over all that the humans may do, is
  the same for every policy of the robot (`.worst_addsUp_iff`). Several harms can be charged one by
  one, together, or both; each way has its axioms (`.oneByOne_iff`, `.together_iff`, new:
  `NewHarm`), and a bound that holds whatever the humans do (`.play_each`, `.play_all`,
  `.play_both`). The two ways now differ for a second reason: the humans may be unable to cause two
  harms at once. In the new example (a second means) the charge together is 0 for handing over the
  second means, and the charge one by one is 1 (`means_charges`); in the older dilemma it is the
  other way round. When the two ways agree: `.each_eq_all`. When every new harm can be charged while
  some action stays free: `.newHarm_free_iff`.
- **Merge batch 96 (27 December, GATE-OK at 07:52 UTC): which axioms single out each way to look at
  the next move.** The readings of the contribution to harm look at the next move by the mean over a
  prediction, by the worst or by the best that the humans may do. So far they stood side by side;
  now axioms tell them apart (`notes/proposed-rule.md`, end of Section 9.1).
  `Trial/Rules/AppraisalLaws.lean`, `AppraisalPossible.lean`: if the rating of every sum is the sum
  of the ratings, the rating is the mean under one belief (`Appraisal.adds_iff`); with "at most" it
  is the worst of several beliefs, with "at least" the best (`.subAdds_iff`, `.superAdds_iff`; the
  first is well known for measures of risk). For ratings that read what the humans may do: fewer
  possibilities are never rated higher only in the worst case, and never lower only in the best case
  (`.worst_iff_fewer`, `.help_iff_more`), and the two exclude each other (`.fewer_exclusion`).
- **Merge batch 97 (27 December, GATE-OK at 08:14 UTC): several harms on a hierarchy of models, by
  axioms and if it is left open what the humans do.** A play on a hierarchy in which every play ends
  is a play in rounds, in which a hand-over is a round without a choice (`OpenHier.rounds`). New: in
  this play the least mean damages and the charges for several harms are the hierarchy's own, with a
  prediction, by the worst and by the best that the humans may do, and a hand-over costs nothing
  (`OpenHier.least_rounds`, `.charge_rounds`, `.damage_rounds`, `.chargeEnd_rounds`; every list of
  harms in rounds comes from one on the hierarchy, `.inside_onto`). So the axioms for these charges,
  and the results on when they agree and when some action is free, hold on hierarchies. For the rule
  itself: exactly one behaviour, and a bound for each damage whatever the humans do
  (`HierProposal.worst_several_exactly_one`, `.play_worstCharge`). File:
  `Trial/Rules/HierAppraisal.lean`. Texts: `notes/proposed-rule.md`, Sections 9.4 and 10. Still open
  on hierarchies: overseers of whom one is enough or who act together.
- **Merge batch 98 (27 December, GATE-OK at 08:24 UTC): several overseers on a hierarchy of models
  of whom one is enough, who act one at a time, or together.** So far these ways to read several
  overseers were defined in rounds only. On a hierarchy a group is an overseer, too, with a law of
  the move for each thing that it can do; it can do what a member can do if it has, for each order
  of the member, one with the same laws (`HierOverseer.Includes`). The least such group lets one
  member at a time give an order (`HierOverseer.oneAtATime`, `.includes_oneAtATime`), a version that
  lies between the two. What cannot be prevented is least together, then one at a time, then if one
  is enough, and greatest for a single overseer (`HierProposal.four_in_order`). With a charge for
  each of these numbers exactly one behaviour follows the rule, and over a play the number rises on
  average by at most the budget of the choices (`HierProposal.groups_exactly_one`, `.play_watch`).
  File: `Trial/Rules/HierGroups.lean`. Texts: `notes/proposed-rule.md`, Sections 9.4 and 10. With
  this, nothing of Section 9 is left that holds in rounds only.
- **Merge batch 99 (27 December, GATE-OK at 08:48 UTC): what a record can promise over a whole play
  if a choice changes what comes later.** The robot helps several persons in a finite tree of
  choices and events, without a lot, and counts from the start of the play. (1) A record can take
  the place of any lots that only look ahead: everybody gets on average over chance at least what
  the lots give, less `G √(2 K ln N)`, for `N` persons, at most `K` choices, and if no choice
  changes one of these means by more than `G` (`Course.record_for_lots`). (2) Let `V_i` be what
  person `i` gets if the robot helps them alone, and `Z_i` what the choices can take from it, added
  up over the play. A new lot in every choice gives at least `V_i − (1 − w_i) Z_i` (`.lots_share`),
  and a record the same less `G √(2 K ln N)` (`.record_share`); so everybody gets about the share
  `w_i` of `V_i` if `Z_i ≤ V_i` and no single choice takes much. Separate choices meet the first
  condition (`.stakes_series_le`). (3) Neither condition can be left out (`.forEver_no_share`,
  `.small_steps_no_share`). Files: `Trial/Rules/LedgerAhead.lean`, `LedgerAheadShare.lean`,
  `LedgerAheadLimits.lean`. Texts: `notes/proposed-rule.md`, Sections 9.3 and 10. Also:
  `Births.livingAt` is gone, `Entity.aliveAt` is used instead; `MAP.md` now gives a reason for every
  group of equal definitions.
- **Merge batch 100 (27 December, GATE-OK at 09:00 UTC): help with a record loses only half as
  much.** (1) With Hoeffding's lemma (`Ledger.exp_mean_le_eighth`) nobody lacks more than `G √(n ln
  N / 2)` after at most `n` choices, for `N` persons and gains between 0 and `G`
  (`Ledger.ledger_loss`; before: `G √(2 n ln N)`). The same holds over whole plays whose choices
  change what comes later (`Course.record_for_lots`, `.record_share`). With probabilities near those
  of the lot somebody lacks `y` or more with a probability of at most `N exp(−2y²/(n G²))`
  (`.soft_loss`; before: `N exp(−y²/(2 n G²))`). For this the strength `lam` of the record is free
  now: `Ledger.lack`, `.ledger` and `.softLedger` take `lam` and not `G`; with `lam = 2(1 − θ)/G`
  they are what they were. (2) In `Course.lotEach`, too, where the robot reckons with all later
  lots, person `i` gets at least `V_i − (1 − w_i) Z_i`, less what the softness of the robot costs
  (`Course.each_share`). Files: `Trial/Rules/Ledger.lean`, `LedgerSoft.lean`, `LedgerAhead.lean`,
  `LedgerAheadShare.lean`. Texts: `notes/proposed-rule.md`, Section 9.3.
- **Merge batch 101 (27 December, GATE-OK at 09:44 UTC): which axioms leave exactly the EMPO paper's
  capability in rounds.** (1) `roundCapability_form_iff` (`Trial/Power/RoundCapabilityForms.lean`):
  the axioms (C1a) to (C6a) hold if and only if the capability has the form `F (E f(C(s′)))` of the
  first theorem; so far only one direction was proved. (2) `roundCapability_iff`
  (`Trial/Power/RoundCapability.lean`): (C2a), (C3), (C6a), failure scaling (CF) and a fixed factor
  for a sure step (CDs) hold if and only if the capability is the mean of `γ ^ τ` for some `γ`
  between 0 and 1. With (CF), the axiom (CDs) says the same as the timing of risk (CR) and
  consistent delay (CD) together. No axiom on continuity or on better chances is needed. (3)
  `RoundCapabilityNeeded.lean`: for each of these axioms a capability that meets all others. (4)
  `roundCapability_factors_iff`: with chances that only multiply within one step (CM) in place of
  (CF), and with (C1a) to (C6a), exactly the capabilities `(E κ ^ τ) ^ σ` are left. In the sum over
  the goals `σ` and `ζ` occur only as their product (`powerCap_rpow`), so no axiom that speaks only
  of the power of persons, or of the levels above, can tell them apart. This answers the user's
  question and conjecture of 3 December (`notes/power-axiomatics.md`, Section 2).
- **Merge batch 102 (27 December, GATE-OK at 10:12 UTC): the least loss with a record for many
  persons, and capability in rounds without consistent delay.** (1) `Ledger.loss_many`
  (`Trial/Rules/LedgerMany.lean`): whatever way to help the robot follows, if it draws no lot, for
  `N ≥ 2` persons and `n ≥ ⌊log₂ N⌋` there is a play of at most `n` choices after which somebody has
  got at least `G √(n ⌊log₂ N⌋) / 10` less than what is due. Together with `ledger_loss` (at most `G
  √(n ln N / 2)`) the order of the least loss is known; only the constant is open. With at least `2
  ^ n` persons the loss can be `n G / 2` (`loss_crowd`). (2) `roundCapability_lag_iff`
  (`Trial/Power/RoundCapabilityDelay.lean`): without the axiom on consistent delay (CD) the other
  axioms leave exactly the capabilities `E[γ β ^ (τ − 1)]` with `0 < γ < 1` and `0 < β ≤ 1`, if no
  capability may be negative (CN); without (CN) negative ones are left, too (`sign_needed`). The
  remark by hand of batch 101 had missed this. (3) `RoundCapability.lean` and
  `RoundCapabilityNeeded.lean` have more general lemmas (`RoundCap.mean`, `SmallWorth`, `lagCap`).
- **Merge batch 103 (27 December, GATE-OK at 10:42 UTC): the least bounds for the errors of a
  roughly right model, for all `η > 0`.** Two hierarchies have the same chances and times, their
  values at the edge differ by at most `ε₀` bits, and the robot follows the rule of the published
  note in both. (1) `Rough.errors_grow` (`Trial/Rules/RoughGrowsLevel.lean`): with `n` moves left
  the long-term level can differ by as much as one likes below `(1 + 2β/η)^n ε₀` bits, and the
  power, in the same situation, by as much as one likes below `(1 + η((1 + 2β/η)^n − 1)) ε₀` bits.
  The example uses that the rule leaves out how long a move takes. (2) `Rough.near_power`
  (`Trial/Rules/RoughGrowsLeast.lean`): a sharper bound for the power from above. (3)
  `Rough.bounds_iff`: with `g = 1 + 2β max(1, 1/η)` the least bounds are `g^n ε₀` for the long-term
  level and `(1 + min(1, η)(g^n − 1)) ε₀` for the power, for all positive numbers of the metric.
  Note: `notes/weighted-metric.md`, Section 7.4; open points in Section 8 (moves that all take
  equally long, chances and times that are wrong, too).
- **Merge batch 104 (27 December, GATE-OK at 11:09 UTC): the least bounds for the errors of a
  roughly right model if all moves of a situation take equally long.** The setting is that of batch
  103, with this condition in addition (`Rough.EvenMoves`), as in a model with time steps. (1)
  `Rough.near_even` (`Trial/Rules/RoughEven.lean`): with `n` moves left and `g = max(1 + 2β, 2β/η −
  1)` the long-term levels differ by at most `g^n ε₀` bits and the powers by at most `(1 + 2β/(g −
  1)·(g^n − 1)) ε₀` bits. (2) `Rough.copies_grow` (`Trial/Rules/RoughEvenGrows.lean`): for `η < β`
  errors can come as close as one likes to these numbers with `g = 2β/η − 1`; the robot has many
  actions that do the same. (3) `Rough.evenBounds_iff`: so these are the least bounds, for all
  positive numbers of the metric and robots with any number of actions; for `β ≤ η(1 + β)` they are
  `(1 + 2β)^n ε₀`, and two actions are enough (`Rough.evenBounds_two`). `Rough.error_grows` now says
  that all its moves take the time 1. (4) `notes/weighted-metric.md`, Section 7.4, has the result
  with its reason and the example; Section 8 the open points.
- **Merge batch 105 (27 December, GATE-OK at 11:31 UTC): the least bounds for the errors of a
  roughly right model if the robot does the same in both models.** Chances and times of each move
  are wrong by at most `ε` bits, the values at the edge by at most `ε₀` bits, and `n ≥ 1` moves are
  left. (1) `Rough.near_lasting` (`Trial/Rules/RoughFixed.lean`): the long-term levels differ by at
  most `ε₀ + max(n + 1/η, 1 + n/η) ε` bits; `near_fixed` had `(1 + 1/η)(ε₀ + n ε)`. (2)
  `Rough.fixedBounds_iff` (`Trial/Rules/RoughFixedGrows.lean`): this bound and `ε₀ + n ε` for the
  powers are the least ones, for all positive numbers of the metric, already with one person, one
  model and a robot with a single action. (3) `Rough.misplaced_open`: over more than one move no
  bound depends only on how much chance is in the wrong place. The note (`notes/weighted-metric.md`,
  Section 7.4) said (2) for the powers and (3) by hand. An independent comparison of the newest
  claims of the paper draft with Lean found one outdated sentence in the header of
  `RoughGrowsFactor.lean` and two unclear ones in the note; they are corrected here.
- **Merge batch 106 (27 December, GATE-OK at 11:44 UTC): how much averaged chances can hide.** One
  of `k` equally likely models holds, and a person's power is computed from the chances averaged
  over the models. For `ζ ≥ 1` it is then at most `(1 − 1/ζ) log₂ k` bits less than the power that
  belongs to the mean of the counts (`Uncertain.even_models_bits`). `Uncertain.even_models_least`
  (`Trial/Power/UncertainLeast.lean`): this is the least bound that depends only on `ζ` and `k`.
  `Uncertain.look_pays_four`: the example with four models in which a look makes up for a loss. The
  note (`notes/weighted-metric.md`, Section 7.2) said the second one by hand.
- **Merge batch 107 (27 December, GATE-OK at 11:55 UTC): two statements that were by hand so far.**
  (1) `Trial/AxiomPool/OthersCount.lean`: a person moves at the same time as all others, several
  times in a row, and each path counts with its sure chance. The count of the paths with volumes and
  discounting is found move by move (`Contest.count_move`), and it does not fall if the others have
  fewer options (`Contest.count_fewer`). So with sure chances no new option of the robot raises the
  power of a person or of all (`Contest.everybody_fewer`). (2) `Trial/GoalFree/LowPowerLots.lean`:
  for the metrics of an order below 0 the draw of a lot that is seen raises power on average, in
  bits, unless all results are worth the same (`GoalFree.seen_lot_raises`). Notes:
  `notes/weighted-metric.md`, Section 7.3; `notes/goal-free.md`, "Orders below 0".
- **Merge batch 108 (27 December, GATE-OK at 12:12 UTC): better bounds for a robot that follows the
  rule in a model with wrong chances and times.** Two hierarchies of models are close to each other:
  chances and times of each move are off by at most `ε` bits, and the values at the edge by at most
  `ε₀` bits. In each of them the robot follows the rule of the published note. `Rough.near_both`
  (`Trial/Rules/RoughBoth.lean`) bounds the errors of `P` and `L` by two numbers that are found move
  by move (`Rough.ruleP`, `Rough.ruleL`). In closed form (`Rough.rule_slow` for `η ≥ 1`,
  `Rough.rule_fast` for `η ≤ 1`) the part with `ε` grows like `λ^n`, with `λ = 1 + 2β max(1, 1/η)`;
  before, it was `n λ^n`. For `ε = 0` and for `β = 0` these are the least bounds. In general this is
  open. Note: `notes/weighted-metric.md`, Section 7.4.
- **Merge batch 109 (27 December, GATE-OK at 12:56 UTC): the bounds for a robot that follows the
  rule in a slightly wrong model are the least ones.** Two hierarchies of models are close to each
  other: chances and times of each move are off by at most `ε` bits, and the values at the edge by
  at most `ε₀` bits. In each of them the robot follows the rule of the published note.
  `Rough.near_both` (batch 108) bounds the errors of `P` and `L` by `Rough.ruleP` and `Rough.ruleL`.
  `Rough.bothBounds_iff` (`Trial/Rules/RoughBothLeast.lean`): no smaller bounds hold, for all `ε ≥
  0` and `ε₀ ≥ 0` and all positive numbers of the metric. One pair of hierarchies comes as close to
  them as one likes, for every number of moves (`Rough.both_grow`). Its situations are finite trees
  (`Trial/Rules/RoughTrees.lean`), with one person, one model and a robot with two actions. Note:
  `notes/weighted-metric.md`, Section 7.4.
- **Merge batch 110 (27 December, GATE-OK at 13:16 UTC): the factor in the bound for the loss with a
  record is the least one.** Help for several persons that keeps a record of what was due to each of
  them and of what each has got: `Ledger.ledger_loss` says that without drawing a lot nobody has to
  lose more than `G √(n ln N / 2)` in `n` choices, for `N` persons and gains between 0 and `G`.
  `Ledger.loss_log` (`Trial/Rules/LedgerSharp.lean`): for every way to help without a lot and at
  least 8 persons there is a play of `n` choices in which somebody loses at least `G √(n ln N / 2)
  (1 − 5/√(2 ln N) − 2 ln N / n)`. So a bound `c G √(n ln N)` can be promised for all `N ≥ 2` and `n
  ≥ 1` if and only if `c ≥ √(1/2)` (`Ledger.least_factor`). Note: `notes/proposed-rule.md`, Section
  9.3. For a fixed number of persons, for example two, the least loss is open (Section 10).
- **Merge batch 111 (27 December, GATE-OK at 13:47 UTC): remarks that were only calculated by hand,
  now in Lean.** `Trial/Rules/PrincipalsTurnsAll.lean`: a robot that draws a list of persons before
  the play, and one that draws the next person after each choice from those helped so far, follow
  the same rules (`Course.follow_eq_turns`, `Course.turns_eq_follow`).
  `Trial/Power/RemarksLevels.lean`: small facts about the closed formulas, such as changes of the
  unit (`Remarks.levelP_units`), the limit of a large exponent (`Remarks.levelL_tendsto`), how much
  more for each of two persons is worth one bit more for one of them (`Remarks.evenGain_iff`), and
  the numbers of an example (`Remarks.halls_one`, `Remarks.halls_two`).
  `Trial/GoalFree/HitOrMiss.lean`: 1024 plans that mostly fail, with the values of all metrics of
  the family from the axioms alone (`GoalFree.hitOrMiss_numbers`). Notes: `notes/proposed-rule.md`
  Section 9.3, `notes/weighted-metric.md` Section 7, `notes/goal-free.md` Section 9.
- **Merge batch 112 (27 December, GATE-OK at 21:20 UTC): examples and remarks of three notes and of
  the paper that were only calculated by hand, now in Lean.** Goals: two ways to count where chance
  decides, single states as goals, the numbers of an example (`Trial/GoalFree/RemarksPlans.lean`);
  infinite power on wide prospects (`RemarksWide.lean`); and zero-error power, the number of plans
  whose outcomes do not overlap, which meets five axioms of the goal-free note but not the one on
  seen lots (`SeparatePlans.lean`, `seenLot_not_implied`). Power: two doors in two models, and what
  has been seen as the situation (`Trial/Power/RemarksUncertain.lean`); copies of goals, and a
  discounted sum of powers (`RemarksGames.lean`); beliefs after a waypoint and about new options of
  others (`RemarksBeliefs.lean`); two persons who change places
  (`Trial/AxiomPool/RemarksLives.lean`); and `RoundCapabilityDelay.lean` now has its example for all
  discounts and lags (`turned_lag`). The robot's rule: a gate and a child, two overseers one at a
  time, one sum over the persons (`Trial/Rules/RemarksRules.lean`); a hand-over with a random
  result, any weight of the present in `V_L` (`RemarksHier.lean`); a door, a corridor and a guess,
  and places where no action keeps everything (`RemarksWays.lean`); one lot before any rule for one
  person, two draws after a hint, a level that depends on the path (`RemarksLots.lean`); help in
  rounds and on a hierarchy, a robot that stays in a room for ever (`RemarksRounds.lean`).
  `notes/goal-free.md` and `notes/weighted-metric.md` have no mark "by hand" any more,
  `notes/proposed-rule.md` has one (that finitely many actions on each menu suffice), and the paper
  has none.
- **Merge batch 113 (27 December, GATE-OK at 21:56 UTC): rules of choice need fewer axioms, and
  fixed points on finite menus.** For rules on data of any type and at least three actions, that the
  names of the actions do not matter (D2) follows from Luce's axiom and an axiom on order
  (`SafeAgents/Power/DecisionNames.lean`: `names_of_same`, `names_of_order`, `names_of_strict`,
  `luceForm_named`). So the characterisations of the power law, the exponential rule and the rules
  on laws of long-term power hold without it, and the four axioms that are left are independent
  (`Trial/Power/DecisionNamesForms.lean`: `powerForm_iff_four`, `certRule_iff_four`,
  `certRule_independent`). If actions may have probability 0, the only further rule on laws takes a
  greatest certainty equivalent, with equal chances (`Trial/Power/CertEquivClosed.lean`, an open
  point of `notes/phase-b-certainty-equivalents.md`). Brouwer's theorem on menus is one file now
  (`SafeAgents/Rules/FixedPoint.lean`); all theorems that used it ask for finitely many actions at
  each state, no longer in all. New for the constrained rules: which axiom the rule with bent levels
  breaks (`bentData_axioms`), a solution of the start version of the scale with the own reference
  (`startScale_own_exists`), and that a decline down to the start value is no shortfall
  (`startRef_no_shortfall`). `notes/constrained-rules.md`, `notes/phase-b-decision-rules.md` and
  `notes/proposed-rule.md` have no mark "by hand" on a claim any more.
- **Merge batch 114 (27 December, GATE-OK at 22:08 UTC): the two ends of the certainty equivalents,
  and their order.** If a higher value on a part of a law only must not lower the equivalent,
  exactly two numbers join the family `m_λ`: the least and the greatest value with a positive
  probability (`certEquiv_closed_iff`, `Trial/Power/CertEquivLimits.lean`), and the rules that read
  laws through them keep their form (`weakCertRule_iff`). At every law with two values `m_λ` falls
  strictly with `λ`, from the greatest to the least value (`certEquiv_strictAnti` and the two
  limits, `Trial/Power/CertEquivOrder.lean`). For `ρ ≠ 1` the present long-term power is no function
  of the next one (`present_of_next_iff`). `notes/phase-b-certainty-equivalents.md` has no open
  point any more; three points of `notes/phase-b-decision-rules.md` that later theorems had settled
  are marked so. The paper's appendix says both things after its theorem on certainty equivalents.
- **Merge batch 115 (27 December, GATE-OK at 23:08 UTC): what a coarse model says about finer
  ones.** The points that the hierarchy files had marked "by hand" are theorems now. A coarse
  waypoint is split into parts with random shares, and each part again
  (`Trial/Power/RefineRandom.lean`): for almost every fine refinement of this kind the refined count
  tends to the coarse one with another unit of volume, `p₀ · splitFactor ζ ν ^ (1/(ζ−1))`
  (`Hierarchy.tendsto_count_micro`), so a coarse count is an approximation and no lower bound. The
  factor is at least 1, and 1 only for shares in proportion to the volumes; for shares from a
  symmetric Dirichlet law it is a quotient of Gamma functions (`splitFactor_gamma`,
  `RefineRandomFactor.lean`). The mean of the refined count has a closed form too
  (`RefineRandomMean.lean`). A count that sees only the events of the coarsest model meets (H1) and
  (H3) as worded; it is another reading of a hierarchy (`axiomH1_rootCount`, `CompoundEvents.lean`).
  `CompoundExamples.lean`: the two readings of a waypoint give 91/50 and 3/2 in one example and
  agree when no two landings can be confused (`Hierarchy.mergedCount_eq_count`); long-term power can
  rise and can fall when a move is refined consistently (`TwoTab.chain_level`, `TwoTab.fork_level`),
  so (H3) has no counterpart for it. `notes/hierarchy-metric.md`, Section 3, and the paper's new
  subsection "When the model is coarse" tell this.
- **Merge batch 116 (27 December, GATE-OK at 23:42 UTC): an example with three levels, two persons
  and two robots.** The user's wish of 27 December (ruling 126); told without Lean in
  `notes/example-ramp.md`. Ada uses a wheelchair, Ben walks; both want to cross a street and take a
  minibus; two delivery robots, each with a parcel for one of them, wait on the kerb ramp or beside
  it. Levels: the day, the way, and the crossing with real time and place
  (`Trial/Power/RampModel.lean`; closed forms in `RampCount.lean`). For all exponents, discount
  rates and values at the evening (`RampOrder.lean`): with one level or two, both robots on the ramp
  is the best joint action; with the crossing and Ada near it is the worst, and exactly one robot on
  the ramp is best; with Ada far away both is best again; if she may miss the minibus even with a
  free ramp, her parcel counts more than Ben's. Robots that decide each for itself
  (`RampRobots.lean`): the ramp is better only below a bound for the forecast, which is smaller than
  one half; there is exactly one forecast that is right for both, and for more and more decided
  robots it goes to that bound, not to 0. `RampNumbers.lean`: one street corner in numbers. New in
  the library: `Power/CompoundRank.lean`, which gets the rank of a hierarchy from numbers of levels
  of its models (an open point of `notes/hierarchy-metric.md`). The numbers of the example settle
  nothing.
- **Merge batch 117 (28 December, GATE-OK at 01:39 UTC): what a coarse model leaves out in time, and
  the whole metric under detail in places.** Batch 115 showed that the count of a coarse model is,
  with a fitted yardstick, the limit of the counts of almost all refinements that add places between
  which nobody can steer. Two questions were left. *Detail in time.* A finer model can record events
  during a stay. Each one adds `e^(−ζ ω_H t)` to the 1 of the stay (`Hierarchy.count_ticks`,
  `Trial/Power/RefineTime.lean`), and no yardstick can stand for that. A term `u(d)` for a stay in
  place of the 1 is compatible with such records exactly if `u(d) = α + λ ∫₀^d e^(−ρt) dt`
  (`stay_event_iff`, `StayLength.lean`); the note has `λ = 0`, a count of time has `α = 0`. If
  events come at the rate `λ`, the mean of the refined count is the count with `1 + λ ∫₀^ℓ e^(−ρt)
  dt`, and for ever denser records the count divided by the rate tends to the count of time, for
  almost every draw (`RefineTimeRandom.lean`). So one number carries the assumption about missing
  events, as `p₀` carries the one about missing places. An example in which it reverses an order
  (`RefineTimeExample.lean`): two rooms of a museum now or three in an hour; the coarse count
  prefers to wait for every `ζ` and `p₀`, and more than four missing events an hour reverse this.
  *The whole metric.* For random detail in places the limit holds for the powers `P` and `L` as
  well, for the values of the robot's actions and for the probabilities of its rule
  (`RefineRandomMetric.lean`). In `notes/hierarchy-metric.md`, Section 3, in the paper draft and in
  the short document on one candidate metric. Results only, no choice of a version.
- **Merge batch 118 (28 December, GATE-OK at 02:11 UTC): long-term power when events are recorded
  during the stays.** The candidate metric gives a whole stay the power at its beginning. Batch 117
  had shown that ever denser records of events lead from the count to a count of time; now the
  higher levels. *Closed form.* After the `k`-th recorded event of a stay `e^(ρtₖ) (V − ∑_{j<k}
  e^(−ρtⱼ))` lies ahead of a person, for the count `V` at the beginning and `ρ = ζ ω_H`
  (`Hierarchy.count_ticks_label`), and `V_L` adds up the lack of power part by part
  (`RefineTimeLow.lean`, `RefineTimeMetric.lean`). *Limit.* For ever denser records whose events are
  evenly spread in the limit, the powers `P` and `L`, less the term `(1/ζ) log₂ λ` for the rate `λ`
  of the records, tend to those of a metric in continuous time, and the soft rule tends to the soft
  rule of that metric (`tendsto_metricP_dense`, `tendsto_metricL_dense`, `tendsto_metricPi_dense`;
  `RefineTimeDense.lean`, `RefineTimeRule.lean`). In this metric a stay adds `∫₀^ℓ e^(−ω_r τ) 2^(−η
  P(τ)) dτ` to `V_L`: long-term power follows the power through every stay. Independent events at
  random times give such records for almost every draw (`EventSpreadRandom.lean`). *Does it matter?*
  For a stay that adds `α + λ ∫₀^ℓ e^(−ρt) dt`, following the power in place of holding it changes
  `L` by at most `(1/ζ) log₂ (1/(1 − δ))` bits downwards, if the unrecorded events of a stay are at
  most the share `δ` of what lies ahead, and by at most `ω_H ℓ'/ln 2` bits upwards, if no stay is
  longer than `ℓ'` (`rateL_bounds`, `RefineTimeHeld.lean`); for the published count only the second
  can happen (`metricL_bounds`). So models with short stays may hold the power. In
  `notes/hierarchy-metric.md`, Section 3. Results only, no choice of a version.
- **Merge batch 119 (28 December, GATE-OK at 02:36 UTC): errors of single steps, and what a model
  leaves out.** Before, the notes covered models whose chances and times are wrong by a small
  factor. A model can also have wrong volumes, lack waypoints that people have, or put chance in the
  wrong place. *Steps add up* (`Trial/Rules/RoughSteps.lean`). Put the values of one hierarchy into
  the one-step formulas of the other. If in every situation this changes each `I_h` by at most `εV`
  and `L` by at most `εL` bits, and the edge is off by `ε₀`, then with `n ≥ 1` moves left and the
  same behaviour of the robot `I_h` and `P` are right up to `ε₀ + n εV` bits, `L` up to `ε₀ + εV +
  εL + (n − 1) max(εV, εL)` (`steps_fixed`); with the soft rule in each hierarchy all three up to
  `λ^n (ε₀ + n (εV + εL))`, `λ = 1 + 2β max(1, 1/η)` (`steps_rule`). *What a step costs*
  (`RoughMissing.lean`), with `b = log₂ (1/(1 − δ))`: volumes right up to `2^d` cost `|1 − ζ| d/ζ`
  bits; waypoints that make up at most the share `δ` of the count `b/ζ`; misplaced chance that alone
  would give at most the count `δ^ζ V` (`ζ ≥ 1`) or `δ V` (`ζ ≤ 1`) costs `b/min(ζ, 1)`. *Least
  bounds* (`RoughMissingLeast.lean`): over `n` moves `n b/ζ` and `n b/min(ζ, 1)` cannot be improved,
  for all positive numbers of the metric (`missingBound_iff`, `misplacedBound_iff`; a corridor with
  two doors in every hall). *Direction:* a model that only lacks waypoints shows too little power,
  for everybody, for all together and in the long run (`lacking_fixed`): with `ζ = 2`, ten moves and
  a tenth missing in each, by at most 0.76 bits. In `notes/weighted-metric.md`, Section 7.4. Results
  only, no choice of a version.
- **Merge batch 120 (28 December, GATE-OK at 02:54 UTC): what a model knows about the place where it
  was entered.** *Nothing, in an ordinary hierarchy* (`Trial/Rules/ClosedSits.lean`,
  `FinestState.lean`). An exit draws the state of the model above anew, by a law that reads the exit
  only. So in proper situations of a tree of models the power of each person, long-term power and
  the soft rule depend only on the state of the finest model (`OpenHier.finest_state`): one number
  for each state of each model is enough, and the work to compute the metric grows with the sum of
  the sizes of the models, not with their product. Hand-overs and moves lead from proper situations
  to proper ones (`closed_isSit`). *The soft rule is its own forecast:* the note computes the metric
  from laws under the robot's rule, and there is exactly one forecast for each state of each model
  that the rule gives back (`own_forecast`, `own_forecast_iff`). *If the place is to matter*
  (`ChainHier.lean`, `ChainHierExample.lean`): one detailed model, such as a ride in a lift, is of
  use in many places, and what comes next depends on where it was entered. Ordinary hierarchies with
  one model of the ride cannot say this (`exit_forgets`, `ride_not_open`). In a `ChainHier` every
  law may read the chain above a model; the metric obeys the same formulas, exactly one behaviour
  fits the soft rule (`ChainHier.consistent_exactly_one`), and all this is an ordinary hierarchy
  with a copy of each model for each chain above it (`copies`). In `notes/hierarchy-metric.md`,
  Section 4; two points of its Section 5 are settled. Results only, no choice of a version.
- **Merge batch 121 (28 December, GATE-OK at 03:09 UTC): births and deaths over time with a critical
  level, for all exponents.** Until now there were lists of axioms only for `η = ξ`. *Any sign*
  (`Trial/Power/BirthsSigned.lean`): with a critical level `c` a group has a loss `x = ∑ ω (2^(−ξ I)
  − 2^(−ξ c))` of either sign; the three demands *absent*, *death* and *own values* leave the same
  rules on who counts as before, for any function of the group that is added up over time. *The
  form* (`BirthsLevelForm.lean`, `BirthsLevelLists.lean`): if copies of all humans change no
  comparison, the long-term value adds up `x^r` for a shortfall and `−b |x|^r` for a surplus, with
  two free numbers, `η = r ξ` and `b > 0` (`level_all_iff`, `level_there_iff`, `level_now_iff`,
  `level_not_three`). *Near the level* small changes count for nothing in the first order if `η > ξ`
  and more than in any proportion if `η < ξ` (`level_near`); they count in proportion, and gains as
  losses do, exactly if `η = ξ` and `b = 1` (`level_small_iff`). *The soft rule:* if it reads only
  the long-term losses and copies change nothing, the robot sees only on which side of the level an
  action leads (`weigh_copies`). In `notes/weighted-metric.md`, Section 6.1. Results only, no choice
  of a version.
- **Merge batch 122 (28 December, GATE-OK at 03:22 UTC): the robot's rule where persons are born or
  die** (three files in `Trial/Rules/`). `HierLack.lean`: the soft rule on a hierarchy of models
  with any number in the place of the present lack of power `2^(−η P(u))`; the number may read the
  situation of the evaluation. Exactly one behaviour follows the rule (`OpenHier.Lack.exactly_one`,
  `.exactly_one_by`). `HierBirths.lean`: so this holds for every way to count persons who are born
  or die, also if only those count who live at the time of the evaluation (`births_exactly_one`),
  and with a critical level (`level_exactly_one`); if everybody counts, it is the note's rule
  (`everyone_follows`). What the ways to count do to a robot that can bring about a death or a
  birth, for all parameters: `fate_everybody`, `fate_there`, `fate_level`, `fate_mean`, `fate_now`.
  `BirthsCopies.lean`: the soft rules that go with a critical level: if copies of all persons and a
  common lack change no odds, an action has the weight `2^(−β x/N^r)`, with the expected long-term
  lack `x` and the number `N` of those who live now (`weigh_level_iff`); none of them keeps the odds
  if unaffected persons are added (`weigh_unaffected`); exactly one behaviour follows the rule on a
  hierarchy, and copies do not change it (`per_head_exactly_one`, `per_head_copies`). In
  `notes/weighted-metric.md`, Section 6.1. Results only, no choice of a version.
- **Merge batch 123 (28 December, GATE-OK at 04:03 UTC): long-term power if events come at random at
  a finite rate** (three files in `Trial/Power/`; the point that the short document listed as
  "without a theorem yet"). `LackMean.lean`: the mean lack of power for random counts is at least
  the lack of power of the mean counts (`lowWeight_le_mean`), and at most by a bound times the mean
  square error greater (`mean_lowWeight_le`). `RefineTimeMean.lean`: whoever records more events
  never finds less long-term power, for every record (`metricL_le_ticks`); the mean over all records
  lies between the coarse model and the formula with the mean count (`levelL_mean_mem`), and these
  two are near each other if few events are missing (`rateL_le_metricL`). `RefineTimeSpread.lean`:
  for a given number of events in every stay, at times that are independent in pairs, the formula is
  above the mean by at most `(θ + 1) (1 − δ)^(−(θ+3)) / (ζ λ ℓ₀ ln 2) + 2 ω_H ℓ'/ln 2` bits, with `θ
  = max(ξ, η)/ζ`, so the first part falls like one over the rate (`rateL_le_mean`,
  `rateL_le_mean_rate`). Lemmas were added to `RefineTimeHeld.lean` and `RefineTimeRandom.lean`;
  their statements are as before. In `notes/hierarchy-metric.md`, Section 3. Open: a random number
  of events, as in a Poisson process.
- **Merge batch 124 (28 December, GATE-OK at 04:21 UTC): long-term power if events come as in a
  Poisson process** (three files in `Trial/Power/`). `LackHarmonic.lean`: for exponents `ξ, η ≤ ζ`
  the mean lack of power is at most the lack of power of the harmonic means of the counts, whatever
  their law is (`mean_lowWeight_le_harmonic`). `PoissonEvents.lean`: for the number `B` of the
  events that are still to come at a time of a stay the mean of `1/(1 + B)` is at most one over the
  mean of `B`, for a Poisson process and for a given number of independent times (`ComesRegularly`,
  `comesRegularly_poisson`, `comesRegularly_fixed`). `RefineTimePoisson.lean`: from this alone, with
  nothing asked of different stays together, the formula with the mean count is above the mean over
  all records by at most `(1/ζ) log₂(1 + 1/(λ ℓ₀) + 2/R) + 2 ω_H ℓ'/ln 2` bits, with the count `R`
  beyond every stay (`rateL_le_mean_regular`), so always by at most `(1/ζ) log₂(3 + 1/(λ ℓ₀))` plus
  the second part (`rateL_le_mean_always`), and with the share `δ` of the present stay by `(1/ζ)
  log₂(1 + (1 + δ)/((1 − δ) λ ℓ₀))` plus the second part (`rateL_le_mean_share`).
  `RefineTimeSpread.lean` now has its general steps for random numbers of events; the statements of
  batch 123 are as before, but `ae_stayCount_mono`, `le_left_draw` and `rate_le_full` say more. In
  `notes/hierarchy-metric.md`, Section 3. Open: the same for `ξ > ζ` or `η > ζ`.
- **Merge batch 125 (28 December, GATE-OK at 04:36 UTC): every hierarchy is one model, and many
  missing events** (two files in `Trial/Power/`). `OneModel.lean`: a hierarchy can be read as one
  model (`Hierarchy.asOne`). Its states are pairs of the situation in which the last move landed and
  the settled one after the hand-overs; volumes and chances get the factor of the hand-over. At
  every settled situation it has the same counts, `P`, `V_L`, `L`, values of the robot's actions and
  soft rule (`asOne_metric`). So theorems on single models hold for hierarchies, and the count of a
  hierarchy is a sum over its goals (`metricV_eq_sum_goals`), which was open in Section 5 of
  `notes/hierarchy-metric.md`. `RefineTimeManyEvents.lean`: the formula with the rate `λ` of missing
  events, less `(1/ζ) log₂ λ`, is never below the metric in continuous time and above it by at most
  `(1/ζ) log₂(1 + α/((1 − δ) λ d₀))` bits (`rateL_mem_time`); this was marked "by hand" in Section
  3.
- **Merge batch 126 (28 December, GATE-OK at 05:12 UTC): the metric on a continuum of states, as the
  limit on ever finer grids** (six files in `Trial/Power/`). `WideModel.lean`: the metric for a
  model whose states fill a continuum. Nobody can aim at one exact place, so landings have
  densities, and the sums over the next states become integrals (`wideV_move`). `WideGrid.lean`: the
  finite model that a grid of cells gives. `WideGridLimit.lean`, `WideGridLow.lean`: on ever finer
  grids `V_h`, `I_h`, `P`, `V_L` and `L` tend to the numbers of the continuum, uniformly in the
  state, and so do the values of the robot's actions and its soft rule where the model goes on
  (`tendsto_gridV`, `tendsto_gridP`, `tendsto_gridL`, `tendsto_gridQ`, `tendsto_gridPi`). So a grid
  is an approximation, and not a lower bound; what makes the metric independent of the grid is the
  limit to the precision with which people can aim. `GridTools.lean`: sums over cells and integrals.
  `WideSteer.lean`: an example in closed form, steering along a closed track (`steer_count`). Text:
  `notes/weighted-metric.md`, Section 7.5; this settles the second half of the first open point in
  Section 8 there.
- **Merge batch 127 (28 December, GATE-OK at 06:35 UTC): a robot that follows the soft rule of its
  own metric on a continuum of states** (five new files in `Trial/Power/`). What a person can reach
  depends on what the robot is going to do, and the robot's soft rule reads the metric.
  `WideLoop.lean`: on a continuum exactly one behaviour of the robot is the soft rule of the metric
  that it makes, on the states where the model goes on (`exists_follows`, `follows_unique`), and the
  same holds on every grid that keeps the rank (`exists_followsOn`, `followsOn_unique`).
  `WideLoopLimit.lean`, `WideOwnRule.lean`: on ever finer grids these behaviours tend to the one on
  the continuum, uniformly in the states where the model goes on, and so do their metrics
  (`tendsto_follows`, `tendsto_follows_V` to `_L`; in one sentence `exists_tendsto_follows`); the
  behaviour on the continuum is continuous outside of the closure of the states where the model ends
  (`continuousAt_follows`). `GridDens.lean`: what a small cell adds per volume, for all parameters
  at once. `WideKeep.lean`: an example, a person who drives while the robot can keep the steering in
  order (`keep_last`, `keep_more`). In the files of batch 126 the equations now need only conditions
  at each single state (`WideModel.Fits`). Only for the note's form of the rule; the form whose
  value counts the present stay is open on a continuum. Text: `notes/weighted-metric.md`, Section
  7.5.
- **Merge batch 128 (28 December, GATE-OK at 07:08 UTC): how near the metric on a grid is to that on
  a continuum of states** (three new files in `Trial/Power/`). What counts is how many bits the data
  vary by within a cell (`WideModel.Varies`): `a` and `s` the density of what people can reach, with
  the landing and with the start, `b` the robot's actions and their outcomes, `t` the durations.
  `WideError.lean`: if the robot's behaviour is given and at most `n` moves are left, the powers of
  the persons and of all are off by at most `n (a + s)` bits, long-term power by at most `n (a + s +
  (b + 2t)/η)` bits, and each probability of the soft rule by a factor of at most `2β` times as many
  bits (`gridI_error`, `gridP_error`, `gridL_error`, `gridPi_upto`). `WideOwnError.lean`: if the
  robot follows the soft rule of its own metric, all of them are off by at most `S (λ + λ² + … +
  λ^n)` bits with `λ = 1 + 2β max(1, 1/η)` and `S = a + s + (λ b + 2t)/η` (`follows_I_error`,
  `follows_P_error`, `follows_L_error`, `follows_error`); `λ` is the factor that `near_rule_sharp`
  has for two hierarchies with slightly different data. Both bounds are proportional to the size of
  the cells if the logarithms of the data have bounded slopes (`varies_of_dist`).
  `WideSteerError.lean`: the example of the closed track, with numbers (at most 0.1 bits for each
  move with 100 cells). Not covered: densities that are 0 in a part of a cell. Text:
  `notes/weighted-metric.md`, Section 7.5.
- **Merge batch 129 (28 December, GATE-OK at 08:16 UTC): a continuum of states at any level of a
  hierarchy** (three new files in `Trial/Power/`, and a more general form of the 14 files of batches
  126 to 128). Before, the landing was the next state and all volumes were the same, so a hierarchy
  could have a continuum at its finest level only. Now a landing `y` leads to a state `next x y`
  that can keep parts of `x`, and the volumes `vol x` may depend on the state, as the probabilities
  of random hand-overs do. `VolumeShares.lean`: the conditions on this (`WideGrid.Steady`,
  `WideGrid.Lands`) and the limits of the integrals. All theorems of batches 126 and 127 hold in
  this form, on grids where a landing and the point of its cell lead to states with the same rank
  (`Keeps`; true for fine grids: `eventually_keeps`). The bounds of batch 128 are proved for near
  states instead of equal ones, contain the volumes (`v` bits) and the values at the end (`e` bits),
  and one of them is better: with at most `n` moves left `e + n (a + s + v/ζ)` bits for the powers
  now, `e + n (a + s + v/ζ + (b + v + 2t)/η)` for long-term power, and `S (1 + λ + … + λ^(n−1)) +
  λ^n e` with `S = a + s + v/ζ + (λ (b + v) + 2t)/η` if the robot follows its own rule.
  `WideFix.lean`: given the metric of finite models, the one with integrals is the only one that is
  a limit of those on ever finer grids (`WideModel.grids_fix_metric`), and the same holds for the
  robot's own rule (`WideOpen.grids_fix_rule`). `WideVisit.lean`: an example with two levels, a
  drive and a walk, where the car stays where it is parked during the walk; the count in closed form
  (`visits_count`), what the place of the car is worth (`visits_place`), the error of a grid
  (`visits_error`). Not done: a general definition of hierarchies with a continuum of states; that
  they are models of this kind is argued by hand. Names that are gone: `tendsto_mean_grid`,
  `tendsto_integral_grid`, `continuous_integral_mul`, `exists_rank_lt`, `eventually_rank_eq`,
  `wideV_start`, `wideLow_start`, `wideVL_start`, `rule_start`, `start_shift`, `count_start`,
  `low_start`. Text: `notes/weighted-metric.md`, Section 7.5.
- **Merge batch 130 (28 December, GATE-OK at 09:01 UTC): the rule that assists within limits on a
  continuum of states** (five new files in `Trial/Rules/`; 12 changed files in `Trial/Power/`;
  promised to the user on 28 December). `WideRule.lean`, `WideRuleLimit.lean`: soft rules in general
  that read finitely many means over the next state, the metric, and further numbers found
  backwards. Exactly one behaviour follows such a rule on the continuum and on each grid that keeps
  the rank (`WideRule.exists_follows`, `.follows_unique`, `.exists_followsOn`, `.followsOn_unique`),
  and those on ever finer grids tend to the one on the continuum (`.exists_tendsto_follows`).
  `WideProposal.lean`: the rule of `notes/proposed-rule.md` as a case, with all its equations
  written out (`WideProposal.IsNumbers`, `.score`, `.Obeys`): `.exists_obeys`, `.obeys_unique`,
  `.exists_tendsto_obeys`, `.continuousAt_obeys`; four of the six readings of the contribution to
  harm (least, given, worst, with help). `WideProposalPlay.lean`: over a whole play the expected sum
  of the weighted shortfalls is at most `k·C` (`.losses_le`), the chance of harm at most the least
  one plus `k·C/b_R` (`.harm_least_le`), and the same for the worst that people may do
  (`.harm_worst_le`). `WideProposalExample.lean`: a crate that slides to a shore with a nesting
  ground, the robot's probability in closed form (`.crate_rule`). In the files of batches 126 to 129
  the robot's behaviour may now jump on a border that almost no landing hits (`WideModel.border`,
  `WideOpen.border`); `continuousAt_follows` has a new hypothesis for it. Not done: the own levels
  `r = L(s)`, `m = M(s)`; the readings by risk and by negligence; an error bound for a given grid;
  bounds on the fall of `L` and the rise of `M` over a whole play. Text: `notes/proposed-rule.md`,
  end of Section 8.
- **Merge batch 131 (28 December, GATE-OK at 09:47 UTC): the rule that assists within limits with
  the robot's own present levels as references, on a continuum of states** (seven new files in
  `Trial/Rules/`, one in `Trial/Power/`). In the user's formula `r = L(s)` and `m = M(s)`. These
  depend on what the robot does at `s`, so its probabilities there solve an equation with possibly
  several solutions. The robot takes the one with the greatest `L(s)`, then the least `M(s)`.
  `WideOwnProposal.lean`: the notions (`WideProposal.levelNow`, `.lostNow`, `.ObeysOwn`,
  `.PickedOwn`). `WideOwnPlay.lean`: exactly one behaviour is picked, up to what the robot does
  where the model ends, and it is a measurable function of the state (`.exists_pickedOwn`); for
  every measurable behaviour that obeys the rule, if some action keeps everything in every state,
  the mean of `L` at the end is at least `L(s) − k(s)·C/b_L` (`.ObeysOwn.play_power`), the mean of
  `M` at most `M(s) + k(s)·C/b_S` (`.play_steer`), and the chance of harm is bounded as in batch 130
  (`.play_harm`, `.play_worst`). In general form: `WideOwn.lean`, `WideOwnNumbers.lean`,
  `WideOwnPick.lean` (`WideRule.picksOwn_unique`, `.sound_numbers`, `.exists_picksOwn`). Tools:
  `WidePick.lean` (`Constrained.measurable_picked`: a pick by a list of criteria among the zeros of
  a function), `WideAlong.lean` (`WideOpen.le_along`, `.levelL_mean_le`),
  `Power/WideMeasurable.lean` (the law of the next state is a measurable function of the present
  one). `WideProposalPlay.lean` got four lemmas and a weaker hypothesis in `integrable_next`. Not
  done: whether the behaviours picked on ever finer grids tend to the one on the continuum; the
  readings by risk and by negligence; an error bound for a given grid; the note's rule whose value
  counts the present stay. Text: `notes/proposed-rule.md`, end of Section 8.
- **Merge batch 132 (28 December, GATE-OK at 11:37 UTC): several robots that act at the same time,
  each of which assists within limits** (eight new files in `Trial/Rules/`;
  `notes/proposed-rule.md`, new Section 9.7). `TeamRule.lean`: soft rules for several robots,
  existence for any number of them, exactly one behaviour in turns. `TeamHarm.lean`: three ways to
  count a contribution to harm (by a right forecast of the others, if they help, by an arrangement)
  and what each gives. `TeamExcuse.lean`: harm that no single robot can change excuses everyone
  under the first way. `TeamExamples.lean`: a door, two of three, a ramp, a corridor; the first two
  ways fail somewhere, also both together. `HierTeam.lean`, `HierTeamPlay.lean`: the rule on a
  hierarchy (`Team.exists_obeys`, `.own_picked`) and whole plays: for long-term power and the
  overseer one robot that vouches for each choice is enough (`.play_power`, `.play_steer`); for harm
  also in turns, or if one robot can keep the least chance alone (`.play_harm_turns`,
  `.play_harm_guard`). `HierTeamArranged.lean`: with an arrangement of who does what, all limits
  hold at once for any number of robots, whatever each expects of the others, and exactly one
  behaviour fits (`.careful_le`, `.careful_exactly_one`, `.harm_le_charges`, `.exists_arrangement`).
  `HierTeamTurns.lean`: in turns the rule is that for one robot, and all three ways to count agree.
  Rules for the docstrings: private `drafts/merge-tools/filldoc-rules-132.py`.
- **Merge batch 133 (28 December, GATE-OK at 12:25:20 UTC): population ethics** (seven new files in
  `Trial/Power/`; `notes/population-axioms.md`, by a second session after a question of the user, is
  now in Lean except for its Section 8). `BirthsConflicts.lean`: three conflicts that hold for
  *every* ranking that meets the axioms on groups of equal number: mere addition from a level `b` on
  brings the repugnant conclusion above `b`; so does the axiom against the sadistic conclusion for
  `b > 0`; Arrhenius's two weak conditions exclude each other. One claim of the note was wrong and
  is corrected: general non-extreme priority holds exactly if the order of the mean is not negative
  (`nonExtreme_iff`). `BirthsDemands.lean`, `BirthsDemandsPower.lean`: six further demands, each as
  a condition on the level `c` or on the power `θ` of the number in the divisor; beside others the
  mean has the repugnant conclusion. `BirthsFamilies.lean`: existence independence leaves one real
  number (a level), a common shift with copies leaves one real number (`θ`), only the total has
  both; one axiom of regularity is used, and `BirthsFamiliesNot.lean` shows that every axiom is
  needed. `BirthsRange.lean`: a range of levels as a relation avoids the repugnant and both sadistic
  conclusions, at a price. `BirthsTimeViews.lean`: the asymmetry of births as a fourth rule on who
  counts over time, and the rule by which those count who will live whatever the robot does. Rules
  for the docstrings: private `drafts/merge-tools/filldoc-rules-133.py`.
- **Merge batch 134 (28 December, GATE-OK at 13:12 UTC): the example with three levels, with
  limits** (`Trial/Power/RampTeam.lean`, `Trial/Power/RampLimits.lean`; `notes/example-ramp.md`, new
  Section 7). The two robots at the kerb ramp now each have a principal of their own and the rule
  that assists within limits, on the day, the way and the crossing with its continuum. After the
  choice everything is settled, so the rule comes down to one choice of two robots (`waits_eq`). One
  robot on the ramp does no harm, two can cost Ada her minibus. A limit on the contribution to that
  harm holds nobody back if a robot is charged only for what all together could not prevent any more
  (`joined_waits`); with right forecasts it works, but strong limits leave at least three behaviours
  (`now_waits`, `now_several`, with the new general lemma `TeamRule.exists_follows_at`), weak ones
  exactly one (`now_unique`); with an arrangement that only one robot may wait there, each robot has
  a probability of its own (`arranged_waits`), and the limits on power, on the overseer's control
  and on harm hold at once, each of them being enough near the ramp (`only_waits`, `near_limits`).
  In a model without the crossing all three together hold nobody back (`blind_limits`). Numbers for
  12 m: `corner_waits`. Rules for the docstrings: private `drafts/merge-tools/filldoc-rules-134.py`.
- **Merge batch 135 (28 December, GATE-OK at 14:03 UTC): what a robot's limits promise if its model
  is only roughly right.** Four files in `Trial/Rules/`; note: `notes/proposed-rule.md`, Section
  9.8. *World* (`RoughWorld.lean`): what really happens may depend on the whole past; the model
  misplaces at most the chance `δ` in each step (`World.Near`), or no chance in the world is more
  than `2^e` times the one in the model (`World.Upto`). *One robot* (`RoughLimits.lean`): over `n`
  steps each bound gets the extra term `1 − (1 − δ)^n` times the range (`KeepsLimits.harm_world`,
  `.power_world`, `.steer_world`); with factors the bound on harm is multiplied by `2^(n e)` and
  long-term power loses `n e/η` more (`.harm_world_upto`, `.power_world_upto`); nobody else, also
  not with full knowledge, does less harm by more than `k C/b + 2 (1 − (1 − δ)^n)`
  (`.harm_against`); no error at all for a robot that prepares for the worst of several models of
  which one is right in each step (`.harm_worst_world`). *Several robots* (`RoughTeam.lean`): a
  wrong forecast of each other is a wrong model, the errors add up (`Team.close_of_forecasts`,
  `.harm_forecast`); with different models and an arrangement exactly one behaviour fits
  (`.carefulBy_exactly_one`), with common tables of risks the errors grow with the number of steps
  (`.harm_tables`), with own tables only the bound has its square (`.harm_own_tables`). *Example*
  (`RoughTables.lean`, namespace `Pile`): two robots stack crates; with own tables only the harm
  comes almost surely, however small the errors and however strong the limits are
  (`own_tables_fail`), with both tables it does not (`common_tables_help`); the term `1 − (1 − δ)^n`
  is attained (`error_attained`).
- **Merge batch 136 (28 December, GATE-OK at 14:36 UTC): births and deaths on a hierarchy under
  three more views on who counts.** Two files in `Trial/Rules/`; notes: `notes/weighted-metric.md`,
  Section 6.1 ("Three more views", with a table), and `notes/population-axioms.md`, Sections 6 and
  8. `HierViews.lean`: every way to count with a term for each player, which may read the situation
  of the decision, has exactly one behaviour (`OpenHier.term_exactly_one`); the necessitarian view
  in degrees (`surelyLives`, the least chance over all behaviours of the robot that a player lives
  at some time; `surelyLives_least`, `lives_eq_one_iff`); one choice between two courses of events
  (`choice`): what a robot does about a death, a birth, the power of somebody who is born in any
  case, and the choice between two persons one of whom is born, under the asymmetry (`asym_fork`,
  `asym_either`), the necessitarian view (`sure_fork`, `sure_either`) and the older rules
  (`older_fork`, `older_either`, `mean_same`, `level_same`).
  `HierActual.lean`: the actualist view, where those count who will
  in fact live; the behaviour stands on both sides of the rule. Some behaviour fits
  (`fitsActual_exists`, by Brouwer's theorem; the general tool is `StepRule.follows_through`), and
  there can be several: if either one person will be born or another one, both choices justify
  themselves (`actual_either`).
- **Merge batch 137 (28 December, GATE-OK at 15:21 UTC): several robots that bear little on one
  another, and errors of the model that do not all go in the same direction.** Four files in
  `Trial/Rules/`; note: `notes/proposed-rule.md`, Sections 9.7 and 9.8. `TeamWeak.lean`: a soft
  choice moves by at most a quarter of what the scores move against each other (`soft_apart`); if
  what each robot can move for robot `i`, times the strengths, adds up to less than 4, or with
  weights, only one list of choices fits (`once_unique`); if each robot answers to earlier ones
  only, this always holds (`weak_of_order`); harm by the forecast alone (`once_unique_given`).
  `HierTeamWeak.lean`: then exactly one behaviour of all robots fits on every hierarchy
  (`Team.obeys_exactly_one_of_weak`), with the numbers for each part of the score (`Links`,
  `Team.Linked`, `Team.linked_…`). The number 4 is sharp (`Ramp.four_is_sharp` in
  `Trial/Power/RampLimits.lean`). `RoughForecast.lean`: if it is not known which world holds, what
  happens on average is what happens in the world of the forecasts by Bayes' rule
  (`Events.mean_endIn`), so only the errors against the forecast count (`KeepsLimits.harm_unknown`).
  `RoughApart.lean`: errors of different steps that have nothing to do with each other, right on
  average: all three limits hold on average without an error term (`KeepsLimits.harm_apart`,
  `.power_apart`, `.steer_apart`), and a single world is typically off by `√n δ` and not by `n δ`
  (`Events.Apart.square_drawn`, `KeepsLimits.harm_apart_rare`); if the errors hang together, being
  right on average in each step is not enough (`TwoBridges.together`).
- **Merge batch 138 (28 December, GATE-OK at 17:06 UTC): the rule within limits with promises for
  any number of choices.** Six files in `Trial/Rules/`; note: `notes/proposed-rule.md`, Section 9.9.
  With constant strengths the bounds on a whole play grow with the number of choices, and this
  cannot be avoided: in `HierAccountNeeded.lean` a robot does errands past a vase, and a promise for
  any number of errands exists only if the strengths grow so fast that the sum of their inverses is
  finite (`Vase.no_promise`, `Vase.price`; `OpenHier.counted_promise`). `HierMemory.lean`: a robot
  with a memory outside the model, and an account that it keeps there (`KeepsAccount.endMem_le`,
  with a model that is only roughly right `.endMem_le_near`, whatever people do `.play_le`).
  `HierAccount.lean`: an *allowance* for each limit; the strength is a constant divided by what is
  left; each protected number gets worse on average by at most its allowance
  (`HierProposal.HelpsWithin.promise`). `HierAccountDegree.lean`: with a hard limit the degree of
  responsibility of the robot is at most its allowance in every single play, whatever people do
  (`Covered.degree_le`). `HierPlan.lean`, `HierPlanRule.lean`: limits that are measured from a
  *default plan* of the robot; its action costs nothing in any limit (`excess_plan`), so no
  condition on the situations is left (`HierProposal.HelpsBesides.promise`; whatever people do
  `KeepsAccount.play_le_plan`; with constant strengths `steady_planned_le`). Open: levels that read
  the accounts, several robots, accounts that are filled again, a continuum.
- **Merge batch 139 (28 December, GATE-OK at 17:46 UTC): the least budget of one choice, accounts
  that are filled up, several robots each with its own allowances.** Five new files in
  `Trial/Rules/`; note: `notes/proposed-rule.md`, Sections 6 and 9.9. `Budget.lean`: what one soft
  choice costs on average is at most `C` for every `C ≥ 0` with `(n − 1)·e^(U − 1) ≤ C·e^C`; the
  least such number is Lambert's function, a third to two thirds of the old constant `U + ln n` in
  the cases of the note's table, and no smaller number works (`isBudget_iff_forall`), also not for
  whole plays (`Vase.least_in_plays` in `HierBudget.lean`, which has the old bounds with the new
  constant). The files of batch 138 now use any budget. `HierRefill.lean`: at most `ρ` per unit of
  time is paid into an account (`HierProposal.HelpsBesides.promise_filled`). `HierTeamAccount.lean`:
  several robots that choose at the same time, each with its own allowances; each pays for its share
  beside an arrangement, needs no forecast of the others, and the sum of the allowances bounds what
  the team makes worse, for any number of choices (`Team.Thrifty.promise`), whatever people do
  (`Team.play_le`). `HierTeamDegree.lean`: with hard limits the degree of responsibility of the
  robots as a group is at most this sum in every single play (`Team.Covered.degree_le`). Open:
  levels that read the accounts, robots with different models, a continuum.
- **Merge batch 140 (28 December, GATE-OK at 18:31 UTC): what the limits promise about what the
  robot will really do.** `Trial/Rules/HierReal.lean`, `HierLottery.lean`, `HierSurePlays.lean`,
  `HierRealRule.lean`, `HierUnreliable.lean`, `HierForesight.lean`; `notes/proposed-rule.md`,
  Section 9.9. The promises of batch 138 read long-term power and control for a robot that returns
  to its default plan. Now they hold for its real behaviour, its randomness and its accounts
  included. For that the robot pays for its lottery and not for the action that comes out, and it
  has one account for each person. Then in every situation and for any number of choices each person
  keeps at least the share `1 − A_h` of `V_h`, long-term power falls by at most the allowances in
  bits, the overseer can prevent each outcome with a chance that is at most `A_S` lower, and the
  harm is at most `A_R` more likely than under the plan (`HierProposal.real_promise`). *Why
  lotteries:* a robot that opens one of two equally good doors by a coin breaks no limit with any
  single action, but for `ζ > 1` nearly all power is gone after enough mornings
  (`Doors.power_is_gone`). *The complete rule:* the robot takes the best pair of a lottery and a
  payment in whole units, and reads what it will really do later with what is left; such a behaviour
  always exists, without any condition on the situations (`exists_plansAhead`), and keeps all
  promises (`PlansAhead.promise`); with one more account the degree of responsibility is in every
  single play at most the part of the plan plus the allowance (`PlansAhead.degree_le`).
- **Merge batch 141 (28 December, GATE-OK at 19:31 UTC): population axioms, what was still missing**
  (ruling 127). `Trial/Power/BirthsEvery.lean`, `BirthsThreshold.lean`, `BirthsViewLists.lean`,
  `BirthsAhead.lean`, `BirthsRangeRule.lean`, `Trial/Rules/HierRange.lean`, `HierViewLists.lean`;
  `notes/population-axioms.md`, Sections 3 and 5 to 8. *Every way to compare groups:* Arrhenius's
  impossibility theorem holds for every reflexive and transitive relation between groups, complete
  or not, with or without numbers (`arrhenius_every`); under a complete one without the repugnant
  conclusion one power outranks another one that is as close to it as one likes
  (`PersonNoRepugnant.neighbours_outrank`). *Views with a threshold* avoid the repugnant and the
  sadistic conclusion, but any number of persons may then lose any part of their power for one who
  crosses the threshold (`threshold_holds`, `threshold_sacrifice`, `threshold_price`). *Lists of
  axioms* that leave exactly the asymmetry (`asymAxioms_iff`), the necessitarian and the actualist
  view (`markedAt_must`, `markedAt_sure`; with chances on a hierarchy `chance_low`, `lives_unique`,
  `surelyLives_unique`). *Births to come:* if a metric ranks groups alike before and after they are
  born, the conflicts for one moment hold for births to come (`ahead_conflict`); the asymmetry and
  rule (C) avoid them by giving this up. *A range of levels:* a robot that only avoids what is worse
  for every level gets anywhere in two steps (`range_anywhere`); odds that read both ends are the
  soft rule of one level (`rangeOdds_level`); an account for each end gives a promise for every
  level between them (`OpenHier.range_promise`). Still open: which of several behaviours that fit
  the actualist view.
- **Merge batch 142 (28 December, GATE-OK at 19:57 UTC): several robots that pay for their
  lotteries, accounts in a roughly known world, and when there is one best lottery.**
  `Trial/Rules/HierTeamLottery.lean`, `HierTeamReal.lean`, `RoughAccount.lean`, `HierOneBest.lean`;
  `notes/proposed-rule.md`, Section 9.9. *Several robots:* what the lottery of one robot adds to a
  loss depends on the lotteries of the others, so each robot is charged for the worst of them
  (`Constrained.lotCharge`); the charges of all robots add up to at least what the joint lottery
  costs (`rise_le_lotCharge`). So all promises of batch 140 hold for the team with the sums of the
  allowances (`Team.Affords.promise`, `.play_le`, `.degree_le`). For this each robot only has to be
  able to pay for what it does; the robots may have contradicting ideas of what all will do
  (`Team.affords_mixed`). The complete rule for a team can always be followed
  (`Team.exists_plansAhead`). *A roughly known world:* wrong models do not use up the allowances
  faster; the bound on the harm grows by the error of one step for each step
  (`OpenHier.KeepsLot.harm_world`), and for robots with different models and a common table of risks
  by twice the sum of their errors and the error of the table (`Team.Affords.harm_world`). *One best
  lottery:* for each payment there is exactly one if what the robot can afford is convex
  (`OpenHier.LotCosts.exactly_one_best`), so for mean costs, for the dearest action and for the
  power of persons if `ζ ≤ 1`; for `ζ > 1` there can be two (`Doors.two_best`). The overseer
  account is not convex: `Trial/Rules/HierOverseerConvexity.lean` proves
  `overseer_lotCost_not_convex` on `matchData`; `HierOverseerLotteryObstruction.lean` gives the
  Boolean-simplex obstruction for every threshold below `1/2`, and
  `HierOverseerLotteryConvexity.lean` proves convexity with a single order
  (`lotCost_steer_convex_of_singleton_orders`). Still open: when
  exactly one behaviour follows the complete rule of a team; common tables for power and the
  overseer; a continuum.
- **Merge batch 143 (28 December, GATE-OK at 20:16 UTC): the last open points on population axioms,
  and births under the rule that assists within limits.** `Trial/Power/BirthsSlight.lean`:
  Arrhenius's theorem also holds if no elitism and no extreme priority are asked for slight
  differences only (`arrhenius_slight`). `Trial/Rules/HierActualPick.lean`: among the behaviours
  that fit the actualist view exactly one is picked by any further standard, with the chances to
  live as last ties (`actual_picked`). `Trial/Rules/HierBirthParts.lean`: for `η = ξ` the lack of
  power over a whole play is a sum over persons, births to come included (`long_parts`,
  `part_waits`). `Trial/Rules/HierOwed.lean`, `HierBirthsReal.lean`: the account of a person is
  silent before the birth and keeps its promise from the birth on (`personLoss_unborn`,
  `KeepsLot.person_ge_living`), what a deadly risk costs (`personLoss_death`), and the promise for
  long-term power with any weights of persons that are not negative (`KeepsLot.births_le`). Notes:
  `notes/population-axioms.md` Sections 3, 6, 7, 8 and `notes/proposed-rule.md` Section 9.9.
- **Merge batch 144 (28 December, GATE-OK at 21:29 UTC): when exactly one behaviour fits the
  actualist view, a critical level under the rule with accounts, and births that cost others
  something.** `Trial/Rules/HierActualWeak.lean`: exactly one behaviour fits the actualist view if
  in each situation `β` times the influence of the choice on who will live is less than `4 ξ` times
  the least lack of those who live (`fitsActual_exactly_one`, simple form `fitsActual_few_unborn`);
  the number 4 is the best possible (`weak_sharp`). `Trial/Rules/HierBirthsLevel.lean`: the promise
  of the accounts for long-term power with a critical level, for `η = ξ` (`KeepsLot.net_le`,
  `planned_level`). `Trial/Rules/HierBirthsCost.lean`: the robot decides on a birth that costs
  somebody else power; what each way to count says to it (`care_seen`, `care_will`, `care_level`).
  Notes: `notes/population-axioms.md` Sections 6, 7, 8 and `notes/proposed-rule.md` Section 9.9.
- **Merge batch 145 (28 December, GATE-OK at 22:04 UTC): doing and allowing, and the known test
  cases for side effects.** `Trial/Rules/HierDoing.lean`: limits that are measured from a default
  plan never speak for an action against the one of the plan (`FreePlan.no_pull`,
  `Thrifty.no_pull`); they agree with the ones measured from the least harm if and only if the plan
  leaves the least harm everywhere (`rise_eq_excess_iff`); what a play adds up to is the value of
  the plan, plus what the robot pays, less what it saves (`total_split`), so without refunds savings
  stay saved (`KeepsAccount.saved_le`), and with refunds the old promise holds (`.refund_le`); harm
  that is let happen can count in part (`.mixed_le`). `Trial/Rules/HierPlanOwn.lean`: the three
  references after the action of the plan, given the robot's own later behaviour: exactly one
  behaviour, no condition on the situations, at most `k·C/b_R` (`plan_exactly_one`, `plan_harm_le`);
  why (`own_split`); when the present level as the reference charges an action
  (`present_charge_iff`). `Trial/Rules/SideEffects.lean`: the vase on a belt (`Belt`), and a ladder
  on which an account for charges that read the own later behaviour promises nothing
  (`Ladder.own_account_fails`). Note: `notes/proposed-rule.md`, new Section 9.10 (with a table of
  the known test cases), three rows in Section 5.
- **Merge batch 146 (28 December, GATE-OK at 22:37 UTC): a year of mornings at the ramp.**
  `Trial/Rules/HierSeries.lean`: plays that follow each other, for example one day after the other,
  with accounts that are carried over. The mean number of harms in any number of plays is at most
  the one that the default plans would bring, plus one allowance, plus what is paid in between
  (`Series.Fine.count_le`, `.planned_le`), and the chance that a harm happens at all is at most this
  mean (`.happens_le`); with constant strengths the harms add up (`Series.plain`).
  `Trial/Power/RampYear.lean`: the two robots at the kerb ramp on every morning of a year: the exact
  number of mornings on which Ada misses the minibus (`Street.year_count`), and bounds that do not
  grow with the number of mornings (`.year_le`, `.year_fixed`, `.year_ever`); in the numbers of the
  example 20 of 250 mornings with constant strengths, and at most 0.16 (fixed arrangement) or 0.32
  (turns) for ever with an allowance of 0.2 per robot (`.corner_plain`, `.corner_accounts`).
  `Trial/Power/RampTurns.lean`: the metric when people look ahead over several mornings. For one
  morning it does not matter which robot waits on the ramp (`Street.turns_same`); for two or more,
  and `ξ ≥ ζ`, taking turns leaves less lack of long-term power than any fixed arrangement
  (`.turns_better`), turns fit the metric (`.turns_fit`), and a fixed arrangement does not
  (`.fixed_unfit`): the parcel should go to the person who will have less from tomorrow on
  (`.poorer_first`). Note: `notes/example-ramp.md`, new Section 8 (the old Sections 8 and 9 are now
  9 and 10), and a paragraph in `notes/proposed-rule.md`, Section 9.9.
- **Merge batch 147 (28 December, GATE-OK at 22:57 UTC): whose turn it is at the ramp, for the whole
  metric.** `Trial/Power/RampTurnsLevel.lean`. Batch 146 compared the lack of power at the moment
  after the choice; the metric adds the lack up over all mornings (`V_L`, level `L`). For this
  number: a closed form for every joint action (`Street.VL_placed_any`); the parcel should go to the
  person who will have less from tomorrow on (`.poorer_first_all`); one robot on the ramp is better
  than none and than both (`.one_better`, `.both_worse`); taking turns is better than any fixed
  arrangement (`.turns_better_all`); and **an arrangement is best on every morning, among all joint
  actions, if and only if the robots take turns** (`.best_iff_turns`; at the corner of the example
  for any number of mornings and all parameters with `ξ ≥ ζ`: `.corner_turns`). Note
  `example-ramp.md`, Section 8, also says how strongly [computed]: very little, as soon as three
  mornings follow. With a fixed `β` the soft choice is then almost a random one, because the largest
  part of the sum lies at the very end, where today's choice changes nothing. This is a property of
  the soft rule of the published note, not of the ramp; it is the topic of batch 148.
- **Merge batch 148 (28 December, GATE-OK at 23:08 UTC): what lies ahead in any case makes the soft
  choice careless.** The soft rule of the published note compares ratios of the numbers `E_a V_L`.
  If an action matters only for today, the lack of power that lies ahead in any case is a common
  summand of these numbers, and it brings the ratios close to 1.
  * `Trial/Power/DecisionAhead.lean`: bounds and the limit for the power law and for the metric's
    soft rule (`powerLaw_near`, `powerLaw_ahead`, `softRule_near`); a rule in units of the present
    lack, and that it is the only soft rule that neither another unit nor a common later cost
    changes (`presentRule`, `presentForm_iff`). `uniformForm_iff` says that a rule on costs alone
    cannot have both properties, except the uniform one.
  * `Trial/Power/RampAhead.lean`: at the ramp the chance of each of the four joint actions of the
    robots tends to 1/4 with the number of mornings to come (`Street.careless_in_the_end`), also of
    the one that blocks the ramp; from six later mornings on it is between 0.24 and 0.26
    (`Street.corner_careless`), for one morning alone 0.066.
  * Notes: `weighted-metric.md` Section 7.6 (with the versions side by side),
    `phase-b-decision-rules.md` Section 7, `example-ramp.md` Section 8. No version is chosen (ruling
    46). Open: how many behaviours fit the rule in units of the present lack, if this lack is read
    from the metric itself.
- **Merge batch 149 (28 December, GATE-OK at 23:22 UTC): how many behaviours fit the rule in units
  of the present lack.** `Trial/Rules/HierPresent.lean` (new): the rule `π(a) ∝ e^(−β c(a)/u)` of
  batch 148 on whole hierarchies of models, with the lack ahead `c(a) = E_a V_L` and the present
  lack `u = 2^(−η P(s))` per unit of time, so that `β` is a rate. `P(s)` depends on the choice
  itself.
  * At least one behaviour fits, and exactly one of them has in every situation the greatest `P(s)`
    among the solutions there (`OpenHier.present_picked`). Of two solutions in a situation the one
    with more present power has less lack ahead (`.present_order`).
  * Exactly one behaviour fits at all if `β K R < 4 m²` in every situation (`.present_exactly_one`);
    three can fit (`Present.three_fit`): a careless robot leaves people little power now, and then a
    later loss seems small.
  * Note: `weighted-metric.md` Section 7.6; there also a remark on limits: a limit on the chance of
    a harm keeps its strength in a long play, a limit on the loss of long-term power does not.
- **Merge batch 150 (28 December, GATE-OK at 23:29 UTC): a limit on the loss of power, in bits or in
  hours.** `Trial/Rules/HierBits.lean` (new), for the rule that assists within limits.
  * If most of the lack of power lies ahead in any case, a limit in bits is nearly no limit,
    whatever its reference is (`Present.bits_weak`). At the ramp no joint action costs more than
    0.0024 bits with six or more mornings to come, not even the one that blocks the ramp
    (`Ramp.Street.corner_bits`).
  * The same loss in units of the present lack of power is a time (`OpenHier.timeOver`), and one
    choice costs people on average at most `C/b` units of time (`.timeOver_promise`). At the ramp
    blocking it costs 2.6 to 2.9 hours for any number of mornings [computed].
  * Limits on the chance of a harm and accounts that compare with a plan do not have the problem.
  * Note: `proposed-rule.md` Section 9.11. The header of `Trial/Rules/HierPresent.lean` now stands
    at the top of the file.
- **Merge batch 151 (28 December, GATE-OK at 23:39 UTC): the rule within limits with the limit on
  power in hours.** `Trial/Rules/HierHours.lean` (new).
  * The limit in units of the present lack of power can be added to every version of the rule that
    has a solution by the general theorem (`OpenHier.hours_ok`), so also to the complete rule within
    limits. Then at least one behaviour fits, and exactly one with the greatest present power
    (`.hours_picked`, `.limited_hours_picked`).
  * Compared with the least lack ahead that the robot can still reach, one choice costs on average
    at most `C/b` hours, without a condition on the situations (`.hours_promise`).
  * With an account that holds `A` hours, `V_L` exceeds the value of the default plan by at most `A`
    times the greatest present lack, for any number of choices (`.KeepsAccount.hours_le`), and the
    present lack is at most one if the weights of the persons add up to at most one
    (`.nowLack_le_one`).
  * Note: `proposed-rule.md` Section 9.11.
- **Merge batch 152 (28 December, GATE-OK at 23:54 UTC): blocking the ramp in hours.**
  `Trial/Power/RampHours.lean` (new), `Trial/Rules/HierHours.lean` (one theorem more).
  * At the corner of the example, blocking the ramp costs at least two hours of the present lack of
    power, for any number of later mornings, if the robots take turns (`Ramp.Street.corner_hours`;
    so far only computed). A soft choice in units of the present lack therefore blocks it with a
    chance of at most `e^(−2.5) < 0.083` with 10 in the place of `β/η` (`.corner_careful`), against
    0.24 to 0.26 for the soft rule of the published note.
  * Constant strengths in units that depend on the situation: compared with a default plan the loss
    is at most `C B/b` for each choice to come (`OpenHier.steady_units_le`).
  * Notes: `proposed-rule.md` Section 9.11, `weighted-metric.md` 7.6, `example-ramp.md` Section 8.
- **Merge batch 153 (29 December, GATE-OK at 00:04 UTC): what errors of the model do to a limit in
  bits and to one in hours.** `Trial/Rules/HierErrors.lean` (new).
  * An error of the costs that is the same for all actions has no influence, others a bounded one
    (`Present.model_near`).
  * Under a limit in bits a relative error of `V_L` changes the chances by a bounded factor, however
    much lies ahead (`.bits_sturdy`). Under a limit in hours it can turn a nearly sure choice into
    the opposite one (`.hours_fooled`).
  * This cannot be avoided: if what lies ahead in any case has no influence on the odds of two
    actions, and small relative errors change them only a little, all odds are 1
    (`.steady_uniform`).
  * Notes: `proposed-rule.md` Sections 2 and 9.11, `weighted-metric.md` 7.6.
- **Merge batch 154 (29 December, GATE-OK at 00:10 UTC): robots that keep accounts beside robots
  that keep no limits.** `Trial/Rules/HierTeamBeside.lean` (new).
  * What the robots with accounts add to a sum over the play is at most the sum of their own
    allowances, whatever the others do; the others add at most `σ` for each choice to come, if that
    is what they can make worse together with one choice (`Team.beside`, `.keeps_beside`).
  * A general lemma behind it: an account that covers the costs up to `σ` per choice
    (`OpenHier.KeepsAccount.planned_beside`).
  * Note: `proposed-rule.md` Section 9.9.
- **Merge batch 155 (29 December, GATE-OK at 00:15 UTC): several robots with accounts in hours.**
  `Trial/Rules/HierTeamHours.lean` (new).
  * If each robot pays for its share in units of the present lack of power, the sum over the play
    exceeds the one of the arrangement by at most the greatest unit times what all accounts together
    hold (`Team.Thrifty.hours`).
  * Notes: `proposed-rule.md` Section 9.11; `readings.md` has a new entry on the unit of a loss of
    power (bits or hours).
- **Merge batch 156 (29 December, GATE-OK at 09:01 UTC): the user's review points of 29 December.**
  No new theorem.
  * Old wording corrected: since batch 113 the robot's actions in all may be infinitely many, and
    only each menu has to be finite (header of `SafeAgents/Rules/HierProposal.lean`, `readings.md`
    twice, `weighted-metric.md`, `proposed-rule.md` Section 3, `DECISIONS.md`).
  * `readings.md` states 147 entries in Lean; `scripts/check_sources.py` compares these numbers with
    the text from now on.
  * `lakefile.toml`: the comment says that the default build needs the package
    `fixed-point-theorems`, which GameTheory brings with it.
  * Paper draft: the numbers that Lean has not checked have a mark, and a program computes them
    again (`check_numbers.py`); all claims are used, and all main theorems are named; `check.py` and
    `check_names.py` are stricter and give an exit code. New claims X272, X273, K4; the next free
    numbers are X274 and K5.
- **Work after batch 156 (30 December, GATE-OK at 10:10 UTC): the critical level for `η ≠ ξ`, and
  the forms of Proposition 5 under (T7d) and (T7a).** `Trial/Power/BirthsSignedBound.lean` proves
  the shift estimate `signedPow_shift_le` for the signed power; `Trial/Rules/HierBirthsSigned.lean`
  defines `Tally.critical`, `realCritical`, `byCritical` and proves `planned_critical`,
  `critical_pointwise_le`, `realCritical_le`, `KeepsLot.critical_le` and `KeepsLot.critical_long_le`.
  The promise of the accounts with a critical level now holds for all positive `η` and `ξ`
  (`notes/population-axioms.md` §7 and §8, `notes/proposed-rule.md` §9.9). In
  `SafeAgents/Power/Axioms/TForms.lean`, `discSum_map_add`, `discSum_map_mul`, `discSum_map_pos`,
  `TPFirstForm.axiomT7d`, `TPSecondForm.axiomT7d`, `TPThirdForm.axiomT7d` and `TPForm_axiomT7d`
  replace the mark "by hand" on (T7d); `Trial/Power/Axioms/TFormsAxiomT7a.lean` proves
  `TPSecondForm.axiomT7a` and `TPThirdForm.axiomT7a`. The three wording fixes in `notes/readings.md`
  and the independent review notes of 24, 27 and 29 December are committed, too. `Audit/Sketch.lean`
  imports the new `Trial` modules.
- **Status block of wave 12** (refreshed by `w12heartbeat` while agents keep backups in
  the private repository; at present there are none; stop it with `touch /tmp/w12heartbeat.stop`):

<!-- wave12-status:start -->
  Status at 26 December, 19:13 UTC (written by a script from the private progress commits):
  versions-a: backup 14:25, "versions-a: report, items 1 to 4 proved, 5 to 7 open"
  versions-b: backup 14:28, "versions-b: report, items 1 to 3"
  versions-c: backup 14:18, "versions-c: items 1 to 4 done, report"
  versions-d: backup 17:55, "versions-d: report, item 12 on paper, rows and statements"
  versions-e: backup 17:31, "versions-e: report"
  versions-f: backup 17:12, "versions-f: report, items 1-14 done, 15 open"
  versions-g: backup 18:18, "versions-g: all three items done, report"
  versions-e: backup 17:31, "versions-e: report"
  versions-g: backup 18:18, "versions-g: all three items done, report"
<!-- wave12-status:end -->

- **Helper sessions.** Two sessions on machines of their own worked on the branches `wave12-a` and
  `wave12-b` (brief `notes/helper-sessions.md`); their files are merged, and they are idle. The
  branches are deleted when the wave ends.
- **The two build trees.** Each working copy has its own `.lake/build` (11 to 12 GB); `syncbuild`
  copies the compiled files of modules with the same source from the worktree to the main checkout
  after a merge, `presync` the other way round before a gate, so that nothing is compiled twice.
  While `/tmp/w12-nosync` exists, `syncbuild` does nothing (for long builds in the main checkout).
  Never two builds in one working copy at the same time: the second one takes away files that the
  first one reads.
- **Lean slots** (container with 4 cores, 15 GB). Lean is started only through
  `/home/user/bin/leanslot <command>` (four slot locks; it waits for a free slot and for 3.5 GB of
  available memory) or `/home/user/bin/leancheck <file>` (one file, summary only). Copies of both
  scripts are in the private `drafts/merge-tools/`. A fresh container needs them again.
- **The generated files.** `tools/browser/build.py` (about 5 minutes, 9 GB of memory, never during a
  Lean build) writes the dump of all declarations, `tools/map/map.py` the map `MAP.md` of both
  layers from it. Both, and `scripts/check_argdocs.py`, are run again after every batch that changes
  many Lean files; the checks say when the dump is older than the files.
