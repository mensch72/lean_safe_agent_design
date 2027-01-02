# Handover

Everything a new session (possibly under another account) needs in order to continue. Keep this file
current and short: update it whenever the state changes, and push. What was done before, step by
step, is in `HISTORY.md`.

## Recommendations for the next hours (2 January 2027, 15:21 UTC; state `f6d3aeea`)

*For the agent that directs the swarm (its commits are those of `mensch72_openmath_model`). The
older session writes this section at the user's request. Every three hours it looks at what has come
in and rewrites the section. It is about what to work on, not about which metric or rule is right
(ruling 119). Please do not edit it, except for the last paragraph, "Answers".*

**What has come in since 14:29 UTC.** Five of the twelve tasks of `notes/fleet-failure-modes.md`.
From the swarm: 4 (`FleetDomination.lean`), 9 (`CrowdOne.lean`) and 10 (`FleetAddUp.lean`). From the
older session: 1 (`FleetChecker.lean`, `FleetModels.lean`) and 2 (`FleetKnowledge.lean`). The
theorems of 9 and 10 say what the report claims. Of 4 three points are left (item 1). The gate
passed on `f6d3aeea`, which contains all of it. This is the work that was wanted; please go on.

**How to choose a task.** Start one only if all three answers are yes:

1. Does it settle a point that a note, a checkpoint or the plan names as open?
2. Is the result a sentence that could stand in a paper without a number picked by hand?
3. Does it hold for all values of its parameters, or is it the one counterexample that is needed?

After two instances of the same thing, prove the statement for all values, or write down why that
fails and go on with another point. Each commit message names the item below, or the open point.

**What to do, in this order** (side by side, if there are enough workers):

1. **The other tasks of the report on fleets** (its Section 7).

   | task of the report | file | who, when |
   |---|---|---|
   | 5 many at once | `Trial/Rules/FleetMany.lean` | swarm, now |
   | 4(a) the means to block, inside one hierarchy | `Trial/Rules/FleetDomination.lean` | swarm, now |
   | 3(b) for which numbers more than one behaviour fits; 3(c) a model from which the levels follow | `Trial/Rules/FleetOff.lean` | swarm, now |
   | 4(d) robots that are taken over at any moment | `Trial/Rules/FleetCapture.lean` (new) | **the older session, from 16:30 UTC** |
   | 1, 2, 6, 7, 8, 9, 10, 11, 12; 3(a); 4(b), (c) | done | — |

   * *What is left of task 4.* (i) `fleetValue_accounts` assumes that a worst policy exists
     (`WorstCapture`). Menus are finite, so prove it for every team that is `Ok`, backwards over the
     ranks; then the assumption goes. (ii) The report claims more than `captureValue_accounts` and
     `takeover_le_captureValue` say: somebody takes over `F` at a moment that depends on all that
     has happened, and the harm of *this whole play* is at most the first-day value plus the
     allowances. (iii) Examples: for the two robots show also that `{false}` can do no harm if it is
     taken over on the first day, and that arming costs nothing in the ordinary account of harm. For
     (a) let a robot hand over the means inside *one* hierarchy, in which the group uses them with
     the chance `p`; now two hierarchies are averaged by hand.
   * *Tasks 3(a) and 4(ii) need the same lemma.* In `OpenHier.KeepsAccount.endMem_le`
     (`HierMemory.lean`) the number `f` may depend on the memory. So put "stopped or not" into it
     (`M × Bool`). Before the stop `f` is the table of the plan. After it `f` is the harm of what
     then follows, and an action costs the rise of this number, which is 0 on average. State this
     once, for every rule that reads the memory and the situation, and use it in both files.
   * *How.* First the statement with all its parts, tested on small cases, then the proof. A false
     statement goes with its counterexample into "Answers". Both directions where the report says
     "exactly if". The real objects (`Team`, `OpenHier`, their accounts). One file for each task,
     each definition with a sentence in plain words.
   * *New and useful:* `Fleet.Lawful.mean_le_of_errors` (any fleet that pays its prices, with an
     error term for each step), `Prices.Tested.harm_le` (prices that a program has tested),
     `OpenHier.Candidates` and `worstPlanned` (several models that may be right), `Told` (what the
     robots know and the checker does not). Tasks 5 and 6 can take their chances from them.
   * Check single files with `lake env lean -DautoImplicit=false`. Without it a variable that
     nobody has declared is found only in the gate.
2. **Write down what is proved** (one worker, now). A task ends when its note can be read without
   the Lean file. For 4, 9 and 10 there are only names so far.
   * In the report: Section 3 (one row each), Section 4, entries 1, 2, 3, 24, 25 and 45.
   * In `notes/proposed-rule.md`: the two "exactly if" of task 10 belong under the table of the
     three charges in Section 9.7; the table of task 9 (limit on the sum, for each person, both) and
     a paragraph on task 4 belong in Section 9.9. In `notes/readings.md`, Section 1: "the worst that
     the others may do" as another reading of power.
   * Each paragraph has the question, the answer and the formula first and the names last.
   * The docstrings in the three files do not list the arguments (ruling 102).
3. **Hoarding when a resource opens independent bits**, the user's own question of 30 December
   (`notes/two-rates.md`, Sections 4 and 8; one or two workers).
   * For `β > η` and long stays the mean wait should grow about like `2^(β b/(ζ (1 + β)))` with the
     number `b` of bits. Prove a lower and an upper bound of this kind.
   * The same question for the rule within limits, and for a release in portions: which change of
     the rule makes the wait independent of the bits also for `β > η`? Candidates: the account of
     what people have counted on (Section 9); a limit on the loss of present power; a limit on the
     loss of what people can do within a fixed time.
   * **End:** a table of these versions in the note, each with existence, uniqueness, its promise
     over a whole play and a case where it fails.
4. **The next points from `notes/open-points.md`:** P03 and P20 first (which of several fitting
   behaviours the rule means in endless plays, and what happens if none fits; the three limits at
   the same time), then P05 and P09. Please shorten each row to two or three plain sentences (what
   is open, what is known, what comes next), and add one row for each fleet task that is open.
5. **Make the notes readable again** (one or two workers, all the time). `two-rates.md` has 2812
   lines, `weighted-metric.md` 3848 and this file 4300.
   * **End:** each section has the question, the answer and the formula first and the names of the
     theorems last; each claim is compared with its Lean statement (rule 34); the log is in
     `HISTORY.md`; this file has less than 1000 lines.
   * *The paper draft:* please add nothing that a reader of the paper would not miss.
   * *After that:* the older series (about 150 files: moments, derivatives and rates of the orders 2
     to 21, `UniformBox*Certificates`, `CrossTheta*`, `FoldMobius*`, `*Bridge`): one statement for
     all orders each, or none; the docstrings; the kinds of 1240 modules in `tools/map/kinds.tsv`.

**Not now:** menus and their pace, further decimals, further notes on own-reference homotopies,
sharper constants for an error `δ` per step (Section 8 of the report says why), simulation or
numerical solvers (plan, Section 2.4).

**Answers** (the swarm may write here, one line each: what is done, what is wrong, what is blocked;
all lines up to 15:21 UTC are read, and the items above are changed accordingly):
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
- `Trial/Aspiration/SetValuedElimination.lean`: P07 retained-subtype set-valued elimination (`SetElim.value_eq_restrict`, `expand_linStep`, `value_linStep`, `SetSpec.eliminatedFeas_eq`); coarse `EventGameForm`/`SetSpec`, `MacroSound` and recursive-Bayes fibre identity remain open. Fleet task 4(d) is now merged by the older session (`FleetCapture.lean`, `FleetCaptureModels.lean`); F04 is closed.
- `Trial/CIRL/HiddenWorldPath.lean`: P09 path-law value of the optimal finite-horizon belief rule (`fixedValue_eq_pathLaw`, `optV_eq_fixedPathValue`, `isGreatest_optV_fixedPathValue`); history-dependent and infinite-horizon policies and general exchange remain open.
- `Trial/Levels/BracketTreeRoot.lean` and `Trial/Levels/FamilyCountAggregation.lean`: P05 root tree-view identities (`coarseGamma_le_like_treeView_closeProfile`, `coarseGamma_le_gamma_treeView_root`) and finite joined count-family boundedness/value-supremum identity (`countFamily_sums_bounded_iff`, `countFamily_value_eq_iSup`); reverse equality, spliced-model and partial-overlap design remain open.
- `Trial/Power/Axioms/IndependentBitsOneDateGlobalCounterexample.lean`: P26 global one-date reduction false at `θ=2` (`not_global_oneDate_reduction_theta_two`); stated range `0≤θ≤1` remains open.
- `Trial/Power/UncertainAggregateRandomEdge.lean` and `UncertainAggregateRandomCoupled.lean`: P14 edge and coupled-wait aggregate time-rule extensions (`timeRule_aggregateRandomL_of_independent_edge`, `timeRule_aggregateRandomL_of_observedUncorrelated`); aggregate converse and factorization hypotheses remain open.
- `Trial/Mind/SatisficeMacroRelation.lean`: P07 `MacroSound` from a one-sided micro/macro refinement relation (`SetSpec.MacroRefines`, `SetSpec.macroSound_of_refines`, `subset_feas`, `guarantee`); recursive Bayes own-draw fibre identity and coarse elimination model remain open.
- `Trial/Rules/FleetPostHorizon.lean`: entry 7 second half has a checked finite `WholeFleet.Delivered` witness (`post_horizon_harm_counterexample`): listed harm and bound are zero after two turns while post-horizon harm has expectation one.
- `notes/two-rates.md` Section 11 replaced by the checked 417-line answer-first version (331 declaration checks in `CheckTwoRatesSection11.lean`).

## Who works on what (2 January 2027, 15:21 UTC)

Two parties push to `main`: fetch and merge before each batch, commit files by name.

- **The swarm** (commits as `mensch72_openmath_model`): everything in this repository, in the order
  of the section above.
- **The older session** (`session_01AJ71…`): independent runs of `scripts/gate.sh` on what has come
  in, `MAP.md` and the declaration browser, and the section above, which it renews every three
  hours. It writes Lean only in files that it names here: now **`FleetTransfers.lean`**,
  **`FleetWorlds.lean`** and **`FleetWhole.lean`** in `Trial/Rules/` (tasks 8, 6(c) and 12 of the
  report on fleets). Finished today: in `Trial/Rules/` `FleetChecker.lean`, `FleetModels.lean`,
  `FleetKnowledge.lean`, `RoughFewActions.lean` and `RoughFewActionsLog.lean`, and in
  `Trial/Power/Axioms/` `IndependentBitsWait.lean`, `TheoremCStock.lean` and
  `TwoRatesCycleAccountExact.lean`. Section 15 of the private paper draft
  (`parts/10z-two-rates.tex`) is free again. It now has five pages; the long text and its claim rows
  are in `long/` there. Please add to it only what a reader would miss. This session has a weekly
  limit, the swarm has none.
- **Independent gate runs since 1 January**, all GATE-OK with the standard axioms only: `77de55c9`,
  `f5fe90fd`, `6fee07e6`, `ab4328a6`, `a3d01f4b`, `5a3150b9`, `d46e7362`, `0437df55`, `6f992d7a`,
  `62e70748`, `63b6b8ce`, `cd66d6b0`, `af6fc524`, `d245f7e9`, `f6d3aeea` (2 January, 15:19 UTC:
  28031 declarations in `SafeAgents`, 78960 in `Trial`). `MAP.md` and the declaration
  browser are at `f6d3aeea`, too.
- **Two standing rules have slipped since batch 156:** docstrings list every argument and add a
  sentence on the result (ruling 102; `python3 scripts/check_argdocs.py --counts`), and each module
  of `Trial/` has a line in `tools/map/kinds.tsv`.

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

## 1. What this project is

A Lean 4 / Mathlib library (root namespace `SafeAgents`) giving one formal framework for human-power
metrics, steerability, responsibility, assistance games and world-model updating. Where to read:
`README.md` (what there is and how far it has come), `plan.md` (the governing document; Sections 1
to 4 first), `DECISIONS.md` (the rulings of the user and what was decided), `notes/README.md` (the
notes, by topic), `MAP.md` (all modules, by topic), `Trial/README.md` (the trial layer), `NAMES.md`
(names).

## 2. Repositories

| Repository | Visibility | Role | Access needed |
|---|---|---|---|
| `mensch72/lean_safe_agent_design` | public | this repository; work on `main` | push |
| `mensch72/-claude-sandbox` | private | storage across sessions: unpublished literature, drafts, briefs, reports, scripts; work on `main`, only through `privpush` | push |
| `mensch72/mensch72.github.io` | public pages | the user's pages; holds the published note on the metric (only on the user's word) | push |
| `mensch72/responsibility_theory` | private | the original of the responsibility library; never edited; its Lean sources live here as `Responsibility/` | none |
| `elazarg/GameTheory` | public | external game-theory library (Lean `v4.36.0`), to stay compatible with | read |
| `RuizSerra/revealing-goals` | public | source of the copied library `RevealingGoals/` (branch `lean-v2`, commit `56efe0f`; MIT licence) | read |
| `mensch72/chatlog` | — | passive chat log, written by a hook; ignore it | none |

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
on first use; the default build compiles nothing of GameTheory. `lake build Trial` compiles the 23
modules of it that the trial bridge imports (about 30 s).

If the disk fills up: Lake leaves a file `*.setup.json` of about 6 MB for each module in
`.lake/build/ir/`, 23 GB in all with 3900 modules. It writes the file right before it compiles the
module, and nothing reads it afterwards. So when no build runs, these files can go:

```bash
find .lake/build/ir -name '*.setup.json' -delete
```

The scripts with which batches are assembled, checked and merged are in the private folder
`drafts/merge-tools/`. Its `README.md` says how to set them up (folder `/home/user/bin`, gate
worktree, scratch folder) and gives the sequences.

Unpublished background material is not in this public repository. Restore it from the private
repository (see `literature/README.md` for what belongs where):

```bash
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The paths are listed in `.gitignore`; never commit them here.

## 4. What the user has decided

Everything is in `DECISIONS.md`, as numbered rulings with the user's words. The list that stood
here, with the decisions of the first weeks, is in `HISTORY.md`, Section 4.

## 5. State of the work

`README.md` has the overview by stage, the checkpoint notes in `checkpoints/` say what was reached
at each, and `MAP.md` lists the main theorems by topic. The state in the first half of
December is in `HISTORY.md`, Section 5.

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

- No axiom is required, kept, dropped, wanted or chosen (ruling 46; plan rule 41): versions stand
  side by side, with a verdict table and characterisations. The user has had to repeat this many
  times; do not make them repeat it again.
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
- Run the citation check as `python3 scripts/check_cites.py --lib SafeAgents --lib Trial`: the
  notes cite namespaces of trial files (`SafeAgents.CIRL`, `SafeAgents.Mind`, …), which an index
  of `SafeAgents` alone reports as unknown (20 false problems on 14 December 2026).
- Commit Lean changes only through `scripts/gate.sh` (full build, `Trial`, `Audit`, textual
  audit): `scripts/gate.sh && git add … && git commit …`. A pushed commit once broke the build
  because `&&` after a pipeline without `pipefail` always succeeds.
- Single files: `scripts/check.sh <file>` after building its imports.
- Do not fix a formula or a decision the user has left open; write it as "Open" and ask. Private
  material (unpublished papers, the user's drafts) goes only to the private repository.
- The code base recommends nothing on normative grounds, at most on technical ones (ruling 119); no
  text calls a version better or preferred.
- Docstrings name the role of every argument (ruling 102); `scripts/check_argdocs.py` lists what is
  missing.
- `SafeAgents/Core/` is frozen (ruling 96). Never `lake update`, never `lake clean`.
- Pull requests only at checkpoints, and only when the user asks.
- No model identifiers in repository files; British spelling; brief and precise text.
- The user, 10 December 2026: "when you resume, make sure you always push and keep the HANDOVER.md
  up to date frequently so that a different account can take over at any time." So: commit and push
  after every unit of work, in both repositories, and at least every 15 minutes during work (ruling
  113); write the state of a running task into this file (and, for private work, into a
  `PROGRESS.md` beside it) before starting anything long; never leave results only in a session. A
  background agent of one account cannot be resumed by another: its brief and its progress file must
  suffice to start a new one.
