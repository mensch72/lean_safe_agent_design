# Checkpoint 3: EMPO end to end on the finite layer

25 December 2026. *Status: for the user's decision (Section 4). Still in work: the claims audit of
`notes/goals.md`.*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 3*". "Met" means: proved in Lean,
without `sorry`, with the standard axioms only. "Trial": the theorems stand in `Trial/`, and the
definitions they use await the user's review.

| Criterion | State | Where |
|---|---|---|
| Round domain, objects, operations and axioms in the library | met | `notes/phase-a-move.md` |
| Necessity results for GAC, IP and PP, with realisation lemmas | met | below |
| Question E2 settled by a theorem | met | below |
| Tasks 3.4 (weights) and 3.5 (goals) | met | `weightTheorem`; `notes/goals.md` |
| The user's choices recorded | met | `DECISIONS.md`, rulings 97 to 114 |
| Decision 1: the count characterised, B4 settled by it | met on trees and acyclic graphs, also with weights; trial for lengths, hidden states and kinds of events; the freeze: for the user | Section 4 |
| Task 3.1, the paper's setting as a special case | met | `notes/phase-b-embedding.md` |
| Task 3.2, individual and long-term power | met (trial) | below |
| Task 3.3, relabelling | met (trial) | `Trial/Power/Relabel*.lean` |
| Task 3.6, the policy model, for `ρ = 1` | met (trial) | `notes/phase-b-policy-model.md` |
| No change of the core | met | Section 5 |
| A worked example over ℚ with exact numbers | met (trial) | `Trial/Examples/PowerPolicy.lean` |
| A claims audit; this note | met, but for `notes/goals.md`, which no pass has covered yet | Section 6 |

**Necessity** (library). On the Round domain the axioms force these forms and no others:

* GAC: `C = 1` in the goal, `0` at the other terminal states, else `F(E f(C(s′)))`
  (`firstTheoremGAC_uncond`).
* IP: `I = λ ld Σ_g φ(C_g)`, with the corrected axiom (I7-S) (`firstTheoremIPRound_uncond`).
* PP: `P = κ I` for one human (`firstTheoremPOne`); for several the log-sum form, or, with (P7a)
  read at powers `≥ 0`, the log-mean form (`firstTheoremPRoundSum`, `firstTheoremPRoundMeanNonneg`).

They hold on the SemiMarkov domain too: for GAC if a step is read at the end of its event, for IP if
capabilities lie in `[0, 1]` (`smFirstTheoremGACEnd_uncond`, `smFirstTheoremIPC01`,
`smFirstTheoremPSum_uncond`). On the Tick domain only GAC is treated (`tickFirstTheoremGACEnd`).

**E2.** Axiom (I7) as printed contradicts the others: no capability and individual power meet them
all (`ConflictI7Coverage`; for absorbing goals `conflictC3I7Absorbing`). The corrected (I7-S) asks
for additivity only if one of the two components has no moves left.

**Task 3.2.** The weighted trajectory count, read as individual power `λ ld V`, meets (I2), (I3) and
(I4). It fails (I1) and (I5a), as its goals have volumes, and (I6n) and (I7) even with volume 1
(`not_TrajPowerNeutral`, `not_TrajPowerTransfer`, `not_TrajPowerScale`, `not_TrajPowerProduct`). On
the Round domain, where the goals are the single states, it is the count N2 of Section 4, with
positive weights (`HumanModel.ReadsRound.trajCount_eq_n2WeightCount`).

**Limits.** 3.1 covers equation (2) as a form only: on general models the library has no candidate
with an exponent `ζ ≠ 1`, only objects that serve the proof of single claims (`Z2Gadget.powIP`).
3.2 defines the sum of long-term power on the Round domain only. 3.6 leaves open `ρ ≠ 1` and AI
players that do not observe the state. The example has no logarithms.

## 2. The representation choices of Stage 3 and their tests

* *A domain is a type of models* (`RoundModel`, `TickModel`, `SemiMarkovModel`). Test: the theorems
  of Section 1 range over all models of such a type, or of a stated part of it.
* *A metric is an object*, a function of models (`GACObject` to `LPObject`), and an axiom a property
  of objects. Test: the paper's formulas, with verdicts (`Trial/Power/Axioms/Paper*.lean`).
* *Realisation lemmas* build models with given values (`profileN_realised`, `chain_realised`,
  `lottery_realised`). Test: the necessity theorems for PP and the levels above rest on them.
* *The count* solves a linear system of the core (`HumanModel.trajCount`). Test: it is the integral
  over all trajectory goals (`HumanModel.trajCount_isPowerCountReal`).
* *The switching basis* keeps two capabilities per goal, before and after the change
  (`switchStaged`). Test: a flag in the state gives the same capabilities, if the policy models read
  capabilities only (`switchValue_eq_flagForm`).
* *The embedding* reads a round as one event: sub-moves take no time, the landing takes one unit.
  Test: whole trajectories have the paper's law (`RoundModel.embedded_path_law`).
* *Relabelling is a relation between models* (ruling 107). Test: each model has exactly one
  relabelled model (`WorldModel.existsUnique_relabelled`).

## 3. What to look for

These definitions fix what the theorems mean and await the user's review (plan rule 37); the full
list is in `HANDOVER.md`, "For the user's review". "Decides" names what a wrong choice would change.
The six that matter most:

1. *The AI player that may turn harmful* (`SwitchWeights.perTime`, `PolicyModel.adversary`) changes
   at most once and for good, at a rate per unit of time, to a reference policy or to the worst case
   for each goal. The change enters `L` through people's capabilities; the path along which `L` is
   summed is the planned one. With the change on the path too, `L` is another number (`2^(−L)` is
   13/6 in place of 8/3 in an example, `not_aggregateOnFlaggedModel`). Decides: the power the robot
   thinks people have, and so all its choices.
2. *Individual power with volumes* (`GoalSet.IsIndividualPowerReal`) is `λ ld Σ_g μ(g)
   (C(g)/μ(g))^ζ`, `μ(g)` the volume of the goal. Decides: how coarse and fine goals weigh, at every
   level above.
3. *Rounds of different lengths* (`G3ShapeWith`, `durDagDomainT`): the shape of the count is
   assumed, and terminal states have the length 1. Decides: the count D-t of Section 4.
4. *What a human observes* (`ObsAdm`, `AxiomRecObsBlind`, `AxiomC1Obs`): goals, menus and behaviour
   read the observation only. Decides: which states are waypoints (Section 4).
5. *The robot's decision rule* (`AxiomD1` to `AxiomD7`): the two forms that remain differ in whether
   `β_r` carries the unit of `L`. Decides: the robot's policy.
6. *The paper's setting* (`RoundForm.PaperLaws`, `EventGameForm.occSum`): no cycles, in place of a
   rank; the last state counts for one unit of time. Decides: whether the time integral is
   proportional to the paper's sum.

The others, by topic:

* *Count:* one target at a time (`HumanModel.OneTargetAt`); random waits as chance events or by
  their mean discount (`eventRule`, `capRule`); actions with weights (`actCount`). Decides: Section
  4.
* *Relabelling* (`GameSig.Relabelling`, `AxiomRelabelC` and the like): names change, the order of a
  menu does not. Decides: how much the invariance axiom demands.
* *Binding* (`EventGameForm.withCommitment`): a commitment is a part of the state that removes
  actions, and everyone sees it. Decides: what the robot can gain by one.
* *Composition in general models* (`ParFaithful`): additivity only for parts that the product
  represents faithfully. Decides: whether the first theorem there says anything.
* *Power inside a long event* (`TimedSit.GoalSplitOf`): what a split wait shows of it. Decides:
  level T per instant; under the older reading it says nothing on waits
  (`TimedSit.not_instPath_of_pos`).
* *Also:* results of the paper (`LossNotMadeUp`, `MenuOptimal`), the example's two models and
  exponents, and a candidate metric on hierarchies of models (`Hierarchy`).

## 4. The comparison question: decision 1

Decision 1 says: events are waypoints, sub-moves never are, and other agents' events count for every
human; only the event that ends a model under a terminal hazard is no waypoint (amendment of
Checkpoint 0). Its freeze was postponed to this stage, until the count of goals is derived from
axioms (step (g) of task 3.8). Question B4 asks which events enter the sequence of a goal. You
expected that recursive computability forces every event to enter. **On the domains below this is
proved, from recursion together with the other axioms named there.**

**The count.** N2 is `V(s) = 1 + Σ_c (a q(s,c))^ζ V(c)`: `c` runs over the next states, `q(s,c)` is
the probability to reach `c` when the human aims at `c`, `a` is the discount per round. In all rows
of the table the goals of every human are the single states, all of them and no others, and the
human aims at one target at a time.

**The axioms**, (CN0) to (CN6). A state without successors counts 1. *Recursion, (CN1):* `V(s)`
depends only on the pairs `(q(s,c), V(c))`. Disjoint sets of successors add up; a successor that
cannot be reached adds nothing; the count grows with `q` and `V(c)`, continuously. Only the depths
and probabilities of the reachable goals matter. What a successor adds is proportional to its count.

| Domain | The axioms force | Assumed besides | Theorem |
|---|---|---|---|
| trees, acyclic graphs | N2 | – | `firstTheoremCountGraphN2` |
| the same, weighted states | N2 with weights | all masses, split | `firstTheoremCountWeightedAll` |
| rounds of fixed lengths | D-t, if `a ≠ 1` | shape, split | `firstTheoremCountSMFull` (trial) |
| hidden states | as if not hidden | (CN1) on world states | `firstTheoremCountInfo` (trial) |
| events of several kinds | each counts, whoever decides | below | `firstTheoremCountKinds` (trial) |

"Trial" marks theorems whose definitions await your review. "Split": to split a state, or a wait,
into two changes nothing. "Shape": the count of a round of length `d` is `c(d) + δ(d) Σ q^ζ V` for
some `c` and `δ`, where `δ` is positive and either never falls or never rises with `d`; this form is
assumed, not derived. Terminal states have the length 1. D-t is the case `δ(d) = a^(ζ d)`, in which
every unit of time counts once. "All masses": where all states weigh the same, whatever the weight,
the axioms of the first row hold. The fourth row also assumes what the third does, for the models in
which everything is observed. The last row assumes the axioms of the first for each kind alone, so
also that a kind of event counts where no other kind occurs, and (CN1) with one rule per kind; for
one exponent `ζ` in all kinds also that only the kinds along a goal and its probability matter.

**Sub-moves.** Let a round be played in two sub-rounds, with the same aims, and let later states
record the first outcome. Under D-t the count stays the same exactly if no time passes after the
first sub-round (`dtCount_subRounds`, `dtCount_subRound_iff`, trial; the one other case is `Σ q^ζ =
1` in the first). So sub-moves are no waypoints because they take no time: with a unit of time for
each, the first outcomes would count as goals (`n2Count_subRound`, trial). Robots that act at once
are one robot with joint actions (`robotsCount_eq_n2`, trial).

**Excluded.** A count of goals as end states, however they are reached, meets (CN1) on graphs only
for `ζ = 1` (`stateGoalCountFailsREC`). A count that is N2 on trees and meets (CN1) on graphs is N2
on graphs, whatever its goals mean (`countGraphOfTree`, trial). To leave out a kind of event
violates one of the axioms of the last row (`firstTheoremCountKindRule`, trial).

**Goals read from what a human observes** (trial; rounds of length 1; a goal is one cell of the
observation, no union of cells). Let the count be N2 where the human observes everything. Then two
further axioms are possible, and each selects one count:

* (CN1) on the world states: a change that the human does not see is a waypoint too
  (`obsReadingRec`). Decision 1 holds as worded.
* The count depends only on the sequences of observations: the waypoints are the observed states
  (`obsReadingC1`). This count obeys the recursion on the human's beliefs (`beliefCount_rec`).

For `ζ ≠ 1` the two exclude each other (`seqCount_rec_iff`, `cellCount_c1_iff`). Both stay as
candidates, in `Trial/`.

**Not fixed by the axioms**, so a choice of those who use the metric: the discount of each kind of
event, that is, how long its events count as lasting (`kindDiscounts_free`, trial); whether an event
of no duration counts; and `ζ ≠ 1`, which comes from the axioms (I5) and (I6) of individual power.
For `ζ = 1` the merging of paths changes nothing.

**Not covered by a theorem:** goals that are sets of several states, but for the observed ones
above; weights of states together with lengths or hidden states; a model of robots that act one
after the other (read here as sub-rounds); kinds of events together with weights, lengths, random
waits or partial observation; observed goals with other lengths; random waits and weights of
actions, beyond the rule of one state; a recursion from one chosen event to the next; the exception
for terminal hazards.

**The question to you: the freeze.**

* *Freeze for the covered domains* (proposed). Decision 1 then names its domains and its axioms:
  (CN0) to (CN6), with (CN1) on the world states, and what the table assumes besides. Elsewhere it
  stays a hypothesis, and the count on observed states stays a candidate beside it.
* *Freeze as worded.* Decision 1 then also binds where there is no theorem. A later result against
  it would reopen a frozen decision.
* *Postpone.* Stage 4 then uses decision 1 as a hypothesis, as Stage 3 did; nothing changes in Lean.

## 5. The changes of the core

None. The seven files of `SafeAgents/Core` have the same code as at the freeze (`8944f13`), compared
without comments and docstrings, by `scripts/check_doc_only.py` and by a second script. No file was
added or removed. The commits since then complete docstrings (ruling 102). Lean and Mathlib have the
same versions. So no batched change was needed.

## 6. Claims audit (rule 34)

Four passes compared about 2800 claims with the Lean statements cited for them. They cover nineteen
documents: the README (status and rules), six notes of Phase A, four on domains and axioms, seven of
Phase B, and this note.

| Kind of entry | wrong | overstated | hypothesis missing | out of date | cosmetic | all |
|---|---|---|---|---|---|---|
| Number | 20 | 21 | 50 | 50 | 17 | 158 |

Three definitions of the library were found not to say what was meant: (I7-Z) on the Tick and
SemiMarkov domains (`AxiomI7Z`, `AxiomI7ZSM`) and the split of a wait (`TimedSit.SplitOf`). No other
error was found in a Lean statement. All corrections of the documents are applied. Not audited:
proofs; derivations by hand as such; about a third of the helper lemmas; the measurable layer;
`plan.md`, `DECISIONS.md`, `NAMES.md`; what was added to the notes of Phase A on 24 and 25 December,
but for step (g) with hidden states and kinds of events. Still to do: `notes/goals.md` (task 3.5),
which no pass covers; the criterion needs it too.

## 7. What the user decided since Checkpoint 2, and what is left

**Decided** (rulings 97 to 114 of `DECISIONS.md`):

* *Claims.* They are proved or disproved, not put to you (108); slips are repaired at once (100);
  variants are added without asking, and you are asked where a step is hard to reverse (112).
* *Metrics.* Nobody here adopts one; society chooses, and a focus is no choice (109).
* *Level C.* Candidate axioms on waits and risks select its form (101): (CD-t); beside it (CD-tr)
  for random waits (104); on the SemiMarkov domain (CD-t) and (CF-t) (105). They are relations
  (107).
* *Level I.* The failure of Proposition 2 is recorded and (I7-S) is a candidate (97); convexity is
  asked on realised capabilities only (98); one first theorem combines both (103).
* *Levels P to L.* The sum form comes first (111); (T8b) and (L5b) are candidates too (110).
* *Named classical theorems* stay hypotheses until they are proved (99, 106); all now are.
* *Work.* Docstrings explain every argument (102); a push every 15 minutes (113); one branch (114).

**Open, for you**, each with what holds if you do not answer:

1. The freeze of decision 1 (Section 4). *Default:* postponed.
2. For a human who does not observe everything: (CN1) on the world states, or a count that depends
   only on the sequences of observations (Section 4). *Default:* both counts stay side by side.
3. The definitions of Section 3. *Default:* they and the theorems on them stay in `Trial/`.
4. Decisions 6, 10, 13 and 16 freeze with this stage (Section 8). *Default:* as amended.
5. Is the example enough at the level of counts? *Default:* yes; it moves to `Examples/` once you
   have reviewed its model.
6. Does `β_r` carry the unit of `L` (question B2)? *Default:* both forms stay.
7. The end value of the time integral. *Default:* one unit of time, as in the theorem.
8. Should the library name an individual power on general models with `ζ ≠ 1` as a candidate?
   *Default:* yes.
9. Should a harmful change also be on the path of `L` (Section 3, item 1)? *Default:* no, as now; the
   other form becomes a candidate beside it.

## 8. What froze, and what was harder than expected

*By the plan* decisions 6 (human models), 10 (goal types), 13 (policy models; again at Stage 8) and
16 (axioms first; domains) freeze with this stage. For decision 1 see Section 4.

*False as first stated*, with the theorem that refutes it (most of them trial) and the repair that
is proved:

* Proposition 2 of the EMPO paper on the Round domain: `not_firstTheoremIP_uncond`; (I7-S).
* Levels P and T there: `not_firstTheoremPRoundMean`, `not_firstTheoremTRound`; powers `≥ 0`,
  (T8-SC).
* Levels I and P on the SemiMarkov domain: `not_smFirstTheoremIPSep`, `not_smFirstTheoremPWeighted`;
  capabilities in `[0, 1]`, an axiom on the scale of the weights.
* The power form of level C from (I6a): `not_findingI6aPowerSM`; a strictly increasing `f`.
* The count with weights: `not_firstTheoremCountWeightedAx`; the rules for all masses (Section 4).
* Binding gains nothing, for the actual policy: `not_bindingGainsNothingActual`; no repair, it can
  gain.

*True, but empty*, since nothing meets the hypotheses (all trial): `firstTheoremIPZ`,
`firstTheoremIPZRel`, `smFirstTheoremGAC`, `tickFirstTheoremGACPow`, and the claims with (I7-Z) as
stated on the SemiMarkov and Tick domains (`smZ2`, `smP8Z`, `tickZ2`, `tickP8Z`).
`smFirstTheoremTStep` covers only plays of duration 0. The delay axiom (I6a) as printed demands
nothing on a part of the Round domain (`FindingI6aEmpty`).

*Classical theorems that had to be proved*, for lack of them in Mathlib: additive separability and
expected utility (`quasiArithRepSeq_holds`, `quasiArithRepLottery_holds`), generators that keep
their order under shifts and scalings (`invariantGeneratorShift_holds`,
`invariantGeneratorScale_holds`), and the equation of the logarithm for increasing functions
(`additiveOuter_holds`).

## 9. Next

*Of Stage 3 runs on:* the claims audit of `notes/goals.md`; 3.7, the model of Proposition 7;
3.9, the bridge to GameTheory, with one `sorry`; 3.10 (b), whose statements go to you first. 3.11 is
done.

*Stage 4* has begun, in `Trial/`. Proved are the unfolding into trees (4.1), the theorems of the
responsibility library read on models (4.2), the recall predicates (4.3), the reordering of
sub-moves for profiles (4.4), and the 28 statements on steerability of the narrow scope (4.5). Then
follow ambiguity (4.6) and groups (4.7). If decision 1 stays open, Stage 4 uses it as a hypothesis.
