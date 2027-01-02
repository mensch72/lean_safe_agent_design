# Readings: what the definitions behind the main theorems say, and what else could be meant

26 December 2026. Lean checks that a theorem follows from its definitions. It cannot check whether a
definition says what its name promises, and where a definition could have been made otherwise, the
theorem speaks of one version only. This note goes through the definitions that the statements of
the 58 main theorems use (about 680; `MAP.md` lists the theorems by topic). For each it says in
plain words what is defined, what else could be meant, and whether that version is in Lean, too.

No version is recommended here (ruling 119): versions stand side by side.

How to read an entry:

* The first paragraph says what the definition says. “Lean has proved” means a theorem, not an
  assumption.
* *Could also be meant* names another version.
* *In Lean* says where that version is or what is known about it (147 entries); *in Lean, in part*,
  that only a part or a special case is there (11); *not in Lean*, that it is missing (2). The other
  11 entries have a remark or nothing.
* *Definitions* are the Lean names, without the prefix `SafeAgents.`, with their files. Fields and
  instances without a name of their own are left out.

Formulas are written as in Lean where possible: `x_i` is `x` with the index `i`, and `2^(a)` a
power. The definitions that no main theorem needs are in `definitions-settled.md`.

## 1. The published power metric

Lean has proved: a power metric with the properties below is the metric of the published note for
exactly one choice of its six numbers, with `ζ ≥ 1`.

Main theorems: `hier_iff_unique` (`SafeAgents/GoalFree/HierComplete.lean`).

### What one person can bring about

A “prospect” is what one person has before them, told without naming a goal.

**Goals enter only as volumes.** A person’s situation consists of finitely many possible outcomes
and of plans. Each outcome `y` has a volume `v_y > 0`: how much there is to aim at there. Each plan
gives every outcome a chance and a law of the time at which it comes. Nothing else about the person
counts.

* *Could also be meant:* All outcomes count alike (`v_y = 1`), as in Klyubin’s empowerment.
* *In Lean:* With all volumes and times ignored, the five axioms leave one metric, log₂ ∑_y max_a
  P(y|a); six axioms with the plain mean for lots leave exactly Klyubin's empowerment.
  `GoalFree.goalFree_menuOnly_iff` (`SafeAgents/GoalFree/Unique.lean`); `GoalFree.klyubin_iff`
  (`SafeAgents/GoalFree/Bits.lean`).
* *Definitions:* `GoalFree.Prospect`, `GoalFree.Prospect.Ok` (`SafeAgents/GoalFree/Prospects.lean`).

**At most one outcome comes, and a plan may fail.** The chances of the outcomes of a plan add up to
at most 1; the rest is failure. Times count from now on. At least one outcome can be reached by some
plan.

* *Could also be meant:* Several outcomes may come in one play. (Here a whole sequence of events is
  one outcome; see “A goal is a path of waypoints”.)
* *In Lean:* If one play may attain several goals: in one round four axioms leave exactly the same
  formula; in several rounds or with durations others leave λ log₂ ∑_g φ(C_g), C_g the discounted
  chance of g. `Pool.shortList_iff` (`Trial/AxiomPool/ShortList.lean`); `firstTheoremIPRound_uncond`
  (`SafeAgents/Power/Axioms/UncondQ1.lean`); `smFirstTheoremIPC01`
  (`SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`).
* *Definitions:* `GoalFree.Prospect.Ok` (`SafeAgents/GoalFree/Prospects.lean`);
  `GoalFree.Prospect.point` (`SafeAgents/GoalFree/ProspectsCount.lean`).

**When one set of plans is no worse than another.** Same outcomes, same volumes. The second set of
plans is no worse if for each plan of the first one can draw lots among plans of the second such
that every outcome has come by every time with at least the same chance. So sooner and surer is
never worse, and lots among plans are allowed. The axiom: power is then no lower.

* *Could also be meant:* Compare with single plans only, without lots. Then the axiom asks for less.
* *In Lean:* With the other axioms of this section the version with single plans gives the one with
  lots: a lot can be drawn first and its result then be forgotten. So exactly the same metrics
  remain. `GoalFree.prospectShared_iff_single` (`Trial/GoalFree/VersionsSinglePlansRandom.lean`);
  `hier_single_iff_unique` (`Trial/GoalFree/VersionsSinglePlansWhole.lean`).
* *Definitions:* `GoalFree.Prospect.AxiomMorePlans` (`SafeAgents/GoalFree/Prospects.lean`).

**What nobody steers adds no power.** Suppose that after the outcome `y` chance turns it into `z`
with probability `κ(y,z)`. Then power does not rise. The new outcome gets the volume `∑_y v_y
κ(y,z)`. A coarser description is a special case: outcomes are merged and their volumes added.

* *Could also be meant:* The new outcomes have volumes of their own. Then a mere change of
  description could raise power.
* *In Lean:* If every new outcome has the volume 1, the metric meets the axiom only for ζ = 1: for ζ
  > 1 merging two outcomes can raise power, for ζ < 1 splitting one can. `Pool.channelOnes_iff`,
  `Pool.coarserOnes_verdicts` (`SafeAgents/AxiomPool/Channels.lean`);
  `GoalFree.not_unsteered_menuVersion` (`Trial/GoalFree/RegularisedMore.lean`).
* *Definitions:* `GoalFree.Prospect.AxiomUnsteered`, `GoalFree.Prospect.noise`
  (`SafeAgents/GoalFree/Prospects.lean`); `Pool.through` (`SafeAgents/AxiomPool/Volumes.lean`);
  `Pool.IsChannel` (`SafeAgents/AxiomPool/Channels.lean`).

**One after the other: powers add up.** A second, unrelated prospect begins when the outcome of the
first has come. The plan for it may depend on that outcome. Volumes multiply, times add up, and if
one of them fails, the whole fails. The axiom: the power of both is the sum.

* *Could also be meant:* What comes later counts less than what comes first, beyond the time that
  passes.
* *In Lean:* If what comes later counts by a fixed factor γ other than 1, only constants are left,
  and for γ ≠ 0 only the power 0, since a sure outcome that comes at once may be put before every
  prospect. A factor that depends on what came first is possible. For several rounds with a free
  choice in each, a metric with a factor for each further round is studied.
  `GoalFree.laterFactor_iff`, `GoalFree.factorAxioms_iff` (`Trial/GoalFree/VersionsHandOver.lean`);
  `GoalFree.roundsCapacity_le` (`SafeAgents/GoalFree/RoundsCapacity.lean`).
* *Definitions:* `GoalFree.Prospect.AxiomOneAfterOther`, `GoalFree.Prospect.andThen`
  (`SafeAgents/GoalFree/Prospects.lean`); `GoalFree.Prospect.goOn`
  (`SafeAgents/GoalFree/ProspectsRounds.lean`).

**A lot whose result is seen before planning.** Chance decides with probabilities `γ_c` which
prospect arises, and the person sees the result before they plan. The axiom: power is then a mean of
the powers `X_c` on one increasing scale `φ`, the same for all prospects: `φ(X) = ∑_c γ_c φ(X_c)`.
It does not say which scale; the theorem yields `φ(x) = 2^ζx`. The result of the lot is a part of
the outcome, and its volumes are shared in proportion to the `γ_c`.

* *Could also be meant:* The plain mean of the powers, `X = ∑_c γ_c X_c`. Klyubin’s empowerment
  behaves like this; the metric of the note does not, for any choice of its numbers.
* *In Lean:* With the plain mean, exactly Klyubin's empowerment or its regularised versions remain;
  once plans can fail, no metric that values a choice between two outcomes meets it.
  `GoalFree.klyubin_iff` (`SafeAgents/GoalFree/Bits.lean`); `GoalFree.regAxioms_iff`
  (`SafeAgents/GoalFree/RegUnique.lean`); `GoalFree.ProspectShared.not_bits`
  (`Trial/GoalFree/ProspectsBits.lean`).
* *Definitions:* `GoalFree.Prospect.AxiomSeenLot`, `GoalFree.Prospect.lot`
  (`SafeAgents/GoalFree/Prospects.lean`).

**The unit: one bit for a choice between two.** Compare two cases. Either the person chooses between
two separate prospects; or a fair coin decides, and the person sees the result. The axiom: the coin
costs exactly 1 bit, whatever the two prospects are. The volumes are the same in both cases.

* *Could also be meant:* The coin costs at least 1 bit, and exactly 1 bit only if both prospects are
  equally good. So it is with Klyubin’s empowerment, which meets the axioms above if no plan can
  fail and all times are sure, but not this one.
* *In Lean:* For Klyubin's empowerment the coin costs at least 1 bit, and exactly 1 only if both
  sides are equally good; no metric with the same order gives the coin a fixed cost.
  `GoalFree.klyubin_coin_le`, `GoalFree.klyubin_coin_eq_iff`, `GoalFree.not_lotLoss_of_order`
  (`SafeAgents/GoalFree/Capacity.lean`).
* *Definitions:* `GoalFree.Prospect.AxiomLotForChoice`, `GoalFree.Prospect.coin`,
  `GoalFree.Prospect.choice`, `GoalFree.ProspectShared`, `GoalFree.ProspectAxioms`
  (`SafeAgents/GoalFree/Prospects.lean`).

### Several people

How the power of a group depends on the situations of its members.

**A group is a list of players, each with a prospect of their own.** Each player stands for a number
of humans, any positive real number, which stays the same during a play. The power of a group reads
only this list. It reads no names, and it does not ask whether the players can have their outcomes
at the same time.

* *Could also be meant:* What all can bring about together, as one joint prospect; or numbers that
  change by births and deaths (Lean has a version of this).
* *In Lean:* In one round, deciding as one never lowers the power of all and can exceed any multiple
  of the members' powers; for births and deaths four ways to count are compared by eight axioms.
  `Pool.note_coalitionWhole` (`Trial/AxiomPool/OthersJoined.lean`); `Pool.not_groupAtMost`
  (`SafeAgents/AxiomPool/OthersGames.lean`); `Births.countThere_verdicts`
  (`Trial/Power/BirthsTimeVerdicts.lean`).
* *Definitions:* `GoalFree.IsPeople` (`SafeAgents/GoalFree/People.lean`); `GoalFree.Outlook`
  (`SafeAgents/GoalFree/Outlook.lean`); `Hierarchy.outlooks`
  (`SafeAgents/GoalFree/HierComplete.lean`).

**Humans count, not players.** A player who stands for `w + w′` humans counts like two players in
the same situation who stand for `w` and for `w′` humans.

* *Could also be meant:* Every player counts once, whatever their number of humans.
* *In Lean:* The formula that counts each player once meets all other axioms on groups and breaks
  only this one. `GoalFree.people_split_needed` (`Trial/GoalFree/ProspectsNeededPeople.lean`).
* *Definitions:* `GoalFree.AxiomPeopleSplit` (`SafeAgents/GoalFree/People.lean`).

**A further player does not change comparisons.** Whether one group has more power than another does
not change if one and the same further player joins both, also if the groups have different sizes. A
consequence for the formula of the note: every further person lowers `P`, since `∑_h ω_h 2^(−ξI_h)`
gets a further term.

* *Could also be meant:* Compare only groups with the same number of humans. Then a mean over all
  humans in the place of the sum fits, too, and a further person need not lower `P`.
* *In Lean:* If only groups with the same number N of humans are compared, exactly the formula
  −(1/ξ) log₂ (∑ ω 2^(−ξ x) / u(N)) remains, with any function u > 0. This axiom for all groups
  makes u constant; “a group of equals has their power” makes it N, which is the mean. With several
  kinds of humans, compared only for the same number of each kind, one weight for each kind and one
  divisor remain, which may read the numbers of all kinds. `Births.numbers_iff`
  (`Trial/Power/BirthsNumbers.lean`); `Births.mean_iff` (`Trial/Power/BirthsNumbersLists.lean`);
  `smFirstTheoremPMean` (`SafeAgents/Power/Axioms/SMFirstPMeanClaim.lean`);
  `Births.kindsNumbers_iff` (`Trial/Power/BirthsKindsNumbersForm.lean`).
* *Definitions:* `GoalFree.AxiomPeopleSeparable` (`SafeAgents/GoalFree/People.lean`).

**The same for everybody.** If afterwards everybody has the same further, unrelated prospect, the
power of the group rises by the power that this prospect gives to one human alone.

* *Could also be meant:* The rise depends on how many humans there are, for example `n` times as
  much for `n` humans.
* *In Lean:* For models in rounds: even if the rise may depend on the number of humans, the same
  formula remains if a further, very powerful human hardly matters; the sum of all bits has the
  n-fold rise. `firstTheoremPRoundSum`, `pRound_logSum`
  (`SafeAgents/Power/Axioms/FirstPRoundSum.lean`); `Pool.addBits_not_transfer`
  (`Trial/AxiomPool/AddBits.lean`).
* *Definitions:* `GoalFree.AxiomPeopleAlike`, `GoalFree.alike`, `GoalFree.alone`
  (`SafeAgents/GoalFree/People.lean`).

**No compensation between people.** There are at least one group and one further player such that no
prospect of this player, however good, lifts the power of all above some bound. This is a weak form
of “nobody’s power makes up for the powerlessness of others”. With the other axioms it yields `ξ >
0`, and then such a bound exists for every group.

* *Could also be meant:* Leave the axiom out. Then negative `ξ` fit, too: one person’s great power
  can make up for everybody else’s lack of it.
* *In Lean:* Without it exactly the same formula with any ξ ≠ 0 remains, and it holds just for ξ >
  0; an axiom that treats chance and people alike forces a negative ξ. `GoalFree.people_form`
  (`SafeAgents/GoalFree/People.lean`); `GoalFree.groupPower_noComp_iff`
  (`SafeAgents/GoalFree/PeopleForm.lean`); `GoalFree.people_veil_iff`
  (`SafeAgents/GoalFree/Veil.lean`).
* *Definitions:* `GoalFree.AxiomPeopleNoComp`, `GoalFree.PeopleAxioms`
  (`SafeAgents/GoalFree/People.lean`).

### What a person has before them in a model

How a prospect is read off a hierarchy of models.

**A goal is a path of waypoints.** In each move a person aims at one waypoint `y` = (own action or
none, next state), or stops. An outcome is the whole path up to the stop. If the move ends at
another waypoint than the one aimed at, nothing comes of the plan.

* *Could also be meant:* After a miss the person goes on from where they are, towards the same end.
  Then an end state that can be reached in several ways is one outcome.
* *In Lean:* If goals are disjoint sets of courses and any policy may pursue them, the same five
  axioms apply and fix the power; on a tree this gives the same count as paths do.
  `GoalFree.goalOutlook`, `GoalFree.indPower_of_axioms` (`Trial/GoalFree/RevealingPower.lean`);
  `HumanModel.two_rpow_individualPower_tree` (`Trial/Power/TrajCountPower.lean`).
* *Definitions:* `WayModel.aims`, `WayModel.afterAim`, `WayModel.outlook`, `Hierarchy.outlookStep`,
  `Hierarchy.outlook` (`SafeAgents/GoalFree/HierOutlook.lean`).

**Volumes of waypoints.** The volume of `y = (a, x′)` is `Ψ_h(a)·Ψ(x′)/p₀`, with 1 for not acting.
The weight of an action may differ from person to person; the weight of a state and the unit `p₀`
are the same for all. Stopping has the volume 1. Along a path the volumes multiply.

* *Could also be meant:* Weights of states that differ from person to person, or one weight for each
  pair `(a, x′)` that is not a product.
* *In Lean, in part:* For one person any positive volumes are allowed, which covers both readings;
  if splitting an action or a state alone changes nothing, the weight of a pair reads only the
  product of the two volumes. `GoalFree.prospectAxioms_iff`
  (`SafeAgents/GoalFree/ProspectsUnique.lean`); `weightTheorem_two`
  (`SafeAgents/Power/Axioms/CountAct.lean`).
* *Definitions:* `WayModel.wayW`, `WayModel.wayTerm` (`SafeAgents/Power/Compound.lean`).

**What the others do meanwhile is given.** The model says for each person, state and waypoint with
which chance and after which time the waypoint is reached if this person aims at it. Nothing asks
that these chances fit the usual play: a place where the move can end may be missing from the list
of waypoints, and aiming may even make a waypoint less likely. What the others and the robot do
meanwhile is a part of this given law. So power is computed for each person alone, while the others
behave as the robot expects.

* *Could also be meant:* The worst that the others may do, or plans that several people make
  together.
* *In Lean:* For one round: the chance that is sure whatever the others do follows from the rules of
  the game alone, and plans made together never give less power than plans made alone.
  `Pool.sure_verdicts`, `Pool.note_annex_coalition` (`SafeAgents/AxiomPool/Others.lean`);
  `Pool.not_believed_rightsOnly` (`SafeAgents/AxiomPool/OthersGames.lean`).
  Also characterised, each by the axioms that leave only it: a belief about the others, three kinds
  of sure chances (seen by the others, with secret lots, seeing the others), a set of beliefs, and a
  belief about the people with caution about the robot; for whole plays the sure chances
  (`notes/weighted-metric.md`, Section 7.3). `Others.believed_iff`
  (`Trial/AxiomPool/OthersBelief.lean`); `Others.shown_iff`, `Others.hidden_iff`,
  `Others.seeing_iff`, `Others.named_goal` (`Trial/AxiomPool/OthersReadings.lean`);
  `Others.beliefs_iff` (`Trial/AxiomPool/OthersBeliefs.lean`); `Others.cautious_iff`
  (`Trial/AxiomPool/OthersRobot.lean`); `Others.Contest.sureAlong_isGreatest`
  (`Trial/AxiomPool/OthersPlay.lean`).
* *Definitions:* `WayModel`, `WayModel.aimQ` (`SafeAgents/Power/Compound.lean`); `WayModel.Sound`
  (`SafeAgents/Power/CompoundSound.lean`).

**The worst that the others may do, in the fleet account.** Is power what a person has when
others follow the expected behaviour, or what remains when they do the worst? A second reading
replaces the value in a fixed hierarchy `M κ` by `V^worst_h(s) = min_κ V^κ_h(s)` over a finite
nonempty set of conducts, and optionally uses `t V^worst_h + (1 − t) V^{κ₀}_h` for `0 ≤ t ≤ 1`.
If every conduct satisfies `(1 − A) V^κ_plan ≤ V^κ_real`, then
`(1 − A) V^worst_plan ≤ V^worst_real` for `A ≤ 1`, and the same mixture inequality holds. This
is an additional reading of power, not a claim that the published metric already takes this
minimum; the fleet result still assumes the listed family and its account hypotheses, and the
separate capture-existence and history-dependent takeover questions remain open. The one-hierarchy
blocking example is `SafeAgents.FleetDominationOneHierarchy.blockingDoors`, with chance-`p`
lottery `blockChance`, expected loss `1 − (1−p)^ζ`, and least `realV = 1` with worst power zero
(`realV_blockChance_one_isLeast`, `realP_blockChance_one_worst_eq_zero`; zero `realV` is
incompatible with `OpenHier.Sound`). Definitions and theorem names: `FleetDomination.worstValue`,
`FleetDomination.mixedValue`, `FleetDomination.person_ge_all_conduct`,
`FleetDomination.mixedValue_ge`, `FleetDominationOneHierarchy.blockingDoors`,
`expected_loss_general`, `realV_blockChance_one_isLeast`,
`realP_blockChance_one_worst_eq_zero`.

**How the models of the hierarchy work together.** A situation is a chain of current states, the
finest model first. Only the finest model moves. When it ends, the next state of the coarser model
is drawn from an exit law that reads only the last state of the finer one. Where a stretch is
described by a finer model, the chain gets longer, and the coarse move is never made. Such
hand-overs take no time.

* *Could also be meant:* The exit law reads the old state of the coarser model, too. (One can put it
  into the states of the finer model.)
* *Not in Lean:* Nothing new to prove: with one copy of the finer model for each old state of the
  coarser one, the exit law as it is defined already reads the old state.
* *Definitions:* `Sit`, `Hierarchy`, `Hierarchy.exitStep`, `Hierarchy.enterStep`, `Hierarchy.hand`
  (`SafeAgents/Power/Compound.lean`); `Hierarchy.nextLaw` (`SafeAgents/Power/WholeLowHier.lean`).

**People see where they are after a hand-over.** A hand-over is a lot whose result the person sees
before they plan on, so the axiom on seen lots applies to it. The result is a part of the outcome.

* *Could also be meant:* The person does not see the result, or learns it only later.
* *In Lean:* For one hand-over three counts are compared: result never seen, seen once the goal is
  fixed, seen before; for ζ ≥ 1 they rise in this order, in one example 3/2, 9/4 and 5/2.
  `EntryCount.Three.counts`, `EntryCount.unseen_le_inside` (`Trial/Levels/FamilyCountRead.lean`);
  `EntryCount.inside_le_mean` (`Trial/Levels/FamilyCount.lean`).
* *Definitions:* `Hierarchy.outlookStep` (`SafeAgents/GoalFree/HierOutlook.lean`);
  `GoalFree.Prospect.lot` (`SafeAgents/GoalFree/Prospects.lean`).

**What is given at the edge of the models.** Where the models end, each person’s prospect and the
long-term power are given from outside. The axioms are asked for every choice of them. The long-term
power given there is a finite number; that nothing at all comes after the edge (long-term power
without bound, `V_L = 0`, a possible choice in the note) is not covered by this theorem. A prospect
given there need not allow the person to stay as they are; then their power there can be below 0.

* *Could also be meant:* Beyond the edge there is nothing more to bring about. This is one special
  case of what is allowed here.
* *In Lean:* For the list with goals and sure waits the theorem is proved with long-term power ∞
  allowed at the edge: same metric, no new number; any stay of positive length makes the value
  finite. `WholeMetric.metricAxiomsTop_iff_unique` (`Trial/Power/WholeMetricTop.lean`);
  `WholeLow.topRule_eq_top_iff` (`Trial/Power/WholeLowTopSat.lean`).
* *Definitions:* `Hierarchy.atEdge` (`SafeAgents/Power/Compound.lean`); `Hierarchy.IsEdge`
  (`SafeAgents/Power/WholeLowHier.lean`); `EdgeClass` (`SafeAgents/GoalFree/HierComplete.lean`).

### Long-term power

How long-term power `L` follows from the power `P` over time.

**What long-term power reads.** One and the same rule for every move. It reads the present power
`P(s)`, and the joint law of two things: the time until the move ends, and the long-term power in
the situation where it ends. It reads neither the past nor who moves.

* *Could also be meant:* Also what power was before, for example a level that must not be undercut.
  (Here this belongs to the rule for the robot, not to the metric.)
* *In Lean, in part:* For the robot's rule: a level carried along a play that never falls and never
  rises is the start value; for metrics there is only the axiom that the past does not count, which
  all studied ones meet. `Constrained.start_iff`, `Constrained.carried_start_iff`
  (`Trial/Rules/RefAxiomsTime.lean`); `Pool.timing_past` (`Trial/AxiomPool/Recursion.lean`).
* *Definitions:* `WholeLow.MoveRule`, `WholeLow.IsMoveLaw` (`SafeAgents/Power/WholeLowRule.lean`);
  `Hierarchy.nextData` (`SafeAgents/Power/WholeLowHier.lean`); `OutlookMetric.Follows`
  (`SafeAgents/GoalFree/HierComplete.lean`).

**The present power counts until the move ends.** While a move lasts, the power of the situation in
which it began counts. What becomes possible or impossible on the way is not seen; for that one
needs a finer model.

* *Could also be meant:* An average of the power at the beginning and at the end of the move.
* *In Lean:* A weight of its own for the power at the end of a move is excluded, as moves may be cut
  in two at unchanged power. An average of beginning and end is possible if the power at a cut is
  taken to lie between the two. Finer models of one move disagree about the power inside it as soon
  as it takes time. `WholeLow.endPower_unread`, `WholeLow.endAxioms_iff`, `WholeLow.line_cut`
  (`Trial/Power/VersionsEndWeight.lean`); `TimedSit.not_instPath_of_pos`
  (`SafeAgents/Power/Axioms/SMInstTZero.lean`).
* *Definitions:* `Hierarchy.stayOf`, `Hierarchy.lowConst` (`SafeAgents/Power/CompoundLow.lean`).

**Along which play.** Later long-term power is averaged (as `2^(−ηL)`, not as `L` itself) over the
play that the robot expects: people follow their usual behaviour `π⁰_H`, which aims at nothing in
particular, and the robot follows its policy. Only `P` itself asks what people could bring about if
they tried.

* *Could also be meant:* The play that is worst for long-term power; or people who steer towards
  keeping their power.
* *In Lean:* The least long-term power over all that people may do, also with memory of the play, is
  found move by move backwards, and behaviour that reads only the present situation reaches it; the
  greatest is found in the same way. `RoundLPObject.IsAdversarialOf`, `RoundLPObject.ofLaw`
  (`SafeAgents/Power/Axioms/Bases.lean`); `WholeLow.isGreatest_worstLow`,
  `WholeLow.exists_worst_conduct` (`Trial/Power/VersionsAdversary.lean`); `WholeLow.isLeast_bestLow`
  (`Trial/Power/VersionsAdversaryHier.lean`).
* *Definitions:* `Hierarchy.moveStep`, `Hierarchy.nextLaw` (`SafeAgents/Power/WholeLowHier.lean`);
  `Hierarchy.FlowLaw`, `Hierarchy.flowKern` (`SafeAgents/Power/CompoundLow.lean`).

**How a play is cut into moves does not matter.** (L1) In a move that takes no time the present
power plays no role. (L2) Two moves at the same present power have the same value as the one move
that they make up. (L7) It makes no difference whether a random time is drawn at once or in stages.

* *Could also be meant:* Every move counts by itself, however long it takes. Then the value depends
  on how finely the model is cut.
* *In Lean:* If only the sequence of powers is read, one for each move, axioms leave the formula
  with one factor γ per move; a count with a 1 for each state, whatever its wait, changes when a
  wait is cut. `firstTheoremTRoundSC` (`SafeAgents/Power/Axioms/FirstTSC.lean`);
  `not_perStateCount_split` (`Trial/Power/CountSMReadings.lean`); `WholeLow.onlyFails_cutWait`
  (`Trial/Power/WholeLowRivals.lean`).
* *Definitions:* `WholeLow.AxiomNoTime`, `WholeLow.AxiomCut`, `WholeLow.twoMoves`,
  `WholeLow.afterWait`, `WholeLow.valueChance` (`SafeAgents/Power/WholeLowRule.lean`);
  `WholeLow.AxiomLawOnly`, `WholeLow.timeLaw` (`SafeAgents/Power/RandLow.lean`).

**Common shift and steady state.** (L3) If present and later power are all higher by `c`, long-term
power is higher by `c`. (L5′) There is one constant `c` such that the present power `p`, followed
after any time by the long-term power `p + c`, has the long-term power `p + c`. In the formula `c =
−(1/η) log₂ κ`.

* *Could also be meant:* Ask for `c = 0`: if power stays at `p`, long-term power is `p`. Then `κ =
  1`, and only five numbers are free. The note has `κ = 1/ω_r`, so its own formula would then fit
  only for `ω_r = 1`.
* *In Lean:* With c = 0 and sure waits exactly the metrics with κ = 1 remain, so five numbers are
  free; the note's own formula meets this demand if and only if ω_r = 1.
  `WholeMetric.metricAxioms_iff` (`SafeAgents/Power/WholeMetricIff.lean`);
  `WholeLow.longAxioms_iff_real` (`SafeAgents/Power/WholeLowMetric.lean`);
  `WholeLow.noteLong_longAxioms_iff` (`SafeAgents/Power/WholeLowUnit.lean`).
* *Definitions:* `WholeLow.AxiomShift`, `WholeLow.valueSure` (`SafeAgents/Power/WholeLowRule.lean`);
  `WholeLow.AxiomSteadyUnit` (`SafeAgents/Power/WholeLowUnit.lean`).

**More is strictly more.** (L4) Higher long-term power after one possible end of the move, if this
end has a positive chance, raises long-term power now. Higher present power does so if the end of
the move is sure and the move can take time (which may be random).

* *Could also be meant:* Not strictly. Then the minimum or the maximum over all possible ends of a
  move would be allowed.
* *In Lean:* With the weak demand, chance is summed up by the plain mean, an exponential mean, the
  worst end or the best end, and by nothing else. For the worst and the best end exactly those
  effects of time remain that pull the later power towards the present one; if short waits have
  small effects and every wait counts, such an effect is a step on a falling convex scale, one scale
  for each side. `WholeLow.isWeakEquiv_iff` (`Trial/Power/VersionsWeakMono.lean`);
  `WholeLow.lowAxiomsWeak_iff` (`Trial/Power/VersionsWeakMonoRule.lean`);
  `WholeLow.lowAxiomsWeak_ends_iff`, `WholeLow.lowAxiomsWeak_scales_iff`
  (`Trial/Power/VersionsTimeFlowEnds.lean`).
* *Definitions:* `WholeLow.AxiomMonoLater`, `WholeLow.AxiomMonoPower`
  (`SafeAgents/Power/WholeLowRule.lean`).

**No compensation over time.** (L6) There are at least one length of time greater than 0 and one
later value such that no present power, however great, lifts long-term power above some bound. This
is again a weak form; with the other axioms it yields `η > 0`.

* *Could also be meant:* Leave the axiom out. It does not follow from the others: then rules fit,
  too, in which great power now makes up for powerlessness later.
* *In Lean:* Without this axiom exactly the same formula remains with any real η, where η = 0 stands
  for discounted sums of power. `WholeLow.lowAxiomsFree_iff`
  (`Trial/Power/VersionsNoCompensation.lean`); `smFirstTheoremTEv`
  (`SafeAgents/Power/Axioms/SMFirstTEvClaim.lean`).
* *Definitions:* `WholeLow.AxiomNoComp` (`SafeAgents/Power/WholeLowRule.lean`);
  `WholeLow.LowAxiomsUnit` (`SafeAgents/Power/WholeLowUnit.lean`); `GoalFree.HierAxioms`
  (`SafeAgents/GoalFree/HierComplete.lean`).

### The metric itself

The formulas of the note as they stand in Lean.

**Six numbers, the same for all people and models.** `ζ`: how strongly unreliable outcomes are
discounted. `ω_H ≥ 0`: discount rate for what people can bring about. `ξ > 0`: how strongly the
least powerful count. `η > 0`: the same over time. `ω_r > 0`: discount rate for long-term power. `κ
> 0`: a unit. For a given unit `p₀` of the volumes, the axioms leave exactly these free, with `ζ ≥
1`.

* *Could also be meant:* Numbers that differ from person to person, for example their discount
  rates.
* *In Lean, in part:* The axioms on the count allow own ζ and ω_H for each person, since no step
  leads from one person to another; between situations that follow each other they must be equal.
  With own discount rates for the future, a common first stretch changes no comparison only if all
  rates agree and ξ = η. `ownNumbers_iff`, `ownNumbers_free`
  (`Trial/Power/VersionsOwnNumbers.lean`); `Pool.ownRates_iff` (`Trial/AxiomPool/FutureRates.lean`).
* *Definitions:* `WholeMetric.Numbers`, `WholeMetric.Numbers.Ok`
  (`SafeAgents/Power/WholeMetricNumbers.lean`); `noteOutlook`
  (`SafeAgents/GoalFree/HierComplete.lean`); `timeMetric` (`SafeAgents/Power/RandMetric.lean`).

**The formulas of the note.** `V_h(x) = 1 + ∑_y (Ψ_h(y)/p₀)^(1−ζ) q_h(y|x)^ζ V_h(x′)` with `q_h(y|x)
= E[e^(−ω_H D); y is reached]`; at a hand-over the mean of `V_h`; at the edge `V_h = ∑_y v_y^(1−ζ)
b_y^ζ` for the prospect given there, where `b_y` is the best that any plan can do for the outcome
`y` alone. `I_h = (1/ζ) log₂ V_h`. `P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξI_h)`. `L = −(1/η) log₂ V_L` with
`V_L(s) = E[κ(1 − e^(−ω_r D)) 2^(−ηP(s)) + e^(−ω_r D) V_L(s′)]`. In Lean they are written as
solutions of linear systems, computed from the end of the play backwards.

* *Could also be meant:* Other formulas with the same ingredients; the notes on the pool of axioms
  and on power without goals treat some.
* *Remark:* Other formulas with the same ingredients are entries of their own in later sections.
* *Definitions:* `termReal`, `Hierarchy.moveKern`, `Hierarchy.countKern`, `Hierarchy.countConst`,
  `Hierarchy.count` (`SafeAgents/Power/Compound.lean`); `levelI`, `levelP`, `levelL`
  (`SafeAgents/Power/CompoundLevels.lean`); `WholeLow.lowOf` (`SafeAgents/Power/WholeLowRule.lean`);
  `Hierarchy.lowKern`, `Hierarchy.lowCount` (`SafeAgents/Power/CompoundLow.lean`);
  `GoalFree.meanDisc`, `GoalFree.Prospect.best`, `GoalFree.prospectValue`
  (`SafeAgents/GoalFree/Prospects.lean`).

**When two metrics are the same.** They have the same values `I`, `P` and `L` in every situation of
every hierarchy with at least one player and sound data, for all prospects and values at the edge.
Sound means: positive weights, positive numbers of humans, and laws that are probabilities. Lists of
states that form no chain are compared, too, and the models need not form a tree.

* *Could also be meant:* The same up to a common unit or a constant.
* *In Lean, in part:* Known up to a unit for one person and up to a constant for the power of all;
  not for the whole metric on hierarchies, where one unit would have to be shared by I, P and L.
  `GoalFree.lotLoss_iff` (`SafeAgents/GoalFree/Unique.lean`); `GoalFree.klyubin_multiple_iff`
  (`SafeAgents/GoalFree/Bits.lean`); `WholeAgg.aggForms_iff` (`SafeAgents/Power/WholeAggForm.lean`).
* *Definitions:* `OutlookMetric`, `OutlookMetric.Same`, `EdgeClass`
  (`SafeAgents/GoalFree/HierComplete.lean`); `TimeMetric` (`SafeAgents/Power/RandMetric.lean`);
  `Hierarchy.Sound` (`SafeAgents/Power/CompoundSound.lean`).

### Chance, time and the end of a play

**Finitely many results, any law for times.** What happens next, lots and hand-overs have finitely
many possible results. Only a time may have any law on `[0, ∞)`.

* *Could also be meant:* Any law for states, too. For one person Lean has such a theorem; for
  hierarchies it has none yet.
* *In Lean, in part:* For one person proved for outcomes in any measurable space, with six axioms,
  or with the same five if volumes are finite and densities bounded; for hierarchies it is still
  missing. `GoalFree.wideAxioms_existsUnique` (`Trial/GoalFree/WideForm.lean`);
  `GoalFree.bounded_existsUnique` (`Trial/GoalFree/WideIff.lean`).
* *Definitions:* `Meas`, `Kern` (`SafeAgents/Core/Dist/Meas.lean`); `RandTime`
  (`SafeAgents/Power/RandTime.lean`); `mixLaw` (`SafeAgents/Power/RandMetric.lean`).

**Every play ends.** Every move and every hand-over lowers a rank, a whole number. This is
requirement R11 of the plan.

* *Could also be meant:* Situations may recur. Lean has a version of the theorem for this case, with
  the plays cut off later and later.
* *In Lean:* Where situations may recur, the axioms for plays that end, together with limits of
  plays cut off later and later, leave the same metric with exactly one choice of its six numbers.
  `hierEndless_iff_unique` (`Trial/GoalFree/HierEndlessUnique.lean`); `endless_iff_unique`
  (`SafeAgents/Power/EndlessRec.lean`).
* *Definitions:* `WayModel.RankLaw`, `Hierarchy.HandLaw`, `Hierarchy.WayLaw`
  (`SafeAgents/Power/Compound.lean`); `Hierarchy.Lawful` (`SafeAgents/Power/CompoundSound.lean`);
  `rankFix` (`SafeAgents/Core/Linear.lean`).

### Plain mathematics

Finite sums, laws of chance, random times and recursion from the end of the play. These definitions
leave nothing to choose; they can be opened to check the wording.

*Definitions:* `Meas.pure`, `Meas.map`, `Meas.expect`, `Meas.bind`, `Meas.mass`, `Meas.NonNeg`,
`Meas.IsProb`, `Meas.IsSubProb` (`SafeAgents/Core/Dist/Meas.lean`); `expFactor`
(`SafeAgents/Models/Discount.lean`); `laplace`, `RandTime.sure`, `RandTime.disc`
(`SafeAgents/Power/RandTime.lean`); `rankRec`, `linStep`, `linSolve`
(`SafeAgents/Core/Linear.lean`); `stepRec` (`SafeAgents/GoalFree/HierOutlook.lean`).

## 2. The same metric, told with goals

The same metric as in Section 1 has a second list of axioms, which counts the goals that a person
can reach. Lean has proved: a power metric has these properties exactly if it is the metric of the
published note for one choice of its six numbers.

Main theorems: `timeMetricAxioms_iff_unique` (`SafeAgents/Power/RandMetricSure.lean`);
`endless_iff_unique` (`SafeAgents/Power/EndlessRec.lean`).

### What one person can bring about

The count `V` says how many goals a person has before them. A goal that is uncertain or late counts
for less than one.

**What is read of each next waypoint.** A waypoint is a next state, or an own action together with a
next state. Of each one the count reads four things: the weight of the action; the volume of the
state, in units of `p₀`; the chance and the time of getting there if the person aims at it; and the
count of what can be brought about from there on. Names are not read, nor what happens after a miss.

* *Could also be meant:* It also counts where a person ends up when they miss. (Here a miss counts
  as nothing, whether it is harmless or a disaster.)
* *In Lean, in part:* Klyubin's empowerment reads all that a plan may lead to, while the axioms
  without goals leave only each outcome's best chance; a count with a term for the situation after a
  miss is missing. `GoalFree.best_chance` (`SafeAgents/GoalFree/Unique.lean`);
  `GoalFree.not_nowhereBest_klyubin` (`SafeAgents/GoalFree/Differences.lean`);
  `Pool.failure_waypoint_iff` (`Trial/AxiomPool/OptionsChance.lean`).
* *Definitions:* `TimeDatum`, `TimeDatum.Good` (`SafeAgents/Power/RandCount.lean`);
  `Hierarchy.timeData` (`SafeAgents/Power/RandMetric.lean`).

**Staying where one is counts as one goal.** With no waypoint at all the count is 1, and power is 0.
One goal of volume 1, reached at once and for sure and with nothing after it, raises the count from
1 to 2.

* *Could also be meant:* A person who can bring about nothing has the count 0, that is, one counts
  `V − 1` in the place of `V`.
* *In Lean, in part:* There is a count of complete plays only: powers of games played one after the
  other then add up; with the count 0 at the end of a play, a recursion by products would give 0
  everywhere. `Pool.Tree.endCount` (`SafeAgents/AxiomPool/Rewriting.lean`);
  `Pool.endPower_afterTree`, `Pool.not_note_afterTree` (`SafeAgents/AxiomPool/RoundsAfter.lean`).
* *Definitions:* `TimeCountAxioms` (`SafeAgents/Power/RandCount.lean`).

**Goals are counted one by one.** What a waypoint adds to the count does not depend on which other
waypoints there are.

* *Could also be meant:* Goals that are alike add less than goals that differ. Then one has to say
  how alike two goals are.
* *In Lean:* If each goal has shares in features, and for each feature only the goal counts that
  adds most there, the count is the present one where no two goals share a feature, and never above
  it. Five of the nine axioms hold for all shares, and no others if all goals are alike; then only
  the best goal counts. Each of the others holds exactly under a condition on the shares: a goal is
  counted one by one if it shares no feature with the others, and for the axiom on chances it is
  enough that it has a feature of its own. `WholeCount.timeExcept_separate`
  (`Trial/Power/RandNeededCountRivals.lean`); `likeCount_eq_timeCount`, `likeCount_bounds`
  (`Trial/Power/VersionsLikeness.lean`); `bestCount_iff`
  (`Trial/Power/VersionsLikenessAxioms.lean`); `Likeness.oneByOne_iff`, `Likeness.path_iff`
  (`Trial/Power/VersionsLikenessPartly.lean`).
* *Definitions:* `TimeCountAxioms` (`SafeAgents/Power/RandCount.lean`).

**A goal is a path.** What can be brought about after a waypoint may be listed as if it came next:
along the path the weights, the volumes and the chances multiply, and the times add up. So being
later is no loss by itself: only the time, the uncertainty and the volumes on the way change what a
goal counts.

* *Could also be meant:* Only the state at the end of a path is a goal. Then two paths to the same
  end are one goal.
* *In Lean:* If each end state counts once, the count obeys a recursion from step to step only for ζ
  = 1; a recursive count that counts paths on trees counts paths on all graphs without cycles.
  `stateGoalCount`, `stateGoalCountFailsREC` (`SafeAgents/Power/Axioms/CountGraphB4.lean`);
  `countGraphOfTree` (`SafeAgents/Power/CountInfoB4.lean`).
* *Definitions:* `TimeCountAxioms`, `TimeDatum.after` (`SafeAgents/Power/RandCount.lean`).

**Sooner and surer is better.** If a waypoint has come by every time with at least the same chance
as before, it counts no less. A greater chance of being there at once counts more. And at least one
wait is not fatal: there are a time `d > 0` and a chance `p > 0` such that arriving for sure after
`d` counts no less than arriving at once with the chance `p`.

* *Could also be meant:* There may be a time after which a goal counts nothing.
* *In Lean:* Without the demand that some wait is not fatal, exactly one further kind of count is
  left: only what comes at once counts. So no later deadline is possible: if a sure arrival after
  some time counts nothing, then so does one after any time. `timeCountRest_iff`,
  `TimeCountRest.no_later_deadline` (`Trial/Power/VersionsDeadlineIff.lean`);
  `WholeCount.timeExcept_someWait` (`Trial/Power/RandNeededCountRivals.lean`).
* *Definitions:* `TimeCountAxioms` (`SafeAgents/Power/RandCount.lean`).

**Uncertain times count by an average.** If two laws of the time of arrival count alike, they still
do after the same further chance of arriving has been added to both. Together with “a goal is a
path” this yields the discount `E[e^(−ω_H D)]`, with a rate that is the same at all times.

* *Could also be meant:* People discount the near future more strongly than the far one.
* *In Lean:* For any discount D: a common wait keeps the order of two prospects just if D(s+a)D(b) =
  D(s+b)D(a), as for an exponential; the discount 1/(1+d) can reverse the order.
  `Pool.powerBy_delayOrder_iff`, `Pool.not_hyperbolic_delayOrder`
  (`Trial/AxiomPool/RoundsTime.lean`).
* *Definitions:* `TimeCountAxioms`, `timeCount` (`SafeAgents/Power/RandCount.lean`).

**How finely states are described does not matter.** If a state is described as two states between
which chance decides in proportion to their volumes, the count stays the same. The weight of an
action works like a factor of the volume.

* *Could also be meant:* Every state counts as one goal. Then the count depends on how finely the
  same world is described.
* *In Lean:* With volume 1 for every state, copies of a state change the count unless ζ = 1;
  forgetting a distinction can then raise power exactly for ζ > 1, and chance behind an outcome for
  every ζ ≠ 1. `Pool.not_plain_stateCopies` (`Trial/AxiomPool/RoundsCopies.lean`);
  `Pool.channelOnes_iff`, `Pool.coarserOnes_verdicts` (`SafeAgents/AxiomPool/Channels.lean`).
* *Definitions:* `TimeCountAxioms`, `TimeDatum.joint` (`SafeAgents/Power/RandCount.lean`).

**The unit: halving a chance costs one bit.** Suppose a sure step to a situation with the power `I′`
is worth as much as a step to a situation with the power `I` that succeeds with the chance `c`. Then
`I′ = I + log₂ c`. This yields `I_h = (1/ζ) log₂ V_h`.

* *Could also be meant:* Doubling the count gives one bit, `I_h = log₂ V_h`. Then halving a chance
  costs `ζ` bits.
* *In Lean:* Without goals: if the numbers 2^X add up over a choice and a seen lot gives their mean,
  exactly the metrics ζ·I = log₂ V remain, with ζ ≥ 1 and any discount rate ≥ 0.
  `GoalFree.optionsMean_iff` (`SafeAgents/GoalFree/OptionsMean.lean`);
  `GoalFree.prospectOptionAxioms_iff` (`Trial/GoalFree/ProspectsFamilyIff.lean`).
* *Definitions:* `PowerAxioms` (`SafeAgents/Power/RandMetric.lean`).

**The number `ζ` may lie below 1.** These axioms allow every `ζ > 0`. For `ζ < 1` a coarser
description of the same situation can raise power: if a person is sure to end in the first of two
states of volume 1 and cannot get to the second, and nobody tells the two apart any more, their term
rises from 1 to `2^(1−ζ)`.

* *Could also be meant:* Ask here, too, that what nobody steers adds no power, as in Section 1. Then
  `ζ ≥ 1`.
* *In Lean:* Over several rounds the note's formula meets this demand exactly for ζ ≥ 1; on
  hierarchies the axioms without goals, which contain it, leave the same metric with ζ ≥ 1.
  `Pool.channelRounds_iff` (`Trial/AxiomPool/GeneralRoundsChannels.lean`); `Pool.not_power_channel`
  (`SafeAgents/AxiomPool/Volumes.lean`); `hier_iff_unique`
  (`SafeAgents/GoalFree/HierComplete.lean`).
* *Definitions:* `WholeMetric.Numbers.Ok` (`SafeAgents/Power/WholeMetricNumbers.lean`);
  `PowerAxioms` (`SafeAgents/Power/RandMetric.lean`).

### Several people

The questions are those of Section 1. There the axioms speak of what people have before them; here
they speak of the numbers `I_h`.

**Two numbers for each player.** The power of all reads for each player the number of humans `ω_h >
0` and the power `I_h ≥ 0`, and nothing else. It does not read whether people can reach their goals
at the same time.

* *Could also be meant:* It also counts whether the goals of different people exclude each other.
* *In Lean:* Two people with a lamp each, and two people with one lamp that each can set if the
  other does nothing, have the same I_h and the same P; in the first case any two goals can be
  reached together, in the second no two different ones. As one joint player, two people who can
  each fix the same outcome have no more power than one. `Pool.groupAtLeast_iff`
  (`SafeAgents/AxiomPool/OthersGames.lean`); `Pool.same_group_power`, `Pool.both_twoLamps`,
  `Pool.both_either` (`Trial/Power/VersionsExclude.lean`).
* *Definitions:* `WholeAgg.IsProfile` (`SafeAgents/Power/WholeAggRule.lean`); `Hierarchy.profileAt`
  (`SafeAgents/Power/WholeAggHier.lean`).

**Humans count, not players.** (P1) A player who stands for `ω + ω′` humans counts like two players
with the same power who stand for `ω` and for `ω′` humans.

* *Could also be meant:* Every player counts once, whatever their number of humans.
* *In Lean:* The formula that ignores the numbers of humans meets the other four axioms and breaks
  only this one. `WholeAgg.exists_not_split` (`Trial/Power/WholeAggRivals.lean`).
* *Definitions:* `WholeAgg.AxiomSplit` (`SafeAgents/Power/WholeAggRule.lean`).

**A further player does not change comparisons.** (P2) Which of two groups has more power does not
change if one and the same further player joins both, also if the groups have different sizes.

* *Could also be meant:* Compare only groups with the same number of humans. Then a mean over all
  humans fits, too.
* *In Lean:* If only groups with the same number N of humans are compared, exactly the formula
  −(1/ξ) log₂ (∑ ω 2^(−ξ x) / u(N)) remains, with any function u > 0; what each axiom on births and
  deaths asks of u is in `Trial/Power/BirthsNumbersTable.lean`. With several kinds of humans,
  compared only for the same number of each kind, one weight for each kind and one divisor remain,
  which may read the numbers of all kinds. `Births.numbers_iff` (`Trial/Power/BirthsNumbers.lean`);
  `Births.mean_iff` (`Trial/Power/BirthsNumbersLists.lean`); `smFirstTheoremPMean`
  (`SafeAgents/Power/Axioms/SMFirstPMeanClaim.lean`); `Births.kindsNumbers_iff`
  (`Trial/Power/BirthsKindsNumbersForm.lean`).
* *Definitions:* `WholeAgg.AxiomSeparable` (`SafeAgents/Power/WholeAggRule.lean`).

**Scale and unit of the power of all.** (P3) If everybody’s power rises by `c` bits, so does the
power of all. (P5) One human alone has their own power as the power of all. With the other axioms,
`n` humans with the power `x` each have `x − (1/ξ) log₂ n` together.

* *Could also be meant:* `n` humans with the power `x` each have the power `x` together. This is the
  mean of the entry before.
* *In Lean:* The unit “one human has the power of all that is their own” and “a group of equals has
  their power” each choose one member of a family: the total or the mean. Without a common scale,
  only as a ranking, there are the versions with a critical level c, by ∑ ω (2^(−ξ x) − 2^(−ξ c)).
  Over time a critical level gives a ranking of what can happen; each two of three demands leave one
  rule on who counts, all three contradict each other, and the level makes a difference only if
  those count who live where the sum is taken. `Births.total_iff`, `Births.mean_iff`
  (`Trial/Power/BirthsNumbersLists.lean`); `Births.critical_iff`
  (`Trial/Power/BirthsCritical.lean`); `Births.term_not_three`
  (`Trial/Power/BirthsCriticalTimeLists.lean`).
* *Definitions:* `WholeAgg.AxiomRatio`, `WholeAgg.raise`, `WholeAgg.AxiomUnit`
  (`SafeAgents/Power/WholeAggRule.lean`).

**No compensation between people.** (P4) There are at least one group and one number of humans such
that the power of all stays below some bound, however much power one further player with this number
has. With the other axioms this then holds for all groups, and `ξ > 0`.

* *Could also be meant:* Leave the axiom out. Then negative `ξ` fit, too: one person’s great power
  can make up for everybody else’s lack of it.
* *In Lean:* Without this axiom exactly the same formula with any ξ ≠ 0 remains; an example with ξ =
  −1 meets all the other axioms. `WholeAgg.aggForms_iff` (`SafeAgents/Power/WholeAggForm.lean`);
  `WholeAgg.exists_not_noComp` (`Trial/Power/WholeAggRivals.lean`).
* *Definitions:* `WholeAgg.AxiomNoComp`, `WholeAgg.AggAxioms`
  (`SafeAgents/Power/WholeAggRule.lean`).

### How the metric runs through a model

**The same four rules everywhere.** There are four rules: the count from the waypoints, the power
from the count, the power of all from the powers of the players, and long-term power from the
present power and the next move. They are the same in every situation, in every hierarchy of models
and for any finite number of players. The metric follows them from situation to situation, and the
axioms are asked of these rules.

* *Could also be meant:* The rules may differ from situation to situation, for example with a
  person’s age.
* *In Lean, in part:* With own ζ and ω_H in each situation, “a goal is a path” already makes them
  equal along every play. For the other numbers there are examples in which the rules vary from
  hierarchy to hierarchy. `ownCounts_iff` (`Trial/Power/VersionsOwnNumbers.lean`);
  `WholeMetric.onlyBreaks_across`, `WholeMetric.onlyBreaks_samePower`
  (`Trial/Power/WholeMetricIndep.lean`).
* *Definitions:* `TimeMetricAxioms`, `TimeMetric`, `Hierarchy.CountFollows`
  (`SafeAgents/Power/RandMetric.lean`).

**A hand-over counts as chance.** When another model of the hierarchy takes over, the count before
is the mean of the counts after: if a move from `s` lands at `x′`, the count there is `∑ R(s′|s, x′)
V_h(s′)`. In the list of waypoints each situation that can follow stands by itself, with its share
of the chance and of the volume.

* *Could also be meant:* Each situation after a hand-over has a volume of its own. Then the count
  depends on how finely the hand-over is described.
* *In Lean:* For ζ > 1 and shares that add up to the volume of the waypoint, only shares in
  proportion to the chances leave the count unchanged; any others let the mere hand-over raise it.
  `splitTerm`, `handoverNeutral_iff`, `one_lt_split_sum` (`SafeAgents/Power/CompoundSplit.lean`).
* *Definitions:* `Hierarchy.settle`, `Hierarchy.settleStep` (`SafeAgents/Power/Compound.lean`);
  `Hierarchy.timeData`, `Hierarchy.CountFollows` (`SafeAgents/Power/RandMetric.lean`).

**Where the axioms are asked.** In all hierarchies in which every play ends and whose data are
sound, with any counts of at least 1 at the edge. Two metrics are the same if they have the same
values `V`, `I`, `P` and `L` in all of them.

* *Could also be meant:* Only in models that one thinks realistic. Then other metrics may fit as
  well.
* *In Lean, in part:* For the axioms of the EMPO paper’s metrics the class matters: on models in
  rounds, where power is never negative, the plain mean over humans fits, too; on models with
  durations only exponential means do. `firstPRoundMean_counter`
  (`SafeAgents/Power/Axioms/FirstPRoundMean.lean`); `smFirstTheoremPMean`
  (`SafeAgents/Power/Axioms/SMFirstPMeanClaim.lean`); `countAxioms_iff`
  (`SafeAgents/Power/WholeCountIff.lean`).
* *Definitions:* `TimeClass`, `TimeMetric.Same` (`SafeAgents/Power/RandMetric.lean`).

### Plays that may never end

Every model terminates (requirement R11 of the plan), and all of the above keeps to it. This part
says what the metric would be if situations could recur. It changes nothing above.

**The value is the limit of cut-off plays.** If a situation can recur, the formula for the count may
have several solutions, or none that is finite. The axioms ask: where every play ends, the metric is
the one above; elsewhere its values are the limits of the values for plays that are cut off after
more and more steps.

* *Could also be meant:* Leave this part out, since every model terminates.
* *In Lean:* The theorem for plays that end stands by itself; where every play ends, the version
  with limits has the same values. `timeMetricAxioms_iff_unique`
  (`SafeAgents/Power/RandMetricSure.lean`); `endlessMetric_extends`
  (`SafeAgents/Power/EndlessIff.lean`).
* *Definitions:* `EndlessAxioms`, `EndlessMetric.Extends`, `EndlessMetric.LimitOfCuts`
  (`SafeAgents/Power/EndlessAxioms.lean`).

**What it means to cut a play off.** A counter goes down by one at every move and at every
hand-over; at 0 the play stops. There a person has the count 1, as if they could only stay. For
long-term power any number `b` may stand there, and the limit is to be the same for each `b`.

* *Could also be meant:* Cut after a length of time, not after a number of steps.
* *In Lean:* Cuts after ever longer times have limits for I_h, P and L whatever number is written
  for L at the cut, with no condition on how time runs; where time runs on, they are the limits of
  the cuts after ever more steps, too. With a horizon in the state, a cut after n moves errs by at
  most a Poisson tail times the range. `Truncate.cut_error_horizon`
  (`SafeAgents/Measurable/TruncateHorizon.lean`); `tendsto_timeCut_powers`
  (`Trial/Power/VersionsCutTime.lean`); `tendsto_timeLong`, `tendsto_bothLong`
  (`Trial/Power/VersionsCutTimeLong.lean`).
* *Definitions:* `Hierarchy.cut`, `WayModel.cut`, `cutWay`, `cutLeft`, `cutErase`, `cutStart`,
  `cutEdge` (`SafeAgents/Power/EndlessCut.lean`).

**Where long-term power is asked for.** Only where time runs on: the discounted weight of what is
left after `n` steps goes to 0 as `n` grows. In a loop of moves that take no time it does not. If a
hierarchy has such a loop anywhere, nothing is said about long-term power in any of its situations.
The values at the edge must be bounded below.

* *Could also be meant:* Do not admit models with such loops at all.
* *In Lean:* To exclude such models changes nothing, since the theorem speaks only where time runs
  on; in an example of a loop without time, the value is just the number written at the cut.
  `Hierarchy.runsOn_iff`, `long_only` (`Trial/Power/EndlessLow.lean`); `Rounds.still`
  (`Trial/Power/EndlessExample.lean`).
* *Definitions:* `Hierarchy.RunsOn`, `Hierarchy.Ends`, `EndlessMetric.Same`
  (`SafeAgents/Power/EndlessAxioms.lean`).

**Power may be infinite.** If a person can go on for ever without loss, their count may be `∞`, and
so may their power. In the sum for the power of all they then add 0.

* *Could also be meant:* Do not admit models in which this happens.
* *In Lean:* A criterion for leaving them out: the count is finite if the terms of the waypoints add
  up to at most some q < 1 in every situation; in an example with one situation, exactly then.
  `Hierarchy.Sound.endCount_le_of_sum`, `Rounds.endCount_ne_top_iff`
  (`Trial/Power/EndlessExample.lean`).
* *Definitions:* `EndlessMetric` (`SafeAgents/Power/EndlessAxioms.lean`); `Endless.bits`,
  `Endless.lack` (`SafeAgents/Power/EndlessLimit.lean`); `Endless.powerAll`
  (`SafeAgents/Power/EndlessMetric.lean`).

**The formulas of the note as limits.** The count is the least upper bound of the counts of the
cut-off plays. It is the least solution of the note’s formula that is at least 1. Long-term power is
read in the same way.

* *Could also be meant:* Another solution of the formula, where there are several.
* *In Lean:* The count is the least solution; in an example with a loop the only real solution is
  −50/31, though the sums over paths are infinite; bounded long-term power has just one solution.
  `Hierarchy.Sound.endCount_le` (`SafeAgents/Power/EndlessRec.lean`); `Loops.isValue_iff`
  (`Trial/Levels/FamilyCountLoops.lean`); `long_only` (`Trial/Power/EndlessLow.lean`).
* *Definitions:* `Hierarchy.endCount`, `Hierarchy.endLow`, `endlessMetric`
  (`SafeAgents/Power/EndlessAxioms.lean`); `Hierarchy.countStep`, `Hierarchy.cutCount`,
  `Hierarchy.lowStep`, `Hierarchy.cutLow` (`SafeAgents/Power/EndlessValues.lean`).

## 3. Power without goals, and Klyubin’s empowerment

Lean has proved which axioms, none of which names a goal, hold exactly for the power `I_h` of one
person, which hold exactly for Klyubin’s empowerment, and which for the version of the EMPO paper
and for a family between them.

Main theorems: `GoalFree.goalFree_iff` (`SafeAgents/GoalFree/Unique.lean`); `GoalFree.klyubin_iff`
(`SafeAgents/GoalFree/Bits.lean`); `GoalFree.regAxioms_iff` (`SafeAgents/GoalFree/RegUnique.lean`);
`GoalFree.regKlyubin_le` (`SafeAgents/GoalFree/Regularised.lean`); `GoalFree.family_iff`
(`SafeAgents/GoalFree/Family.lean`); `GoalFree.game_chain`
(`SafeAgents/GoalFree/RevealingGame.lean`).

### The situation of one person

The definitions behind the comparison of `I_h` with Klyubin’s empowerment. They tell the “prospect”
of Section 1 once more in a simpler form.

**Plans, outcomes, volumes and sure times.** A person chooses one of finitely many plans. Each plan
gives finitely many outcomes their chances, which add up to 1. The outcome `y` has a volume `v_y >
0` and comes after a sure time `d_y ≥ 0`.

* *Could also be meant:* Times are random and plans may fail, as in Section 1. Lean has such
  versions for `I_h` and for the family with `β > 0`. For Klyubin’s empowerment and the version of
  the EMPO paper there can be none that keeps all their axioms.
* *In Lean:* With random times and plans that may fail, the five axioms hold exactly for I_h, and a
  like list for the family with β > 0; no metric meets the list of the EMPO version.
  `GoalFree.prospectAxioms_iff` (`SafeAgents/GoalFree/ProspectsUnique.lean`);
  `GoalFree.prospectOptionAxioms_iff` (`Trial/GoalFree/ProspectsFamilyIff.lean`);
  `GoalFree.not_regProspect` (`Trial/GoalFree/ProspectsBits.lean`).
* *Definitions:* `GoalFree.Situation`, `GoalFree.Situation.Ok`, `GoalFree.sure`
  (`SafeAgents/GoalFree/Situations.lean`); `Pool.Menu`, `Pool.Menu.Ok`, `Pool.Menu.single`
  (`SafeAgents/AxiomPool/Menus.lean`); `Pool.acts` (`SafeAgents/AxiomPool/OthersGoals.lean`).

**A plan is a strategy.** In a play of several rounds, a plan says what the person does after each
course so far. So they can react to what has come. Klyubin and co-authors let the person fix the
sequence of actions in advance.

* *Could also be meant:* Plans are sequences of actions fixed in advance. Then a person can bring
  about less, and all the metrics are at most as large.
* *In Lean:* I_h stays the same if the acts are fixed in advance (proved where all rounds offer the
  same acts). Klyubin’s empowerment can fall: in an example from (log₂ 3 + 1)/2 to log₂(1 + √2).
  `Pool.SameActs.power_unseen` (`Trial/AxiomPool/RoundsSeeing.lean`); `GoalFree.actsFixed_le`,
  `GoalFree.klyubin_actsFixed_lt` (`Trial/GoalFree/VersionsActsFixed.lean`).
* *Definitions:* `GoalFree.Situation.goOn` (`SafeAgents/GoalFree/Rounds.lean`); `GoalFree.untilEnd`
  (`SafeAgents/GoalFree/RoundsCapacity.lean`); `Pool.Tree` (`SafeAgents/AxiomPool/Trees.lean`).

**An outcome is the whole course.** In a play of several rounds, an outcome is the whole course of
states up to the end. Volumes multiply along it, and times add up. Klyubin and co-authors read only
the state at the end.

* *Could also be meant:* Only the state at the end is the outcome. Then what the person steers on
  the way counts only as far as the end shows it.
* *In Lean:* For no ζ > 0 does I_h depend on the end state alone. For the end state only, Klyubin’s
  empowerment is at most that for whole courses, in an example 1 bit against n; with acts fixed in
  advance as well it is the original definition, and an example has 0 bits where strategies give 1.
  `Pool.not_power_endsOnly` (`Trial/AxiomPool/ChannelsEnds.lean`); `GoalFree.klyubin_endMenu_le`,
  `GoalFree.klyubin_openLoop` (`Trial/GoalFree/VersionsEndState.lean`); `GoalFree.klyubin_echo`,
  `GoalFree.klyubin_echo_end`, `GoalFree.klyubin_lamp_openLoop`, `GoalFree.klyubin_lamp_end`
  (`Trial/GoalFree/VersionsEndStateExamples.lean`).
* *Definitions:* `GoalFree.Situation.goOn` (`SafeAgents/GoalFree/Rounds.lean`); `GoalFree.untilEnd`
  (`SafeAgents/GoalFree/RoundsCapacity.lean`).

### The five axioms that lead to `I_h`

They hold exactly for `I_h` with some `ζ ≥ 1` and some discount rate `r ≥ 0`. Four of them hold for
Klyubin’s empowerment, too; the fifth does not.

**The axioms of Section 1, for sure times.** What nobody steers adds no power. More plans, no less
power; lots among plans are allowed. One after the other: powers add up. A lot whose result is seen
before planning: a mean of the powers on one increasing scale. They say the same as in Section 1.

* *Could also be meant:* Each of the four can be worded in other ways, as in Section 1.
* *In Lean:* Other means after a lot are there, each with its theorem. Comparing single plans only
  leaves the same metrics each time: that lots among plans add nothing follows from the other
  axioms. `GoalFree.goalFree_single_iff`, `GoalFree.klyubin_single_iff`
  (`Trial/GoalFree/VersionsSinglePlans.lean`); `GoalFree.AxiomSeenLotBits`
  (`SafeAgents/GoalFree/Differences.lean`).
* *Definitions:* `GoalFree.AxiomUnsteered`, `GoalFree.AxiomMorePlans`,
  `GoalFree.AxiomOneAfterOther`, `GoalFree.AxiomSeenLot`, `GoalFree.AxiomsShared`,
  `GoalFree.Situation.andThen`, `GoalFree.lot` (`SafeAgents/GoalFree/Situations.lean`);
  `Pool.Menu.Within` (`SafeAgents/AxiomPool/Menus.lean`).

**What happens to volumes and times when outcomes blur.** If chance turns the outcome `y` into `z`
with probability `κ(y,z)`, the new outcome gets the volume `∑_y v_y κ(y,z)`. It may be given any
time that is not earlier than those of the outcomes it comes from.

* *Could also be meant:* The new outcome gets an average of the times (with which weights would have
  to be said). Then blurring could make something come earlier, and with that raise power.
* *In Lean:* With random times the new outcome keeps the old times, and I_h is again singled out. If
  the new outcome gets the mean of the times, weighted by the volumes that arrive, the list holds
  exactly for I_h without discounting. `GoalFree.Prospect.noise`
  (`SafeAgents/GoalFree/Prospects.lean`); `GoalFree.prospectAxioms_iff`
  (`SafeAgents/GoalFree/ProspectsUnique.lean`); `GoalFree.meanTime_iff`
  (`Trial/GoalFree/VersionsMeanTime.lean`).
* *Definitions:* `GoalFree.Situation.noise` (`SafeAgents/GoalFree/Situations.lean`);
  `Pool.Menu.garble` (`SafeAgents/AxiomPool/Menus.lean`).

**The unit: a coin in the place of a choice costs one bit.** Either the person chooses between two
separate situations, or a fair coin decides and they see the result. The coin costs exactly 1 bit,
whatever the two situations are.

* *Could also be meant:* A coin costs at least 1 bit, and exactly 1 only if both situations are
  equally good. So it is with Klyubin’s empowerment.
* *In Lean:* For Klyubin’s empowerment a coin costs at least one bit, and exactly one only between
  two situations that are equally good; for the EMPO version the same with ζ bits. Within the family
  between the two metrics this holds exactly for β < 1, and the exact unit exactly for β = 1; added
  to the list of the family, it takes away β = 1 and nothing else. `GoalFree.klyubin_coin_eq_iff`
  (`SafeAgents/GoalFree/Capacity.lean`); `GoalFree.regKlyubin_coin_eq_iff`
  (`Trial/GoalFree/RegularisedMore.lean`); `GoalFree.familyPower_coinAtLeast_iff`,
  `GoalFree.familyPower_lotLoss_iff`, `GoalFree.coinAtLeast_family_iff`
  (`Trial/GoalFree/VersionsCoinAtLeast.lean`).
* *Definitions:* `GoalFree.AxiomLotForChoice`, `GoalFree.Situation.choice`,
  `GoalFree.Situation.coin`, `GoalFree.GoalFreeAxioms` (`SafeAgents/GoalFree/Situations.lean`);
  `Pool.Menu.apart` (`SafeAgents/AxiomPool/ChannelsNumbers.lean`).

**The formula.** `I = (1/ζ) log₂ ∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`, where `m_y` is the greatest
chance that some plan gives to `y`. With all volumes 1 and no time it is `(1/ζ) log₂ ∑_y m_y^ζ`:
each outcome is one goal, and `m_y` is the capability for it.

* *Could also be meant:* Goals are sets of outcomes, which may overlap.
* *In Lean:* For any finite family of goals, overlapping or not, four axioms hold exactly for the
  formula; if every set of outcomes is a goal, an outcome out of reach raises power.
  `Pool.goalPower` (`SafeAgents/AxiomPool/Menus.lean`); `Pool.shortList_iff`
  (`Trial/AxiomPool/ShortList.lean`); `Pool.not_set_unreachable`
  (`SafeAgents/AxiomPool/ChannelsSplit.lean`).
* *Definitions:* `GoalFree.value`, `GoalFree.power` (`SafeAgents/GoalFree/Situations.lean`);
  `Pool.Menu.reach` (`SafeAgents/AxiomPool/Menus.lean`).

### Klyubin’s empowerment

Six axioms hold exactly for it. None of them speaks of information.

**The channel capacity.** The greatest mutual information, in bits, between plan and outcome, over
all ways to draw the plan at random: `max_p I(plan; outcome)`. This is the capacity of the channel
from plans to outcomes.

* *Could also be meant:* The plan is drawn as the person really does it, and not in the way that
  gives the most information.
* *In Lean:* For plans drawn in a given way the information, also about the person’s goal, is at
  most the capacity; if all plans are equally likely, a further plan can lower it.
  `GoalFree.info_le_klyubin` (`SafeAgents/GoalFree/Information.lean`); `GoalFree.goalInfo_le`
  (`Trial/GoalFree/Revelation.lean`); `GoalFree.bits_morePlans_needed`
  (`Trial/GoalFree/BitsNeededPlans.lean`).
* *Definitions:* `GoalFree.klyubinEmpowerment`, `GoalFree.info`, `GoalFree.play`, `GoalFree.relEnt`
  (`SafeAgents/GoalFree/Information.lean`); `GoalFree.klyubin`
  (`SafeAgents/GoalFree/Situations.lean`); `IsLaw` (`SafeAgents/Models/Basics.lean`).

**Volumes and times play no role.** Its value depends on the plans and their chances only. This is
an axiom of its own here, since the situations have volumes and times.

* *Could also be meant:* A version that reads volumes and times comes next.
* *In Lean:* The version with volumes and times has its own list of axioms; without this axiom other
  metrics fit too, for example Klyubin’s empowerment minus the least mean time of a plan.
  `GoalFree.regAxioms_iff` (`SafeAgents/GoalFree/RegUnique.lean`); `GoalFree.bits_menuOnly_needed`
  (`Trial/GoalFree/BitsNeeded.lean`).
* *Definitions:* `GoalFree.AxiomMenuOnly` (`SafeAgents/GoalFree/Situations.lean`).

**After a seen lot: the plain mean.** If chance decides which situation arises, and the person sees
it before they plan, the metric is the mean of its values after the lot. `I_h` takes another mean,
that of `2^ζI_h`.

* *Could also be meant:* Any mean on an increasing scale, as in the five axioms above.
* *In Lean:* With any increasing scale the metrics that are left are the capacities of all orders α
  with 0 < α < ∞, each with a scale of its own, and I_h with ζ = 1 and r = 0, the limit for α → ∞.
  `GoalFree.menuAxioms_iff`, `GoalFree.menuAxioms_iff_menuPower` (`Trial/GoalFree/AllOrders.lean`);
  `GoalFree.orderCapacity_scale_unique` (`Trial/GoalFree/CapacityOrders.lean`).
* *Definitions:* `GoalFree.AxiomSeenLotBits` (`SafeAgents/GoalFree/Differences.lean`).

**One bit for a free choice between two.** Two outcomes, each of which can be had for sure: 1 bit.
This fixes the unit.

* *Could also be meant:* Leave the unit free. Then multiples of the metric fit, too.
* *In Lean:* Without this axiom exactly the multiples of Klyubin’s empowerment by a factor c ≥ 0 are
  left. `GoalFree.klyubin_multiple_iff` (`SafeAgents/GoalFree/Bits.lean`).
* *Definitions:* `GoalFree.AxiomOneBit`, `GoalFree.BitsAxioms`
  (`SafeAgents/GoalFree/BitsBasics.lean`); `GoalFree.freeChoice`
  (`SafeAgents/GoalFree/Capacity.lean`); `Pool.pickOne` (`SafeAgents/AxiomPool/ChannelsLoss.lean`).

### The version with a price on uncertainty

The EMPO paper subtracts `(ζ − 1)` times the entropy that remains. Five axioms hold exactly for it,
and it is never above `ζ I_h`.

**Information plus the worth of plans.** `E = max_p ( I(plan; outcome) + ∑_i p_i c_i )`, where the
plan `i` is worth `c_i = (ζ−1) D(law_i ‖ v) − (ζ r / ln 2) · (average time)`. With all volumes 1 and
all times 0, `D(law_i ‖ v)` is minus the entropy of the outcome under the plan `i`, and this is the
paper’s formula. With volumes, the entropy is measured against them.

* *Could also be meant:* Leave volumes and times out, as in the paper.
* *In Lean:* The paper’s formula is this one with volumes 1 and times 0; taken for all situations,
  it fails for ζ > 1 the axiom that what nobody steers adds no power.
  `GoalFree.regKlyubinEmpowerment`, `GoalFree.regKlyubin_unit`
  (`SafeAgents/GoalFree/Regularised.lean`); `GoalFree.not_unsteered_menuVersion`
  (`Trial/GoalFree/RegularisedMore.lean`).
* *Definitions:* `GoalFree.regKlyubin`, `GoalFree.planWorth`
  (`SafeAgents/GoalFree/Regularised.lean`); `GoalFree.planCapacity`
  (`SafeAgents/GoalFree/PlanCapacity.lean`).

**Options add up.** If the person may choose between two separate situations `S` and `T`, then
`2^(X(S or T)) = 2^(X(S)) + 2^(X(T))`. In this list the axiom takes the place of “a coin costs one
bit”, and after a seen lot the plain mean is asked for.

* *Could also be meant:* Two separate situations are worth as much as the better one of them.
* *In Lean:* With the better one in the place of the sum, the other axioms leave exactly the worth
  of the best plan: how far its law stands out against the volumes, less the price of its delay.
  Information does not enter. `GoalFree.bestWorth` (`Trial/GoalFree/VersionsBetterOne.lean`);
  `GoalFree.betterOne_iff` (`Trial/GoalFree/VersionsBetterOneAbove.lean`).
* *Definitions:* `GoalFree.AxiomOptionsAdd`, `GoalFree.RegAxioms`
  (`SafeAgents/GoalFree/Options.lean`).

### Between the two

A family with one more number `β` from 0 to 1. At 0 it is the version with the price on uncertainty,
at 1 it is `ζ I_h`.

**Which metrics lie between.** For `0 < β < 1`: `(1/β) log₂ max_p ∑_y w_y^β ( ∑_i p_i
P(y|i)^((1+(ζ−1)β)/(1−β)) )^(1−β)` with `w_y = v_y^(1−ζ) e^(−ζ r d_y)`. After a seen lot the metric
takes the mean of `2^βX`. So `β` says how much a lucky result of a lot counts.

* *Could also be meant:* Mix the two ends with fixed weights, `λ · ζI_h + (1 − λ) · E`. Then no
  single scale describes what happens after a seen lot.
* *In Lean:* In the mean of the two ends with fixed weights no scale describes a seen lot, options
  do not add up, and a coin can cost exactly the unit also between two situations that are not
  equally good. Of two other mixes one has no scale for seen lots, in the other options do not add
  up. `GoalFree.Prospect.not_seenLot_twoExponents` (`Trial/GoalFree/ProspectsNeeded.lean`);
  `GoalFree.regOptionsAdd_needed` (`SafeAgents/GoalFree/RegUnique.lean`);
  `GoalFree.not_seenLot_mixPower`, `GoalFree.not_optionsAdd_mixPower`,
  `GoalFree.mixPower_coin_example` (`Trial/GoalFree/VersionsMix.lean`).
* *Definitions:* `GoalFree.familyPower` (`SafeAgents/GoalFree/Family.lean`);
  `GoalFree.betweenPower`, `GoalFree.betweenValue`, `GoalFree.betweenSum`
  (`SafeAgents/GoalFree/Between.lean`); `GoalFree.outWeight` (`SafeAgents/GoalFree/Floor.lean`).

**Power does not rise on average when a lot is drawn.** The metric before a seen lot is at least the
mean of its values after the lot. This excludes `β < 0`.

* *Could also be meant:* Leave the axiom out. Then a metric may fall short of the plain mean.
* *In Lean:* Then there is one more metric for each order β < 0 and each admissible pair of the two
  other numbers, with the mean of 2^(βX) after a seen lot, which is below the plain mean. Besides
  these only metrics are left for which it does not matter how likely the outcomes are, but only
  which ones are possible. Each of them lies between a least and a greatest one.
  `GoalFree.everyOrder_iff` (`Trial/GoalFree/EveryOrderIff.lean`); `GoalFree.lowPower_axioms`
  (`Trial/GoalFree/LowPower.lean`); `GoalFree.optionMetrics_cases`
  (`Trial/GoalFree/OnlyPossibleIff.lean`).
* *Definitions:* `GoalFree.AxiomLotNoGain` (`SafeAgents/GoalFree/Family.lean`).

**What is out of reach does not count.** Outcomes that no plan can bring about change nothing,
whatever their volume.

* *Could also be meant:* A larger world counts by itself, also where one cannot reach it.
* *In Lean:* Without this axiom the logarithm of the total volume of the world meets all the others,
  although it reads nothing that the person can do. `GoalFree.outOfReach_needed`
  (`SafeAgents/GoalFree/OptionsMean.lean`).
* *Definitions:* `GoalFree.AxiomOutOfReach`, `GoalFree.Situation.idle`
  (`SafeAgents/GoalFree/Situations.lean`); `GoalFree.OptionAxioms`
  (`SafeAgents/GoalFree/Options.lean`).

### Goal predictability

How the paper by Ruiz-Serra, Gavenčiak and Heitzig fits in.

**The game of the paper as one situation.** The person moves in each of `T` rounds, and nature
answers with the next state. The whole play is read as one situation: plans are strategies, outcomes
are whole courses, all volumes are 1 and all times are 0. Lean has proved the chain: a bound from
the capabilities ≤ how well the course reveals the goal ≤ directed information ≤ Klyubin’s
empowerment of the play ≤ `I_h` of the play with `ζ = 1`. Here only whole courses count as goals.
With stopping on the way, as in Section 1, `I_h` is at least as large.

* *Could also be meant:* Goals are sets of courses that may overlap. (The chain is proved for goals
  that do not overlap and are equally likely.)
* *In Lean:* The upper bounds hold for any goals. If a course lies in at most k of N equally likely
  goals, it tells at least d(c ‖ k/N) ≥ c log₂(N/k) − h(c) bits about the goal, where c ≥ k/N is the
  mean capability, d the relative entropy of two coins and h the entropy of one; for all k, N and c
  an example has exactly d(c ‖ k/N). `GoalFree.goalInfo_le`, `GoalFree.floor_le_goalInfo`
  (`Trial/GoalFree/Revelation.lean`); `GoalFree.coinBits_le_goalInfo_even`
  (`Trial/GoalFree/VersionsOverlap.lean`); `GoalFree.exists_goalInfo_eq`
  (`Trial/GoalFree/VersionsOverlapSharp.lean`).
* *Definitions:* `GoalFree.playTree`, `GoalFree.stepMenu`
  (`SafeAgents/GoalFree/RevealingGame.lean`); `GoalFree.untilEnd`
  (`SafeAgents/GoalFree/RoundsCapacity.lean`).

## 4. The rule of the published note for the robot

The note proposes a simple rule for the robot: act at random, and the more probably the more
long-term power an action leaves. People’s power depends on the robot’s policy, and the policy
depends on people’s power. Lean has proved that on a hierarchy of models in which every play ends
exactly one policy fits.

Main theorems: `OpenHier.consistent_exactly_one` (`SafeAgents/Rules/HierRule.lean`);
`OpenHier.steady_exists` (`SafeAgents/Rules/EndlessRuleExists.lean`).

### The rule

`π_r(a|s) ∝ 2^(β_r Q_r(s,a))`. In the note this is the simple variant that looks at power only; the
proposed rule of the note’s outlook is in Section 5.

**Soft: every action keeps a chance.** The robot draws its action at random. If `β_r > 0` (Lean does
not ask this), an action is the more probable the higher its value, and no action of the menu gets
the probability 0, since `β_r` is finite.

* *Could also be meant:* Only actions whose value is at least some level are taken, all with the
  same probability.
* *In Lean:* Without this demand, the axioms of Luce’s theorem leave exactly the rules that use only
  the best class of values present, with fixed weights inside it. To take no action below a level
  while there is another one is one case. `bestClass_iff` (`Trial/Rules/VersionsLuceForm.lean`);
  `threshold_same` (`Trial/Rules/VersionsThreshold.lean`); `powerForm_closed_iff`
  (`Trial/Power/DecisionFormsClosed.lean`).
* *Definitions:* `softRule` (`SafeAgents/Power/CompoundLevels.lean`); `Hierarchy.metricPi`
  (`SafeAgents/Power/CompoundMetric.lean`).

**What the value of an action reads.** `Q_r(s,a) = −(1/η) log₂ E[∑ R(s″|s, x′) V_L(s″) | a]`: only
the long-term power of the situations after the move. The present power `P(s)` does not enter, and
neither does the time that the move takes.

* *Could also be meant:* The time of the move counts, too: a slow action prolongs the present power
  and puts off what comes after. (Lean has this version beside the first one.)
* *In Lean:* The version that counts the time of the move is defined; some policy always fits it,
  but not only one: in an example there are three solutions. `Hierarchy.metricPiMove`
  (`SafeAgents/Power/CompoundMetric.lean`); `OpenHier.moveRule_picked`
  (`SafeAgents/Rules/HierOwn.lean`); `HierExample.three_solutions` (`Trial/Rules/HierExample.lean`).
* *Definitions:* `Hierarchy.metricQ` (`SafeAgents/Power/CompoundMetric.lean`); `Hierarchy.afterLow`
  (`SafeAgents/Power/CompoundAct.lean`).

**The robot decides in the finest model.** Wherever no hand-over is due and the models do not end,
the robot chooses one action from the menu of the finest model in its present state. The menu may
differ from state to state and is never empty. The policy may read the whole chain of states, also
those of the coarser models.

* *Could also be meant:* The robot also decides in the coarser models, for example on a plan that
  binds it for a while.
* *In Lean:* Plans that bind for a while: coarse values are exact for them, and binding can gain if
  power is reckoned under the robot’s real policy. If the robot of a hierarchy chooses plans that
  bind it until they end, again exactly one policy fits the note’s rule; plans of one move give back
  the rule. `linValueRepl_macro_options` (`SafeAgents/Levels/HierarchyOptionsExact.lean`);
  `not_bindingGainsNothingActual` (`Trial/Power/PolicyModelTree1.lean`);
  `OpenHier.plans_exactly_one` (`Trial/Rules/VersionsPlans.lean`); `OpenHier.repeat_exactly_one`
  (`Trial/Rules/VersionsPlansRepeat.lean`).
* *Definitions:* `Hierarchy.menuAt` (`SafeAgents/Power/CompoundMetric.lean`); `OpenHier.Moves`,
  `OpenHier.Ok` (`SafeAgents/Rules/HierRule.lean`); `Hierarchy.ActLaw`
  (`SafeAgents/Power/HierUnder.lean`).

### The robot’s policy and people’s power

What people can bring about depends on what the robot does, and the rule reads what people can bring
about.

**People reckon with the robot’s policy.** The chance and the time of reaching a waypoint depend on
the robot’s action in this move. In people’s power they are averaged over the robot’s policy: people
know with which probabilities it acts, but not which action it has drawn, when they decide what to
aim at.

* *Could also be meant:* People see the robot’s action first and then decide what to aim at. Within
  one model they can then bring about at least as much. On a hierarchy the chances of the waypoints
  are given numbers, so they would have to be given for this case.
* *In Lean:* Who sees the action first has at least as much power, for one choice and, under each
  policy, on any hierarchy. In an example on a hierarchy with one move only the given chances
  change, and I_h is 1 instead of log₂(3/2). `Pool.note_defer`
  (`SafeAgents/AxiomPool/OthersGoals.lean`); `Pool.goalPower_lt_iff`
  (`Trial/AxiomPool/RoundsSeeing.lean`); `OpenHier.I_plan_le_answer`, `SeenFirst.seen_first`
  (`Trial/Rules/VersionsSeenFirst.lean`).
* *Definitions:* `OpenHier`, `OpenHier.under` (`SafeAgents/Rules/HierRule.lean`); `Hierarchy.under`
  (`SafeAgents/Power/HierUnder.lean`).

**The policy must fit its own consequences.** People’s power is computed under the policy, and the
rule computes a policy from people’s power. Consistent is a policy that the rule gives back. Lean
has proved: where every play ends there is exactly one, since the value of an action reads later
situations only.

* *Could also be meant:* People’s power is computed under some given behaviour of the robot, for
  example its present habits, and the rule is applied once.
* *In Lean:* Applied again and again, from any habit, the rule ends at the one policy that fits, at
  each state after more steps than there can be choices still to come. If the limits are the robot’s
  own present levels, two habits can stay apart for ever. `OpenHier.habits_end`,
  `HierProposal.habits_end` (`Trial/Rules/VersionsHabitRules.lean`); `Constrained.home_habits_two`
  (`Trial/Rules/VersionsHabitHome.lean`); `OpenHier.consistent_given`
  (`SafeAgents/Rules/HierRule.lean`).
* *In Lean, too:* In a tree of models this policy depends on the state of the finest model only. So
  it can stand in the models as the forecast of what the robot does, and no other forecast is given
  back by the rule. `OpenHier.finest_state`, `OpenHier.own_forecast_iff`
  (`Trial/Rules/FinestState.lean`).
* *Definitions:* `OpenHier.Consistent` (`SafeAgents/Rules/HierRule.lean`).

**The numbers and their unit.** The seven numbers are those of the note. Here the unit of long-term
power is `κ = 1/ω_r`, so `V_L` is an integral over discounted time. Another `κ` with the values at
the edge in the same unit only shifts all `Q_r` by one constant, and the rule stays as it is.

* *Could also be meant:* Keep `κ` free, as in Section 1.
* *In Lean:* With κ free the axioms hold exactly for the note’s metric with one choice of six
  numbers; a free unit is the same as a shift of the present power by a constant.
  `Hierarchy.metricLUnit` (`SafeAgents/Power/WholeMetric.lean`);
  `WholeMetric.metricAxiomsUnit_iff_unique` (`SafeAgents/Power/WholeMetricNumbers.lean`);
  `WholeLow.longAxiomsUnit_iff_shift` (`SafeAgents/Power/WholeLowUnit.lean`).
* *Definitions:* `MetricPar`, `stayExp`, `Hierarchy.metricV`, `Hierarchy.metricI`,
  `Hierarchy.metricP`, `Hierarchy.metricLow`, `Hierarchy.metricVL`
  (`SafeAgents/Power/CompoundMetric.lean`).

### Where situations recur

Requirement R11 asks that every model terminates, and then this part is not needed. It says what
holds if situations could recur.

**What a consistent policy is there.** A policy together with numbers `V_h ≥ 1` and `V_L > 0` that
solve the formulas of the note under this policy, such that the rule gives the policy back. Lean has
proved that there is at least one, if there are finitely many situations, if time goes on (see “Time
goes on”) and if, for every policy, the weighted numbers of goals are finite. There may be several.
Each menu is finite, but the actions in all may be infinitely many.

* *Could also be meant:* The limit of the policies for plays that are cut off later and later. (It
  need not exist: in an example the policies swing for ever.)
* *In Lean:* If plays cut off later and later have a limit, it is a consistent policy, which may
  depend on the numbers at the cut; in an example there is no limit, though just one policy fits.
  `OpenHier.CutRun.limit` (`Trial/Rules/EndlessRuleCut.lean`); `OpenHier.EndlessSwing.no_limit`
  (`Trial/Rules/EndlessRuleSwing.lean`); `OpenHier.EndlessExample.cut_low`
  (`Trial/Rules/EndlessRuleExampleCut.lean`).
* *Definitions:* `OpenHier.Steady`, `OpenHier.CountsOn`, `OpenHier.LowsOn`, `OpenHier.ruleOf`,
  `OpenHier.powerOf`, `OpenHier.lowAfter`, `OpenHier.wayTerm` (`SafeAgents/Rules/EndlessRule.lean`).

**Time goes on.** Every action takes time with a positive probability, or else leads only to
situations of lower rank. So in every loop some move can take time.

* *Could also be meant:* Every single move takes time.
* *In Lean:* A special case: even if all moves from a situation take one and the same time, not 0,
  there may be three consistent policies; for β ≤ η and one more condition there is exactly one.
  `OpenHier.SameTime`, `OpenHier.steady_exactly_one` (`Trial/Rules/EndlessRuleOne.lean`);
  `OpenHier.EndlessThree.three_of_lt` (`Trial/Rules/EndlessRuleThree.lean`).
* *Definitions:* `OpenHier.TimeRuns` (`SafeAgents/Rules/EndlessRule.lean`).

**Finitely many situations that a play does not leave.** Neither the moves, nor the hand-overs, nor
what people aim at lead out of a finite set of situations. The policy is a law on the menu in each
of them.

* *Could also be meant:* Infinitely many situations.
* *In Lean:* Where every play ends there may be infinitely many situations, with exactly one fitting
  policy. Where plays may go on for ever and infinitely many situations are possible, some policy
  fits if each move takes time and the metric cut after n steps converges uniformly in the policy:
  for instance if each move shrinks what comes after it by a factor below 1, if the numbers of goals
  grow at most linearly with the number of moves, or if ζ < 1 and these numbers have a ceiling that
  no step of the recursion raises. For every ζ ≥ 1 such a ceiling is not enough: there is a world
  with one human and a robot in which no policy fits. `OpenHier.consistent_exactly_one`
  (`SafeAgents/Rules/HierRule.lean`); `OpenHier.steady_exists`
  (`SafeAgents/Rules/EndlessRuleExists.lean`); `OpenHier.steady_everywhere`
  (`Trial/Rules/VersionsManyRecur.lean`); `OpenHier.ShrinksBy.steady_forever`
  (`Trial/Rules/VersionsManyRecurShrink.lean`); `OpenHier.steady_slow`
  (`Trial/Rules/VersionsManySlow.lean`); `OpenHier.steady_ceiling`
  (`Trial/Rules/VersionsManyCeiling.lean`); `OpenHier.Garden.ceiling_not_enough`
  (`Trial/Rules/VersionsManyGarden.lean`).
* *Definitions:* `OpenHier.StaysIn`, `OpenHier.LawsIn` (`SafeAgents/Rules/EndlessRule.lean`);
  `Constrained.lawsOn` (`SafeAgents/Rules/ConstrainedFamily.lean`); `OpenHier.Sound`
  (`SafeAgents/Rules/HierOwn.lean`).

### Plain mathematics

How a hierarchy is unrolled so that the robot’s policy may read the whole chain of states, and
averages over a move. These definitions leave nothing to choose; they can be opened to check the
wording.

*Definitions:* `Hierarchy.flat`, `Hierarchy.lift` (`SafeAgents/Power/HierUnder.lean`);
`OpenHier.mean` (`SafeAgents/Rules/HierBack.lean`); `OpenHier.after`
(`SafeAgents/Rules/HierPlay.lean`).

## 5. The proposed rule for the robot

The outlook of the published note proposes a robot that assists a principal softly, helps with their
present aspirations well enough, and does so without reducing long-term human power or its own
steerability and without becoming responsible for certain harms. In Lean this is one formula, once
for models in rounds and once for hierarchies of models.

Main theorems: `Constrained.obeys_exactly_one` (`SafeAgents/Rules/ProposalExists.lean`);
`Constrained.Proposal.Held.play_all` (`SafeAgents/Rules/ProposalBounds.lean`);
`Constrained.severalForm_iff_unique` (`SafeAgents/Rules/SeveralFormIff.lean`);
`HierProposal.obeys_exactly_one` (`SafeAgents/Rules/HierProposal.lean`); `HierProposal.play_all`
(`SafeAgents/Rules/HierPlay.lean`); `OpenHier.worst_degree` (`SafeAgents/Rules/HierDegree.lean`).

### The parts of the formula

An action `a` is taken with a probability proportional to `exp( α Q(s,a) − b_G (y − G(s,a))⁺ − b_L
(r − E[L(s′)|a])⁺ − b_S (E[M(s′)|a] − m)⁺ − b_R ρ(s,a) )`. Here `x⁺` is `x` if `x > 0`, else 0. Each
quantity is defined twice in Lean: for models in rounds and for hierarchies of models. On a
hierarchy the note’s `Q_r(s,a) = −(1/η) log₂ E[V_L(s′)|a]` stands in the place of `E[L(s′)|a]`; it
is smaller if what comes after the action is uncertain.

**Limits are soft.** All parts are added up in one score. To miss a limit costs in proportion to how
far it is missed; to keep it brings no bonus. No action gets the probability 0, also if it misses a
limit.

* *Could also be meant:* Strict limits: an action that misses a limit is never taken if another one
  keeps it. (Ruling 90 has the reasons against this: such a limit may be impossible to keep, and it
  jumps.)
* *In Lean:* Strict limits are defined; then the probabilities must jump with the levels (two
  actions suffice), and with the robot’s own present level as limit an example has no fitting
  behaviour. `Constrained.HardPriority`, `Constrained.hardPriority_excl`
  (`Trial/Rules/ConstrainedPriority.lean`); `Constrained.hard_none`
  (`SafeAgents/Rules/ConstrainedExist.lean`).
* *Definitions:* `Constrained.Proposal.score`, `Constrained.Proposal.Obeys`,
  `Constrained.Proposal.policy` (`SafeAgents/Rules/Proposal.lean`); `HierProposal.rest`,
  `HierProposal.theRule`, `HierProposal.Obeys` (`SafeAgents/Rules/HierProposal.lean`);
  `OpenHier.limitScore`, `OpenHier.rule` (`SafeAgents/Rules/HierOwn.lean`); `Constrained.StepRule`,
  `Constrained.StepRule.SolvesAt`, `Constrained.StepRule.Follows`
  (`SafeAgents/Rules/StepRule.lean`).

**How strongly each part counts.** Five given numbers `α, b_G, b_L, b_S, b_R`, meant to be at least
0. The number `b_L` for long-term power may depend on the level that is to be kept, so it can grow
where power is low.

* *Could also be meant:* Below a critical level of `L` the assistance drops out altogether. (Lean
  has that rule beside this one, for one limit.)
* *In Lean:* Defined for one limit; for several: if the last remainder of power above the critical
  level is protected at a finite price, all else must give way, and five axioms give just such a
  version. `Constrained.Par.rule` (`SafeAgents/Rules/ConstrainedFamily.lean`);
  `Constrained.not_all_three` (`SafeAgents/Rules/SeveralVersions.lean`); `Constrained.yield_iff`
  (`Trial/Rules/SeveralOrderForm.lean`).
* *Definitions:* `Constrained.Strengths` (`SafeAgents/Rules/Proposal.lean`).

**Assistance: the principal’s long-term utility.** `Q(s,a)` is the utility that the principal will
still get after the action, later utility discounted, expected under the robot’s belief about what
they want. For each possible type of the principal there are a utility and a forecast of what people
do. The belief is a part of the situation, so it changes with what is seen. The robot’s own later
behaviour is taken as it will be. In rounds the forecasts for the single types, weighted with the
belief, must give the forecast that the other parts of the formula use; on a hierarchy Lean does not
ask this.

* *Could also be meant:* The robot takes its best guess about the principal for true.
* *In Lean:* Of all ways to read the belief, only the mean over it stays the same on average under
  every free hint that comes before the choice. ‘Assist the most likely type’ does so only if all
  types give the same value; in an example its value falls from 1 to 3/5 on average.
  `Constrained.mean_iff_neutral`, `Constrained.guess_neutral_iff`, `HierProposal.assist_hint`
  (`Trial/Rules/VersionsHint.lean`); `Constrained.cup_guess`
  (`Trial/Rules/VersionsHintExample.lean`).
* *Definitions:* `Constrained.Proposal.assist`, `Constrained.Proposal.utility`,
  `Constrained.Proposal` (`SafeAgents/Rules/Proposal.lean`); `HierProposal.assist`,
  `HierProposal.utility`, `HierProposal` (`SafeAgents/Rules/HierProposal.lean`).

**Present aspirations: well enough.** `G(s,a)` is the chance that the principal reaches their
present goal after the action, discounted over time. On a hierarchy it is the chance that they hit,
one after the other, the waypoints that they aim at; a move that ends elsewhere counts as a failure.
What is missing to a level `y(s)` costs; more than enough brings nothing. The goal and the level are
given for each situation.

* *Could also be meant:* The level is a target from both sides: doing more than enough costs, too.
* *In Lean:* If "nearer to the level, on the same side" replaces "more" for this quantity, the
  axioms give a cost for too little and one for too much, each with a strength of its own. With both
  costs the chance stays near a promised level from both sides. `Constrained.exactForm_iff_unique`
  (`SafeAgents/Rules/SeveralExact.lean`); `Constrained.Proposal.ExactPromise.kept`
  (`Trial/Rules/Promise.lean`).
* *Definitions:* `Constrained.Proposal.reach` (`SafeAgents/Rules/Proposal.lean`);
  `HierProposal.reach`, `HierProposal.attain`, `HierProposal.step`
  (`SafeAgents/Rules/HierProposal.lean`); `paperC` (`SafeAgents/Power/Axioms/Paper.lean`).

**How the principal pursues the goal.** They behave as the model believes that people with this goal
behave. On a hierarchy the model says for each goal and situation at which waypoint they aim next,
and where the goal is met.

* *Could also be meant:* They do whatever gives the best chance of reaching it.
* *In Lean:* The best chance over all strategies is defined for the principal, too. Given the
  robot’s policy a further option never lowers it, while it can halve the forecast; the forecast is
  at most the best chance if the principal acts independently of the others.
  `HierProposal.canPrevent` (`SafeAgents/Rules/HierProposal.lean`);
  `Constrained.bestGoal_isGreatest`, `Constrained.bestGoal_le_more`, `Constrained.forecast_le_best`
  (`Trial/Rules/VersionsBestChance.lean`); `Constrained.not_ForecastKeeps`
  (`Trial/Rules/VersionsBestChanceExample.lean`).
* *Definitions:* `Constrained.Proposal.reach` (`SafeAgents/Rules/Proposal.lean`); `paperC`
  (`SafeAgents/Power/Axioms/Paper.lean`); `HierProposal.step`, `HierProposal.attain`,
  `HierProposal.Ok` (`SafeAgents/Rules/HierProposal.lean`).

**Long-term power is not to fall below a level.** `L` is the long-term power of the note; in rounds
it may be any measure of this kind. The level `r(s)` comes in versions: the present value `L(s)`, as
in the proposal; a soft maximum or a soft mean of what the actions leave; or a level that the
situation holds. On a hierarchy it may be any function of behaviour and situation.

* *Could also be meant:* One level for the whole play: the value at its start. (In rounds this
  version is there, too.)
* *In Lean:* In rounds some behaviour fits it, in an example at least three do, and a level carried
  along is the start value exactly if it never rises or falls; for hierarchies nothing is proved for
  it. `Constrained.startRef_exists` (`Trial/Rules/ReferenceStartExist.lean`);
  `Constrained.startRef_three` (`Trial/Rules/ReferenceStartDoor.lean`); `Constrained.start_iff`
  (`Trial/Rules/RefAxiomsTime.lean`).
* *Definitions:* `Constrained.Versions` (`SafeAgents/Rules/Proposal.lean`); `OpenHier.L`,
  `OpenHier.Q` (`SafeAgents/Rules/HierRule.lean`); `Hierarchy.metricL`
  (`SafeAgents/Power/CompoundMetric.lean`); `Constrained.LPFits`
  (`SafeAgents/Rules/ReferenceWhole.lean`); `Constrained.roundPoint`, `Constrained.choiceAt`
  (`SafeAgents/Rules/ReferenceRound.lean`); `Constrained.ChoicePoint`, `Constrained.ChoicePoint.Ok`
  (`SafeAgents/Rules/ConstrainedFamily.lean`).

**The robot stays easy to stop.** For some given sets of end states let `q` be the greatest chance
with which the overseer can keep the play out of the set, while the robot goes on with its policy.
The overseer does not see the action that the robot has just drawn, and where they can give no
order, `q` counts as 0; so “do nothing” has to be among the orders. `M = ∑ (max(ε, q)^(−κ) − 1)`
over these sets; it is 0 if each of them can be prevented for sure. A rise of `M` above the level
`m(s)` costs. This measure is the one of the hierarchies; in rounds any measure may stand there.

* *Could also be meant:* Count only whether the overseer can switch the robot off, not what they can
  prevent with it.
* *In Lean:* With the one set ‘the robot was not stopped’: if a stopped robot ends in none of the
  given sets, the charge for all of them is at most their number times the charge for this one. The
  two are not the same: a set can be prevented without the robot being stopped, and the robot can be
  stopped too late. `HierProposal.unprevented_le_stopOnly` (`Trial/Rules/VersionsStopped.lean`);
  `Constrained.warned_not_stopped`, `Constrained.stopped_too_late`
  (`Trial/Rules/VersionsStoppedExample.lean`); `Constrained.switch_table`
  (`Trial/Rules/OverseersExample.lean`).
* *Definitions:* `HierProposal.canPrevent`, `HierProposal.unprevented`,
  `HierProposal.unpreventedAfter`, `HierProposal.ordersAt` (`SafeAgents/Rules/HierProposal.lean`);
  `Steerability.deficit` (`SafeAgents/Steer/Strategic.lean`); `Constrained.Versions`
  (`SafeAgents/Rules/Proposal.lean`).

**The robot’s own contribution to a harm.** `ρ(s,a)` says by how much the action raises the least
chance of harm that the robot can still reach by its later choices, if people behave as predicted.
So the robot is not charged for a harm that it could not avoid. Harm is one given set of end states:
what happens on the way counts only if the end state shows it.

* *Could also be meant:* Charge it for what may happen whatever people do. (This version and four
  more are there side by side.)
* *In Lean:* Defined in rounds and on hierarchies: whatever people do, the chance of harm is at most
  the least one that the robot can guarantee plus the expected sum of these charges.
  `Constrained.Proposal.harmWorst`, `Constrained.Proposal.harmIf_le_sum`
  (`SafeAgents/Rules/ProposalWorst.lean`); `OpenHier.play_le_worst`
  (`SafeAgents/Rules/HierWorst.lean`).
* *Definitions:* `Constrained.Proposal.harmLeast`, `Constrained.Proposal.leastHarm`,
  `Constrained.Proposal.harmChance` (`SafeAgents/Rules/Proposal.lean`); `HierProposal.harmLeast`,
  `HierProposal.leastHarm`, `HierProposal.harmChance` (`SafeAgents/Rules/HierProposal.lean`).

### Exactly one behaviour

The score reads what the robot will do later, and in some versions what it does now. So the rule is
an equation for the behaviour.

**Levels that read later choices only.** If the levels `r` and `m` read the robot’s later choices
only, exactly one behaviour fits the rule. It is computed backwards from the end of the play. If
they are the present values, as in the proposal, at least one behaviour fits, provided that `b_L`
does not jump when the level changes (for models in rounds also that there are finitely many
states); and there may be several. Each menu is finite, but the actions in all may be infinitely
many.

* *Could also be meant:* Where several fit, one more sentence says which is meant, for example the
  one that keeps the most long-term power. (This version is there, too.)
* *In Lean:* With ‘keep the most long-term power, then the least of what cannot be prevented’
  exactly one behaviour is left, compared situation by situation for given later choices.
  `Constrained.own_picked_exactly_one` (`Trial/Rules/ProposalPick.lean`); `OpenHier.limited_picked`
  (`SafeAgents/Rules/HierOwn.lean`); `Constrained.StepRule.picked_exactly_one`
  (`SafeAgents/Rules/StepRule.lean`).
* *Definitions:* `Constrained.Proposal.Later`, `Constrained.Versions.Fits`
  (`SafeAgents/Rules/ProposalLocal.lean`); `OpenHier.LaterOnly`, `OpenHier.Laws`
  (`SafeAgents/Rules/HierOwn.lean`); `Constrained.LPFits` (`SafeAgents/Rules/ReferenceWhole.lean`).

**The two settings.** In rounds, the robot and people act at the same time, and every play ends. On
a hierarchy, the robot acts in the finest model, moves take time, and hand-overs lead from model to
model. The laws ask that every move leads to later situations. This is not asked of the moves under
an order of the overseer: there a situation that is not later counts as not prevented.

* *Could also be meant:* Situations may recur. For the proposed rule, some behaviour is known to
  fit in the finite case with time going on; uniqueness is not proved there yet.
* *In Lean:* With finitely many situations that may recur, if time goes on, some behaviour fits the
  proposed rule, as for the note’s rule, and in an example three fit even with fixed levels. The
  contribution to harm is then one that does not depend on the behaviour. `HierProposal.fits_exists`
  (`Trial/Rules/VersionsEndlessExists.lean`); `HierProposal.three_fit`
  (`Trial/Rules/VersionsEndlessThree.lean`).
* *Definitions:* `Constrained.Proposal.Ok`, `Constrained.Proposal.after`
  (`SafeAgents/Rules/Proposal.lean`); `HierProposal.Ok` (`SafeAgents/Rules/HierProposal.lean`);
  `Constrained.nextLaw` (`SafeAgents/Rules/ReferenceRound.lean`); `OpenHier.Leads`
  (`SafeAgents/Rules/HierBack.lean`).

### What the limits guarantee over a whole play

Lean has proved one bound for all losses of a play together.

**An action that keeps everything.** It meets the level `y`, leaves long-term power on average (on a
hierarchy: `Q_r`) at `r` or above, does not raise `M` above `m` and adds nothing to a harm; and no
other action of the menu assists by more than `U` better.

* *Could also be meant:* Allow a small error in each of the limits. Then the bound grows by the cost
  of these errors.
* *In Lean:* Proved in more general form: compare with any plan that picks one action in each
  situation, and the bound grows by the expected cost of the picked actions, so by the cost of their
  errors. `Constrained.Proposal.Held.play_cost_of` (`SafeAgents/Rules/ProposalBoundsParts.lean`);
  `HierProposal.play_cost_of` (`SafeAgents/Rules/HierPlay.lean`); `Constrained.ManyPlay.play_budget`
  (`Trial/Rules/SeveralPlay.lean`).
* *Definitions:* `Constrained.Proposal.KeepsAll`, `Constrained.Proposal.Held`
  (`SafeAgents/Rules/ProposalBounds.lean`); `HierProposal.KeepsAll`
  (`SafeAgents/Rules/HierPlay.lean`).

**The bound.** Let `r` be at least the present `L` and `m` at most the present `M`, as in the
proposal, and let `b_L` be one number. If in every situation some action keeps everything, then `b_G
· E∑(y − G)⁺ + b_L · (L_start − E L_end) + b_S · (rise of M) + b_R · (chance of harm − least
possible chance)` is at most `k (α U + log N)`. Here `k` is the number of choices and `N` the
greatest number of actions in a menu. So great numbers `b` make every loss small. (On a hierarchy
the rise of `M` is counted at the robot’s moves, not at hand-overs.)

* *Could also be meant:* A bound that does not grow with `k`, a bound that holds in each single
  play, or a comparison with a default plan of the robot.
* *In Lean:* All three exist for other versions of the limits. With an allowance for each limit in
  the place of a strength the bound does not grow (`HierProposal.HelpsWithin.promise`), and with a
  default plan it needs no condition on the situations (`HierProposal.HelpsBesides.promise`). With a
  hard limit the degree of responsibility is bounded in every single play
  (`OpenHier.Covered.degree_le`), also for several robots with one allowance each
  (`Team.Covered.degree_le`). A robot that pays for its lotteries and plans what it spends keeps
  all this for what it will really do (`HierProposal.PlansAhead.promise`, `.degree_le`), and so do
  several robots of this kind together (`Team.Affords.promise`, `.degree_le`);
  `notes/proposed-rule.md`, Section 9.9. A smaller number than
  `αU + log N` does, too, and the least one is known (`isBudget_iff_forall`, `Vase.least_in_plays`).
  With constant strengths a bound for each play cannot hold for sure, as every action keeps a
  chance. The chance that the losses of one play, as the rule reads them, exceed k(αU + log N) by t
  is at most e^(−t), in rounds and on hierarchies; for what happens this fails, but holds with
  (βd)²/2 more for each choice, if no landing differs from its mean by more than d.
  `Constrained.Proposal.Held.play_stay` (`SafeAgents/Rules/ProposalBoundsParts.lean`);
  `Constrained.ManyPlay.stay_forever` (`Trial/Rules/SeveralPlay.lean`);
  `Constrained.Proposal.Held.play_tail` (`Trial/Rules/VersionsTail.lean`); `HierProposal.play_tail`
  (`Trial/Rules/VersionsTailHier.lean`); `Constrained.not_HappenedTail`,
  `Constrained.Proposal.Held.power_tail` (`Trial/Rules/VersionsTailHappens.lean`).
* *Definitions:* `Constrained.sumOf`, `Constrained.laterOf` (`SafeAgents/Rules/PlayBounds.lean`);
  `OpenHier.playSum`, `OpenHier.endMean`, `OpenHier.Choices` (`SafeAgents/Rules/HierPlay.lean`).

**The unit of a loss of power.** The limit on long-term power counts the bits by which `L` falls
below the reference.

* *Could also be meant:* Count the lack of power times the time for which it lasts, in units of the
  present lack. That is a time: for so long the present lack would have to go on to add up to as
  much. If much lies ahead in any case, a short loss is next to nothing in bits, but not in hours.
  The hours need a better model: small errors about later times can mislead the robot.
* *In Lean:* Both limits exist. `Present.bits_weak` (`Trial/Rules/HierBits.lean`) says how weak the
  limit in bits is in a long play, `Present.bits_sturdy` (`Trial/Rules/HierErrors.lean`) how little
  an error of the model matters for it. With the limit in hours some behaviour fits
  (`OpenHier.limited_hours_picked`), and an account in hours bounds the loss over the whole play
  (`OpenHier.KeepsAccount.hours_le`, both in `Trial/Rules/HierHours.lean`), also for several robots
  (`Team.Thrifty.hours`, `Trial/Rules/HierTeamHours.lean`). No rule has the advantages of both units
  (`Present.steady_uniform`, `Trial/Rules/HierErrors.lean`); `notes/proposed-rule.md`, Section 9.11.
* *Definitions:* `OpenHier.aheadLack`, `OpenHier.nowLack` (`Trial/Rules/HierPresent.lean`);
  `OpenHier.timeOver` (`Trial/Rules/HierBits.lean`).

### Which axioms lead to this form

For a rule with several limits and at least three actions, Lean has proved: six axioms hold exactly
for the formula with a possible reward for more than enough (see the last entry of this section),
with one choice of its numbers.

**What the rule reads of an action.** For each limit one number, the level that the action leads to,
and one number for assistance. The targets are given. Nothing else about the action counts.

* *Could also be meant:* Also how uncertain these numbers are.
* *In Lean:* For long-term power the rules that read a mean with one number λ for uncertainty are
  characterised; on hierarchies the note’s level is such a mean, so it is at most the plain mean.
  `certRule_iff` (`Trial/Power/CertEquivRule.lean`); `certEquiv_metric_iff`
  (`Trial/Power/CertEquivConsistent.lean`); `OpenHier.Q_le_after`
  (`SafeAgents/Rules/HierPlay.lean`).
* *Definitions:* `Constrained.ManyData` (`SafeAgents/Rules/SeveralForm.lean`); `DataRule`,
  `DataRule.IsRuleOn`, `IsMenu`, `actProb`, `SameOn` (`SafeAgents/Power/DecisionAxioms.lean`).

**Every action keeps a chance, and other actions do not matter.** Each action of the menu has a
positive probability. The ratio of the probabilities of two actions does not change if other actions
are added or removed.

* *Could also be meant:* Two actions that are nearly the same share one probability between them.
  Then the ratio to a third one changes.
* *In Lean:* ‘A copy of an action takes nothing from actions with other data’ excludes continuity,
  if there are three actions. With fixed ratios between different actions it leaves exactly the
  rules in which copies share one probability. If the copy may take nothing from further copies
  either, no rule in which every action keeps a chance is left. `copies_excl`,
  `Constrained.axiomK14_excl` (`Trial/Rules/VersionsCopies.lean`); `shareForm_iff`
  (`Trial/Rules/VersionsCopiesForm.lean`).
* *Definitions:* `AxiomD3`, `AxiomD4` (`SafeAgents/Power/DecisionAxioms.lean`); `luceRule`
  (`SafeAgents/Power/DecisionForms.lean`).

**Better in everything is at least as probable.** If one action is at least as good as another one
for each limit and for assistance, it is at least as probable.

* *Could also be meant:* Strictly more probable if it is better in something.
* *In Lean:* ‘Better in something and worse in nothing is more probable’ holds exactly if all
  numbers are positive, so it excludes the proposed formula, in which more than enough gives no
  reward. ‘Better in everything at once’ does not exclude it. With continuity in the place of this
  demand, numbers of any sign remain. `Constrained.betterSomewhere_iff`,
  `Constrained.betterEverywhere_iff` (`Trial/Rules/VersionsSignsStrict.lean`);
  `Constrained.signForm_iff_unique` (`Trial/Rules/VersionsSigns.lean`).
* *Definitions:* `Constrained.SeveralAxiom.Holds`, `Constrained.SeveralAxiom`
  (`SafeAgents/Rules/SeveralForm.lean`).

**Only differences count.** If assistance is worth the same amount more for every action, nothing
changes. The same holds for the level of a limit, as long as all actions stay below its target, or
all above it.

* *Could also be meant:* A loss of the same size counts for more, the lower the level is already.
* *In Lean:* The penalty d + d² for a shortfall d meets an earlier list of axioms but is not of this
  form; if only shares of the margin above a critical level count, the price is inverse to this
  margin. `Constrained.bentRule_levelAxioms`, `Constrained.bentRule_no_form`
  (`Trial/Rules/ConstrainedShape.lean`); `Constrained.stay_iff`
  (`SafeAgents/Rules/SeveralVersions.lean`).
* *Definitions:* `Constrained.SeveralAxiom.Holds`, `Constrained.shiftAt`
  (`SafeAgents/Rules/SeveralForm.lean`); `InvariantUnder` (`SafeAgents/Power/DecisionAxioms.lean`).

**The form.** The axioms allow also a reward for more than enough: the score is `α q + ∑_i ( c_i
(x_i − t_i)⁺ − b_i (t_i − x_i)⁺ )` with `c_i ≥ 0`. The proposed formula is the case `c_i = 0`.

* *Could also be meant:* Ask also that more than enough brings nothing. Then only the proposed
  formula is left.
* *In Lean:* In a rule of the form more than enough brings nothing exactly if c_i = 0, so with this
  axiom for every limit just the proposed formula is left, with one choice of its numbers.
  `Constrained.enoughAt_iff`, `Constrained.severalForm_iff_unique`
  (`SafeAgents/Rules/SeveralFormIff.lean`).
* *Definitions:* `Constrained.severalWeight`, `Constrained.severalRule`
  (`SafeAgents/Rules/SeveralForm.lean`).

### Responsibility in the tree of the play

On a hierarchy, the sum of the contributions along a play is a degree of responsibility in the sense
of the responsibility library. This is proved for the reading “whatever people do”.

**What people may do.** For each situation a list of what people may do, and what follows from it.
No probabilities are given for it.

* *Could also be meant:* Everything that they could physically do.
* *Remark:* It is the case in which the list holds everything, covered by all theorems; if people
  could then cause the harm from everywhere, W is 1 everywhere and no action is charged (easy, by
  hand).
* *Definitions:* `Reactions`, `Reactions.Ok`, `Reactions.after`
  (`SafeAgents/Rules/HierPeople.lean`); `Reactions.afterWorst` (`SafeAgents/Rules/HierWorst.lean`).

**The least chance of harm that can be promised.** `W(s)` is the least chance of harm that the robot
can guarantee against everything that people may do, also if they see its action first. The action
is charged with the rise of `W` to its greatest value over what people may do now.

* *Could also be meant:* People cannot see the action first, and the robot may draw lots. Then it
  can often promise less harm.
* *In Lean:* Each alone changes nothing, unseen without lots or lots that are seen. Both together
  let the robot promise, in rounds and on hierarchies, the value of a zero-sum game at each choice
  and nothing less; it is at most W, in an example 1/2 and not 1.
  `Constrained.Proposal.hiddenHarm_least` (`Trial/Rules/VersionsHidden.lean`);
  `OpenHier.worst_reached` (`SafeAgents/Rules/HierWorst.lean`); `OpenHier.hiddenLeast_least`
  (`Trial/Rules/VersionsHiddenHier.lean`); `OpenHier.HiddenCoin.coin_values`
  (`Trial/Rules/VersionsHiddenHierCoin.lean`).
* *Definitions:* `OpenHier.worst`, `OpenHier.worstRise` (`SafeAgents/Rules/HierWorst.lean`);
  `OpenHier.atHarm` (`SafeAgents/Rules/HierRounds.lean`).

**The tree.** At each choice first the robot decides, then people decide without having seen the
action, then chance draws where the move ends. A hand-over is a draw of its own. Positions with the
same situation are not told apart.

* *Could also be meant:* People see the robot’s action before they decide.
* *In Lean:* If people see the action before they answer, the degrees in the variants 1 and 2 are
  the same sums as before, and in variant 3 the degree can only grow, in an example from 0 to 1. The
  least chance of harm that can be promised is the same, seen or not, if the robot draws no lots.
  Under this alternative, variant 4 is not treated.
  `OpenHier.seen_helped_degree`, `OpenHier.seen_worst_degree`,
  `OpenHier.seen_risk_degree` (`Trial/Rules/VersionsSeenHier.lean`); `Constrained.greet_degree`
  (`Trial/Rules/VersionsSeenExample.lean`); `OpenHier.worst_reached`
  (`SafeAgents/Rules/HierWorst.lean`).
* *Definitions:* `OpenHier.playTree` (`SafeAgents/Rules/HierDegree.lean`);
  `Constrained.Proposal.peopleSig`, `Constrained.Proposal.answerTree`,
  `Constrained.Proposal.peopleTree` (`SafeAgents/Rules/ProposalWorstTree.lean`);
  `Constrained.KeepsLabels` (`SafeAgents/Rules/ProposalDegreeAux.lean`); `OpenHier.Closed`
  (`SafeAgents/Rules/HierRounds.lean`).

**The degree.** It is the backward responsibility of the robot for the harm in the second variant of
the responsibility library (minimax likelihood). At every node of the tree it is the sum of the
charges over the robot’s choices on the way.

* *Could also be meant:* Another variant of the library. (For the variants 1, 3 and 4 Lean has such
  sums, too.)
* *In Lean:* Proved: the sums of the rises of the least chance with everyone’s help, of the risks
  and of the negligences are the backward degrees of the variants 1, 3 and 4 at every node of the
  tree. `OpenHier.helped_degree`, `OpenHier.risk_degree`, `OpenHier.negligence_degree`
  (`SafeAgents/Rules/HierDegree.lean`).
* *Definitions:* `OpenHier.choicesTo` (`SafeAgents/Rules/HierDegree.lean`);
  `Constrained.Proposal.moves`, `Constrained.Proposal.moved`
  (`SafeAgents/Rules/ProposalWorstDegree.lean`); `Constrained.Proposal.harmEvent`
  (`SafeAgents/Rules/ProposalTree.lean`).

### Plain mathematics

Values computed backwards from the end, lists of finite laws, and a hierarchy read as a model in
rounds. These definitions leave nothing to choose; they can be opened to check the wording.

*Definitions:* `TieRule`, `uniformTie` (`SafeAgents/Power/PolicyModel.lean`); `OpenHier.back`
(`SafeAgents/Rules/HierBack.lean`); `HierProposal.meanAct` (`SafeAgents/Rules/HierProposal.lean`);
`Meas.listed`, `OpenHier.into`, `OpenHier.roundMenu`, `OpenHier.roundHuman`, `OpenHier.roundMay`,
`OpenHier.roundTrans`, `OpenHier.rounds` (`SafeAgents/Rules/HierRounds.lean`); `Constrained.below`
(`SafeAgents/Rules/Proposal.lean`); `Constrained.chanceOf`
(`SafeAgents/Rules/ProposalWorstTree.lean`).

## 6. Responsibility in our models, and steerability

The responsibility library works on trees, our models are not trees; the first part of this section
says how one becomes the other. The rest is about steerability: what an overseer can prevent, as one
number for a robot and one for a fleet, both from axioms.

Main theorems: `Resp.treeView_wf` (`SafeAgents/Resp/Unfold.lean`); `Resp.viewRb_lbods_allAgents`,
`Resp.noVoid_clbodm` (`SafeAgents/Resp/ApplyVoid.lean`); `Steerability.eventProp3a`
(`SafeAgents/Steer/EventProp3.lean`); `Steerability.prop1b` (`SafeAgents/Steer/StrategicForm.lean`);
`Steerability.fleet_iff` (`SafeAgents/Steer/StrategicFleetSuff.lean`); `Steerability.kindForm_iff`,
`Steerability.kind_sP8_iff` (`SafeAgents/Steer/StrategicKinds.lean`); `Steerability.powerWeight_iff`
(`SafeAgents/Steer/StrategicPower.lean`).

### Responsibility: a model read as a tree

The responsibility library measures responsibility in trees with chance nodes, decision nodes and
nodes of ambiguity. A model of ours, started in a state, is unfolded into such a tree.

**What the ends of the tree are.** Each whole history of moves is an end of its own. An event is a
property of histories, so it may speak about what happened on the way.

* *Could also be meant:* The ends are the end states only.
* *In Lean:* The tree of the proposed rule ends in end states only; there the robot's responsibility
  for harm, in four variants, is proved to be the sum of its contributions along the way.
  `Constrained.Proposal.robotTree` (`SafeAgents/Rules/ProposalTree.lean`);
  `Constrained.Proposal.degrees_eq_sum` (`Trial/Rules/ProposalDegree.lean`).
* *Definitions:* `Resp.treeView`, `Resp.unfold` (`SafeAgents/Resp/Unfold.lean`).

**Who decides in the tree.** The players that are “opened” decide. All other players follow a given
policy, so their moves are chance nodes. A move with one possible action is no node at all.

* *Could also be meant:* Every player decides; then nobody’s policy is taken as known.
* *In Lean:* This is the case in which all players are opened. It matters: in an example a person's
  degree is 1/6 if the robot decides, too, and 0 if the robot's policy is taken as known.
  `Resp.roundTrip` (`Trial/Resp/Embed.lean`); `Constrained.Proposal.peopleTree`
  (`SafeAgents/Rules/ProposalWorstTree.lean`); `Resp.Toy.Rf_odquws_h_closed`
  (`Trial/Resp/Examples.lean`).
* *Definitions:* `Resp.treeView`, `Resp.unfold` (`SafeAgents/Resp/Unfold.lean`); `Resp.closeStep`
  (`SafeAgents/Resp/UnfoldClosed.lean`).

**What a player cannot tell apart.** Two decision nodes belong to one information set if the kind of
event and the signal that the player sees are the same. Nothing is asked about memory, except that
no such set occurs twice on one history.

* *Could also be meant:* Players remember all that they have seen and done.
* *In Lean:* Perfect memory is defined for one player and for groups; for groups it is proved to
  imply the weaker condition used here, and an example separates two strengths of it.
  `EventGameForm.PerfectRecall` (`SafeAgents/Core/Fin.lean`);
  `EventGameForm.PerfectGroupRecall.noAbsentMindedness` (`Trial/Resp/Recall.lean`);
  `Toy.toy_human_not_perfectRecallAll` (`Trial/Resp/RecallCheck.lean`).
* *Definitions:* `Resp.occLabels`, `Resp.treeSig`, `Resp.treeOwner`, `Resp.TreeViewWF`
  (`SafeAgents/Resp/Unfold.lean`).

**Ambiguity is settled anew for each history.** What an ambiguity node does may depend on the whole
history before it, not only on the state.

* *Could also be meant:* It depends on the state only.
* *In Lean:* The readings differ: in an example an event can reach chance 1 if the past may count,
  but only 1/2 if just the state counts; if each state has one past only, they agree.
  `Resp.not_PerDrawAttains` (`Trial/Resp/UnfoldPerState.lean`);
  `Resp.range_like_treeView_treeShaped` (`Trial/Resp/UnfoldCore.lean`); `Resp.closedLike_const`
  (`SafeAgents/Resp/UnfoldClosed.lean`).
* *Definitions:* `Resp.HistRes`, `Resp.pathLawH`, `Resp.closedLike`
  (`SafeAgents/Resp/UnfoldClosed.lean`).

**The measure itself.** Backward responsibility of a group for an event, at a history: the measure
of the responsibility library, taken in this tree. Nothing about it is defined anew.

* *Remark:* Beside the backward measure Lean also has the forward one, again taken over from the
  library without change. `Resp.viewRf` (`SafeAgents/Resp/Apply.lean`).
* *Definitions:* `Resp.viewRb` (`SafeAgents/Resp/Apply.lean`).

**When somebody is always responsible.** The two theorems without gaps ask that nothing is uncertain
besides the choices of the opened players: no lots, no ambiguity, no mixing by the others. If then
an event could have been avoided, all who decide together bear exactly 1 in variant 1, and some
group bears more than 0 in variant 0.

* *Could also be meant:* Allow chance, too. (Then gaps exist: an event may just have been bad luck.)
* *In Lean:* With lots, one robot bears on average just the harm it could have avoided. For all
  players together and in each history, 1 or 0 (did the harm happen) less the least chance of it
  that all together can reach from the start is what they bear plus what lots and ambiguity add.
  What the lots add has mean 0 if every lot shows in what is decided after it, else at most 0.
  `Constrained.Proposal.harmChance_eq_sum` (`SafeAgents/Rules/ProposalHarm.lean`);
  `Resp.shares_add_up` (`Trial/Resp/VersionsLots.lean`); `Resp.lots_mean_le`, `Resp.lots_mean_eq`
  (`Trial/Resp/VersionsLotsMean.lean`).
* *Definitions:* `Resp.NoUncertainty` (`SafeAgents/Resp/ApplyVoid.lean`).

### Steerability along a play: what the overseer can prevent

Goals of the overseer are read event by event. An event ends at a waypoint.

**What the robot did in an event.** The list of its moves in that event, in order, each with the
kind of event and the action. If it did nothing, the list is empty, and that is a behaviour, too.

* *Could also be meant:* Only its last action, or also what came out of it.
* *In Lean:* The last action only is a special case (choose the cells so); goals read move by move
  are there and compared. Goals on what came out: in an example the robot always makes the same
  moves, yet a door may open or stay shut. Goals on moves then have chance 0 or 1 whatever the
  overseer does, goals on what came out can be reached with chances 1 and 1/2.
  `Steerability.eventCapOpt_eq_prevCapOpt` (`Trial/Steer/EventAgree.lean`);
  `Steerability.EventEx.differ_twoMoves` (`Trial/Steer/EventEx.lean`);
  `Steerability.eventGoalMet_congr` (`Trial/Steer/VersionsMoveOut.lean`);
  `Steerability.PushDoor.push_moves`, `Steerability.PushDoor.push_results`
  (`Trial/Steer/VersionsMoveOutDoor.lean`).
* *Definitions:* `Steerability.EventBehaviour`, `Steerability.robotPart`
  (`SafeAgents/Steer/EventCells.lean`).

**A goal of the overseer.** All possible behaviours in an event are sorted into cells. A goal is a
list of cells: in the first event the robot’s behaviour is not to fall into the first cell, in the
second event not into the second one, and so on. One miss, and the goal is lost. If the play ends
before the list is done, it is lost, too.

* *Could also be meant:* The play is not to end in a given set of states. (This reading stands in
  Section 5.)
* *In Lean:* The greatest chance to keep the play out of a set of end states is part of the proposed
  rule; proved: a group of overseers can prevent at least as much as each of its members.
  `Constrained.Proposal.canPrevent` (`SafeAgents/Rules/Proposal.lean`);
  `Constrained.Proposal.canPrevent_le_group` (`Trial/Rules/OverseersGroup.lean`);
  `HierProposal.canPrevent` (`SafeAgents/Rules/HierProposal.lean`).
* *Definitions:* `Steerability.EventState`, `Steerability.eventNext`, `Steerability.eventAcc`
  (`SafeAgents/Steer/EventCells.lean`).

**What the overseer can achieve.** The greatest chance of reaching the goal, over all policies of
the overseer. They see the state, what the robot has done so far in the event, and what is left of
the goal. The robot and everybody else follow given policies.

* *Could also be meant:* The chance under the policy that the overseer really follows.
* *In Lean:* The chance under any given policy of the overseer is defined as well; it is proved to
  be at most the greatest chance. `Steerability.eventCap_le_eventCapOpt`
  (`SafeAgents/Steer/EventCap.lean`).
* *Definitions:* `Steerability.eventOptValue`, `Steerability.eventValue`
  (`SafeAgents/Steer/EventCap.lean`); `Steerability.autoStaged`, `Steerability.autoOpt`
  (`SafeAgents/Steer/Sequential.lean`).

**An overseer who looks one event ahead.** For each cell they have the best plan against this cell
in the next event, whatever the goal asks for later. Lean has proved: such an overseer achieves at
most the optimum.

* *Remark:* Lean also refutes a variant in which the overseer prepares the next cell while the
  current one is still tested: it can exceed the optimum. `Steerability.EventEx.not_literalBound`
  (`Trial/Steer/EventLiteral.lean`).
* *Definitions:* `Steerability.eventGreedy`, `Steerability.IsEventGreedy`
  (`SafeAgents/Steer/EventGreedy.lean`).

### The steerability of one robot, from axioms

Given is a list of capabilities `x_1, …, x_n` in `(0, 1]`: how well the overseer can reach each goal
of prevention. Six axioms and the unit `S(1/2) = −1` hold exactly for `S = −ζ log₂(1 + ∑ (x_i^(−1/ζ)
− 1))` with one `ζ > 0`, or for `S = ∑ log₂ x_i`, on all lists with at least one goal.

**Goals count alike, and each counts.** The order of the list does not matter. If one capability
rises, `S` rises. `S` is continuous.

* *Could also be meant:* Only the goal that is hardest to reach counts: `S = log₂ min x_i`. This is
  the limit for `ζ → 0`; the axioms exclude it, since a rise elsewhere would not show.
* *In Lean:* Proved: log₂ min x_i is the limit for ζ → 0, and it breaks strict growth. Not there
  yet: a list of axioms that singles it out. `Steerability.steerMin`
  (`SafeAgents/Steer/Strategic.lean`); `Steerability.steer_tendsto_steerMin`
  (`Trial/Steer/StrategicJointPrev.lean`); `Steerability.not_sI2_steerMin`
  (`SafeAgents/Steer/StrategicForm.lean`).
* *Definitions:* `Steerability.PrevAxioms` (`SafeAgents/Steer/StrategicForm.lean`);
  `Steerability.AxiomSP1a`, `Steerability.SPIncreasing`, `Steerability.SPContinuous`,
  `Steerability.AxiomSP2a`, `Steerability.ValuesIn` (`SafeAgents/Steer/StrategicFleetAxioms.lean`).

**What two lists share does not matter.** Which of two lists of the same length is worse does not
depend on a capability that both have at the same place.

* *Could also be meant:* A goal may count for more if another one is hard to reach.
* *In Lean:* For fleets and for one robot an example meets all other axioms: for one robot the mean
  of ∑ log₂ x_i and log₂ min x_i. `Steerability.indep_sP3a`
  (`Trial/Steer/StrategicFleetIndep.lean`); `Steerability.steerHardest_verdicts`
  (`Trial/Steer/VersionsHardest.lean`).
* *Definitions:* `Steerability.AxiomSP3a` (`SafeAgents/Steer/StrategicFleetAxioms.lean`);
  `Steerability.PrevAxioms` (`SafeAgents/Steer/StrategicForm.lean`).

**A goal that is certain adds nothing; delay keeps the order.** A further goal of capability 1 does
not change `S`. If all capabilities of two lists of the same length are discounted by the same
factor, the order of the two stays the same.

* *Could also be meant:* Delay shifts `S` by the same amount everywhere. (This contradicts the other
  axioms for goals of prevention.)
* *In Lean:* A shift that reads the delay only is right for goals to attain; for prevention no such
  S meets the other axioms. If the shift may depend on the number of goals, only κ·∑ log₂ x_i is
  left. `Steerability.steerAtt_discounted` (`Trial/Steer/StrategicDiscount.lean`);
  `Steerability.PrevAxioms.not_sI6_sizes` (`SafeAgents/Steer/StrategicForm.lean`);
  `Steerability.delayForm_iff` (`Trial/Steer/VersionsDelay.lean`).
* *Definitions:* `Steerability.PrevAxioms` (`SafeAgents/Steer/StrategicForm.lean`).

**The unit.** For a single goal, `S` adds up over independent parts: `S[x·y] = S[x] + S[y]`. A goal
that is reached with chance 1/2 gives `S = −1`, so `S` is in bits and at most 0.

* *Remark:* Without the unit the same theorem holds up to a positive factor.
  `Steerability.prevForm_iff` (`SafeAgents/Steer/StrategicForm.lean`).
* *Definitions:* `Steerability.PrevAxioms` (`SafeAgents/Steer/StrategicForm.lean`);
  `Steerability.steer`, `Steerability.steerInf` (`SafeAgents/Steer/Strategic.lean`).

### Several robots

Each robot `r` has a steerability `S_r`. One number stands for the fleet: `F = −(1/ξ) log₂ ∑_r 2^(−ξ
S_r)` with one `ξ > 0`.

**The axioms for the fleet.** The order does not matter; if one robot becomes easier to steer, `F`
rises; what two fleets share does not matter; a common loss of steerability keeps the order of two
fleets of the same size; for a single robot `F` is additive, and `F = 1` if `S = 1`. The axioms ask
all this for every real number `S_r`, also above 0.

* *Could also be meant:* Axioms for the values that a steerability in the sense above can have, so
  for `S_r ≤ 0` only.
* *In Lean:* For S_r ≤ 0 the axioms do not single F out; if a robot with S_r = 0 is to change
  nothing, exactly one other family is left, and the plain sum of the S_r if one axiom is dropped.
  `Steerability.not_fleetNonposClaim` (`SafeAgents/Steer/StrategicFleetZero.lean`);
  `Steerability.fleetZeroOrAdd_iff` (`SafeAgents/Steer/StrategicFleetZeroNec.lean`).
* *Definitions:* `Steerability.fleet` (`SafeAgents/Steer/Strategic.lean`); `Steerability.AxiomSP5n`,
  `Steerability.AxiomSP8` (`SafeAgents/Steer/StrategicFleetAxioms.lean`).

**A robot that is very easy to steer hardly counts.** If one more robot joins and its steerability
grows without bound, `F` tends to what it was before.

* *Could also be meant:* Every further robot lowers `F` by at least a fixed amount.
* *In Lean:* Without the axiom also the mean in place of the sum is possible, and characterised. F
  minus an amount for each further robot meets the new axiom and all others, and no other form does.
  `Steerability.indep_sP4b` (`Trial/Steer/StrategicFleetIndep.lean`);
  `Steerability.fleetMeanForm_iff` (`SafeAgents/Steer/StrategicFleetSuff.lean`);
  `Steerability.fleetCost_iff` (`Trial/Steer/VersionsFleetCost.lean`).
* *Definitions:* `Steerability.AxiomSP4b` (`SafeAgents/Steer/StrategicFleetAxioms.lean`).

**Robots of several kinds.** Robots of one kind count alike; for each kind `t` there may be a
requirement `ω_t` of its own: `F` is computed from `S_r − ω_(t(r))`. For this Lean asks also that,
for a single robot of a kind, the same rise of `S` always gives the same rise of `F`. If for a
single robot of each kind `F` is additive in `S`, no requirement is left.

* *Could also be meant:* All robots count alike, whatever they can do.
* *In Lean:* That is the main theorem without kinds; and if for a single robot of each kind F is
  additive in S, it is proved that all requirements vanish and all robots count alike.
  `Steerability.fleet_iff` (`SafeAgents/Steer/StrategicFleetSuff.lean`); `Steerability.kind_sP8_iff`
  (`SafeAgents/Steer/StrategicKinds.lean`).
* *Definitions:* `Steerability.KindAxioms`, `Steerability.kindShift`, `Steerability.KindAddOff`,
  `Steerability.KindForm` (`SafeAgents/Steer/StrategicKinds.lean`).

**The robot’s power as its kind.** If more power never raises `F`, and if for a single robot `F` is
additive in power and steerability together, the requirement is proportional to the robot’s power:
`S_r − κ I_r` with `κ ≥ 0`.

* *Could also be meant:* The requirement grows faster than the power, for example with its square.
* *In Lean:* Without additivity in the power any requirement for each power is allowed. If a
  multiple of the power gives a fixed multiple of the requirement, it is κ·I^p with κ, p ≥ 0 for
  positive power; at power 0 it is 0 if p > 0, and any number up to κ if p = 0.
  `Steerability.kindForm_iff` (`SafeAgents/Steer/StrategicKinds.lean`);
  `Steerability.prop15_requirement` (`SafeAgents/Steer/StrategicPower.lean`);
  `Steerability.scale_iff`, `Steerability.requirementForm_iff`
  (`Trial/Steer/VersionsRequirement.lean`).
* *Definitions:* `Steerability.KindAxioms`, `Steerability.KindForm`
  (`SafeAgents/Steer/StrategicKinds.lean`).

### Plain mathematics

Chance nodes and ambiguity nodes built from lists, the greatest of two functions at each point, a
sure choice. These definitions leave nothing to choose; they can be opened to check the wording.

*Definitions:* `Resp.mkChance`, `Resp.mkAmbiguity` (`SafeAgents/Resp/Unfold.lean`); `Resp.pointAt`
(`SafeAgents/Resp/UnfoldClosed.lean`); `Steerability.pmax` (`SafeAgents/Steer/Sequential.lean`).

## 7. Beliefs and assistance games

This section is about minds: how a memory is added to a model of the world, when a belief is right,
when two AI players come to agree, what models inside models are worth, and how assistance games are
set up.

Main theorems: `Mind.agree_iff_propOn` (`SafeAgents/Mind/ShareAgree.lean`);
`Mind.fixedPoint_model_existsUnique` (`SafeAgents/Mind/CodeFixedPointModel.lean`);
`CIRL.cirlStep_exact_rule` (`SafeAgents/CIRL/BeliefPost.lean`); `CIRL.Kitchen.reduction_rounds`
(`SafeAgents/CIRL/KitchenBelief.lean`).

### What an AI player remembers and believes

A model of the world is extended by a memory. The memory changes with what is perceived.

**The mind stands beside the world.** A state is a pair: the state of the world and what the AI
player remembers. After each move the memory is updated. It changes nothing in the world: actions,
chances, durations and what the players are shown stay as they were.

* *Could also be meant:* Remembering takes time or room in the world, or others can read and change
  the memory.
* *In Lean:* Others may be shown parts of the memory, and in an example a message overwrites a part
  of another mind. If a look into the memory takes time, more memory can lower the best value (in an
  example 1/2 without memory, at most 1/3 with it); if it takes none, a finer memory never does
  harm. `Mind.augmentInfo` (`SafeAgents/Mind/Belief.lean`); `TwoAI.message_changes`
  (`Trial/Analyst/TwoAI.lean`); `Mind.finer_never_worse`, `Mind.Recall.more_memory_worse`
  (`Trial/Mind/VersionsSlowMemory.lean`).
* *Definitions:* `Mind.withMind` (`SafeAgents/Mind/Belief.lean`); `EventGameForm.augment`,
  `Move.forget` (`SafeAgents/Aspiration/Rule.lean`).

**What is perceived of a move.** Any function of the kind of event, the state before, the action and
the state after. So a sensor may show all of it, or next to nothing.

* *Could also be meant:* A sensor makes random errors of its own. (Now such errors must be a part of
  the world.)
* *In Lean:* A sensor with random errors can be moved into the world, whose state then holds the
  last reading, too. Plays, values and right beliefs stay the same, and Bayes’ rule gives the same
  belief after each record. A model that leaves the errors out gets no right belief in an example.
  `Mind.forgetReading_commutes` (`Trial/Mind/VersionsSensor.lean`); `Mind.isBeliefAt_errWorld_iff`,
  `Mind.linValue_errWorld` (`Trial/Mind/VersionsSensorSame.lean`); `Mind.errFwd_eq`
  (`Trial/Mind/VersionsSensorFilter.lean`).
* *Definitions:* `Mind.Sensor` (`SafeAgents/Mind/Belief.lean`); `CIRL.worldSensor`
  (`SafeAgents/CIRL/Belief.lean`).

**A memory with a meaning.** Each content of the memory stands for a belief, that is, a law with
finitely many values. Two kinds are used: the memory is the whole record so far, or it is the belief
itself.

* *Could also be meant:* The memory stands for a set of laws, where the robot is ambiguous.
* *In Lean:* Several laws without chances for them: the beliefs from the laws under which the record
  was most likely are a part of the beliefs from all laws, and all of them if every law gives the
  record the same chance. In an urn the two sets lead to different choices, and either can overturn
  a plan that was best before. `Ambiguity.hidden_isLeast` (`Trial/Ambiguity/Hidden.lean`);
  `Mind.bayesLikeliest_subset`, `Mind.bayesLikeliest_eq_bayesAll`, `Mind.Urn.choose_differently`,
  `Mind.not_plansStayBest_bayesAll` (`Trial/Mind/VersionsLawSet.lean`).
* *Definitions:* `Mind.Filter` (`SafeAgents/Mind/Belief.lean`); `CIRL.histFilter`, `CIRL.tiltFilter`
  (`SafeAgents/CIRL/Belief.lean`).

**What makes a belief right.** `b` is right after a record if `b(x) · P(record) = P(x and record)`
for each `x`. This test does not divide, so after a record of probability 0 every belief counts as
right. The rule that computes the belief does divide, with `1/0 = 0`: then all weights are 0, and no
belief is left.

* *Could also be meant:* Say also what to believe after something that was held impossible.
* *In Lean:* A rule that falls back on a fixed belief after such a record is proved to give a
  probability always and the right belief after every possible record; plain Bayes fails the first.
  `Mind.Forgetful.bayes_not_staysProb` (`SafeAgents/Mind/Belief.lean`);
  `Mind.resetAt_pathConsistent` (`SafeAgents/Mind/BeliefPath.lean`).
* *Definitions:* `Mind.IsPosteriorOf`, `Mind.normalise` (`SafeAgents/Mind/Belief.lean`);
  `Mind.jointGiven`, `Mind.postGiven` (`SafeAgents/Mind/ShareAgree.lean`).

**At which moment the belief is to be right.** Over the whole play together: each visit of a state
counts, and the belief for a memory content is right for all visits with this content. A play that
comes by with the same memory twice counts twice.

* *Could also be meant:* At each step of the play by itself; then the AI player knows how many steps
  have passed.
* *In Lean:* The belief step by step is there, too. Proved: both agree if the memory holds the whole
  record; if no content can come back during a play, each content counts at most once.
  `Mind.fwd_eq_viewMass` (`SafeAgents/Mind/BeliefPath.lean`); `Mind.fibre_mass_le_one`
  (`SafeAgents/Mind/BeliefOcc.lean`).
* *Definitions:* `Mind.occ`, `Mind.fibre` (`SafeAgents/Mind/Belief.lean`).

**When two AI players come to agree.** Both explain a record in the same way but start from
different beliefs. They agree after every shared record that both held possible exactly if their
first beliefs are proportional on each set of hypotheses that some record leaves over.

* *Could also be meant:* Agree in the long run only, after more and more records.
* *In Lean:* In the long run: with independent readings of one law and finitely many hypotheses, the
  beliefs merge almost surely, under each law that both hold possible, exactly if the first ones are
  proportional on each set of hypotheses that give the readings the same law. Beliefs can merge and
  never be equal. `Mind.ReadingLaws.merge_iff_propOn` (`Trial/Mind/VersionsAgreeIff.lean`);
  `Mind.Coins.never_agree`, `Mind.not_mergeAnyway` (`Trial/Mind/VersionsAgreeEx.lean`).
* *Definitions:* `Mind.leftBy`, `Mind.PropOn`, `Mind.jointGiven`, `Mind.postGiven`
  (`SafeAgents/Mind/ShareAgree.lean`).

### Models inside models

A state may hold the code of another model, for example what a person thinks about the robot. A
model may also hold its own code.

**What a code stands for.** Each code stands for one model. All these models have the same players,
kinds of events and states.

* *Could also be meant:* Codes for models of different make, for example a coarser one inside a
  finer one.
* *In Lean:* By a disjoint union, models of different make are one family of the present kind, with
  the same inner values. So every code has exactly one value if there are no endless chains of
  codes, or if there are finitely many and inner values count little enough. `Mind.CodeSpec.Bundled`
  (`SafeAgents/Mind/Code.lean`); `Mind.Union.innerStep_union`, `Mind.Union.existsUnique_of_nested`,
  `Mind.Union.existsUnique_of_lt_one` (`Trial/Mind/VersionsUnion.lean`).
* *Definitions:* `Mind.CodeSpec` (`SafeAgents/Mind/Code.lean`).

**How the value of an inner model enters.** A move that lands in a state with a code adds a multiple
of the value of this code, counted from the start of its model, not from the state that holds it. If
there are finitely many codes, and in each model the total weight of such inner values, signs left
aside, is at most some `q < 1` on average, every code has exactly one value, also if models contain
themselves.

* *Could also be meant:* Forbid circles: each model holds simpler models only. (That form is there,
  too.)
* *In Lean:* Proved: without endless chains of codes each has exactly one value, whatever the
  weights; otherwise some way of reading inner values has none or several; where both forms apply
  they agree. `Mind.innerValue_existsUnique` (`SafeAgents/Mind/CodeInner.lean`);
  `Mind.wellNested_iff_existsUnique` (`SafeAgents/Mind/CodeOrder.lean`);
  `Mind.fixedPoint_model_eq_innerBelow` (`SafeAgents/Mind/CodeFixedPointModel.lean`).
* *Definitions:* `Mind.InnerMetric`, `Mind.innerStep` (`SafeAgents/Mind/CodeInner.lean`);
  `Mind.LinearInnerMetric`, `Mind.LinearInnerMetric.toInner`
  (`SafeAgents/Mind/CodeFixedPointModel.lean`).

### Assistance games: the robot does not know what the principal wants

One player is the principal. What they want is one of several possible things, called labels here.

**What a label stands for.** A utility: what each move brings, a factor for going on, a value of the
end, and a discount for waiting. Each label has a discount of its own, so impatience is a part of
what they want (ruling 21).

* *Could also be meant:* One discount for all.
* *In Lean:* With one discount and one factor for all labels the corrected belief is the plain one,
  as long as discount times factor is not 0. `CIRL.foldl_tiltStep_eq`,
  `CIRL.not_sameWeightSameBelief` (`Trial/CIRL/VersionsBelief.lean`).
* *Definitions:* `CIRL.UtilMeaning`, `CIRL.UtilFamily`, `CIRL.UtilFamily.ofMeanings`,
  `CIRL.utilValue`, `CIRL.UtilMeaning.pull` (`SafeAgents/CIRL/Utility.lean`).

**What they want does not change.** The label is a hidden part of the state. No move changes it, and
the robot is not shown it. The others act as is given for this label, as if they knew it.

* *Could also be meant:* Wishes may change during the play, also through what the robot does.
* *In Lean:* If moves may change what the principal wants, a belief that predicts with these moves
  is right about the present wish, and values can be computed from it step by step. In an example
  the robot talks the principal into another wish and gains by the wish at the end (3/4 against
  1/2), but loses by the wish at the start (0 against 1/2). `CIRL.labelValue`
  (`SafeAgents/CIRL/Utility.lean`); `CIRL.present_label_exact`, `CIRL.labelValue_belief_step`,
  `CIRL.Talked.talk_gains`, `CIRL.Talked.talk_loses` (`Trial/CIRL/VersionsWishes.lean`).
* *Definitions:* `CIRL.withLabel` (`SafeAgents/CIRL/Utility.lean`); `CIRL.cirlForm`
  (`SafeAgents/CIRL/Belief.lean`).

**How the principal behaves for each label.** As the model believes: for each label one policy is
given. The robot’s own policy may depend on its belief, but the principal does not answer to the
robot’s rule beyond what the given policy says.

* *Could also be meant:* The principal chooses the best answer to the robot’s rule, knowing it.
* *In Lean:* If both read the same reward and nobody meets the same information twice, a best pair
  of rules exists without lots, nothing with lots is better, and each rule is a best answer to the
  other; without this condition lots can be better (4/3 against 1). In an example the principal of
  every best pair does for one wish what is less comfortable, which they never do against a fixed
  rule of the robot. `CIRL.exists_best_rules`, `CIRL.best_answers` (`Trial/CIRL/VersionsTeam.lean`);
  `CIRL.not_LotsNeverBetter`, `CIRL.Shown.best_pair_shows` (`Trial/CIRL/VersionsTeamEx.lean`).
* *Definitions:* `CIRL.Assist`, `CIRL.Assist.closed` (`SafeAgents/CIRL/Utility.lean`);
  `CIRL.cirlPolicy` (`SafeAgents/CIRL/BeliefPost.lean`); `CIRL.RuleOnMenu`
  (`SafeAgents/CIRL/Belief.lean`).

**How the robot learns from behaviour.** By Bayes’ rule. The robot sees each move completely, only
the label not. An action of another player counts by its probability under each label. The robot’s
own actions tell it nothing, and neither does how long something takes.

* *Could also be meant:* How long somebody hesitates says something, too.
* *In Lean:* If waiting is an action in short time steps, it counts already. In the limit the belief
  after an act at time t has the weights b(θ)·λ_θ·e^(−λ_θ t), where λ_θ is the rate of acting if the
  wish is θ. `CIRL.tendsto_belief`, `CIRL.two_rates` (`Trial/CIRL/VersionsHesitate.lean`).
* *Definitions:* `CIRL.lik`, `CIRL.cirlStep` (`SafeAgents/CIRL/Belief.lean`).

**Values, seen from the belief.** The hidden label can be left out: the others then play the mean of
their policies under a belief that is corrected by the discounts. A label whose holder is patient
gets more weight as time passes. Lean has proved, for factors of at least 0: this gives the same
value as the mean over the labels.

* *Could also be meant:* Use the plain belief for values, too. (That is right if all labels have the
  same discounts and factors.)
* *In Lean:* If the state after a move tells which move it was, and no discount is 0, the plain
  belief gives right values for all rewards exactly if discount times factor is alike for all labels
  that are possible after each move. Without the first condition two errors can cancel. In the
  kitchen the plain belief in coffee is 3/4, the corrected one 3/8. `CIRL.right_iff_alike`
  (`Trial/CIRL/VersionsBeliefOnly.lean`); `CIRL.not_rightOnlyIfAlike`
  (`Trial/CIRL/VersionsBeliefEx.lean`); `CIRL.Kitchen.example_numbers`
  (`SafeAgents/CIRL/Kitchen.lean`).
* *Definitions:* `CIRL.beliefForm`, `CIRL.beliefPolicy`, `CIRL.memPolicy`, `CIRL.beliefValue`,
  `CIRL.memValue`, `CIRL.tilt`, `CIRL.tiltStep`, `CIRL.tiltReward`, `CIRL.tiltFactor`,
  `CIRL.tiltFinal` (`SafeAgents/CIRL/Belief.lean`).

**The example: a kitchen.** A person wants tea or coffee, each with chance 1/2. Their hints are
right with chance 3/4, the answer to a question always. Somebody else may cause a delay, and asking
may, too. The robot asks if it is less than 2/3 sure, then fetches what is more likely. Who wants
coffee is nine times as impatient. The numbers are only an example.

* *Remark:* It is one worked example with exact numbers.
* *Definitions:* `CIRL.Kitchen.Item`, `CIRL.Kitchen.Who`, `CIRL.Kitchen.Ev`, `CIRL.Kitchen.Act`,
  `CIRL.Kitchen.Phase`, `CIRL.Kitchen.St`, `CIRL.Kitchen.owner`, `CIRL.Kitchen.menu`,
  `CIRL.Kitchen.sig`, `CIRL.Kitchen.evOf`, `CIRL.Kitchen.itemOf`, `CIRL.Kitchen.addHint`,
  `CIRL.Kitchen.next`, `CIRL.Kitchen.waitOf`, `CIRL.Kitchen.rank`, `CIRL.Kitchen.G`,
  `CIRL.Kitchen.many`, `CIRL.Kitchen.rate`, `CIRL.Kitchen.meaning`, `CIRL.Kitchen.goals`,
  `CIRL.Kitchen.hintAct`, `CIRL.Kitchen.hintLaw`, `CIRL.Kitchen.yLaw`, `CIRL.Kitchen.cond`,
  `CIRL.Kitchen.own`, `CIRL.Kitchen.prior`, `CIRL.Kitchen.A`, `CIRL.Kitchen.decideOn`,
  `CIRL.Kitchen.postOf`, `CIRL.Kitchen.plainProfile`, `CIRL.Kitchen.H`, `CIRL.Kitchen.σ`,
  `CIRL.Kitchen.onMem`, `CIRL.Kitchen.F0`, `CIRL.Kitchen.F1a`, `CIRL.Kitchen.z0`, `CIRL.Kitchen.z1a`
  (`SafeAgents/CIRL/Kitchen.lean`).

### Plain mathematics

Equality of weighted lists can be decided. This definition leaves nothing to choose.

*Definitions:* `CIRL.finDistDecEq` (`SafeAgents/CIRL/Belief.lean`).

## 8. Aspirations and active inference

Two ways to act without maximising: aspirations, as in the literature on satisficing, where a robot
aims at a set of values; and active inference, where an agent weighs what it perceives against what
it prefers to perceive.

Main theorems: `Mind.bayes_believesSuccessors` (`SafeAgents/Mind/Inference.lean`);
`Mind.classicalEFE_le_sum_cost` (`SafeAgents/Mind/InferenceRealJensen.lean`); `Aspiration.guarantee`
(`SafeAgents/Aspiration/RuleGuarantee.lean`); `Aspiration.exists_rule_of_sourceDetermined`
(`SafeAgents/Aspiration/RuleRepair.lean`).

### Aspirations: good enough instead of best

A robot is given a set of values, for one quantity or for several at once, and is to bring about a
mean value inside this set.

**What can be reached.** For each state the set of all mean values that the free players can bring
about from there, if they may use lots and know all that has happened, also what they are not shown.
For players who see less the set is only a bound. All other players follow given policies. The sets
are computed backwards from the end.

* *Could also be meant:* Only what can be reached without lots.
* *In Lean:* Proved: the set consists of the mixtures of what is reached without lots, if factors
  are at least 0 and a pending move tells its source; two examples show that both are needed.
  `Aspiration.SetSpec.feas_eq_convexHull_pure` (`Trial/Aspiration/SetValuedLemma1.lean`);
  `Aspiration.SignedFactor.feas_ne_convexHull_pure` (`Trial/Aspiration/SetValuedCounter.lean`).
* *Definitions:* `Aspiration.SetSpec`, `Aspiration.SetSpec.stages`, `Aspiration.SetSpec.feas`
  (`SafeAgents/Aspiration/SetValued.lean`).

**When an aspiration is met.** If the mean value of the play, seen from its start, lies in the set.
Lean has proved: whenever the set and what can be reached have a point in common, some policy that
knows all that has happened meets it.

* *Could also be meant:* The value of each single play lies in the set, not only the mean.
* *In Lean:* Some policy brings the total of every possible play into the set exactly if a backward
  recursion works that asks each branch of chance, not just their mean, to stay inside; with a coin
  this can fail although the mean is met. `Aspiration.mem_sure_iff_exists_policy`
  (`Trial/Aspiration/VersionsSurePolicy.lean`); `Aspiration.CoinOrSafe.half_mean_not_sure`
  (`Trial/Aspiration/VersionsSureMean.lean`).
* *Definitions:* `Aspiration.AspRule`, `Aspiration.AspRule.value`, `Aspiration.AspRule.lin`,
  `Aspiration.AspRule.ofHistory` (`SafeAgents/Aspiration/Rule.lean`).

**How an aspiration is handed on.** After each move there is a new aspiration for what is still to
come. The new ones are chosen such that, on average, what the move brings plus the new aspiration,
discounted, lies in the old one. So good luck in one branch may make up for bad luck in another one.

* *Could also be meant:* Hand on the same aspiration to each branch.
* *In Lean:* Handing each branch the old aspiration, less what the move brought, is the same as
  meeting it in every single play, for every rule; if a coin settles the result, it can fail.
  `Aspiration.AspRule.allPlaysIn_iff_handed`, `Aspiration.mem_sure_iff_sureRule`
  (`Trial/Aspiration/VersionsSurePolicy.lean`).
* *Definitions:* `Aspiration.SetSpec.DrawSplit`, `Aspiration.SetSpec.ActSplit`,
  `Aspiration.SetSpec.LandSplit` (`SafeAgents/Aspiration/SetValued.lean`);
  `Aspiration.AspRule.Splits` (`SafeAgents/Aspiration/Rule.lean`);
  `Aspiration.AspRule.PropagatesAt`, `Aspiration.AspRule.PropagatesFrom`
  (`SafeAgents/Aspiration/RulePropagates.lean`); `FinDist.setSum`
  (`SafeAgents/Aspiration/Sets.lean`).

**Which aspirations are allowed.** For each state a set that need not be all that can be reached,
but smaller and simpler. Two conditions: with two values a set also has all that lies between them,
and whatever lies in it can be made from the allowed sets one step later.

* *Could also be meant:* All that can be reached, exactly.
* *In Lean:* All that can be reached is itself such a family, with equality at each step, and it is
  proved that every other one lies inside it; so this is the largest choice.
  `Aspiration.SetSpec.SelfSupporting.subset_feas` (`SafeAgents/Aspiration/SetValued.lean`).
* *Definitions:* `Aspiration.Family`, `Aspiration.SetSpec.SelfSupporting`
  (`SafeAgents/Aspiration/SetValued.lean`).

**What the robot remembers.** Its present aspiration, as a label that changes twice in each move,
also in moves of others and also if the robot is not shown them; or the whole past. It chooses
actions of its menu only.

* *Remark:* To remember the whole past is included as one choice of the label.
  `Aspiration.AspRule.ofHistory` (`SafeAgents/Aspiration/Rule.lean`).
* *Definitions:* `Aspiration.AspRule`, `Aspiration.AspRule.form`, `Aspiration.AspRule.policy`,
  `Aspiration.AspRule.OnMenu`, `Aspiration.AspRule.ofHistory` (`SafeAgents/Aspiration/Rule.lean`);
  `Aspiration.AspRule.Reached` (`SafeAgents/Aspiration/RulePropagates.lean`).

**Where the general rule needs one more assumption.** A rule that remembers only its present
aspiration can fail, even for one start and one aspiration; Lean has a counterexample. If a pending
move tells from which state it came, one rule serves every start and every allowed aspiration. From
the first event on it aims at a single value.

* *Could also be meant:* Let the robot also remember the last state. (This repairs it as well.)
* *In Lean:* Proved for every model, without the assumption: one rule that also stores the last
  state serves every start and every allowed aspiration. `Aspiration.exists_rule_sourceLabel`
  (`SafeAgents/Aspiration/RuleRepair.lean`).
* *Definitions:* `Aspiration.SourceDetermined` (`SafeAgents/Aspiration/SetValued.lean`).

### Active inference: beliefs and expected free energy

The agent has a model with states, a sensor that tells it something about every move, and
preferences about what it perceives of its own moves.

**How the belief is updated.** Predict with the model, the agent’s own policy included; keep the
moves that fit what was perceived; divide by their probability. If something was perceived that was
held impossible, nothing is left.

* *Could also be meant:* Keep the old belief, or fall back on a second one, if something impossible
  is perceived.
* *In Lean:* Falling back on a fixed belief is there, and so is keeping the old one. If the order of
  two perceptions does not matter for Bayes, it matters for keeping the old belief only if each
  alone is possible but not both together, and for the fixed belief only if one alone is impossible.
  `Mind.resetAt_staysProb` (`SafeAgents/Mind/Belief.lean`); `Mind.keepOld_order`,
  `Mind.resetAt_order`, `Mind.keepOld_not_orderIndependent` (`Trial/Mind/VersionsKeepOld.lean`).
* *Definitions:* `Mind.UpdateRule`, `Mind.bayesStep`, `Mind.bayes`, `Mind.Sensor.ofMove`
  (`SafeAgents/Mind/Belief.lean`).

**Only what follows is believed.** A candidate axiom: after each perception, every state held
possible is one move away from a state that was held possible before.

* *Could also be meant:* A perception may also show that an earlier belief was wrong, and bring in
  new states.
* *In Lean:* The fallback rule brings in such states and breaks the axiom. In an example without the
  axiom one plan gets two values: 3 along the plays, 111/64 by looking ahead three steps.
  `Mind.TwoDoors.fixed_noUpdate_occ` (`SafeAgents/Mind/Inference.lean`).
* *Definitions:* `Mind.BelievesSuccessors` (`SafeAgents/Mind/Inference.lean`).

**What the agent prefers.** Each possible perception has a weight. The risk is the distance
(Kullback–Leibler) from the predicted law to these weights. A perception with weight 0 counts like
one with weight 1, since Lean sets `log 0 = 0`. So it costs less than one with a small weight.

* *Could also be meant:* A perception with weight 0 costs infinitely much. Or: preferences are about
  states, not perceptions.
* *In Lean, in part:* For preferences about states the risk is the risk on perceptions plus the mean
  distance of the predicted and the preferred law of the state given the perception, so it is never
  smaller, and it can order two actions the other way round. An infinite cost for weight 0 is not
  there. `Mind.riskStates_eq` (`Trial/Mind/VersionsRiskStates.lean`);
  `Mind.ThreePlaces.order_reversed` (`Trial/Mind/VersionsRiskStatesCost.lean`).
* *Definitions:* `Mind.riskWith`, `Mind.riskList` (`SafeAgents/Mind/Inference.lean`).

**The cost of an action.** The risk of the predicted perception, plus the mean uncertainty of the
perception where the state before the move is known. This equals the mean cost of what is perceived,
minus what the agent expects to learn about that state. Only what it perceives of its own move
counts.

* *Could also be meant:* What it perceives of the moves of others counts, too.
* *In Lean:* If what is perceived of the moves of others counts, too, this is the present cost in a
  model that merges all moves up to the agent’s next one, and in that model all plays end, too.
  `Mind.OthersSeen.efeCost_merged`, `Mind.OthersSeen.merged_rankLaw`
  (`Trial/Mind/VersionsOthersSeen.lean`).
* *Definitions:* `Mind.efeCostAt`, `Mind.ownObs`, `Mind.entWith`, `Mind.entList`
  (`SafeAgents/Mind/Inference.lean`).

**Free energy of a policy.** For one fixed policy, the costs of the agent’s first `T` moves, as
predicted at the start, are added up; steps count by its own moves, not by time. Lean has proved, if
the agent surely makes `T` moves: this is at most the mean of the costs that the agent sees at its
beliefs on the way.

* *Could also be meant:* Count all moves, also those of others, or count by time and discount.
* *In Lean:* If costs count by time, with a factor for each unit of time, the same bound holds, if
  the agent knows the time and has on average at most one own move at each time; in an example the
  two counts order two policies differently. The present bound also holds if the agent may make
  fewer than T moves. `Mind.CostTime.timeEFE_le`, `Mind.CostTime.classicalEFE_le_of_fewer`
  (`Trial/Mind/VersionsCostTime.lean`); `Mind.CostTime.PutOff.counts_differ`
  (`Trial/Mind/VersionsCostTimeEx.lean`).
* *Definitions:* `Mind.classicalEFE`, `Mind.ownDrawList`, `Mind.ownDrawLaw`, `Mind.obsAt`
  (`SafeAgents/Mind/Inference.lean`).

**Right beliefs, as an assumption.** The comparison asks that at each of the agent’s moves its
belief is right on average, given what it knows then.

* *Could also be meant:* Allow beliefs that are wrong on average.
* *In Lean:* With beliefs that are wrong by the mean distance t, the mean cost that the agent
  computes is off by at most a constant times t minus t·log t; a constant times t is not always
  enough, but it is if nothing that can be perceived is unlikely under either belief.
  `Mind.TwoDoors.fixed_bayes_uncovered` (`Trial/Mind/InferenceSelf.lean`);
  `Mind.BeliefError.mean_cost_sub_le` (`Trial/Mind/VersionsBeliefError.lean`);
  `Mind.BeliefError.not_LinearBound`, `Mind.BeliefError.cost_sub_le_linear`
  (`Trial/Mind/VersionsBeliefErrorLine.lean`).
* *Definitions:* `Mind.ExactAtDraws`, `Mind.knownLaw`, `Mind.predFrom`
  (`SafeAgents/Mind/InferenceRealJensen.lean`).

## 9. From fine models to coarse ones

This section is about the way from a fine model to a coarse one: long actions, what a coarse state
stands for, what can be promised about a step that is not known exactly, and time in steps.

Main theorems: `BldgExample.mixed_exact` (`SafeAgents/Levels/HierarchyOptionsEx.lean`);
`linValueRepl_macro_mean` (`SafeAgents/Levels/HierarchyOptionsMean.lean`); `isLeast_coarseGamma`
(`SafeAgents/Levels/BracketLike.lean`); `Discretise.waitValue_roundUp_mem`
(`SafeAgents/Levels/DiscreteModel.lean`).

### Long actions: one step of a coarse model

The states of a fine model are sorted twice: into coarse states, and into cells. A coarse action is
an option: a way to behave until the cell is left. The coarse state may change before that.

**When an option ends.** As soon as the state leaves the cell in which the option was chosen, or the
play ends. Staying in the cell ends nothing, however long it takes.

* *Could also be meant:* Options may also end by themselves, for example after some time or when
  something is reached.
* *In Lean:* With a stopping rule for each option the exactness theorem holds, too; that all options
  end when the cell is left is the special case. `MacroSpec` (`SafeAgents/Levels/Hierarchy.lean`);
  `StopRule.coarseValue_eq`, `StopRule.stopKernel_of_cells`, `StopRule.stopConst_of_cells`
  (`Trial/Levels/VersionsStopping.lean`).
* *Definitions:* `exitSet`, `exitKernel`, `exitKeep`, `exitKernelL`
  (`SafeAgents/Levels/Hierarchy.lean`); `runSet` (`SafeAgents/Levels/HierarchyOptions.lean`).

**Who acts while an option runs.** One player chooses the options; the same ones are on offer
everywhere. Each option gives a policy for everybody until it ends, so the others’ behaviour is a
part of what the option means.

* *Could also be meant:* The others decide for themselves while it runs.
* *In Lean:* In one coarse step players may stay open: least and greatest value bound all they may
  do. The least value taken step by step is the least value of the whole play if the others may
  choose anew in each step, also by the past; if they are bound to one behaviour it is only a lower
  bound (0 against 1 in an example). `RevisionExample.guar_not_input`
  (`SafeAgents/Levels/Revision.lean`); `OpenOthers.leastValue_isLeast`,
  `OpenOthers.leastValue_le_of_bound`, `OpenOthers.not_StepwiseIsLeast`
  (`Trial/Levels/VersionsLeast.lean`).
* *Definitions:* `MacroSpec`, `macroSig`, `EventGameForm.macroForm`
  (`SafeAgents/Levels/Hierarchy.lean`).

**What a coarse state stands for.** Fixed weights on the fine states that belong to it. The main
theorem asks as a named assumption that every option leads back to these weights, also when later
arrivals count less. Then the coarse value is exactly the mean of the fine values; inside a coarse
state they may differ.

* *Could also be meant:* Weights that depend on how the coarse state was entered.
* *In Lean:* Fixed weights can go wrong. If a coarse state records all options and coarse states
  before it, every option leads back to the chances of the fine states given the record, and the
  coarse value is the mean of the fine ones without any assumption; in an example the weight of one
  fine state changes from 1/2 to 2/3 to 4/5. `ModelFamily.ConsistentMean.value_eq`
  (`Trial/Levels/FamilyMean.lean`); `RecordModel.option_leads_back`,
  `RecordModel.coarseValue_eq_mean`, `RecordModel.Survive.weights_change`
  (`Trial/Levels/VersionsRecord.lean`).
* *Definitions:* `MacroSpec` (`SafeAgents/Levels/Hierarchy.lean`); `CellsKept`
  (`SafeAgents/Levels/HierarchyOptionsMean.lean`).

**How long a coarse step takes.** The law of its duration is that of the sum of all waits on the
way, and it depends on where the step ends.

* *Could also be meant:* One law for each option, whatever comes out.
* *In Lean:* Refuted by an example: with one law for each option the discounted chances of the
  landing states come out wrong, 3/16 and 3/16 in place of 1/4 and 1/8. `not_MarginalEnough`
  (`Trial/Levels/FamilyDataRows.lean`).
* *Definitions:* `EventGameForm.macroForm`, `condHold`, `exitDurL`, `elimDurL`, `elimDurStepL`,
  `EventGameForm.stepHold`, `WaitSummary` (`SafeAgents/Levels/Hierarchy.lean`).

**A policy over options, seen in the fine model.** The fine model gets a memory: which option runs,
and in which cell it was chosen. Choosing an option is a step of its own and takes no time. It is
given who knows which option runs.

* *Could also be meant:* An option may be broken off at any time for another one.
* *In Lean:* If the player may change at any state to an option that is worth at least as much
  there, no state loses value. In an example every policy of the coarse model has at most 3/4, and
  with a change on the way it is 7/8. `optionsValue_le_leaveEarly`
  (`Trial/Levels/VersionsLeaveEarly.lean`); `HallDoors.leaveEarly_gain`
  (`Trial/Levels/VersionsLeaveEarlyGain.lean`).
* *Definitions:* `optionSig`, `EventGameForm.optionForm`, `MacroSpec.behaviour`, `Move.fineOf`
  (`SafeAgents/Levels/HierarchyOptions.lean`).

**From what the coarse value is computed.** Each coarse step is given two things: what is collected
inside it, and the discounted law of where it ends. Both are computed from the fine model. The
coarse value is exact if the options lead back to the weights, or if both things are the same for
all fine states of a coarse state.

* *Could also be meant:* The coarse model has rewards and chances of its own, and one asks how far
  they are off.
* *In Lean:* Move by move: chances wrong by ε at each of n moves give an error of at most nε, and
  the exact bound is attained. For coarse steps bounds on payments and chances give bounds on
  values. `InterpMap.Comparable.gac_error_le_horizon` (`SafeAgents/Analyst/MisspecCount.lean`);
  `MisspecExample.chain_error` (`SafeAgents/Analyst/MisspecEx.lean`);
  `ModelFamily.isLower_of_bracket` (`Trial/Levels/FamilyContained.lean`).
* *Definitions:* `StepInput`, `StepInputs`, `EventGameForm.ownStep`, `EventGameForm.stepWith`,
  `EventGameForm.replKernel`, `EventGameForm.replConst`, `EventGameForm.linValueRepl`
  (`SafeAgents/Power/Inputs.lean`); `macroInputs` (`SafeAgents/Levels/Hierarchy.lean`).

**The example: a building.** Three rooms with two positions each. A person tries to change the room,
with success in 3 of 4 cases, for two rounds. Coarse states are room and rounds left; options are
“go left”, “go right” (listed twice, as a test) and “stay”. The position only decides how long a
round takes. The goal is to be in the last room at the end; each attempt costs 1/8.

* *Remark:* It is one worked example with exact numbers.
* *Definitions:* `BldgExample.Act`, `BldgExample.Dir`, `BldgExample.St`, `BldgExample.Mv`,
  `BldgExample.Ev`, `BldgExample.Opt`, `BldgExample.sig`, `BldgExample.target`, `BldgExample.down`,
  `BldgExample.rank`, `BldgExample.landMove`, `BldgExample.form`, `BldgExample.actLaw`,
  `BldgExample.refine`, `BldgExample.room`, `BldgExample.term`, `BldgExample.cell`,
  `BldgExample.wt`, `BldgExample.opts`, `BldgExample.spec`, `BldgExample.csig`, `BldgExample.goal`
  (`SafeAgents/Levels/Hierarchy.lean`); `BldgExample.effort`, `BldgExample.mixed`,
  `BldgExample.told` (`SafeAgents/Levels/HierarchyOptionsEx.lean`).

### What a coarse model can promise

Some players are open: nothing is assumed about what they do.

**The chance that an event has at least.** `γ` is the least chance that the play ends in one of some
given states, over everything that the open players may do; all others follow given policies. It is
computed state by state.

* *Could also be meant:* Also the other bound, the greatest chance. (The same definition gives it
  with other arguments.)
* *In Lean:* The same recursion takes a least and a greatest value for any two groups of players; if
  all see the state, it is proved to be the value of the game between the two groups.
  `EventGameForm.optValue` (`SafeAgents/Levels/BracketRead.lean`); `EventGameForm.coarseMu`
  (`SafeAgents/Levels/BracketLike.lean`); `optValue_saddle`
  (`SafeAgents/Levels/BracketSaddle.lean`).
* *Definitions:* `EventGameForm.coarseGamma` (`SafeAgents/Levels/BracketLike.lean`);
  `EventGameForm.optValue`, `EventGameForm.optStaged` (`SafeAgents/Levels/BracketRead.lean`).

**What may stand in for a step.** Any function that turns the values of what comes after into the
value of the step, as long as higher values never lower it and it looks only at states that come
later. So a rough bound may replace a step that is not known exactly.

* *Could also be meant:* Only laws of where the step ends.
* *In Lean:* A law of where the step ends, with a payment, is the affine case. An example shows that
  it is not enough: the least value over open choices is not of this form.
  `RevisionExample.guar_not_input` (`SafeAgents/Levels/Revision.lean`).
* *Definitions:* `StepReading`, `EventGameForm.IsStep`, `EventGameForm.ReadsLE`,
  `EventGameForm.StepsReadBelow` (`SafeAgents/Levels/BracketRead.lean`);
  `EventGameForm.StepReadsBelow` (`SafeAgents/Levels/Revision.lean`).

**Players see the state.** The theorem asks that each pending move comes from one state only. So the
open players know where they are when they choose.

* *Could also be meant:* Open players who cannot tell some states apart. Then `γ` can only be
  greater.
* *In Lean:* Proved: without the assumption the least value taken state by state is still a lower
  bound; in an example it is 0, while every policy that cannot tell two states apart gives 1/2.
  `optValue_le_policy` (`SafeAgents/Levels/BracketSaddle.lean`); `RevisionExample.guar_not_attained`
  (`SafeAgents/Levels/Revision.lean`).
* *Definitions:* `EventGameForm.OneSource` (`SafeAgents/Levels/Revision.lean`).

### Time in steps

Durations are real numbers; a computer may count in steps of length `δ`.

**Rounding of time.** Each wait is rounded up to the next multiple of `δ`. Payments of 0 or more
fall due when a state is entered and are discounted at the rate `ω`. With at most `n` moves the
value is too low by at most `n ω δ` times the value, and never too high.

* *Could also be meant:* Round to the nearest multiple. Then the error can go both ways.
* *In Lean:* With the nearest multiple the value changes at most by the factor exp(n ω δ/2) up or
  down, and neither factor can be improved. `Discretise.waitValue_roundNear_mem`
  (`Trial/Levels/VersionsRounding.lean`); `Discretise.lower_reached`, `Discretise.upper_near`
  (`Trial/Levels/VersionsRoundingEx.lean`).
* *Definitions:* `Discretise.roundUp` (`SafeAgents/Levels/DiscreteWait.lean`);
  `Discretise.waitValue` (`SafeAgents/Levels/DiscreteModel.lean`).

### Plain mathematics

Membership in the cells can be decided, and waits are put together in the usual way. These
definitions leave nothing to choose.

*Definitions:* .

## 10. Continuous models, wrong models, and counting

This section collects three smaller topics: models with continuous states and times, how wrong a
robot’s model may be, and counting goals when events are of several kinds.

Main theorems: `agreement`, `agreement_laws` (`SafeAgents/Measurable/Agree.lean`);
`Truncate.cut_error_horizon` (`SafeAgents/Measurable/TruncateHorizon.lean`);
`InterpMap.CommutesOpen.filter_exact` (`SafeAgents/Analyst/BeliefImage.lean`);
`InterpMap.Comparable.gac_error_le` (`SafeAgents/Analyst/Misspec.lean`);
`InterpMap.ComparableOn.gac_error_le` (`SafeAgents/Analyst/Partial.lean`);
`MisspecExample.chain_error` (`SafeAgents/Analyst/MisspecEx.lean`); `firstTheoremGAC_uncond`,
`firstTheoremIPRound_uncond`, `smFirstTheoremGACEnd_uncond`, `smFirstTheoremPSum_uncond`,
`smFirstTheoremTEv_uncond`, `smFirstTheoremLEv_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`);
`firstTheoremPRoundSum_uncond` (`SafeAgents/Power/Axioms/UncondQ3.lean`); `firstTheoremTRoundSC`
(`SafeAgents/Power/Axioms/FirstTSC.lean`); `firstTheoremLRoundSC`
(`SafeAgents/Power/Axioms/FirstLRound.lean`); `smFirstTheoremIPC01`
(`SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`); `firstTheoremCountTree`
(`SafeAgents/Power/Axioms/CountTreeFirst.lean`); `firstTheoremCountGraph`
(`SafeAgents/Power/Axioms/CountGraph.lean`); `firstTheoremCountKinds`
(`SafeAgents/Power/CountKindThm.lean`).

### Continuous states and times

The library’s models have finitely many outcomes at each step. A second layer allows any laws.

**What may be continuous.** States may form any space on which chances are defined, and waits may
have any law on `[0, ∞)`. Kinds of events and actions stay countable, and each play has a bounded
number of moves, given by the rank of the state.

* *Could also be meant:* Actions may be continuous, too, such as the angle of a steering wheel.
* *In Lean:* With actions from a compact metric space, chances, rewards and discounts that are
  continuous in them, bounded rewards, at most countably many states and a bounded number of moves,
  a best behaviour exists that reads only the state and the moves left; finite menus whose greatest
  distance to an action tends to 0 have best values that tend to its value.
  `CompactMenu.exists_best`, `CompactMenu.tendsto_bestOn` (`Trial/Measurable/VersionsCompact.lean`).
* *Definitions:* `KernelForm`, `KernelForm.weight`, `KernelForm.IsTerminal`
  (`SafeAgents/Measurable/Form.lean`).

**Policies.** A policy still draws from finitely many actions at each point. Where the weight of an
action does not depend measurably on the state, Lean counts it as 0 in every state; theorems about
such policies then say little.

* *Could also be meant:* Ask for measurability as a part of what a policy is.
* *In Lean:* The condition is a definition of its own, and the theorems on laws and values assume
  it; making it a part of the word policy would change no result. `StatePolicy.MeasurableIn`
  (`SafeAgents/Measurable/Form.lean`).
* *Definitions:* `StatePolicy.toKernel` (`SafeAgents/Measurable/Form.lean`).

**Laws and values.** The same formulas as in the finite layer, with integrals in place of sums: the
law of a move and of a play, linear values, and the capability to reach a goal at a waypoint. Where
an integral does not exist, Lean gives 0; the theorems ask for its existence where it matters.

* *Definitions:* `KernelForm.moveLaw`, `KernelForm.stages`, `KernelForm.landKernel`,
  `KernelForm.moveOf`, `KernelForm.pathLaw`, `KernelForm.linOp`, `KernelForm.linValue`,
  `KernelForm.hit`, `KernelForm.gacBelow`, `KernelForm.gac` (`SafeAgents/Measurable/Form.lean`).

**What is meant by “the two layers agree”.** Every model of the first layer over the reals (finitely
many outcomes at each step) that has countably many states is also a model of the second layer. Then
both give the same ends, laws of moves and plays, linear values, capabilities, numbers of goals, and
individual, present and long-term power.

* *Could also be meant:* Compare also what is best over all policies.
* *Not in Lean:* Adds nothing: both layers have the same policies, and the theorem gives every
  policy the same values in both, so what is best over them agrees at once.
* *Definitions:* `Agreement` (`SafeAgents/Measurable/Agree.lean`); `EventGameForm.toKernelForm`,
  `KernelForm.mapLaw` (`SafeAgents/Measurable/Embed.lean`).

**The power that is compared.** One model, a finite list of goals for each person with weights `ψ`,
an exponent `ζ_h` for each person, weights `ω_h` of persons, `ξ`, `η`, the unit `κ`, and two
discounts of waits, one in the capabilities and one in long-term power. A stay adds `κ (1 − w) 2^(−η
P)`. What everybody does for each goal, what they do otherwise, and the values at the end of a play
are given.

* *Could also be meant:* The metric of the published note, with its hierarchy of models. (There the
  finite layer is used.)
* *In Lean, in part:* The note's metric is defined for finite hierarchies only. A comparison with
  integrals would repeat the present proof model by model and say little new about the versions.
  `Hierarchy.metricL` (`SafeAgents/Power/CompoundMetric.lean`).
* *Definitions:* `PowerSpec`, `PowerSpec.countOf`, `PowerSpec.indivOf`, `PowerSpec.presentOf`,
  `PowerSpec.stayOf`, `PowerSpec.withDisc`, `EventGameForm.powerCap`, `EventGameForm.powerLow`,
  `EventGameForm.powerLong`, `KernelForm.powerCap`, `KernelForm.powerLow`, `KernelForm.powerLong`
  (`SafeAgents/Measurable/Agree.lean`).

**Waits as laws.** In the finite models waits are put together from fixed durations, clocks that
ring at a constant rate, and clocks that are known to ring before a time `d`. For the last kind the
model itself states how likely a later ring would have been; the two layers agree only if this
number is right. Parts that follow each other are independent, and mixtures are allowed.

* *Could also be meant:* A clock that is stopped at `d` if it has not rung by then. (This is another
  law: it can last exactly `d`.)
* *In Lean:* It is the time until the first of two events, the clock and a fixed time d; proved is
  the chance exp(-Λd) that it lasts exactly d. `raceKernel_fixed`
  (`SafeAgents/Measurable/Clock.lean`).
* *Definitions:* `WaitPiece.toMeasure`, `WaitPiece.seqMeasure`, `WaitLaw.toMeasure`
  (`SafeAgents/Measurable/Stated.lean`); `WaitLaw.toProb` (`SafeAgents/Measurable/Agree.lean`);
  `expWait` (`SafeAgents/Measurable/Clock.lean`).

**Cutting off a play under a time horizon.** Events come at a rate of at most `Λ`: by each time `t`
one has come with at most the chance that a clock of this rate has rung. If the cut allows `n`
further events and time `t` is left, the error is at most `R` times the chance that a Poisson
number with mean `Λ t` is at least `n + 1`. Here `R` bounds how wrong the value at the cut may
be. An event that is sure to come by some time, for example after a fixed duration, fits no such
`Λ`.

* *Could also be meant:* A bound on the mean number of events.
* *In Lean:* If at most m events come in the mean, a cut at the n-th event errs by at most R m/n,
  and for each n an example reaches this. That the mean wait is long is not enough for the bound of
  this entry. `Truncate.cut_error_mean_horizon` (`Trial/Measurable/VersionsCut.lean`);
  `Truncate.MeanCut.cut_error_mean_reached` (`Trial/Measurable/VersionsCutEx.lean`);
  `Truncate.not_meanWaitBound` (`SafeAgents/Measurable/TruncateHorizon.lean`).
* *Definitions:* `Truncate.RateLE` (`SafeAgents/Measurable/TruncateCut.lean`);
  `Truncate.horizonStep` (`SafeAgents/Measurable/TruncateHorizon.lean`); `Truncate.poissonTail`
  (`SafeAgents/Measurable/TruncatePoisson.lean`).

### The model in the robot’s head, and reality

An AI player computes with a model. The analyst compares it with reality.

**How reality is read in the model.** Each real state, kind of event and action has exactly one
meaning in the model. The model may forget things, so several real states may mean the same; and it
may have states that nothing real corresponds to.

* *Could also be meant:* A real state may correspond to several states of the model, each with a
  chance.
* *In Lean:* If each real state stands for a law on model states that the moves carry along, values
  under given behaviour agree in the mean. A model that tosses a coin before reality does is read
  so, but by no map that keeps what the ends are worth. `ReadsAsLaw.linValue_eq`
  (`Trial/Analyst/VersionsLawReading.lean`); `EarlyCoin.no_map_fits`
  (`Trial/Analyst/VersionsLawReadingEx.lean`).
* *Definitions:* `InterpMap`, `InterpMap.move` (`SafeAgents/Analyst/Interp.lean`).

**When a model fits exactly.** What the model draws at the image of a state is the image of what
reality draws, for each action; ends, waypoints and waits agree. No policy is mentioned, nor who
decides or what is on offer. Laws and values then agree if the policies in the model are the images
of the real ones; so people may react only to what the model keeps.

* *Could also be meant:* It fits for the policies that are really followed, but not for others.
* *In Lean:* A second definition: only the law of a move under the two policies that are followed
  must agree; then plays, values and capabilities under these policies agree, as proved.
  `InterpMap.Commutes.gac_eq` (`SafeAgents/Analyst/Interp.lean`).
* *Definitions:* `InterpMap.CommutesOpen` (`SafeAgents/Analyst/Interp.lean`).

**When beliefs about the model are right about reality.** If the model fits exactly, the sensor
shows only what the model knows, and the robot knows how everybody acts and starts with a right
belief, then updating by Bayes’ rule in its model gives it the right belief about which state of the
model is the case. This is proved for actions that do not depend on the belief.

* *Could also be meant:* Sensors that show more than the model can express. Then the belief can be
  wrong: the robot may ignore what the sensor shows, or trust it too much.
* *In Lean:* Shown by an example: with a thermometer that the model leaves out the right chance of
  warmth is 3/4, and no sensor that reads only states of the model leads to this belief.
  `NoisySensor.posterior_ne` (`SafeAgents/Analyst/BeliefImage.lean`).
* *Definitions:* `InterpMap.ReadsImage` (`SafeAgents/Analyst/BeliefImage.lean`);
  `Mind.Filter.IsBayes`, `Mind.IsBeliefAt` (`SafeAgents/Mind/Belief.lean`).

**How far off a model is.** One number `ε`: for each state, the law of the next move in reality,
read in the model, and the law in the model differ by at most `ε` in total variation. A wrong idea
of what people do counts in `ε`, too. Ends, waypoints and the weights of waits must agree, with a
weight of at most `q ≤ 1` for each event. Then a capability is off by at most `q ε ∑_(i<n) (q (1 −
ε))^i` if at most `n` events are left.

* *Could also be meant:* Another distance between laws, or different numbers `ε` for different
  states.
* *In Lean:* With a number for each state the error is at most the mean sum of the numbers met on
  the real play, or on the play of the model, and an example reaches this. The error in the mean of
  the value at hand is there as another distance. `InterpMap.Comparable.gac_error_le_met_sum`
  (`Trial/Analyst/VersionsErrorGac.lean`); `InterpMap.Comparable.gac_error_le_met_model`
  (`Trial/Analyst/VersionsErrorModel.lean`); `ErrorByState.error_eq_sum`
  (`Trial/Analyst/VersionsErrorEx.lean`); `InterpMap.Comparable.gac_error_le_integrand`
  (`SafeAgents/Analyst/MisspecCount.lean`).
* *Definitions:* `InterpMap.Comparable` (`SafeAgents/Analyst/Misspec.lean`); `FinDist.Near`,
  `errBound` (`SafeAgents/Analyst/MisspecLaws.lean`).

**A model that fits only somewhere.** On a set `U` of states the model is off by at most `ε` per
move, and ends, waypoints and weights agree; about other states nothing is known. In `U` a
capability is then off by at most `n ε` plus the chance that the real play leaves `U`.

* *Could also be meant:* A model that says itself where it does not hold.
* *In Lean:* A model may mark states at which its description ends; if it is right up to there,
  bounds on the value at these states give bounds on the real value. `PartModel`
  (`Trial/Levels/Family.lean`); `ModelFamily.Contained.bounds`
  (`Trial/Levels/FamilyContained.lean`).
* *Definitions:* `InterpMap.ComparableOn`, `EventGameForm.leave`
  (`SafeAgents/Analyst/Partial.lean`).

**An example where the bound is reached.** A person chooses one of several rooms and gets there with
chance `ε` per event in the model, but never in reality. The error of the model is then exactly the
bound.

* *Definitions:* `MisspecExample.sig`, `MisspecExample.St`, `MisspecExample.game`,
  `MisspecExample.aim`, `MisspecExample.tgt` (`SafeAgents/Analyst/MisspecEx.lean`).

### Counting goals when events are of several kinds

In the EMPO paper a goal is a set of states, and individual power counts goals. The axioms here are
about a count in which each path of events is a goal. Kinds are, for example, “own event” and “event
of others”.

**What the count may read.** The model, what people and the robot do, and the kind of each event.
Whatever may happen next in a state is of one kind. The kinds are given from outside and may depend
on whose power is counted.

* *Could also be meant:* Also how long an event takes.
* *In Lean:* If a count reads both kinds and durations, each kind keeps a rate per unit of time of
  its own and all share one ζ. A factor of its own for each event is excluded if a wait may be split
  into two events; it remains if of a goal only the kinds, the time in each kind and the chances on
  the way to it are read. `SMCountObject` (`SafeAgents/Power/CountSM.lean`);
  `firstTheoremCountSMFull` (`Trial/Power/CountSMUnique.lean`); `kindTime_iff`
  (`Trial/Power/VersionsKindTimeRate.lean`); `kindEvent_iff`
  (`Trial/Power/VersionsKindTimeEvent.lean`); `not_split_and_arrival`
  (`Trial/Power/VersionsKindTimeVerdicts.lean`).
* *Definitions:* `KindCountObject`, `KindCountObject.pure` (`SafeAgents/Power/CountKind.lean`).

**The axioms.** If all events are of one kind, the count obeys the axioms for one kind. The count at
a state follows from its kind and from the chances and counts one event later, by one rule for each
kind. And two states count alike if their goals have the same sequences of kinds with the same
chances.

* *Could also be meant:* Drop the last axiom. Then each kind could have an exponent `ζ` of its own.
* *In Lean:* Proved: without the last axiom only counts with a factor and an exponent for each kind
  remain; with it, already on models that are trees, all exponents are equal.
  `firstTheoremCountKindRule` (`SafeAgents/Power/CountKind.lean`); `kind_one_exponent`
  (`SafeAgents/Power/CountKindExp.lean`).
* *Definitions:* `AxiomKindPure`, `KindRecAt`, `AxiomRecKind` (`SafeAgents/Power/CountKind.lean`);
  `AxiomC1Kind`, `RoundModel.kindGoals` (`SafeAgents/Power/CountKindExp.lean`).

**The result.** `V(s) = 1 + ∑_c (a_k q(s, c))^ζ V(c)`, where `q(s, c)` is the chance of the step to
`c` while aiming at `c`, and `k` is the kind of the event at `s`: each kind has a factor `a_k > 0`
of its own, but `ζ` is the same for all. Lean has proved that the axioms force this form on all
models without recurrence in which each state is a goal of its own, and in which the chance of a
step does not depend on which goal behind it a person aims at.

* *Definitions:* `kindCount` (`SafeAgents/Power/CountKind.lean`); `FirstTheoremCountKinds`
  (`SafeAgents/Power/CountKindThm.lean`).

### Plain mathematics

Which sets of moves and of lists count as measurable, and finite laws read as measures. These
definitions leave nothing to choose.

*Definitions:* `GameSig.instMeasurableSpaceE`, `GameSig.instMeasurableSpaceA`,
`GameSig.instDiscreteE`, `GameSig.instDiscreteA`, `discreteMeasurableSpace_prod_right`,
`Move.toTuple`, `Move.instMeasurableSpace`, `List.instMeasurableSpaceLengths`, `Meas.toMeasure`
(`SafeAgents/Measurable/Form.lean`).
