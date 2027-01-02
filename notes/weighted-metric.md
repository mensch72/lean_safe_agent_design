# The complete weighted power metric: the axioms that hold exactly for it

26 December 2026. *Status: proved in Lean (plan task 3.12).* Definitions and
main theorem: `SafeAgents/Power/WholeMetric.lean`, `WholeMetricIff.lean`, `WholeMetricNumbers.lean`,
`Trial/Power/WholeMetricRound.lean`; independence of the axioms: `WholeMetricClauses.lean`,
`WholeMetricRival.lean`, `WholeMetricIndep.lean`; the parts: `Power/WholeCount*.lean` in
`SafeAgents/` and `Trial/` (the count), `Power/WholeAgg*.lean` in `SafeAgents/` and `Trial/` (all
players), `Power/WholeLow*.lean` in `SafeAgents/` and `Trial/` (long-term power); durations with any
law: `Power/Rand*.lean` in `SafeAgents/` and `Trial/`, `SemiMarkovMetric.lean`; plays that may never
end: `Power/Endless*.lean` in `SafeAgents/` and `Trial/`. Tags: **[Lean]** proved with the standard
axioms and no `sorry`, **[open]**.

No axiom here is required, and the note does not rate the axioms or the versions (rulings 46, 109
and 119 of `DECISIONS.md`). It says which axioms tell the versions apart.

## 1. The metric

The metric is that of `notes/hierarchy-metric.md`. It reads a *hierarchy* of acyclic models of
different detail as one model, in which every region is described by its finest model; a single
model is the case without refinements. A *player* `h` is a person or a group that acts as one and
stands for `ω_h > 0` humans. In a situation `s`, a *waypoint* `y` of `h` is an action of `h`
together with the state that comes next. The metric reads three things of it:

* its volume `v_y > 0`: the weight of the action times the weight of the state, divided by the
  yardstick `p₀` of the model;
* the law `μ_y` of the time until `y` is reached while `h` aims at it; its total mass is the
  probability of success;
* the situation after it.

The four levels are

* the count of the paths that `h` can bring about, `V_h(s) = 1 + ∑_y v_y^(1−ζ) κ_y^ζ E V_h(after
  y)`, with the capability `κ_y = ∫ e^(−ω_H t) dμ_y`; at the edge of the models `V_h` is given;
* the power of one player, `I_h = (1/ζ) log₂ V_h`;
* the power of all players now, `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))`;
* long-term power, `2^(−η L(s)) = E[κ (1 − e^(−ω_r D)) 2^(−η P(s)) + e^(−ω_r D) 2^(−η L(s′))]`,
  where `D` is the random wait until the next situation `s′` when nobody aims at anything; at the
  edge `L` is given. The published note has `κ = 1/ω_r`; with `κ = 1` a power that never changes is
  its own long-term power.

## 2. The theorem

A *power metric on hierarchies* (`HierMetric`) assigns four functions `V`, `I`, `P`, `L` to every
hierarchy, for every finite type of players. The axioms are read on all hierarchies whose data are
sound: laws with finite support, no recurrence, positive weights, no negative wait, and counts of at
least 1 at the edge (`MetricClass`). The long-term power given at the edge is any real number; later
in this section `∞` is admitted too, and models in which a situation can recur.

**[Lean]** (`metricAxiomsUnit_iff_unique`) *A power metric meets the axioms of Sections 3 to 6 if
and only if there is exactly one choice of six numbers `ζ > 0`, `ω_H ≥ 0`, `ξ > 0`, `η > 0`,
`ω_r > 0`, `κ > 0` for which it is the metric of Section 1 on every such hierarchy, for every finite
type of players that is not empty.* Here and in the other theorems of this section "exactly one"
assumes that the robot has at least one action; else nothing moves.

* With the stronger form of the axiom on the steady state the unit is `κ = 1` (`metricAxioms_iff`).
* The metric of the published note meets the axioms, for all values of its numbers
  (`noteMetric_axiomsUnit`).
* No axiom can be left out **[Lean]** (`WholeMetric.exists_onlyBreaks`): the list has 31 axioms,
  twelve on `V`, one across players, three on `I`, five on `P` and ten on `L`. For each of them
  there is a power metric that satisfies the other thirty and not this one, and that is not the
  metric of Section 1 for any choice of its numbers. In all these examples `P(s)` is a function of
  the pairs `(ω_h, I_h(s))` and `L(s)` a function of `P(s)` and the next move, (P0) and (L0). The
  tables below name such a formula for each axiom.
* No axiom asks for continuity. That the count grows with the later counts, that `P` grows with
  every `I_h`, and that the exponents over chance and over time agree in `L` (`ρ = 1`) are results.
* The axioms leave the six numbers open. The weights of states and actions, the numbers of humans
  and `p₀` belong to the models.

**In rounds.** A model of the Round domain, in which everybody acts in rounds, is a hierarchy of one
model. There the axioms give the count N2-w with the discount `e^(−ω_H)` per round, and with
`γ = e^(−ω_r)` and `κ = 1/(1 − γ)` the recursion `2^(−η L(s)) = 2^(−η P(s)) + γ E[2^(−η L(s′))]`,
the one of the EMPO paper at its exponent `ρ = 1` (`metricAxiomsUnit_round`, `hier_metricL_paper`
**[Lean]**).

**An edge after which nothing comes.** With `2^(−η L) = 0` at the edge the world ends there, and no
powerlessness follows. This is the value `L = ∞`. The axioms can be read with it: later values may
be `∞` in (L1) to (L3), with `∞ + c = ∞`; raising a later value to `∞` raises the long-term power,
(L4); the other axioms still speak of real later values (`TopAxioms`, `MetricAxiomsTop`). **[Lean]**
(`metricAxiomsTop_iff_unique`): *these axioms hold exactly for the metric of Section 1 with
`2^(−η ∞) = 0`, again for exactly one choice of the six numbers.* So `∞` is not a further choice.
The idea: a chance of ½ for `y`, ¼ for 0 and ¼ for `∞` can be drawn in two ways, and (L2) then fixes
the value of an even chance of 0 and `∞`: it is `1/η`, half the powerlessness of 0. With real values
at the edge the long-term power is real, and nothing changes (`MetricAxiomsTop.coe_finite`). Off the
edge it is `∞` only where every play reaches such an edge without any time passing
(`topRule_eq_top_iff` **[Lean]**, for one move). Files: `Trial/Power/WholeLowTop*.lean`,
`WholeMetricTop.lean`.

**Durations with any law.** The same holds if every wait in the models, until a waypoint or of a
move, may have any law on `[0, ∞)` (`RandTime`); the landings still have finitely many values.
**[Lean]** (`timeMetricAxioms_iff_unique`): *a power metric on these hierarchies meets the axioms
`TimeMetricAxioms` if and only if there is exactly one choice of the six numbers for which it is the
metric of Section 1, where a random wait `D` of a move is discounted by `E[e^(−ω_r D)]`.* If all
waits are numbers it is the metric of the first theorem (`timeMetric_sure`). The axioms are those of
Sections 3 to 6 in a local form: for each level there is one function of the data that this level
reads, the same on all hierarchies, and the axioms speak of these four functions. Two of them read
differently:

* "Longer wait" compares random waits: if by every time the arrival is at least as likely, the
  waypoint does not count less (`TimeCountAxioms.sooner`).
* For long-term power only the joint law of the time and of the later power counts, one axiom more
  (`WholeLow.AxiomLawOnly`, Section 6).

The step from finitely many values to any law puts a law between two laws on a grid, one sooner and
one later, whose discounted probabilities meet in the limit (`RandCells.lean`). Which axioms can be
left out is said at the end of Section 6.

**Plays that may never end.** Above, some rank falls at every move, so every play ends. In a model
in which a situation can recur there is no such rank, and the recursion for the count may have
several solutions, or none that is finite. The theorem extends to such models if one thing more is
asked: *the values are the limits of those for plays that are cut after more and more steps*
(`EndlessMetric.LimitOfCuts`). At the cut stands the count 1, as for a player that can only stay
where it is. For long-term power any number may stand at the cut, and the limit has to be the same
for each.

**[Lean]** (`endless_iff_unique`) *A power metric whose values may be infinite meets the axioms
`TimeMetricAxioms` where every play ends, and is the limit of cut plays elsewhere, if and only if
there is exactly one choice of the six numbers for which it is the metric of Section 1, read as this
limit (`endlessMetric`).*

* **The count is the least solution of its recursion** that is at least 1, and it may be `∞`
  (`Hierarchy.Sound.endCount_solves`, `endCount_le`). It is finite if at every situation the terms
  of the waypoints add up to at most some `q < 1` and the counts at the edge are at most `1/(1−q)`;
  then it is at most `1/(1−q)` too (`endCount_le_of_sum`).
* **Long-term power** is asked only where *time runs on* (`Hierarchy.RunsOn`) and the values at the
  edge are bounded below. Time runs on if for every positive rate `ω` the mean of `e^(−ω D)` goes to
  0, where `D` is the time of the next `n` steps and a play that has ended counts 0. This holds
  exactly if the number at the cut does not matter in the limit (`Hierarchy.runsOn_iff`), and in
  particular if for each rate there are a number of steps and a bound `q < 1` such that this mean is
  at most `q` at every situation (`Hierarchy.Sound.runsOn_of_steps`). There the only bounded
  solution of the note's recursion gives long-term power (`long_only`).
* **Cuts after a time** (`Trial/Power/VersionsCutTime*.lean`, `VersionsTimeRunsOn.lean`). A play may
  also be cut when a time `T` has passed, instead of after `n` steps. For ever longer `T` this gives
  the same `I_h`, `P` and `L` (`tendsto_timeCut_powers`, `tendsto_timeLong`), whatever number is
  written for `L` at the cut; that time runs on is not needed. A cut at `T` changes `V_L` by at most
  `C e^(−ω_r T)` (`timedLow_close`). Where time runs on, `n` and `T` may grow together in any way
  (`tendsto_bothLong`). And time runs on exactly if in any given time a play makes only finitely
  many steps: for each `T`, the chance that it still goes on after `n` steps although no more than
  `T` has passed goes to 0 (`runsOn_iff_late`).
* *Example* (`Rounds`, `EndlessExample.lean`): one of `m` things of the volume `v`, each of which
  takes the random time `D`, again and again. With `θ = m (v/p₀)^(1−ζ) E[e^(−ω_H D)]^ζ` the count is
  `1/(1 − θ)` if `θ < 1`, and `∞` otherwise. For `v = p₀` and a fixed time `D` it is finite exactly
  if `ζ ω_H D > ln m`. If a round takes time, long-term power is the power now, for `κ = 1`; if it
  takes none, long-term power of every cut play is the number that stands at the cut.
* The behaviour of the players and of the robot is part of a model. So a rule of the robot that
  reads the long-term power of later situations is not covered: the laws of the moves and long-term
  power would have to be found together. On main now, `Trial/Rules/EndlessSelfReferentialLevel.lean`
  writes this coupled system explicitly in terms of the long-term powers `L`
  (`LevelRecursion`, `Coupled`, `ruleOfLevels_eq_ruleOf`) and proves by the change of variables
  `W = 2^(−ηL)` that it is equivalent to the existing steady fixed-point system
  (`steady_of_coupled`, `exists_coupled_of_steady`, `exists_coupled_iff_exists_steady`); hence a
  coupled policy and level exist under the finite time-running hypotheses (`coupled_exists`), and
  for fixed lawful policy and counts the long-term power is unique (`LevelRecursion.unique`).
  Whether the coupled policy itself is unique without the existing steady uniqueness hypotheses
  remains open.

Files: `Power/Endless*.lean` in `SafeAgents/` and `Trial/`. The same holds for the list of axioms
that names no goal (`hierEndless_iff_unique`; `notes/goal-free.md`, Section 15).

**Exponential clocks.** A model of the SemiMarkov domain is such a hierarchy with one model: the
wait of a round is a mixture of sums of fixed durations, exponential clocks and cut clocks, and its
law may depend on the state, on all actions and on the next state. There the axioms give, at every
state that is not terminal (`timeMetricAxioms_semiMarkov` **[Lean]**, for positive weights),

* `V_h(s) = 1 + ∑_c (Ψ(c)/p₀)^(1−ζ) C_h(c)^ζ V_h(c)` over the next states `c`, where `C_h(c)` is the
  mean of `e^(−ω_H D)` on the event that the round ends at `c` while `h` aims at `c`;
* `2^(−η L(s)) = E[κ (1 − β) 2^(−η P(s)) + β 2^(−η L(c))]`, where `β` is the mean of `e^(−ω_r D)`
  given the state, the actions and the next state `c`. A clock of the rate `Λ` contributes the
  factor `Λ/(Λ + ω_r)`.

## 3. The axioms on the count

They speak about the value `V(s)` of any count. The last column names a count that breaks this axiom
and meets the eleven others, so none follows from the rest (`countAxioms_independent` **[Lean]**).

| Axiom | In words | A count that breaks only this one |
|---|---|---|
| (V0) edge | Where the models end, the count is the given one. | always 1 at the edge |
| (V0) hand-over | Where the description passes to another model, the count is its mean over the next situation. | 0 at such places |
| (V0) end of play | With no waypoint left the count is 1. | `2 + ∑ κ V(y)` |
| (V1) same waypoints | The count is a function of the volumes, laws and later counts of the waypoints, the same in all hierarchies and for all players. | an exponent `ζ` that depends on `ω_h` |
| (V2) separate | What a waypoint adds does not depend on the other waypoints. | `1 + (V − 1)²` for the count `V` |
| (V3) flat | A path is a goal: the paths through a waypoint may be listed as waypoints themselves, with the products of the volumes and the law of the total wait. | `1 + ∑ κ √V(y)` |
| (V4) longer wait | A longer wait does not count more. | a negative discount rate |
| (V4) some wait | Some wait leaves something. | only what is reached at once counts |
| (V4) exchange | Two laws of the wait that count alike may be exchanged where a third law is added to both. | `1 + ∑ v⁻¹ q (∫ e^(−t) dμ) V(y)`, `q` the mass of `μ` |
| (V5) likelier | A larger probability counts more. | `1 + ∑ v V(y)`: chance plays no role |
| (V5) unit | One more sure goal as good as staying doubles the count. | `1 + ∑ κ (V(y) + 1)` |
| (V6) split of a state | A state may be modelled as two, with parts of its volume, and with parts of the chance in the same proportion. | `1 + ∑ v κ V(y)` |

*Why.* "Separate" writes the count as 1 plus a sum of terms `t(v, μ, V(y))`. "Flat", for one step
and for two steps that follow, makes the term proportional to the later count: `t = τ(v, μ) V(y)`,
with a multiplicative `τ`. The three clauses of (V4) with (V5) make `τ` a power `κ^ζ` of a
discounted probability of success, and "split" gives the volume the exponent `1 − ζ`. So the
exponents of state weights, action weights and random waits come from the same lines.

One more axiom compares hierarchies with different types of players: **who else plays does not
matter** (`AxiomSameAcross`). A discount rate that is the number of players breaks it alone
(`WholeMetric.onlyBreaks_across` **[Lean]**).

In the complete list two of the examples are others. The power of one player is read from the count
with one exponent `ζ ≠ 0` for all players, so an example must have such an exponent. For (V1) it is
`1 + ∑ v_state^(−1) κ² V(y)`, in which the weight of an action plays no role; for "likelier" it is
`1 + ∑ v² κ^(−1) V(y)`, the case `ζ = −1` (`WholeMetric.exists_countRival` **[Lean]**).

*Own numbers in each situation.* Let each situation have a count of its own that meets the axioms of
this section, and let the axiom "flat" hold across a step from a situation to the next one. Then `ζ`
and `ω_H` are the same in both, so along every play (`ownCounts_iff`, `ownNumbers_iff` **[Lean]**).
No step leads from one person to another, so these axioms allow each person numbers of their own
(`ownNumbers_free` **[Lean]**; both in `Trial/Power/VersionsOwnNumbers.lean`, for a relation "comes
next" between situations; hand-overs between models are not treated).

*Without "some wait".* If no clause says that some wait leaves something, exactly one further kind
of count is left for each `ζ > 0`: the one in the table in which only what is reached at once counts
(`timeCountRest_iff` **[Lean]**, `Trial/Power/VersionsDeadlineIff.lean`, for waits with any law). So
the axioms leave no count with a later deadline: if a sure arrival after some time `d₀ > 0` counts
nothing, then so does a sure arrival after any time `d > 0` (`TimeCountRest.no_later_deadline`
**[Lean]**).

*Kinds and durations in one count* **[Lean]** (`Trial/Power/VersionsKindTime*.lean`). Let the count
read the kind of an event, for example who decides, and how long the event takes, and let a wait be
one that may be cut in two (Section 7). The axioms for counts by kinds and for counts by durations,
put together, leave exactly `V(s) = c_k(d) + a_k^(ζ d) ∑ q^ζ V(c)`: each kind `k` keeps a rate `a_k`
for each unit of time, all kinds share one `ζ`, and `c_k(d)` is `(1 − a_k^(ζ d))/(1 − a_k^ζ)`, or
`d` if `a_k = 1` (`kindTime_iff`, `kindTime_unique`). A factor of its own for each event is
impossible then, since an event of the duration 0 would discount what follows
(`not_KindTimeFactorClaim`). It is possible if of a goal only its probability, the kinds of the
events before it and the time in each kind are read: then exactly
`V(s) = 1 + (f_k a_k^d)^ζ ∑ q^ζ V(c)` is left (`kindEvent_iff`). The two demands exclude each other
(`not_split_and_arrival`).

*Goals that are alike* **[Lean]** (`Trial/Power/VersionsLikeness*.lean`). In the count above every
waypoint adds its full term `c_y`, however much it is like the others. Let each waypoint have shares
`a_y(f) ≥ 0` in features `f`, which add up to 1, and let in each feature only the goal count that
adds most there: `1 + ∑_f max_y a_y(f) c_y` (`likeCount`). Two goals add up exactly if they share no
feature (`likeCount_pair_iff`). So the count is the present one where no two goals share a feature;
it is never above it, and never below 1 plus the term of one goal (`likeCount_eq_timeCount`,
`likeCount_bounds`). If all goals are alike, only the best one counts, and of nine axioms exactly
five hold: end of play, only the product of weight and volume is read, longer wait, some wait, and
the unit (`bestCount_iff`). Another formula weights each goal by its part in what all goals like it
add; it can fall when a goal is added, in an example from 2 to 11/6 (`ratioCount_falls`).

*Goals that are partly alike* **[Lean]** (`Trial/Power/VersionsLikenessPartly.lean`). Five of the
nine axioms hold for all shares: end of play, only the product of weight and volume is read, longer
wait, some wait, and the unit. Each of the others holds exactly under a condition on the shares. The
shares are given, and each axiom is asked for all data (chances, times, volumes, counts after the
goals):

| Axiom | holds exactly if |
|---|---|
| goals are counted one by one (`Likeness.oneByOne_iff`) | the goal shares no feature with the others |
| a larger chance counts more (`Likeness.likelier_iff`); laws that count alike may be exchanged (`Likeness.exchange_iff`) | the goal has a feature that none of the others has |
| a state split in two counts the same, beside any other goals (`Likeness.split_iff`) | the two halves share no feature, and the shares of the state are the mixture of theirs, weighted by volume |
| a goal is a path (`Likeness.path_iff`) | the paths through a goal are as alike as the goals after it are, and share no feature with this goal; the other goals share no feature with this goal and with these paths |

(That a larger chance counts more is no tenth axiom: in the present list it follows from the
others.) The conditions are nested: where a goal is a path it is also counted one by one, and then
the two axioms on chances hold (`Likeness.oneByOne_of_path`, `.chances_of_oneByOne`). For these two
it is enough that each goal has something of its own, however much else it shares. A path may be
given the products of the shares of its steps. Then a goal is a path exactly if the first goal
shares no feature with the others (`Likeness.path_steps`).

## 4. The axioms on the power of one player

| Axiom | In words | A power that breaks only this one **[Lean]** |
|---|---|---|
| Equal counts, equal power (`AxiomSamePower`) | `I` depends on the count alone, whoever the player is. | one bit more in hierarchies in which every situation has a waypoint for the player |
| Halving a chance costs one bit (`AxiomBits`) | If a gate that opens with the probability `c` and leads to `s` counts as much as a sure step to `s′`, then `I(s′) = I(s) + log₂ c`. | `V − 1` |
| No waypoint, no power (`AxiomNoPower`) | `I = 0` where no waypoint is left. | `I + 1` |

With the count of Section 3 they hold exactly for `I = (1/ζ) log₂ V` (`WholeMetric.power_eq`
**[Lean]**). So the logarithm and the factor `1/ζ` come from an axiom about chances. An axiom on two
processes side by side forces the logarithm where goals are sets of states; for paths as goals it
does not, since the counts of two processes do not multiply.

## 5. The axioms on the power of all players now

(P0): `P(s)` is a function of the pairs `(ω_h, I_h(s))`. For this function:

| Axiom | In words | A formula that breaks only this one |
|---|---|---|
| (P1) split | A player who stands for `ω + ω′` humans counts as two players for `ω` and `ω′` humans with the same power. | the numbers of humans are ignored |
| (P2) separable | One and the same further player does not change the comparison of two groups. | an exponent `ξ` that depends on the total number |
| (P3) ratio | The same amount added to all `I_h` is added to `P`. | the mean on another scale, `1/(∑ ω_h/(1 + I_h)) − 1` |
| (P4) no compensation | `P` stays bounded if the power of one player alone grows. | a negative exponent |
| (P5) unit | One player for one human has `P = I`. | a constant added |

They hold exactly for the formula of Section 1 with some `ξ > 0` (`aggHierAxioms_iff`), and each of
(P1) to (P5) is independent of the other four (`exists_not_split`, `exists_not_separable`,
`exists_not_ratio`, `exists_not_noComp`, `exists_not_unit`) **[Lean]**. Without the last two axioms
the same formula remains with any `ξ ≠ 0`, plus a constant (`aggForms_iff`). The least power
`min_h I_h` is the limit `ξ → ∞`; it breaks (P2).

*Goals that exclude each other* **[Lean]** (`Trial/Power/VersionsExclude.lean`). `P` reads two
numbers of each player and nothing else, so it does not tell whether the goals of two people exclude
each other. Take two people with a lamp each, and two people with one lamp that each of them can set
if the other does nothing. Each person has the same menu in both cases, so `I_h` and `P` are the
same (`Pool.same_group_power`, for every metric of a menu and every rule that reads two numbers for
each player). But in the first case any two goals can be reached together, and in the second no two
different ones (`Pool.both_twoLamps`, `.both_either`). The power of the two as one agent shows the
difference; no function of the two own powers gives it (`Pool.group_not_from_own`).

## 6. The axioms on long-term power

(L0): at the edge `L` is given; elsewhere `L(s)` is a function of `P(s)` and of the joint law of the
wait and of the later `L`. For this function:

| Axiom | In words | A rule that breaks only this one |
|---|---|---|
| (L1) no time, no power | In a move that takes no time the present power plays no role. | an average centred at the present power |
| (L2) two chances | Two chance moves without a wait are one. | half the expectation, half the worst branch |
| (L2) cut of a wait | A wait at constant power may be cut in two. | the weight `1/(1 + d)` instead of `e^(−ω_r d)` |
| (L2) chance before a wait | It may be drawn first which sure move follows. | the discount of the mean wait |
| (L2) chance after a wait | The landing may be drawn after the wait. | exponent 1 over time and 2 over chance |
| (L3) common shift | The same amount added to all powers is added to `L`. | the mean on another scale, `−1/(1 + e^x)` |
| (L4) later power | More power later is more. | only the worst branch counts |
| (L4) present power | More power now is more, in a move that takes time. | only the end counts |
| (L5) steady state | A power that never changes is its own long-term power; or (L5′), up to one constant. | the factor 2 on the first term, for (L5); the sum without a discount, `E[D 2^(−P) + 2^(−L)]`, for both forms |
| (L6) no compensation | No amount of power for some time makes up for a later value. | discounted sums of power |

They hold exactly for the formula of Section 1, with (L5) for `κ = 1` and with (L5′) for some `κ >
0` (`longAxioms_iff_real`, `longAxiomsUnit_iff_real`), and each of the ten clauses with (L5) is
independent of the other nine (`exists_onlyFails`) **[Lean]**; so is each clause with (L5′)
(`exists_onlyBreaks_low` **[Lean]**). The sum without a discount shows that the other nine clauses
do not force a discount (`sumRule_holds`). The metric of the published note meets (L5) itself only
for `ω_r = 1`, and (L5′) always (`noteLong_longAxioms_iff`, `noteLong_axioms`).

*Why.* "Two chances" gives an average on some scale. The two clauses on chance and waits make the
effect of a wait affine on this scale, and "cut of a wait" makes its factor `e^(−ω_r d)`. The common
shift leaves exponential scales and the linear one; the last axiom leaves `η > 0`. The clauses on
chance before and after a wait are those of Kreps and Porteus (1978) on the time at which
uncertainty is resolved. The proof holds for waits in any ordered commutative monoid with a positive
element, so for real waits and for ticks.

*Moves whose duration has any law* (`RandTime`: probabilities on `[0, ∞)`, exponential clocks
included) are such a monoid too, with the sum of independent durations. There the axioms leave more
discounts than Laplace transforms, for example the product of two of them (`rand_lawOnly_needed`,
`Trial/Power/RandNeededRules.lean`), because they do not say that a random duration is a chance over
sure ones. One more axiom says this, "only the joint law of time and later power counts". The list
then holds exactly for the formula of Section 1 with `E[e^(−ω_r D)]` as the discount of a random
duration `D`, for some `η`, `κ`, `ω_r > 0` (`WholeLow.lowRand_iff`, `SafeAgents/Power/RandLow.lean`
**[Lean]**). No continuity is assumed: a discount that is multiplicative over independent durations,
positive, below 1 and affine under chance is a Laplace transform (`RandTime.isDisc_affine_iff`,
`RandDisc.lean` **[Lean]**).

If a duration may have any law, three demands of the complete list follow from the others
(`Trial/Power/RandNeeded*.lean` **[Lean]**): that a larger probability counts more, (V5)
(`likelier_of_rest`); that a power that never changes is its own long-term power up to one constant,
(L5′) (`LowAxiomsShort.steady`); and the clause of (L2) that two chance moves without a wait are one
(`twoChances_of_rest`). With sure durations only, none of them follows. The 25 demands that are left
hold exactly for the metric of Section 1, for exactly one choice of the six numbers
(`timeMetricShort_iff_unique`). None of them can be left out: for each there is a metric on
hierarchies that meets all the others and not the list (`time_needed`, `exists_timeOnlyBreaks`).
They are nine on the count, two on the power of one player, (P1) to (P5), and nine on a move: (L1),
the three other clauses of (L2), (L3), both clauses of (L4), (L6), and that only the joint law of
time and later power counts. (All this for models in which the robot and the persons have at least
one action.)

The examples on a move are in the table at the end of Section 12 of `notes/goal-free.md`. Those on
the count are the ones of Section 3 (for (V1) the one at its end), if a law of the wait is read by
its mass, by the mean of `e^(−t)` or by the chance of no wait at all. Two do not carry over:

* *A negative discount rate*, for "longer wait". Some random times have no finite value then, and no
  reading that is linear in the law and multiplicative over independent waits lets a later sure
  arrival count more (`LinRead.longer`). In its place stands `1 + ∑ a V(y)`, where `a` adds up the
  chances of single points of time only. To come after one hour for sure counts like now; to come at
  some time in this hour, all equally likely, does not count at all.
* *The case `ζ = −1`*, for "likelier". It breaks "longer wait" here, which compares laws with
  different probabilities of arrival too (`timeCount_neg_not_sooner`). No example takes its place,
  since (V5) follows from the rest. This depends on two axioms. If "longer wait" compared only laws
  with the same probability, the case `ζ = −1` would be an example again
  (`likelier_needed_sameMass`). Without the axiom that halving a chance costs one bit, the count in
  which chance plays no role is one (`likelier_needed_alone`).

**Two weaker versions of the list.** Both are for one move of a process, with durations in any
ordered commutative monoid **[Lean]**.

* *More is only never worse.* (L4) asks that more power is strictly more. If it asks only that more
  power is no less, then the possible ends of a move without duration are summed up by an
  exponential mean of either sign, the plain mean, the worst end or the best end, and by nothing
  else (`isWeakEquiv_iff`, `weakChance_iff`). With durations, the rules are exactly the pairs of
  such a mean and an effect of time that go together (`lowAxiomsWeak_iff`). For the worst and the
  best end the axioms leave the effect of time open (`IsPull`, `lowAxiomsWeak_of_ends`): the later
  value may, for example, move towards the present power by at most `k` per unit of time
  (`pullBy_noComp`). (`Trial/Power/VersionsWeakMono*.lean`.)
  Suppose in addition that short waits have small effects and that every wait counts. Then the
  effect of time on the distance `u` of the later value from the present power is a step on a scale:
  after a wait `d` it is `φ⁻¹(φ(u) + d)`, or 0 if the scale ends before, with a falling convex `φ`,
  one for later values above the present power and one for those below (`lowAxiomsWeak_ends_iff`,
  `isShrink_iff`, `lowAxiomsWeak_scales_iff`). Each scale is fixed up to a constant
  (`scale_unique`). In the example just named it is linear, and for hyperbolic discounting of the
  distance it is `1/(k u)` (`pullBy_scales`, `hyperPull_scales`).
  (`Trial/Power/VersionsTimeFlow*.lean`.)
* *Without (L6).* Exactly the same formula remains with any real `η`, where `η = 0` stands for
  discounted sums of power, `(1 − e^(−ω_r D)) P + e^(−ω_r D) L`, on average (`lowAxiomsFree_iff`;
  with a free unit, (L5′), `lowAxiomsUnitFree_iff`). (`Trial/Power/VersionsNoCompensation*.lean`.)

**Whatever people do** **[Lean]** (`Trial/Power/VersionsAdversary*.lean`). The metric reads
long-term power for the usual behaviour of people. Let them instead do anything that is possible to
them, as a function of all that has happened (`PeopleMay`, `Conduct`). The least and the greatest
long-term power that they can bring about are found move by move backwards (`worstLow`, `bestLow`;
`isGreatest_worstLow`, `isLeast_worstLong`, `isLeast_bestLow`), and behaviour that reads only the
present situation reaches them (`exists_worst_conduct`). The metric lies between the two for every
usual behaviour that is possible (`metricVL_mem`). The present power `P` is the one of the hierarchy
in all cases.

**The power at the end of a move** **[Lean]** (`Trial/Power/VersionsEndWeight.lean`). Let a rule
read the power of the situation where the move ends, too, beside the present power, the wait and the
later value.

* Suppose that in a move without a wait the present power plays no role, (L1), that a move may be
  cut in two where power is still the present one, and that a common shift of all powers shifts the
  value, (L3). Then the power at the end is not read at all, whatever the form of the rule
  (`endPower_unread`). With the other axioms exactly the rules of Section 1 are left
  (`endAxioms_iff`).
* For weights in a sum the cut alone suffices if the weights at the wait 0 are not negative
  (`endWeight_zero`). With a negative weight it does not: the rule that counts a rise of power by
  itself meets cuts, common shifts and steady states (`riseRule_cut`, `riseRule_shift`,
  `riseRule_steady`), but reads the present power in a move without a wait (`not_noTime_riseRule`).
* An average of the power at the beginning and at the end passes a cut if the power at the cut is
  taken to lie on the line between the two (`line_cut`); its weight for the end is positive
  (`lineEnd_pos`).

### 6.1 Which human lives which life

A player stands for `ω_h` humans, who act as one and fare alike. "It does not matter which human
lives which life" is about humans, so it has to take these numbers along. Let a *population* be a
collection of players, each with its number `ω` and with what its humans have: a power, or a whole
life, that is the course of a power over all situations. How many humans have which `x` is the
measure `∑ ω_h δ_(x_h)`. **[Lean]** for all of the following (`Trial/Power/WeightedLives.lean`,
`WeightedLivesOrder.lean`):

* The value of a population depends only on this measure if and only if it meets "split": a player
  for `a + b` humans counts as two players, for `a` and for `b` humans, who have the same
  (`axiomHumans_iff_split`). Then a player for `n` humans counts as `n` players for one human each
  (`player_eq_humans`).
* The reading that forgets the numbers, "two players may exchange what they have", contradicts split
  as soon as it matters, for three humans, whether one or two of them have `y` rather than `x`
  (`not_swapPlayers`). In the weighted metric two players with different powers may exchange them
  exactly if they stand for the same number of humans (`aggOf_swap_iff`).
* Every metric that meets the list of axioms has the axiom for whole lives: in two hierarchies with
  the same course of events, long-term power is the same if the same number of humans lives each
  life (`MetricAxiomsUnit.lives`). It even has a stronger one: it is enough that in each situation,
  taken alone, the same number of humans has each power (`MetricAxiomsUnit.moments`).
* The stronger one tells two orders of aggregation apart. If each life is aggregated over time first
  and the humans afterwards, `L′ = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ L_h)`, the axiom for whole lives holds
  for all `ξ, η > 0` (`livesFirst_humans`), the stronger one exactly for `ξ = η`
  (`livesFirst_at_iff`), where the two orders agree (`livesFirst_eq_momentsFirst`). This is proved
  for lives over finitely many moments with fixed weights.

**Births and deaths.** Where the number of living humans changes, a metric has to say who is
counted. Several versions stand side by side with their verdicts; none is singled out. Powers and
lives are given data here, and everything in this part is proved **[Lean]**
(`Trial/Power/Births*.lean`; the full tables are in the headers of `BirthsMomentVerdicts.lean` and
`BirthsTimeVerdicts.lean`).

*At one moment*, for `ξ > 0`, there are four versions: the total `P` of those who live; the mean per
human; a critical level `c ≥ 0`, `−∑_h ω_h (2^(−ξ I_h) − 2^(−ξ c))`, used as a ranking; and the
total of all humans who live at some time, with a power `z₀ ≥ 0` for those who do not live now.

* The axioms (P1) to (P5), read for any number of humans, hold for the total only
  (`WholeAgg.aggAxioms_iff`). Under the total every further human lowers `P`, whatever power this
  human has (`total_cons_lt`); so every death raises it, as long as somebody else lives.
* The mean breaks separability, (P2), and only this. A critical level breaks (P3) and (P5). The
  version for all humans ranks exactly like the critical level `z₀`.
* Three axioms exclude each other: more power of one player is more; a common shift of all powers
  changes no comparison; there is a constant critical level (`not_level`).
* With a critical level, no death raises the value exactly if `c = 0`, and there is no repugnant
  conclusion above a level `b ≥ 0` exactly if `c > b`.

*Which of them the axioms leave.* Separability, (P2), says that a further player changes no
comparison of two groups. It also compares groups with different numbers of humans. Let it be asked
only for two groups with the same number. Then (P1), (P3), (P4) and this form of (P2) hold exactly
for

`P = −(1/ξ) log₂ (∑_h ω_h 2^(−ξ I_h) / u(N))`, `N = ∑_h ω_h`,

with some `ξ > 0` and any function `u > 0` of the number `N` of humans (`Births.numbers_iff`,
`Trial/Power/BirthsNumbers.lean`). So how powers are summed up does not depend on births and deaths;
they decide only by which number the sum is divided. The metric determines `ξ` and `u`
(`HasDivisor.unique`). Each further axiom is a condition on `u` alone, and each line is an
equivalence (`BirthsNumbersTable.lean`, `BirthsNumbersLists.lean`):

| Axiom | What it asks of `u` | Theorem |
|---|---|---|
| (P2) for all groups | `u` is constant | `separable_iff` |
| (P5): one human has the power of all that is their own | `u(1) = 1` | `unit_iff` |
| a group in which all have the same power has this power | `u(N) = N` | `equals_iff` |
| only the shares of the numbers count | `u(N) = u(1)·N` | `shares_iff` |
| two groups that are equally good are as good together | `u(N) = u(1)·N` | `join_iff` |
| humans who are born with the power that the group has change nothing | `u(N) = N + c` for some `c ≥ 0` | `present_iff` |
| humans who are born with at least this power never lower the value | `u(N) − N` never falls | `presentUp_iff` |
| humans who are born with at most this power never raise the value | `u(N) − N` never rises | `presentDown_iff` |
| of two groups in which all have the same power `x`, the larger is at least as good | `u(N)/N` never falls | `moreEquals_iff` |
| no birth raises the value | `u` never rises | `birthsNoGain_iff` |
| no repugnant conclusion | `u(N)/N` is bounded from some `N` on | `noRepugnant_iff` |
| from some power on, a birth never lowers the value | impossible | `not_addition` |

The total is `u = 1`, so the list with (P2) for all groups and (P5) has it alone (`total_iff`). The
mean is `u(N) = N`: the list with the third line has it alone (`mean_iff`), and so has the one with
the fifth line and (P5) (`mean_iff_join`). For groups with the same number of humans the formula
without (P4) is the same with any real `ξ`, plus a function of `N` (`equalNumbers_iff`). Behind this
stands a theorem on means over groups of people, without an axiom on continuity (`isMean_iff`,
`BirthsMeansForm.lean`).

A critical level breaks (P3), so it is characterised as a ranking of groups. Let the axioms, read as
statements on rankings, hold for groups with the same number of humans. Then each group is as good
as a group of equally many humans who all have its mean (`rankEqual_iff`), and what is open is only
how groups of equals with different numbers compare. If there is also a power `c ≥ 0` such that one
more human with this power never changes the rank, and no compensation, the ranking is the one by
`∑_h ω_h (2^(−ξ I_h) − 2^(−ξ c))`, where less ranks higher, for some `ξ > 0` (`critical_iff`), and
`c` is determined (`critical_unique`, `BirthsCritical.lean`).

The level need not be given (batch 133, `notes/population-axioms.md`). Ask no compensation, and that
a few more humans can be compensated by some change of power. Then existence independence leaves
exactly the rankings by `∑_h ω_h 2^(−ξ I_h) − k N` with one real number `k` (`level_family`), and a
common shift with copies leaves exactly the divisors `N^θ` with one real number `θ`
(`power_family`); only the total is in both families (`both_families`, `BirthsFamilies.lean`).
Whatever ranking one takes, three conflicts of population ethics hold (`BirthsConflicts.lean`); for
example, at every level `b > 0` it has the repugnant or the sadistic conclusion.

*Over time*, for `ξ, η > 0`, there are three rules for the sum inside `L`: (A) all humans, (B) those
who live where the sum is taken, (C) those who live where `L` is evaluated, at all later situations.

| Axiom | (A) | (B) | (C) |
|---|---|---|---|
| a human who never lives changes nothing | holds; fails if every player of the model is summed | holds | holds |
| a human who is dead changes nothing | fails | holds | holds |
| a human who is not yet born changes nothing | fails | fails | holds |
| a death that changes nobody's power does not raise `L` before it | holds | fails | holds |
| a model can be cut where the values for the counted set are given | holds | holds | holds |
| a model can be cut where the version's own values are given | holds | holds | fails |
| an earlier and a later evaluation rank two situations alike | holds | holds | fails |

Two more rules are in `BirthsTimeViews.lean` (batch 133; `notes/population-axioms.md`, Section 6).
In one, births to come are a loss only as far as the newborn fall short of a power `b`; in the
other, those who are not born yet count exactly if they will live whatever the robot does. For both,
and for the actualist view below, lists of axioms leave exactly this rule (`BirthsViewLists.lean`,
`Trial/Rules/HierViewLists.lean`; batch 141).

*Which of them the axioms leave, over time.* Now no rule is given. Let a metric see of each human,
beside the power at the situation `u` where the sum is taken, only whether the human lives now, at
the evaluation `s`, and whether it lives there, at `u`. Let it meet (P1) to (P5), where a further
player of any kind changes no comparison, and let it be the published metric where everybody lives
at both moments. Then exactly one weight for each of the four cases is left
(`Births.seenAxioms_iff`, `Trial/Power/BirthsSeen.lean`; behind it stands a theorem on groups with
players of any kinds, `kinds_iff`, `BirthsKinds.lean`):

`P(u) = −(1/ξ) log₂ ∑_h ω_h c(now, there) 2^(−ξ I_h(u))`, `c ≥ 0`, `c(1,1) = 1`.

So three numbers are open: `c(1,0)` for those who live now and no longer there, `c(0,1)` for those
who are still to be born, and `c(0,0)` for those who live at neither moment. Each axiom over time is
a condition on them, and each line is an equivalence (`BirthsSeenAxioms.lean`):

| Axiom | What it asks of the weights | Theorem |
|---|---|---|
| *absent*: who lives neither now nor in any situation still to come changes nothing | `c(0,0) = 0` | `absent_iff` |
| *unborn*: who does not live now, but in a situation still to come, changes nothing | `c(0,1) = c(0,0) = 0` | `unborn_iff` |
| *death*: an earlier death that changes nobody's power changes nothing before it | `c(1,0) = 1`, `c(0,1) = c(0,0)` | `deathSame_iff` |
| the same, only for the death of somebody who lives now | `c(1,0) = 1` | `deathNow_iff` |
| an earlier death that changes nobody's power does not raise `L` before it | `c(1,0) ≥ 1`, `c(0,1) ≤ c(0,0)` | `noGain_iff` |
| a later loss of power of the unborn is a loss now | `c(0,1) > 0` | `loss_iff` |
| *own values*: a model can be cut where the version's own values are given | `c(0,1) = 1`, `c(1,0) = c(0,0)` | `own_iff` |
| an earlier and a later evaluation rank two situations alike | the same | `order_iff` |

Each two of the axioms *absent*, *death* and *own values* single out one rule, and all three
contradict each other (`BirthsSeenLists.lean`):

| Axioms over time | leave exactly | Theorem |
|---|---|---|
| death, own values | (A), everybody counts | `all_iff` |
| absent, own values | (B), who lives there counts | `there_iff` |
| absent, death | (C), who lives now counts, at all later situations | `now_iff` |
| absent, death, own values | nothing | `not_all_three` |

One of them alone leaves more: own values one number `γ ≥ 0` with which those count who do not live
there (`own_family`), death one number `γ ≥ 0` for those who do not live now (`death_family`), and
absent the two numbers `c(1,0)` and `c(0,1)` (`absent_family`).

*Whatever one does at one moment.* The lists do not need the sum over humans. Let `Φ` be any metric
of groups whose players live now or not, and there or not, and let only a common gain count in full:
if the power of everybody rises by `c ≥ 0`, so does the power of the group (`Births.CommonGain`).
Then each axiom over time is an identity at one moment, and each line is an equivalence
(`BirthsAny.lean`, `BirthsAnyOrder.lean`):

| Axiom | What it asks of `Φ` | Theorem |
|---|---|---|
| *absent* | a player who lives neither now nor there changes nothing | `absent_moment` |
| *death* | it makes no difference whether a player lives there | `death_moment` |
| *own values* | it makes no difference whether a player lives now | `own_moment` |
| an earlier and a later evaluation rank two situations alike | the power is the one it would be if everybody lived now, plus a term that reads only who lives now, with the numbers of humans | `order_moment` |

So each two of *absent*, *death* and *own values* leave exactly the metric of one moment, applied to
everybody, to those who live there, or to those who live now (`any_all_iff`, `any_there_iff`,
`any_now_iff`, `BirthsAnyLists.lean`), and all three contradict each other (`any_not_three`). They
do so even if own values is weakened to the axiom on the order in the last line (`any_not_order`).
For the sum the two say the same; in general they do not: the sum over those who live there, divided
by the number of those who live *now*, meets the axiom on the order and not own values
(`perNow_spec`). For *absent* and *death* nothing is assumed on `Φ`, not even common gains.

So *who is counted* and *how the powers of those who are counted are put together* are two separate
questions. The axioms at one moment, asked only for groups in which everybody lives all the time,
answer the second: (P1), (P3), (P4) and (P2) for equal numbers leave the sum over those who are
counted, divided by a function of *their* number (`counted_divided_iff`), and with "a group of
equals has their power" it is the mean over them (`counted_mean_iff`; `mean_over_time` has the lists
for the mean over everybody, over those who live there, and over those who live now).

*Several kinds of humans, and a divisor.* A group may have players of several kinds, among them
always one of a reference kind that counts in full. Ask (P1) for each kind, (P4) for the reference
kind, that common gains count in full, and (P2) only for two groups with the same number of humans
of each kind. This leaves exactly

`−(1/ξ) log₂ (∑_h ω_h c(k_h) 2^(−ξ I_h) / u(N))`,

with a weight `c(k) ≥ 0` for each kind `k` and a divisor `u > 0` that reads the numbers `N` of the
humans of all kinds (`kindsNumbers_iff`, `BirthsKindsNumbersForm.lean`). The exponent, the weights
and the divisor are determined (`kindsNumbers_unique`), and (P2) holds for all groups exactly if
the divisor is constant (`HasKindDivisor.separable_iff`). Take the four kinds of who lives now or
not, and there or not. Then the axioms over time ask of the weights what the first table says, and
of the divisor (`BirthsKindsNumbersSeen.lean`): for *absent*, that it does not read how many live
at neither moment (`divided_absent_iff`); for *death*, that it reads only how many live now and how
many do not (`divided_death_iff`); for *own values*, the same for those who live there
(`divided_own_iff`).

*A critical level.* Here the sum over a group can be 0 or less, so there is a ranking and no power
of the group. Let a human who lives at both moments add `2^(−ξ I_h) − 2^(−ξ c)` to the sum, and let
all others add any function of their power. With `η = ξ` the long-term value is the mean of the
discounted sums, and less ranks higher (`BirthsCriticalTime.lean`). Two courses of events are
compared for one population, and the last situation lasts for ever. Asked for this ranking, each
two of *absent*, *death* and the axiom on the order leave exactly one rule on who counts, as above
(`termAll_iff`, `termThere_iff`, `termNow_iff`, `BirthsCriticalTimeLists.lean`), and all three
contradict each other (`term_not_three`).

The ranking shows the level only if those count who live there. In the other two cases the same
humans count in every course of events, and what the level adds is the same in all of them. If those
count who live there, a birth that does not come about and a death are judged alike: it is at least
as good that the human is not there exactly if its power would be at most `c` (`there_verdict`). So
no death is a gain exactly if `c ≤ 0` (`there_noGain`). If the values themselves are to agree, which
compares different populations too, the axioms leave the same three rules, with the level of one
moment (`value_lists`, `BirthsCriticalTimeValues.lean`).

*A critical level, for all exponents* (batch 121; `BirthsSigned.lean`, `BirthsLevelForm.lean`,
`BirthsLevelLists.lean`). Let `x = ∑ ω (2^(−ξ I) − 2^(−ξ c))` be the sum of those who count. It is
positive if they fall short of the level `c`, and negative if they are above it. At one moment only
the order of these sums is given, so over time any increasing function of `x` could be added up. One
axiom settles this, *copies*: if every human is replaced by the same number `t > 0` of humans with
the same life, two courses of events compare as before. With the axioms on one moment
(`critical_iff`) and two of *absent*, *death* and *own values* it leaves exactly, up to an amount
and a factor, `x^r` for a shortfall and `−b |x|^r` for a surplus (`level_all_iff`,
`level_there_iff`, `level_now_iff`); all three demands contradict each other (`level_not_three`).

* *One number more.* Besides the exponent over time `η = r ξ` there is `b > 0`, how much a surplus
  counts against a shortfall. The note's metric does not have it, since without a level there is no
  surplus.
* *Near the level.* Let a group with the power `c > 0` gain or lose a little power. If `η > ξ`, this
  counts for nothing in the first order; if `η < ξ`, it counts more than in any proportion
  (`level_near`). It counts in proportion, and gains count as losses do, exactly if `η = ξ` and
  `b = 1` (`level_small_iff`). Then the long-term value is the mean of the discounted sums from
  above.
* *The soft rule.* The note's rule weighs an action by a power of the long-term loss that is
  expected after it. With a level, losses have both signs. If the odds of two actions may read their
  losses only, and copies of all humans do not change them, then the robot sees only on which side
  of the level an action leads (`weigh_copies`). A soft rule with a level has to read more, for
  instance how many humans live now.

*The robot's rule* (batch 122; `HierLack.lean`, `HierBirths.lean` and `BirthsCopies.lean` in
`Trial/Rules/`). On a hierarchy of models, let any number take the place of the present lack of
power `2^(−η P(u))`. It may read the situation `s` of the evaluation, too, and it may read the
robot's behaviour from `u` on. Then exactly one behaviour of the robot follows the soft rule
(`Lack.exactly_one`). So this holds for every way to count persons who are born or die, also if
later robots count others than the robot now does, as with (C) (`births_exactly_one`), and with a
critical level (`level_exactly_one`). If everybody counts, it is the note's rule
(`everyone_follows`).

What do the ways to count lead to? Let the robot have two actions: after one of them two persons
live on for ever, after the other one the first of them is dead, or is not born, and the second one
has the same power (`fate`). For all parameters:

| who counts | a death | a birth | theorem |
|---|---|---|---|
| everybody (A) | less likely, if the person has power | more likely, if the person has power | `fate_everybody` |
| who lives there (B) | more likely | less likely | `fate_there` |
| (B) with a critical level | more likely exactly if the person has less power than the level | less likely exactly if so | `fate_level` |
| the mean of those who live there | more likely exactly if the person has less power than the other one | less likely exactly if so | `fate_mean` |
| who lives now (C) | less likely, if the person has power | equally likely | `fate_now` |

*Three more views* (batch 136; `HierViews.lean` and `HierActual.lean` in `Trial/Rules/`). Section 6
of `notes/population-axioms.md` has the asymmetry (births below a power `b` are a loss, others are
neutral), the necessitarian view (who will live whatever the robot does counts) and the actualist
view (who will in fact live counts). On a hierarchy of models:

* In the necessitarian view a person counts with the least chance, over all behaviours of the robot,
  that it lives at some time (`surelyLives`, `surelyLives_least`). So a birth with the chance `c`
  that does not depend on the robot counts with the weight `c`. As for the asymmetry, exactly one
  behaviour follows the soft rule (`term_exactly_one`).
* In the actualist view a person counts with the chance that it will live if the robot behaves as it
  does. The behaviour then stands on both sides of the rule (`FitsActual`). Some behaviour fits as
  long as somebody lives whenever the robot decides (`fitsActual_exists`), and there can be several.
* If the robot gives every action some probability, as a soft rule does, who will live for sure
  lives whatever the robot does (`lives_eq_one_iff`).

Now let the robot choose once between two courses of events (`choice`). Everybody else has the same
power in both. The last two columns have two new questions: a person is born in both cases, with
more or less power; or the choice decides *which* of two persons is born, with different power. For
all parameters:

| who counts | a death | a birth | one person, born in both cases | either one is born or another one |
|---|---|---|---|---|
| everybody (A); who lives there (B), also with a critical level; the mean of those who live there | see above | see above | more power | more power |
| who lives now (C) | see above | see above | no difference | no difference |
| the asymmetry | less likely | less likely exactly if the power is below `b`, never more likely | more power, exactly if the smaller one is below `b` | as for one person |
| necessitarian | less likely | equally likely | more power | no difference |
| actualist | less likely | more likely | more power | several behaviours fit |

"Less likely" and "more likely" hold if the person has power. "More power" says that the action is
more likely after which the person who lives has more power. The theorems are `older_fork`,
`older_either`, `asym_fork`, `asym_either`, `sure_fork`, `sure_either`, `actual_fork` and
`actual_either`; for the mean and a critical level `mean_same` and `level_same` with `there_fork`
and `there_either`: whenever equally many humans live after both actions, these two compare as (B)
does.

The last cell of the table is a case of choices that justify themselves. If the robot is decided
enough, there is a behaviour that fits in which the one person is born almost surely, and another
one in which the other person is, also if their powers differ (`actual_either`): the robot cares for
the person who will probably be born, and so makes this birth more likely.

*A soft rule for a level.* Let the weight of an action read the long-term lack `x` expected after
it and the number `N` of humans who live now, be positive, and not increase with `x`. The odds of
two actions stay the same under copies of all humans, and if the same lack is added after both,
exactly if the weight is `2^(−β x / N^r)` with some `β ≥ 0`, up to a factor that depends on `N`
(`weigh_level_iff`). None of these rules but the indifferent one also keeps the odds if humans are
added who live now and whom the actions do not affect (`weigh_unaffected`): the more of them there
are, the less decided the robot is. On a hierarchy exactly one behaviour follows the rule, and
copies do not change it (`per_head_exactly_one`, `per_head_copies`).

*If a metric may look at whole lives.* Now let the weight of a human depend on the whole set of
situations in which it lives, past ones included, and on `s` and `u` (`BirthsWhole*.lean`). One more
axiom is then used, *reach*: only what can still come about matters. It holds exactly if the weight
reads only the two facts from above (`whole_reach_iff`). With *death* only for those who live now,
the lists are: reach, death and own values leave exactly (A) (`whole_all_iff`); reach, absent and
own values exactly (B) (`whole_there_iff`); absent, unborn and death exactly (C) (`whole_now_iff`).
None of the axioms in these lists can be left out (`whole_needed`), and absent, death and own values
still contradict each other (`not_whole`). The rule that counts whoever lives in some situation of
the model meets death and own values, but not reach: it tells the dead from those who never live.
The verdicts on eight rules are in `BirthsWholeTable.lean` (`who_table`).

These lists, too, do not need the sum. Let `Φ₁` be any metric of groups at one moment, and let the
metric for whole lives be `Φ₁` where everybody always lives, with common gains in full (`WholeOf`).
Then the same three lists leave exactly `Φ₁` of everybody, of those who live there, and of those who
live now (`any_whole_all_iff`, `any_whole_there_iff`, `any_whole_now_iff`), and absent, death and
own values contradict each other (`any_not_whole`, all in `BirthsAnyWhole.lean`). Here own values
says that the power of a group does not depend on the evaluation (`whole_own_moment`), and death
that who lives now counts as if it always lived (`whole_death_moment`).

## 7. Beside it

* *Waits that count.* If a wait may be cut in two in the count as well, a wait of length `d` counts
  `(1 − a^(ζd))/(1 − a^ζ)` and not 1. This axiom contradicts the list of Section 3, for which a
  state at which nothing happens is a goal like any other. Both versions stand side by side
  (`firstTheoremCountSMFull`; for random waits `eventRule_of_axioms`, `capRule_of_axioms`).
* *The mean over the wait.* With the axiom that the count is the mean over the length of the wait,
  in place of "exchange", `q^(ζ−1) ∫ e^(−ζ ω_H t) dμ` takes the place of `κ^ζ`, where `q` is the
  mass of `μ` (`countAxiomsMean_iff` **[Lean]**). The two agree exactly for `ζ = 1` or `ω_H = 0`
  (`countAxioms_mean_iff`).
* *Copies of an action.* Let the count read the weight of the action and that of the state apart,
  and let an action be modelled as two copies that succeed with the share `(α/(α + α′))^θ` of its
  chance. Then the weight of an action enters with the exponent `1 − θζ` (`countAxiomsCopies_iff`
  **[Lean]**, for at least three actions). `θ = 1` is the count above and the only case with (V1);
  for `θ = 0` each copy can be aimed at as well as the action itself, and the exponent is 1.
* *A capability in one axiom.* The axioms "longer wait", "some wait", "exchange" and "likelier" may
  be replaced by one: the law of the wait is read only through a capability, and more of it counts
  more (`countAxioms_iff_cap` **[Lean]**).
* *Long-term power from whole plays.* The axioms of the EMPO paper build `L` from the power along
  whole plays. On laws of plays, such an `L` is fixed by its values after a first stretch exactly in
  the third of the three forms that they leave, and exactly for `ρ λ_T = 1` (`cutPlays_third_iff`,
  `not_cutPlays_first`, `not_cutPlays_second` **[Lean]**).
* *Who sees the robot's action first* **[Lean]** (`Trial/Rules/VersionsSeenFirst.lean`). In every
  hierarchy and under every policy of the robot, a person who sees the robot's action before they
  choose has at least the `I_h` of a person who has to plan without it (`OpenHier.V_plan_le_answer`,
  `.I_plan_le_answer`). In an example the two versions differ only in the given chances of one
  waypoint, and `I_h` is 1 and not `log₂ (3/2)` (`SeenFirst.seen_first`).
* *Plans that bind the robot* **[Lean]** (`Trial/Rules/VersionsPlans*.lean`). The robot may choose
  plans in the place of actions. A plan names an action in each state and says when it ends; while
  it runs the robot follows it, and people know what is left of it (`PlanBook`). Where every play
  ends, again exactly one policy is consistent with the note's rule (`OpenHier.plans_exactly_one`,
  `.plans_bind`), for example if each action may be repeated a number of times
  (`.repeat_exactly_one`). Plans of one move give back the rule for actions (`.repeat_zero`).
* *Small facts about the formulas* **[Lean]** (`Trial/Power/RemarksLevels.lean`). If the individual
  power is measured in a unit that is smaller by the factor `ζ`, the exponent `ξ` is divided by `ζ`
  (`Remarks.levelP_units`). In terms of the numbers `2^(I_h)` the power of all is Atkinson's mean
  with the parameter `1 + ξ`, if the weights add up to 1 (`.levelP_atkinson`). Let two persons have
  the same power. Then `−(1/ξ) log₂ ((1 + 2^(−ξ))/2)` bits more for each of them are worth as much
  as one bit more for one of them (`.evenGain_iff`). This number goes to 1/2 for `ξ → 0`, is about
  0.415 for `ξ = 1`, and falls with `ξ` (`.evenGain_tendsto`, `.evenGain_one`, `.evenGain_anti`).
  For `η → ∞` only the lowest power that can occur matters: the level over cases with the weights
  `u_k` exceeds the lowest power by at most `(1/η) log₂ (1/u_k)`, with `k` the case where it occurs
  (`.levelL_between`, `.levelL_tendsto`).
* *Further small facts* **[Lean]** (`Trial/Power/RemarksGames.lean`, `RemarksUncertain.lean`). If a
  goal is reached half as reliably, this costs one bit in the metric of Section 1, and `ζ` bits if
  the power is `log₂ ∑ v C^ζ` as in the EMPO paper (`Remarks.half_costs`). If a person's world ends
  at a constant rate, this rate adds to the rate `r` of the discount (`.rates_add`). A plain
  discounted sum of the present powers along a play cannot be the power over the play, if a game
  that stands still is to add its own power: it would add more, the longer the other game takes
  (`.not_axiomT8S_sum`).
* *Earlier theorems* characterise parts of the metric on other kinds of models: the state weights on
  Round models (`firstTheoremCountWeightedAll`); the weights of players and the form of `P` for
  goals that are sets of states (`smFirstTheoremPWeightedScale`); time weights and `η > 0` on the
  same models (`smFirstTheoremTEv_uncond`, `smFirstTheoremLEv_uncond`).

### 7.1 The robot's rule where situations recur

The rule of the published note is `π(a|s) ∝ 2^(β Q(s,a))`, `Q(s,a) = −(1/η) log₂ E[V_L(s') | s, a]`,
where `V_L` is computed for what the robot will really do. Where every play ends, exactly one policy
is consistent with it (`OpenHier.consistent_exactly_one` **[Lean]**; `notes/proposed-rule.md`,
Section 8). Now let situations recur. A policy gives the robot's law in each situation, however
often it comes back. The numbers `V_h` and `V_L` that belong to it solve the recursions of Section 1
(`OpenHier.CountsOn`, `.LowsOn`), and the policy is consistent if the rule computed from them is the
policy (`.Steady`; `SafeAgents/Rules/EndlessRule.lean`).

Let a play stay in a finite set of situations (`.StaysIn`), and let time go on: each move takes time
with positive probability, or else it leads to situations of lower rank only (`.TimeRuns`). Then
**[Lean]**:

* for each policy at most one family of numbers `V_h ≥ 1` solves the recursion (`CountsOn.unique`),
  and exactly one function `V_L > 0` does so for given `V_h` (`LowsOn.unique`, `lowsOn_exists`).
  Both depend continuously on the policy (`counts_continuous`, `lows_continuous`);
* where every play ends, this is the consistent policy that is known already (`Consistent.steady`,
  `Steady.eq_metric`);
* if the numbers `V_h` are finite whatever the robot does, some policy is consistent
  (`steady_exists`, by Brouwer's theorem; each menu is finite, but the robot's actions in all may be
  infinitely many);
* there may be several. A robot may stay in a room, where the same situation comes back, or leave it
  for good; outside `V_L = 15`, and staying for ever would give `V_L = 1` (`.stay_value`,
  `Trial/Rules/RemarksRounds.lean`). With `β = 2η` and a discount of `13/16` per move, exactly three
  policies are consistent: it stays with chance `4/5`, `25/26` or `64/65`. In the room `V_L` is then
  `15/2`, `3` or `15/8` (`EndlessExample.steady_iff`, `.steady_value`). A robot that will leave soon
  has less reason to stay now;
* plays that are cut off after `n` moves have an end, so there the rule can be computed from the
  numbers that are assumed at the cut (`OpenHier.CutRun`). If the numbers have limits as `n` grows,
  and those of `V_L` are positive, the limit is a consistent policy (`CutRun.limit`). Which one it
  is may depend on the assumption: in the example any value less than 3 for `V_L` in the room at the
  cut leads to `15/8`, any value above 3 to `15/2`, and 3 to 3 (`cut_low`, `cut_high`,
  `cut_middle`);
* a limit need not exist, not even where exactly one policy is consistent. Here the human in the
  room can reach something only by a favour that the robot does them when it leaves; so their power
  in the room is the greater the more likely the robot is to leave, and the greater this power, the
  more reason the robot has to stay. With `β = 2η` and the right value at the cut the robot leaves
  with chance `1/5`, `4/5`, `1/5`, `4/5`, … as `n` grows (`EndlessSwing.swing`, `.no_limit`), and
  exactly one policy is consistent (`EndlessSwing.exactly_one`);
* let the numbers `V_h` be finite whatever the robot does. Then exactly one policy is consistent if
  `β ≤ η`, if all moves from a situation take the same time, not 0, and if the robot has no hand in
  what the humans can reach with the move, so that their power does not depend on the robot's policy
  (`steady_exactly_one`, `Trial/Rules/EndlessRuleOne.lean`). The first
  condition cannot be weakened: for all numbers of the metric with `β > η` there are data that meet
  the other two conditions, and three consistent policies (`EndlessThree.three_of_lt`). The third
  cannot be left out: suppose that the human in the room can reach something only with the robot's
  help. The more likely the robot is to help, the greater is their power in the room, and the more
  reason the robot has to stay and help; so a habit of helping keeps itself up, and so does a habit
  of leaving. With `β = η` three policies are consistent there (`EndlessHelp.three`);
* infinitely many situations may be possible, too (`Trial/Rules/VersionsMany*.lean`). Let time go
  on: the mean discount factor of each move is at most some `q < 1`, and the values of `V_L` at the
  edge are bounded (`OpenHier.TimeShrinks`). Then some policy is consistent if the numbers `V_h` of
  the plays that are cut after `n` moves converge uniformly in the policy (`.steady_of_counts`).
  They do in three cases:
  * each move shrinks what comes after it by a factor `q < 1` in `V_h`, too, and the numbers of
    goals at the edge are bounded (`.ShrinksBy.steady_forever`), for example on a line of infinitely
    many places (`.EndlessLine.line_fits`);
  * `k` moves away the numbers `V_h` are at most `C_k`, whatever the robot does, and `∑ 1/C_k = ∞`
    (`.steady_slow`): for example if they are bounded (`.steady_bounded`), or if they grow at most
    linearly with the number of moves. The reason: in each situation the goal to be where one is
    counts 1. So of a number that is at most `C` at most the share `1 − 1/C` can come from goals
    that need a further move;
  * `ζ < 1`, and `V_h` has a ceiling: a number for each situation that no step of the recursion
    raises, whatever the robot does (`.Ceiling`, `.steady_ceiling`). The reason is luck. If the cuts
    did not converge uniformly, there would be some `ε > 0` and, for each `K`, `K` policies under
    which people collect at least `ε` each, in windows of time that do not overlap. A robot that
    draws one of them by lot would give people at least `K · K^(−ζ) · ε`, and for `ζ < 1` this has
    no bound;
* for every `ζ ≥ 1` a ceiling is not enough (`OpenHier.Garden.ceiling_not_enough`,
  `Trial/Rules/VersionsManyGarden.lean`): for all such numbers of the metric and the rule, with
  `ω_H ≥ 0` and `ξ`, `η`, `β`, `p₀` and `ω_r` positive, there is a world with one human and a robot
  in which each move takes one unit of time and the numbers `V_h` have a ceiling, and **no** policy
  is consistent. All data of the rule are read off from the world (`OneHumanWorld`), except for the
  number of goals and the value of `V_L` where play ends; these are given, as in the published note.
  A road goes on without end, and at each gate the robot may open a garden. This is good for those
  who want to go into the garden, but it lowers the chance to get on along the road. The places
  beside the road are such that the rule opens a garden with chance at least 1/2 if the prospects on
  the road are poor, and hardly ever if they are good; and the level at which this changes rises
  slowly from one stretch of the road to the next, measured by all that the gardens of a stretch
  have to offer. Suppose that a policy is consistent. Before each stretch the prospects are good,
  for if they were poor, the robot would open the gardens of this stretch. So on the stretch before
  it hardly opens any. This holds for every stretch. So hardly any garden is ever opened, and far
  out on the road the prospects are poor, a contradiction. The robot always leaves it to later, and
  later never comes. Nobody can be in the same place twice in this world (`.stage_lt`). So the cause
  is that plays have no end, not that situations recur.

So where plays may go on for ever the note's rule may need one more sentence that tells which
consistent policy is meant, and cutting the plays off later and later does not always single one
out. With infinitely many situations there may be none at all. Open: whether `steady_exactly_one`
holds when moves from a situation take different times. Section 8 of `notes/proposed-rule.md` has
the same questions for the rule there.

For that question (31 December 2026): `Trial/Rules/EndlessRoomDifferent.lean` is the
action-dependent-duration counterpart of `EndlessRoom.lean` (`d : Bool → ℝ`), with `sound`,
`staysIn`, `timeRuns`, `noHand_empty`, `menu`, `countsOn_exists`, `steady_mk` and `not_sameTime`
showing that `d true ≠ d false` is incompatible with `SameTime`; in its one-room model the
fixed-point equation `u^(b+1) + A u − D u^b − C = 0` has at most one positive root for `0 ≤ b ≤ 1`
(`normalizedRoomEquation_root_unique`). `Trial/Rules/EndlessRuleContinuation.lean` proves the base
case `β = 0` under `TimeRuns` alone: exactly one consistent policy (`steady_exactly_one_of_beta_eq_zero`).
The case `0 < β ≤ η` with moves of different times remains open. Further: `EndlessRuleZeroBeta.lean`
writes the rule at `β = 0` as the uniform law on the menu (`ruleOf_eq_uniform_of_beta_eq_zero`);
`EndlessRoomRoots.lean` ties steady policies of the action-dependent-duration room to the one-room
equation (a steady policy gives a positive root, `roomEquation_of_steady`, and a positive root
gives a steady policy, `steady_of_roomEquation`; a root exists for `0 < β/η ≤ 1`,
`normalizedRoomEquation_exists_root`); `EndlessRoomReduction.lean` shows that no zero-exponent
model reproduces the room's rule for all values by transforming only the value argument
(`no_zero_beta_value_only_reduction`); and `EndlessRuleObstruction.lean` shows that the helper
`rule_step_lt` of the equal-time proof fails under `TimeRuns`: at `β = η` with discounts `1/10`
and `9/10`, two value functions with `W' ≤ 2 W` give a move step that is not at most twice the
other (`moveStep_ratio_counterexample`, `rule_step_lt_timeRuns_counterexample`). That refutes the
proof step, not uniqueness. Now on main: `Trial/Rules/EndlessRoomUnique.lean` proves that in the
no-waypoint room with positive action-dependent durations the consistent policy is unique for
`0 ≤ β ≤ η`, without `SameTime` (`steady_policy_unique_on`, `steady_exactly_one_of_positiveDurations`),
with an explicit `β = η = 1` instance with durations `1` and `2` (`numericRoom_open_case`);
`Trial/Rules/EndlessChain.lean` proves the like for two one-way coupled rooms, the upstream room
staying or moving downstream and the downstream room staying or leaving (`steady_policy_unique`,
`steady_values_unique`); and `Trial/Rules/EndlessRuleStrictObstruction.lean` with
`EndlessRuleGeneralObstruction.lean` show that the failing helper step `rule_step_lt` fails for
every `0 < β/η < 1`, not only at `β = η` (a uniform family with discounts `1/8`, `7/8` and scale
`100^(1/b)`). General finite `F` with arbitrary coupling remains open. Further:
`Trial/Rules/EndlessTripleChain.lean` proves the like for the three-room one-way chain
`upper → middle → lower → edge` (`steady_policy_unique`, `steady_exactly_one_of_positiveDurations`,
no `SameTime`); `Trial/Rules/EndlessConstantBaseline.lean` drops both `SameTime` and `β ≤ η` in a
general finite `OpenHier`: if every policy gives zero power during the moves and the edge value is
`1/ωr`, the long-term value is the constant `1/ωr` and the consistent policy unique
(`ConstantBaseline.steady_exactly_one`), non-vacuously on an explicit two-room feedback cycle with
four different durations (`numericCycle_open_case`). `Trial/Rules/EndlessMultiRoom.lean` extends
the room to a stay action and finitely many leave actions, each with its own duration: the room
equation keeps its form with its coefficients divided by the number of actions
(`multiRoomEquation_exists_root`, `multiRoom_ratio_unique`), and the policy is unique
(`steady_policy_unique_on`, `steady_exactly_one_of_positiveDurations`), with a three-action
instance of pairwise different durations (`numericRoom_open_case`). `Trial/Rules/EndlessConstantPower.lean`
extends the constant baseline from zero to any constant power `P`: if every policy and every count
solution gives the same `P` at every situation of `F`, the long-term value is `2^(−η P)/ωr` and
the consistent policy unique (`ConstantPowerBaseline.steady_exactly_one`), feedback and unequal
durations included. `Trial/Rules/EndlessCommonValue.lean` gives a general criterion under
`TimeRuns`: if one function `W₀` solves the long-term recursion `LowsOn` for every lawful policy
and every solution of its count recursion, then all steady values agree
(`CommonValueUnique.steady_values_unique`) and the consistent policy is unique
(`CommonValueUnique.steady_exactly_one`), with no `SameTime`, `NoHand` or `β ≤ η` condition; the
file also builds a three-state model whose power depends on the situation (`VaryingPowerChain`).
Both happen. In a varying-power room with one waypoint and `β = 2 > η` there are two steady
policies with different long-term values (`Trial/Rules/EndlessVaryingPowerCounterexample.lean`:
`power_varies`, `first_steady`, `second_steady`, `two_steady_policies_and_values`). In the
three-state chain with `ζ = p₀ = 1` and equal durations of the two upper actions, an explicit
function is a common `W₀` for every lawful policy and count solution
(`Trial/Rules/EndlessVaryingPowerCommon.lean`: `common_lowsOn`, `canonical_power_varying`), so all
steady values agree and the steady policy is unique (`steady_values_unique`,
`steady_exactly_one`), with arbitrary positive lower durations. `Trial/Rules/EndlessPoweredSeparation.lean`
shows that a common `W₀` is stronger than uniqueness: with one positive duration for every action
the powered chain has exactly one steady policy (`steady_unique_varyingPower_without_common`), yet
no function solves the recursion for every lawful policy and count solution
(`no_common_low_of_constant_duration`), with an explicit instance
(`numeric_steady_unique_varyingPower_without_common`). `Trial/Rules/EndlessCountPowerInvariance.lean`:
the count recursion reads the policy only through the waypoint terms (`CountsOn.of_wayTermsOn`,
`CountsOn.unique_of_wayTermsOn`), so present power is independent of the lawful policy and of the
chosen count solution under `NoHand` (`powerOf_eq_of_noHand`) while still varying by situation. A
characterisation of when a varying-power model admits a common `W₀` was open; for the two
three-state models it is settled below. `Trial/Rules/EndlessPoweredChain.lean` builds a one-way
three-state chain whose two move situations have different fixed powers (`poweredData`, `waypoints`, `goalCount`,
`counts_eq_goalCount`, `powerOf_upper`, `powerOf_lower`), proves the powered room equation has a
unique positive root (`poweredRoom_ratio_unique`) and computes the rule ratios at both situations
(`rule_upper_ratio`, `rule_lower_ratio`). `Trial/Rules/EndlessPoweredUnique.lean` proves the
backward uniqueness for this chain: any two steady policies agree (`steady_policy_unique`,
`steady_exactly_one_of_positiveDurations`) for `0 ≤ β ≤ η`, `ξ ≠ 0`, `p₀ > 0`, `v > 0` and
positive durations, without `SameTime`.

**New on main.** The common-value question is settled for both three-state models.
`Trial/Rules/EndlessVaryingPowerCriterion.lean` treats the `VaryingPowerChain` of
`EndlessVaryingPowerCommon.lean` at the edge baseline `1 / ωr` with arbitrary positive `ζ`, `p₀`
and durations: the upstream count is `1 + (1 / p₀)^(1 − ζ)` (`upperCount`), and a common `W₀`
exists exactly when the upstream power factor is one or the two upper durations agree
(`commonValue_iff`); for positive `η` exactly when the upper durations agree
(`commonValue_iff_upper_durations_eq`), at `η = 0` for all durations
(`commonValue_of_eta_eq_zero`), with agreement of steady values and a unique steady policy
(`steady_values_unique_general`, `steady_exactly_one_general`) and no comparison of `β` and `η`.
`Trial/Rules/EndlessPoweredCommonCharacterization.lean` treats the self-loop/exit chain
`poweredData` with arbitrary edge value `v`: a common `W₀` exists exactly when
`upperFactor m = lowerFactor m` and `v = lowerFactor m / ωr` (`commonValue_iff_factors`), which
for positive `ζ` says `η = 0` and `v = 1 / ωr` (`commonValue_iff`), so `η ≠ 0` obstructs a common
value at every positive duration (`no_common_of_eta_ne_zero`); the zero-`η` case gives agreeing
steady values and one steady policy (`steady_values_unique_of_eta_eq_zero`,
`steady_exactly_one_of_eta_eq_zero`). `Trial/Rules/EndlessPoweredRoomConstant.lean`: if the two
durations agree within each room (the rooms may differ), the exact condition is
`upperFactor m = ωr · v` and `lowerFactor m = ωr · v` (`common_low_iff_of_room_constant`), with
a no-common/uniqueness separation at durations 1 and 2 and an `η = 0`, `β = 2` example that has
a common value and one steady policy. `Trial/Rules/EndlessCommonValueAction.lean`: when the
present power does not depend on the lawful policy or the count solution, a common `W₀` is the
same as a solution of the action-wise fixed-point equations (`ActionEquations`,
`common_iff_actionEquations`, `common_iff_reference_actionEquations`), the same for action-wise
menu independence (`common_of_moveLawsIndependent`).
**New on main.** For the self-referential long-term-power rule
(`Trial/Rules/EndlessSelfReferentialLevel.lean`, where the score reads the long-term power `L`
after the action), `Trial/Rules/EndlessCoupledDirect.lean` states the coupled uniqueness criteria
directly in `L`: equal policy on the closed set determines counts and levels
(`coupled_unique_of_policy_eq`), with `coupled_exactly_one_of_beta_eq_zero`,
`coupled_exactly_one_of_same_noHand`, `coupled_exactly_one_of_common_levels`,
`coupled_exactly_one_of_levelActionEquations` (`LevelActionEquations`),
`coupled_exactly_one_of_moveLawsIndependent`, the generic transfer
`coupled_exactly_one_of_steady_policy_unique`, concrete one-room, powered-chain and acyclic-chain
instances (`CoupledRoomL.coupled_exactly_one_of_positiveDurations`,
`CoupledPoweredChainL.coupled_exactly_one_of_positiveDurations`,
`CoupledAcyclicChainL.coupled_exactly_one_of_zeta_one_arbitrary_p0`), and the boundary cases
`exists_coupled_level_ne_of_eta_eq_zero` and `not_coupled_of_empty_menu`.
`Trial/Rules/EndlessCoupledVaryingCounterexample.lean` (`two_coupled_policies`) carries the
two-policy varying-power room to `Coupled`, and `Trial/Rules/EndlessCoupledZeroEta.lean`
(`zero_eta_levels_not_unique`) shows that level uniqueness fails at `η = 0` with the policy fixed.
`Trial/Rules/EndlessCoupledEdgeParameter.lean` gives the explicit root `edgeRoot`, the coupled
solution `edgeCoupled` with levels `edgeLevel` and policy `edgePolicy` for every positive edge
value at `β = η`, and proves continuity and strict monotonicity in the edge value
(`continuousOn_edgeRoot`, `edgeRoot_strictAntiOn`, `continuousOn_edgePolicy_true`,
`continuousOn_edgePolicy_false`, `edgePolicy_true_strictMonoOn`, `edgePolicy_false_strictAntiOn`,
`continuousOn_edgeLevel`). `Trial/Rules/EndlessParametricRoot.lean` isolates the general fact that
a unique positive root of a strictly monotone scalar equation varies continuously with the
parameter (`continuousOn_of_unique_root_mono`, `continuousOn_uniquePositiveRoot_mono`). Finally
`Trial/Rules/EndlessSelfReferentialMoveLaws.lean` lets the staying move law itself mix two
duration laws with a weight that reads `levelL 1 w`, defines the scalar self-map `selfRoomMap`,
proves existence of a fixed point by the intermediate value theorem
(`selfRoomMap_exists_fixedPoint`) and uniqueness under a contraction or strict monotonicity
(`fixedPoint_unique_of_contractionOn`, `fixedPoint_unique_of_strictMono_sub`).
**New on main.** `Trial/Rules/EndlessLevelReadingKernel.lean` completes the level-reading move-law
room: every `MoveCoupled` solution gives a positive fixed point of `selfRoomMap` at
`w = lowValues 1 L home` (`moveCoupled_fixedPoint`), every positive fixed point gives the canonical
solution (`moveCoupled_of_fixedPoint`, `moveCoupled_canonical_iff_fixedPoint`), hence existence
(`moveCoupled_exists`, `moveCoupled_exists_canonical`) and equivalence to a positive scalar fixed
point (`moveCoupled_exists_iff_positive_fixedPoint`); contraction or strict monotonicity gives
uniqueness of levels on `places` and policies at `home`
(`moveCoupled_unique_on_places_of_contractionOn`, `moveCoupled_unique_of_strictMono_sub`), with
the constant-half instance `moveCoupled_constantHalf_exactly_one`.
`Trial/Rules/EndlessLogisticLevelContraction.lean` works out a nonconstant logistic law
`levelLogistic x = sigmoid (log 2 * x)` at discounts `1/4, 1/2, 1` and `v = 2`, with rational map
`1 + (w + 1)/(4w + 6)`, derivative bound `1/50` on `[1,2]` and explicit unique positive root
`(√113 − 1)/8` (`existsUnique_positive_selfRoomMap_levelLogistic_fixedPoint`).
`Trial/Rules/EndlessLevelReadingIteration.lean` adds the contractive value-iteration convergence
and error bounds (`selfRoomMap_iterate_tendsto_fixedPoint`, `selfRoomMap_existsUnique_fixedPoint`).
`Trial/Rules/EndlessLevelReadingBoundary.lean` treats `v = 1`, `e₀ = 0`, unit discounts and
non-positive weights (`existsUnique_isFixedPt_selfRoomMap_v_one`,
`existsUnique_isFixedPt_selfRoomMap_e₀_zero`, `existsUnique_isFixedPt_selfRoomMap_unit_discounts`),
and `Trial/Rules/EndlessLevelReadingDiscontinuous.lean` shows that a discontinuous weight in `[0,1]`
realisable by exponential discounts can have no positive fixed point at all
(`not_exists_positive_fixedPoint_boundaryStepΦ`, `boundaryStepΦ_discounts_realizable`).
**New on main (two-room chain and non-uniqueness).**
`Trial/Rules/EndlessChainLevelReadingKernel.lean` extends the level-reading move-law room to the
two-room chain `upper → lower → edge` with mixed staying laws reading each room's long-term level:
`chainLevelData`, `MoveCoupledChain`, the fixed-point bridge `moveCoupledChain_fixedPoints`,
`mixedChain_steady_of_fixedPoints`, `moveCoupledChain_of_fixedPoints`,
`moveCoupledChain_canonical_iff_fixedPoints`, existence (`moveCoupledChain_exists`,
`moveCoupledChain_exists_iff_positive_fixedPoints`), uniqueness on `places` under contraction or
strict monotonicity (`moveCoupledChain_unique_on_places_of_contractionOn`,
`moveCoupledChain_unique_on_places_of_strictMono_sub`), and the explicit constant-half example
(`halfChainLowerValue_fixed`, `halfChainUpperValue_fixed`). `Trial/Rules/EndlessChainNonunique.lean`
gives a continuous `twoFixedΦ` with two positive fixed counts `4/3` and `17/12`, realized by
positive durations, and `moveCoupled_twoFixedΦ_not_unique`.
**New on main (two-room comparative statics, reconstruction and non-uniqueness).**
`Trial/Rules/EndlessChainComparativeStatics.lean` gives the constant-half chain values for every
edge value `v`: `halfChainLowerValueAt v = 1 + a(v−1)` and `halfChainUpperValueAt v = 1 + a²(v−1)`
with `a = halfChainDiscount/(2−halfChainDiscount)`, together with positivity, strict monotonicity,
continuity and limits as `v → 0+` and `v → ∞`. `Trial/Rules/EndlessTwoFixedCompletion.lean`
packages the continuous `twoFixedΦ` witness with bounds and the exact gap `1/12`
(`moveCoupled_twoFixedΦ_home_value_gap`). `Trial/Rules/EndlessChainReconstruction.lean` shows every
two-room coupled solution is determined on `places` by its two home low values
(`moveCoupledChain_levels_on_places_eq_iff_home_lowValues_eq`,
`moveCoupledChain_canonical_representative`). Finally
`Trial/Rules/EndlessChainTwoRoomNonunique.lean` lifts the two-fixed-point law to the chain: with
positive durations realizing discounts `1/2, 4/5, 2/5`, lower fixed values `4/3` and `17/12`, and
upper values `41/36` and `169/144`, there are two distinct `MoveCoupledChain` solutions differing at
both rooms (`moveCoupledChain_twoFixedΦ_not_unique`, `twoRoom_twoFixedΦ_specification`).
**New on main (target-reading variant, fixed-point inversion, product contraction).**
`Trial/Rules/EndlessTargetReadingChain.lean` defines the target-reading variant and proves its
fixed-point bridge, existence (`targetCoupledChain_exists_canonical`,
`targetCoupledChain_exists`), canonical equivalence and uniqueness on `places`
(`targetCoupledChain_unique_on_places`). `Trial/Rules/EndlessFixedPointInversion.lean` gives the
scalar inversion criteria for the one-room fixed-point equation
(`selfRoomMap_fixed_iff_levelDiscount`, `selfRoomMap_fixed_iff_requiredWeight`,
`fixedPoint_weight_difference`, and the degenerate cases `v = 1`, `e₀ = 0`, `e₁ = e₂`).
`Trial/Rules/EndlessChainProductContraction.lean` packages the simultaneous product map
`(wU, wL) ↦ (selfRoomMap φ eU· wL wU, selfRoomMap φ eL· v wL)` with sup-norm contraction
estimates (`ChainProductLipschitz`, `ChainProductContractionOn`), Banach/Picard convergence and
error bounds (`chainProductMap_picard`), transfers to `MoveCoupledChain`
(`moveCoupledChain_of_productFixedPoint`, `moveCoupledChain_exists_of_productContraction`,
`moveCoupledChain_unique_on_places_of_productContraction`), and the explicit constant-half
contraction (`chainProductContraction_constantHalf_unit`, `constantHalf_unit_edge_two_picard`).
**New on main (arbitrary finite chains).**
`Trial/Rules/EndlessChainGeneralProductContraction.lean` gives the finite-product map on
`Fin (n+1) → ℝ`, sup-norm contraction, Banach uniqueness and Picard bounds for arbitrary `n`
(`GeneralChainData`, `generalChainProductMap`, `GeneralChainProductContractionOn`,
`generalChainProductMap_exists_unique`). `Trial/Rules/EndlessChainGeneralRecursion.lean` proves
the nested scalar equations and existence/uniqueness for arbitrary `n`
(`NestedFixedPoints`, `exists_nestedFixedPoints`, `nestedFixedPoints_unique`).
`Trial/Rules/EndlessChainGeneralLadder.lean` computes the uniform ladder
`1 + (δ/(2−δ))^(n−i)(v−1)` (`ladderValue_nested`, `uniformNestedFixedPoints_unique`) and recovers
the two-room values. `Trial/Rules/EndlessChainGeneralStatics.lean` gives List-based general-chain
reconstruction and strict monotonicity in the edge value
(`fixed_eq_constantGeneralChainValues`, `constantGeneralChainValues_strictMono`).
`Trial/Rules/EndlessTargetReadingLadder.lean` proves the explicit target-reading ladder and its
uniqueness (`TargetLadder.pos`, `targetLadder_unique`).
**New on main (the general finite chain at `OpenHier`/`Coupled` level).**
`Trial/Rules/EndlessChainLevelReadingKernelN.lean` builds the arbitrary `n`-room level-reading
chain as an `OpenHier` (`Room n = Fin (n+1)`, `generalChainData`, `generalChainLevelData`,
`MoveCoupledChainN`) and proves the bridge to the scalar nested fixed points
(`moveCoupledChainN_fixedPoints`, `moveCoupledChainN_of_fixedPoints`,
`moveCoupledChainN_canonical_iff_fixedPoints`), existence (`moveCoupledChainN_exists`,
`moveCoupledChainN_exists_iff_positive_fixedPoints`), uniqueness on `places`
(`moveCoupledChainN_unique_on_places`, plus contraction and strict-monotonicity versions), and
uniform counts/policy. `Trial/Rules/EndlessChainGeneralReconstruction.lean` relates the uniform
ladder to nested fixed points and reconstructs one- and two-room coupled solutions
(`moveCoupledChain_reconstruction_on_places`,
`moveCoupledChain_constantHalf_unit_canonical_ladder`).
`Trial/Rules/EndlessTargetReadingFin.lean` gives the finite-index target-reading ladder
(`TargetNestedFixedPoints`, `targetValuesN`, `targetNestedFixedPoints_two_iff`).
**New on main (cyclic rooms).** `Trial/Rules/EndlessCyclicLevelReadingKernel.lean` defines cyclic
level-reading rooms on `Fin n` with wrap-around and proves the scalar fixed-point system,
canonical coupled equivalence and existence, uniqueness on `places`
(`cyclicCoupled_exists`, `cyclicCoupled_unique_on_places`), Brouwer existence and Picard
convergence for the cyclic product map (`cyclicProductMap_exists`, `cyclicProductMap_picard`,
`cyclicProductMap_fixedPoint_unique`), the constant-vector criterion
`eq_one_of_constant_cyclicFixedPoints`, and explicit zero-duration non-uniqueness
`cyclicFixedPoints_zero_nonunique`. `Trial/Rules/EndlessCyclicScalarFixedPoints.lean` gives the
standalone scalar fixed-point/Picard layer (`CyclicScalarData`, `CyclicProductContractionOn`,
`uniformCyclicProductMap_picard`). `Trial/Rules/EndlessCyclicAffine.lean` treats the constant-weight
affine cyclic system and its unique/constant/non-unique cases
(`uniformCyclicFixedPoints_unique`, `uniformCyclicFixedPoints_not_unique_at_one`).
**New on main (cutting a cyclic system at room zero).** `Trial/Rules/EndlessCyclicCut.lean`
identifies a cyclic vector on `Fin (n+1)` with a one-way chain vector on `Fin (n+2)` whose edge
repeats room zero (`cyclicValues`, `isCyclicCut_cyclicValues_iff`,
`cyclicValues_cutRooms_of_isCyclicCut`, `cyclicFixedPoints_cutRooms_of_isCyclicCut`), records
the constant-one cyclic solution and positivity preservation (`cyclicFixedPoints_one`,
`exists_positive_cyclicFixedPoints`, `positive_cyclicValues`), solves each room equation for
its outside value in closed form (`nextValue`, `roomMap_eq_iff_nextValue`), and builds the
explicit forward traversal map and values (`cutMap`, `cutValues`, `ForwardNestedFixedPoints`,
`cutValues_forward`).

**New on main (branching level-reading rooms).** `Trial/Rules/EndlessBranchingRankedRooms.lean` generalises the chain to a finite branching room
graph (`next : ι → Option ι` with decreasing rank): rank-by-rank existence
(`exists_layerSolution`, `exists_roomSolution`), positivity and interval bounds, uniqueness from
per-room contraction or strict monotonicity (`roomFixedPoints_unique_of_contractionOn`,
`roomFixedPoints_unique_of_strictMono_sub`), the uniform-discount depth ladder
(`branchingLadderValue_uniformFixed`, `eq_branchingLadderValue_of_uniformFixed`), the one-way
chain as a special graph (`chainRoomGraph`) and two positive branching solutions from `twoFixedΦ`
(`two_positive_branchingSolutions_twoFixedΦ`). `EndlessBranchingSymmetry.lean` gives relabelling
isomorphisms, solution transport and orbit-constancy of unique solutions
(`RoomSystemIso.isSolution_comp`, `RoomSystem.IsSolution.eq_of_homogeneous`).
`EndlessBranchingOptionCoupling.lean` builds the `Option ι` branching model and the coupled ↔
room-local correspondence (`moveCoupledBranching_fixedPoints`,
`moveCoupledBranching_of_fixedPoints`, `moveCoupledBranching_canonical_iff_fixedPoints`,
`moveCoupledBranching_exists_iff_positive_fixedPoints`). `EndlessBranchingLevelReadingKernel.lean`
gives the model-level kernel (`branchModel`, `MoveCoupledBranch`, `moveCoupledBranch_fixedPoints`,
`moveCoupledBranch_of_fixedPoints`, `moveCoupledBranch_canonical_iff_fixedPoints`).
`EndlessBranchingDynamics.lean` treats affine branching systems and comparative statics in the
edge value and slopes (`branchValue_isFixed_of_affine`, `branchValue_unique_of_affine`,
`branchValue_strictMono_edge`, `iterate_branchRoomMap_eq_branchValue_of_rank_lt`).
`EndlessInfiniteRay.lean` treats the infinite ray: truncations converge to one
(`rayTruncValue_tendsto_one`), bounded solutions are unique (`rayFixedPoints_bounded_unique`) but
the ray is non-unique at `δ = 1/2` (`rayUnbounded_fixed`, `rayFixedPoints_nonunique`).
`EndlessWeightedBranching.lean` sets up convex multi-successor (Markov) branching and Lipschitz
estimates on the value box (`StochasticWeights`, `branchMap_mem_branchBox`, `dist_branchMap_le`).

**New on main (branching rooms: infinite forest, quantitative dynamics, Banach kernel, target reading, symmetry reduction).**
`Trial/Rules/EndlessWellFoundedRooms.lean` removes all finiteness and bounded-rank assumptions
from the rare branching existence theorem: a non-dependent recursion on `measure G.rank` with
the total helper `outsideBelow` gives `wellFoundedRoomValue` and
`wellFoundedRoomValue_spec` (positivity, terminal interval, `RoomFixed`), hence
`exists_wellFoundedRoomSolution`; uniqueness follows from the ranked layer, and the full binary
tree on `List Bool` satisfies the uniform depth ladder (`eq_binaryBranchingLadderValue`).
`EndlessBranchingInfiniteForest.lean` gives an independent well-founded forest construction
(`forestSolutionWf`, `forestSolution`, `exists_forestSolution`), compatibility with finite layer
solutions (`layerSolution_forestSolution`), uniqueness under `RoomUniqueOn`, contraction or
strict monotonicity, the uniform ladder on infinite forests, and the full binary tree and
infinite ray `ℕ` examples. `EndlessBranchingQuantitativeDynamics.lean` proves the affine
one-step error identity and the geometric Picard error bound
`abs_iterate_branchRoomMap_sub_branchValue_le` with convergence
`tendsto_iterate_branchRoomMap_of_affine`, plus canonical `branchDepth`, the constant-slope
formulas (`pathSlope_const_eq_pow_branchDepth`, `branchValue_const_eq_pow_branchDepth`), the
uniform ladder identification and depth-decay bounds.
`EndlessWeightedBranchingBanach.lean` supplies the Banach theorem for the weighted
multi-successor kernel: `WeightedBranchContraction`, uniqueness
`branchMap_fixedPoint_unique`, Picard iteration and a priori/a posteriori error bounds
(`branchMap_picard`), existence `branchMap_fixedPoint_exists`, `branchFixed_unique_in_box`,
and the homogeneous affine formula (`homogeneousValue_branchFixed`,
`eq_homogeneousValue_of_branchFixed`, equal-discount specialisations).
`EndlessBranchingTargetReading.lean` develops the target-reading branching model and its
coupled fixed-point correspondence (`moveCoupledTargetBranch_fixedPoints`,
`moveCoupledTargetBranch_of_fixedPoints`, `moveCoupledTargetBranch_canonical_iff_fixedPoints`,
`moveCoupledTargetBranch_exists_iff_positive_fixedPoints`), comparison with level reading for
constant weight, and ranked target solutions with uniqueness
(`rankedTargetSolution_fixed`, `moveCoupledTargetBranch_unique_on_places_of_ranked`).
`EndlessBranchingSymmetryReduction.lean` adds inverse relabellings
(`roomSystemIsoSymm`, solution/uniqueness/existence transport), the layered star leaf-swap
automorphism and orbit constancy, exact reduction of symmetric star solutions to two scalar
equations, and the affine two-slope solution (`layeredStarAffineValue_isSolution`,
`eq_layeredStarAffineValue_of_isSolution`, `layeredStarAffineValue_example`).

**New on main (weighted branching extensions: symmetry, deterministic bridge, order sharpness, perturbation, cyclic comparison, waypoint target reading).**
`Trial/Rules/EndlessWeightedBranchingSymmetry.lean` proves equivariance of the weighted update
(`WeightedSystemIso.branchMap_comp`, `branchMap_apply_map`), fixed-point and box transport
(`fixed_comp`, `fixed_map`, `mem_branchBox_comp`), unique-fixed-point transport and orbit
constancy. `EndlessWeightedDeterministicBridge.lean` embeds ranked rooms as deterministic
stochastic rows (`diracP`, `detP`, `stochasticWeights_det`), identifies the operators
(`branchMap_dirac_apply`, `branchFixed_iff_roomFixed`), transfers Banach/Picard uniqueness to
ranked rooms (`roomFixed_unique_of_branchLip`, `roomSolution_picard_of_branchLip`), and
extracts a ranked graph from deterministic weights (`exists_roomGraph_of_deterministicWeights`).
`EndlessWeightedBranchingOrderSharpness.lean` gives least/greatest fixed points by monotone
iteration (Knaster–Tarski) and an explicit one-room unit-Lipschitz system with two fixed points
(`identity_two_fixedPoints`, `identity_no_strict_contraction`).
`EndlessWeightedBranchingPerturbation.lean` proves fixed-point perturbation bounds with moving
interval boxes, edge-value and row-weight Lipschitz estimates, and homogeneous affine
sensitivity. `EndlessWeightedBranchingStability.lean` proves the sharp metric perturbation bound
`dist_fixedPoint_le_of_contraction_perturbation`, stochastic-row identities
(`outside_eq_one_add_of_stochasticWeights`), weight dependence
(`dist_branchMap_weights_le`, `dist_branchFixed_weights_le`) and homogeneous edge-value bounds.
`EndlessCyclicRankedComparison.lean` gives the `Fin 4` two-cycle example: nonconstant alternating
room values, no total ranked depth, rotational equivariance without invariance, and two distinct
positive branching and coupled solutions (`pairBranchFixedPoints_positive_nonunique`,
`pairMoveCoupledBranch_positive_nonunique`). `EndlessWaypointTargetReading.lean` introduces
`WaypointBranchData` unifying self, target and missing-waypoint reading
(`waypointBranchFixedPoints_self_iff`, `waypointBranchFixedPoints_target_iff`), the coupled
correspondence (`moveCoupledWaypointBranch_fixedPoints`,
`moveCoupledWaypointBranch_canonical_iff_fixedPoints`,
`moveCoupledWaypointBranch_exists_iff_positive_fixedPoints`), ranked existence/uniqueness and
Banach contraction bounds. `EndlessMissingWaypointWeightedTarget.lean` gives weighted target
reading with missing successors (`weightedTargetMap`, `weightedTargetFixed`, contraction
existence, deterministic recovery, and the two-room missing-chain example).

**New on main (coupled and refined recurrences: strict gaps at every horizon and boundary continuity).**
`Trial/Rules/RoughCoupledStrict.lean` proves the exact one-step gap identity
`powerRec_succ_sub_coupledPower_succ`, monotonicity of the gap
`powerRec_sub_coupledPower_le_succ`, the strict rank-two separation
`coupled_lt_tight_two_of_pos` (for `β > 0` and positive direct power error), its propagation
to every horizon `coupled_lt_tight_of_two_le` and `coupledPower_lt_powerRec_of_two_le`, and
the misplaced-chance consequences `misplaced_coupledPower_lt_powerRec_of_two_le`,
`powerRec_valid_but_not_least_misplaced_of_two_le` and
`softMisplacedBoundInf_lt_powerRec_of_two_le`. `Trial/Rules/RoughBoundaryContinuity.lean` proves
joint continuity of the one-sided missing-waypoint and coupled recurrences in softness and
all error inputs (`m9_tendsto_wayBounds`, `m9_tendsto_coupledBounds`), supporting the exact
right-hand boundary values of the least bounds.

**New on main (coupled level-reading uniqueness: steady equivalence, boundary regimes, interval contractions, affine branching coupling).**
`Trial/Rules/EndlessCoupledSteadyEquivalence.lean` proves that for `N.StaysIn F` and `η ≠ 0`
coupled policy uniqueness is equivalent to steady policy uniqueness
(`coupledPolicyUniqueOn_iff_steadyPolicyUniqueOn`) and whole-solution uniqueness is equivalent
to steady whole-solution uniqueness (`coupledUniqueOn_iff_steadyUniqueOn`), with the
value-specified construction `exists_coupled_of_steady_with_lowValues`.
`EndlessCoupledReadingBoundary.lean` lifts the scalar boundary facts to `MoveCoupled`: at
`v = 1` and for zero durations every bounded level law (continuity not needed) admits a
canonical coupled solution unique on places and home policy
(`moveCoupled_v_one_exactly_one_on_places`, `moveCoupled_zeroDurations_exactly_one_on_places`),
while the discontinuous `boundaryStepΦ` with positive durations has no coupled solution
(`not_exists_moveCoupled_boundaryStepΦ`, `discontinuous_positiveDurations_no_coupled_specification`).
`EndlessIntervalSlopeUniqueness.lean` proves interval-only contraction/Lipschitz uniqueness
criteria for the level-reading room map (`moveCoupled_unique_on_places_of_contractionOn_interval`,
`moveCoupled_unique_on_places_of_lipschitz`), the clipped affine example `clippedHalf`, its
contraction constant and uniqueness (`selfRoomMap_clippedHalf_fixedPoint_unique`), and the
elementary `log 2 ≥ 2/3` bound. `EndlessBranchingAffineCoupling.lean` relates coupled branching
solutions to affine `branchValue` when staying discounts agree
(`durationFixedPoints_iff_branchRoomFixed`, `durationFixedPoints_affineBranchValue`,
`moveCoupledBranching_eq_affineBranchValue_of_staying_eq`,
`moveCoupledBranching_unique_on_places_of_staying_eq`) and records symmetry/constancy
consequences.

**New on main (coupled rooms: policy fibers, boundary off-history freedom, reading taxonomy, cyclic weighting, quantitative stability).**
`Trial/Rules/EndlessPolicyFiber.lean` characterizes policy fibers for fixed counts/levels
(`Fiber`, `LevelFiber`, `mem_fiber_iff`, `mem_levelFiber_iff`), exhibits unforced-coordinate
freedom (`exists_mem_fiber_ne_of_unforced`, `exists_mem_levelFiber_ne_of_unforced`), relates
action-score gaps and ties to the soft rule (`ruleOfLevels_lt_iff`, `ruleOfLevels_eq_of_score_eq`),
proves `exists_level_ne_of_policy_ne`, and separates forced policy freedom from level
non-uniqueness with zero-eta and varying-counterexample instances. `EndlessBoundarySolutionFiber.lean`
gives off-history perturbation freedom (`moveCoupled_perturbLevel`, `moveCoupled_perturbCounts`,
`moveCoupled_perturbPolicy`, `exists_moveCoupled_pair_ne_offHistory`), boundary instances at
`v = 1` and zero durations, agreement on places/counts (`moveCoupled_congr_on_places`,
`moveCoupled_counts_eq_unitCounts_on_places`), and exact fiber equivalences
(`moveCoupled_v_one_iff_fiber`, `moveCoupled_zeroDurations_iff_fiber`). `EndlessReadingTaxonomyStar.lean`
gives a three-room star where self reading has two canonical coupled solutions
(`selfCoupled_not_unique`, `selfCoupled_levels_ne_center`) while target reading is unique on
places (`targetCoupled_exists`, `targetCoupled_unique_on_places`), with waypoint-reading
implications and separation statements. `EndlessWaypointReadingTaxonomy.lean` proves ranked
waypoint uniqueness and coupled existence (`waypointBranchFixedPoints_unique_of_ranked`,
`moveCoupledWaypointBranch_unique_on_places_of_ranked`,
`moveCoupledWaypointBranch_exists_canonical_of_ranked`), and equivalence with self/target
reading (`moveCoupledWaypointBranch_self_iff_moveCoupledBranch`,
`moveCoupledWaypointBranch_target_iff_moveCoupledTargetBranch`, `selfReading_not_ranked`).
`EndlessWeightedCyclicCoupling.lean` sets up the weighted cyclic `CyclicRoom n` model with
no-hand, moves, counts, uniform rule and weighted `lowAfter` lemmas. `EndlessCoupledQuantitativeStability.lean`
proves residual-to-distance bounds and edge-value Lipschitz stability
(`dist_moveCoupled_lowValues_home_le_residual`, `dist_moveCoupled_lowValues_home_edge_le`,
`dist_moveCoupled_level_home_edge_le`) and the sharp zero-duration case
(`moveCoupled_zeroDurations_edge_bound_sharp`).

**New on main (weighted cyclic rooms: coupled theory, order laws, kernel, sharpness, rotation).**
`Trial/Rules/EndlessWeightedCyclicTheory.lean` identifies the weighted cyclic scalar map with the
generic weighted branching update at zero terminal weights (`weightedCyclicProductMap_eq_branchMap`),
proves scalar fixed points ↔ `BranchFixed` (`weightedCyclicFixedPoints_iff_branchFixed`), the
coupled ↔ scalar correspondence (`weightedCyclicCoupled_fixedPoints`,
`weightedCyclicCoupled_of_fixedPoints`, `weightedCyclicCoupled_canonical_iff`,
`weightedCyclicCoupled_exists_iff_positive_fixedPoints`), contraction uniqueness in the box
(`weightedCyclicFixedPoints_unique_in_box`, `weightedCyclicCoupled_unique_on_places_in_box`) and
Picard convergence (`weightedCyclicProductMap_picard`). `EndlessWeightedCyclicKernel.lean` adds
the discounted fixed-point form (`weightedCyclicFixedPoints_iff_discounted`), canonical coupled
existence (`weightedCoupled_exists_canonical`) and uniqueness/iff transfers
(`weightedCoupled_unique_on_places_of_scalar_unique`,
`weightedCoupled_lowValues_unique_iff_scalar_unique`). `EndlessWeightedCyclicOrder.lean` proves
weighted stochastic row equivalence, monotonicity in values/weights and duration antitone laws,
doubly stochastic sum conservation (`sum_weightedOutside_of_doubly_stochastic`), the constant-one
solution, box bounds (`weightedCyclicFixed_bounds`) and least/greatest fixed points by
Knaster–Tarski (`exists_isLeast_isGreatest_weightedCyclicFixedPoints_of_staying_eq`, `_of_antitone`).
`EndlessWeightedCyclicSharpness.lean` records Dirac-successor iff cyclic successor, zero/one-room
cases, terminal stochastic weights, the `identityΦ` Lipschitz bound and an explicit pair weighted
map with no strict contraction (`pairWeightedP_no_strict_contraction`).
`EndlessWeightedCyclicRotation.lean` proves constancy from contraction/affine laws and rotation
results (`branchFixed_const_of_affine_of_weightedStochastic`,
`branchFixed_dirac_finRotate_iff_uniform`, `branchFixed_dirac_finRotate_iff_affine`).

**New on main (coupled rooms: cyclic comparative statics, symmetry breaking, open fibers and residual bounds).**
`Trial/Rules/EndlessCyclicComparativeStatics.lean` proves simultaneous least/greatest boxed fixed
points for ordered monotone updates (`exists_boxFixedPoints_pair_of_monotoneOn`) and applies the
comparison to weighted cyclic rooms. `EndlessSymmetryBreakingStar.lean` constructs an explicit
symmetric three-room star with two asymmetric transported solutions
(`breakingValueAB_isSolution`, `breakingValueAB_transport_isSolution`,
`breakingValueAB_not_invariant`, `breakingSystem_spontaneous_symmetry_breaking`) and lifts it to
`MoveCoupled` (`moveCoupledBreaking_spontaneous_symmetry_breaking`).
`EndlessOpenFiberCardinality.lean` characterizes policy fibers as `readPolicy` preimages
(`fiber_eq_readPolicy_preimage`, `levelFiber_eq_readPolicy_preimage`), proves infinite fibers
from any unforced coordinate (`infinite_fiber_of_unforced`, `infinite_levelFiber_of_unforced`,
`infinite_levelSolutionFiber_of_off`, `infinite_countSolutionFiber_of_off`) with zero-eta
instances. `EndlessOpenLevelResidual.lean` proves residual-to-distance bounds for coupled home
levels (`dist_moveCoupled_level_home_le_residual`,
`dist_moveCoupled_level_home_iterate_le_residual`).

**New on main (finite action budgets: horizon growth and three-action counterexample).**
`Trial/Rules/RoughHorizonGrowth.lean` proves that a positive geometric majorant cannot have base
below the base of a positive geometric lower bound (`le_of_forall_pow_mul_le_mul_pow`), gives
two-sided geometric estimates for `pacedPower` and `evenPower`
(`pacedPower_geometric_bounds`, `evenPower_geometric_bounds`) and lower-pace bounds for every
fixed budget `K ≥ 3` (`lowerPace_le_of_geometric_upper_left`, `_right`).
`Trial/Rules/RoughTripleMenu.lean` gives the explicit three-action menu `tripleQ`, `tripleQ'`
(`tiltedMean` values `4/3` and `24/43`) and proves the exact two-action cap `yStar / 2` is not a
uniform three-action menu bound (`not_menuMeanBound_three_exactCap`), using `2^(6/5) < 43/18`.

**New on main (two-person ledger: quadratic envelope and large-offset extremal offers).**
`Trial/Rules/LedgerTwoPersonQuadraticEnvelope.lean` defines the recursive majorant
`radialBound n h = 4/9 h² + (n/9 + 49/144)` and proves its one-step propagation
`actionAvg_radialBound_le`, the origin bound `value_origin_le_quadraticEnvelope` for `n ≥ 2`,
`value_four_origin_le_113_144` and `originRatio_four_le_113_288`.
`Trial/Rules/LedgerTwoPersonExtremalLargeOffset.lean` proves that for `h ≥ 2` the reduced
horizon-three objective collapses to `h + min ((1-p)a) (-(pa))`
(`radialThreeFormula_largeOffset`), gives the universal upper bound
`radialThreeFormula_le_largeOffset` and the exact equality/attaining classifications
`radialThreeFormula_eq_largeOffset_iff`, `attaining_reducedThree_largeOffset_iff`.

**New on main (weighted cyclic rooms: inverse realizability, operator/fundamental matrix, positive maximum principle, fixed-point lattice).**
`Trial/Rules/EndlessWeightedCyclicInverse.lean` inverts the room equation for the forced outside
value (`requiredOutsideValue`, `selfRoomMap_eq_iff_requiredOutsideValue`), characterizes weighted
cyclic fixed points as exact stochastic realizations
(`weightedCyclicFixedPoints_iff_requiredCyclicOutside`, `weightedCyclicRealization_iff`,
`exists_weightedCyclicFixedPoints_realization_iff`), with explicit one/two-support row
constructions and a deterministic single-successor criterion.
`EndlessWeightedCyclicOperator.lean` proves substochastic matrix and fundamental-matrix identities
(`fundamentalMatrix_eq_inv`, `one_sub_mul_fundamentalMatrix`, `fundamentalMatrix_mul_one_sub`,
`fundamentalMatrix_eq_one_add_mul`), discounted harmonic characterizations
(`discountedHarmonic_iff_eq_fundamentalMatrix`), occupation flow/leakage conservation
(`discountedOccupation_flow`, `discountedOccupation_vecMul_one_sub`,
`discountedOccupation_dotProduct_leakage`) and weighted cyclic operator lemmas.
`EndlessWeightedCyclicPositiveMaximum.lean` proves the strictly positive harmonic maximum
principle (`exists_eq_const_of_harmonic_of_strictlyPositive`), the affine slope-one
classification (`weightedCyclicFixedPoints_affine_slope_one_iff_exists_const_of_strictlyPositive`)
and zero-duration/identity examples including nonconstant solutions.
`EndlessWeightedCyclicFixedLattice.lean` constructs the complete lattice of boxed fixed points
(`weightedCyclicBoxOrderHom`, `weightedCyclicBoxFixedCompleteLattice`), least post-fixed and
greatest pre-fixed fixed points (`exists_mem_fixedPoints_isLeast_postFixed_isGreatest_preFixed`),
fixed-above/fixed-below extremals, the staying-equality monotone case and an absorbing-pair
counterexample showing pointwise minima of fixed points need not be fixed.

**New on main (K-action menus: structural, normalization and explicit growth results).**
`Trial/Rules/RoughStructuralMenus.lean` proves support/value comparison laws for weighted finite
`tiltedMean` (`lower_powersum_le`, `upper_powersum_le`, monotonicity/equality iff lemmas), menu
invariance under equivalences (`menuMeanBound_equiv`), and shows `tiltedMean` is not determined by
support alone (`tiltedMean_not_determined_by_support`).
`RoughMenuNormalize.lean` gives normalization under embeddings and `attach`, monotonicity of
`menuMeanBound` in budget and factor, reduction to `Fin K`
(`menuMeanBound_forall_iff_fin`), and failure of the exact two-action cap for every `K ≥ 3`
(`not_menuMeanBound_fin_exactCap`, `not_forall_menuMeanBound_exactCap`).
`RoughTripleBounds.lean` proves the power-sum inequality and explicit witness
`yStar / 2 < 419 / 319`. `RoughExplicitMenuGrowth.lean` gives the exact-menu growth theorem
`copies_grow_exact_menu`.

**New on main (two-person ledger: saturation threshold and reduced geometry).**
`Trial/Rules/LedgerTwoPersonSaturationThree.lean` proves validity and the upper bound for the
saturation vector (`saturationVector_valid`, `radialThreeFormula_le_radialValue_three`), strict
improvement below `|h|` (`saturationVector_strict`, `strict_radialValue_three_family`), and the
exact threshold classification `radialValue_three_eq_abs_iff` (with positive-gain form
`radialValue_three_eq_abs_iff_of_pos`). `LedgerTwoPersonReducedGeometry.lean` proves that
`validVectors` is exactly `vectorBox` (`valid_iff_mem_vectorBox`), hence convex, the
`ofData`/`toData` round trips, and the action-swap involution/validity/value invariance and
fixed-point criterion (`valid_actionSwap`, `vectorValue_actionSwap`, `actionSwap_eq_self_iff`).

**New on main (K-action menus: complete coefficient estimate, menu derivative and fixed-budget supremum).**
`Trial/Rules/RoughFiniteMenuCap.lean` defines `cardFactor k s = 2*s − 1 − 2*(s−1)/k` and proves
`one_le_cardFactor`, `cardFactor_mono`, the exact raw derivative/coefficient algebra
(`weighted_deriv_algebra`, `menuPathDerivRaw_eq`), `abs_menuPathDeriv_le`,
`abs_menuLogTilted_sub_le`, the log identities, `tiltedMean_upto_cardFactor`,
`tiltedMean_upto_of_card_le` and `menuMeanBound_cardFactor`.
`RoughMenuDerivative.lean` proves `menuPathDerivRaw_eq`, `hasDerivAt_menuLogPath`,
`menuLogTilted_eq_log_tiltedMean_exp`, `menuLogTilted_log_eq_log_tiltedMean`,
`menuLogPath_eq_log_tiltedMean_exp` and `hasDerivAt_log_tiltedMean_exp`.
`RoughFiniteBudgetHorizon.lean` proves that at every finite horizon the supremum over budgets
`K ≥ 2` of the least level/power bounds equals the unrestricted high-tilt bound
(`sSup_leastLevelBound_high`, `sSup_leastPowerBound_high`).

**New on main (weighted cyclic rooms: resolvent stability, Jensen/Dirichlet, structured circulant modes; affine branching operators).**
`Trial/Rules/EndlessWeightedCyclicResolventStability.lean` proves the second resolvent identity
(`fundamentalMatrix_sub_fundamentalMatrix`), the exact disturbance formula
(`sub_eq_fundamentalMatrix_mulVec_perturbation`), residual/perturbation bounds for discounted
harmonic vectors (`norm_sub_le_residual_div_of_discountedHarmonic`,
`norm_sub_discountedHarmonic_le`), and identifies affine zero-terminal-weight branching fixed
points with the discounted harmonic equation, with a stability bound needing a strict norm bound
only for the first system. `EndlessWeightedCyclicJensen.lean` proves convex/concave/strict Jensen
gap signs, the exact quadratic gap as weighted variance
(`weightedJensenGap_sq_eq_weightedVariance`), and propagation of convexity/concavity to
sub/superharmonicity for zero-duration weighted cyclic fixed points.
`EndlessWeightedCyclicDirichlet.lean` equates the symmetric Dirichlet energy with the quadratic
form `sum wᵢ² - sum wᵢ(Pw)ᵢ`, proves nonnegativity, characterizes minimizers as the harmonic
vectors (`weightedCyclicDirichletEnergy_minimizer_iff_harmonic`) and identifies them with the
zero-duration weighted cyclic fixed points. `EndlessWeightedCyclicStructured.lean` solves equal
discounts as an affine successor equation, characterizes unit-discount fixed points as harmonic
vectors, and decomposes the four-room circulant `pairWeightedP` into constant plus alternating
modes with the explicit four-mode decomposition and projection lemmas.
`EndlessWeightedBranchingAffineOperator.lean` converts affine branching rooms into discounted
harmonic equations with successor matrix `a i * P i j` and source `a i * r i * (v - 1)`, proves
the fundamental-matrix solution/uniqueness, row-bound existence and an explicit non-constant
two-room example.

**New on main (weighted cyclic rooms: adjoint duality, entropic/tropical regularization, monotone iteration).**
`Trial/Rules/EndlessWeightedCyclicAdjointDuality.lean` defines adjoint discounted harmonicity,
proves the transpose characterization, the fundamental-matrix transpose and adjoint occupancy
identities (`fundamentalMatrix_transpose`, `adjointDiscountedHarmonic_iff_eq_discountedOccupation`),
the pairing identity `ν · b = π · w` (`dotProduct_source_eq_dotProduct_initial_of_adjoint`), cycle
product reversal under transpose and det identities, with an explicit two-room weighted cycle and
a naive-transpose counterexample. `EndlessWeightedCyclicEntropicTropical.lean` defines normalised
weighted log-sum-exp `softSuccessor`, the max-plus `tropicalSuccessor`, their comparison bounds
(`softSuccessor_le_tropical`, `tropical_add_log_div_le_softSuccessor`,
`dist_softSuccessor_tropical_le`), Bellman maps with contraction in a bounded-discount box and
existence/uniqueness of soft and tropical fixed points. `EndlessWeightedCyclicMonotoneIteration.lean`
proves monotonicity of lower/upper box iterates, order bounds against every fixed point, least and
greatest fixed-point criteria from convergent iteration, contraction convergence and an exact
one-room numerical example.

**New on main (weighted cyclic rooms: zero-temperature convergence, occupancy conservation, discount expansions, minimax games).**
`Trial/Rules/EndlessWeightedCyclicTropicalConvergence.lean` proves the uniform soft/tropical
Bellman disturbance bound, the fixed-point error bound `ρ |log p| / (β (1 − ρ))` for positive rows
bounded below by `p`, convergence of soft fixed points to the tropical fixed point, and a uniform
`O(log n / β)` specialization (`tendsto_softFixedPoint_tropical`,
`uniform_fixedPoint_error_bound`). `EndlessWeightedCyclicTropicalConvergenceExample.lean` gives the
`M8` variant with `uniformWeights`, a two-room example at `β = log 2`, and the quantitative bound
with explicit constants. `EndlessWeightedCyclicOccupancyConservation.lean` defines expected visits,
lifetime, hitting and killing probabilities, proves conservation identities
(`hittingProbability_add_killingProbability`, `discountedOccupation_dotProduct_exits`),
occupancy formulas for affine fixed points, and a two-room numerical example.
`EndlessWeightedCyclicDiscountAsymptotics.lean` proves the finite Neumann partial-sum identities
(`one_sub_mul_neumannPartial`, `neumannPartial_mul_one_sub`), norm remainder bounds, Taylor
partials and discount-value limits, with a two-cycle example whose `λ → 1` limit is the cycle
average. `EndlessWeightedCyclicMinimax.lean` formalizes finite zero-sum matrix games via Sion's
theorem (`exists_mixed_saddle`, `lowerValue_eq_upperValue_of_saddle`), cyclic lower/upper Bellman
operators and saddle fixed points, recovery of the weighted cyclic operator against a committed
mixed successor row, and matching-pennies where mixing strictly helps.

**New on main (exact three-action menu constant: harmonic endpoint, curvature and sharp universal constant).**
`Trial/Rules/RoughCapThreeHarmonic.lean` proves that at exponent `s = 1` the tilted mean is the
harmonic mean `card(t) / ∑ q⁻¹`, that `tiltedMean_upto_one` gives factor one for every finite menu,
and that singleton scaling forces `1 ≤ c`; hence `menuMeanBound_one_iff :
MenuMeanBound Ar K 1 c ↔ 1 ≤ c` for nonempty `Ar` and positive `K`, with the `Fin 3` specialization.
`RoughCapThreeSecondOrder.lean` derives the second derivative of `log tiltedMean` along affine
log-coordinate paths as a difference of weighted variances (`menuPathSecondRaw`, exact uniform
variance formulas), proves concavity at exponent one (`concaveOn_menuLogPath_one`) and gives exact
rational curvature values at three-action triples, including the positive second derivative
`1746/101761` at `q = (1,3,3)`, `s = 3`. `RoughCapThreeSharpBudget.lean` defines the sharp universal
constant `sharpMenuConstant K s` as the infimum of admissible `MenuMeanBound` coefficients for all
action types, proves its equivalence, monotonicity in `K`, bounds `1 ≤ sharpMenuConstant K s ≤
cardFactor K s`, exact values at `s = 1` and `K = 1`, the lower bounds `yStar/2` and `5/4` for
`K ≥ 3`, and that uniform menus determine constant one.
`Trial/Rules/RoughCapThreeCoefficient.lean` gives the exact ratio formula for `menuCoeff` at
exponent three (`menuCoeff_three_eq_ratio`), proves the minimum-entry scale bound, the elementary
polynomial inequality `x⁻³ (2x − 3) ≤ 32/243` for `x ≥ 3/2`, and bounds every negative coefficient
by `−menuCoeff t 3 q a ≤ 32/243`.

**New on main (two-person ledger: normalized ratio oscillation and attainment).**
`Trial/Rules/LedgerTwoPersonRatioStructure.lean` computes `originRatio` at horizons one, two and
three, proves the strict oscillation `originRatio 2 < 19/50 < originRatio 3 < originRatio 1`,
non-monotonicity and non-antitonicity of both ratio sequences, the horizon-four bounds
`fourCandidate/2 ≤ originRatio 4 ≤ 113/288`, the rational lower bound `19/50 < leastConstantFromTwo`
with `leastConstantFromTwo_rational_bounds`, and refinements of the attainment alternative
(`leastConstantFromTwo_eq_asymptotic_or_exists_later`,
`leastConstantFromTwo_eq_asymptotic_or_exists_horizon_three`).
`Trial/Rules/LedgerTwoPersonHorizonFiveIntervals.lean` gives rational certificates for the
horizon-five radial value: a tangent lower bound certified by a square, reduced-offer lower
certificates at horizons two through five (`stateTwoLower_le_value_two`, `stateFiveLower_le_value_five`),
a quadratic upper bound `radialValue_five_le_quadratic`, the large-offset ray
`radialValue_five_eq_abs_of_five_half_le`, and exact values `radialValue_five_three`,
`radialValue_five_neg_five_half`.

**New on main (weighted cyclic rooms: inverse positivity, minimax dynamics, circulant spectra, discount limits).**
`Trial/Rules/EndlessWeightedCyclicInversePositivity.lean` defines entrywise nonnegative matrices and
vector order, proves powers and the Neumann fundamental matrix are entrywise nonnegative,
monotonicity of the fundamental matrix in `A` and in the source, residual comparison
(`fundamentalMatrix_mulVec_le_of_le_residual`, `le_fundamentalMatrix_mulVec_of_residual_le`) and
subsolution/fixed-point/supersolution sandwiches, with rational two-room examples.
`EndlessWeightedCyclicMinimaxDynamics.lean` proves finite-horizon determinacy of every cyclic
matrix game, lower/upper horizon Bellman iterations and their equality, contraction and geometric
convergence to the unique saddle fixed point, stability under entrywise matrix perturbation, and a
constant-shift matching-pennies example. `EndlessWeightedCyclicCirculantSpectral.lean` studies the
equal-discount directed cycle, proves harmonic vectors at unit discount are constant, computes the
unit-discount harmonic space as a one-dimensional span and the strictly discounted space as zero,
gives explicit alternating eigenmodes for `n = 4, 6`, numeric eigenchecks for `n = 3,4,5,6`, and
the zero/one harmonic-space dimensions at discount `1/2` and `1`. `EndlessWeightedCyclicDiscountLimit.lean`
proves the two-sided resolvent Lipschitz estimate `norm_discountValue_sub_discountValue_le`,
continuity at unit discount under `‖A‖ < 1`, the zero homogeneous harmonic criterion, and explicit
regular and singular two-cycle formulas and limits.

**New on main (three-action tilted mean: improved `s = 2` bound, symmetry, endpoint structure).**
`Trial/Rules/RoughCapThreeUpper.lean` improves the three-action coefficient estimate: it proves
two-action and three-action absolute-coefficient sum bounds (`sum_abs_menuCoeff_two_le`,
`sum_abs_menuCoeff_three_le`), rational witnesses, and packages the improved `s = 2` coefficient
cap into a genuine menu-mean bound by the segment-derivative argument
(`menuMeanBound_fin_three_two : MenuMeanBound (Fin 3) 3 2 (3 / 2)`,
`universalMenuBound_three_two`, `sharpMenuConstant_three_two_le`), strictly below the old
cardinality value `7/3`. `RoughCapThreeSymmetry.lean` proves common positive rescaling laws for
softmax weights, menu coefficients and their absolute sums, existence of a minimum-normalized
scaling, scale invariance of tilted-mean `Upto`, and explicit Fin 3 rational witnesses.
`RoughCapThreeStructure.lean` compares budgets at exponent two (`sharpMenuConstant 2 2 < 5/4 <
sharpMenuConstant K 2` for `K ≥ 3`), proves continuity of `cardFactor` at exponent one and
right-continuity of `sharpMenuConstant K` at `s = 1`.
`Trial/Rules/RoughCapThreeUpperThree.lean` transfers the exponent-three coefficient cap
`∑ |menuCoeff t 3 q a| ≤ 371/243` through the segment-derivative argument into
`menuMeanBound_fin_three_three : MenuMeanBound (Fin 3) 3 3 (371 / 243)`, its universal form
`universalMenuBound_three_three`, and `sharpMenuConstant_three_three_le : sharpMenuConstant 3 3 ≤
371 / 243` (far below the cardinality value `11/3`).
`Trial/Rules/RoughCapThreeBridge.lean` proves the infinitesimal–finite bridge for the tilted mean:
a uniform bound on `∑ |menuCoeff|` implies `MenuMeanBound` via the segment-derivative argument
(`abs_menuPathDeriv_le_of_coeffSum`, `abs_menuLogPath_sub_le_of_derivBound`,
`upto_tiltedMean_of_coeffBound`, `menuMeanBound_of_coeffBound`), while conversely any
`MenuMeanBound` dominates the coefficient sum at every positive input
(`coeffSum_le_of_menuMeanBound`). Applied to `q = (1,3,3)`, `s = 3` and the rational witness
`bridge_coeffSum = 419/319`, this proves the sharp lower bound
`witness_le_sharpMenuConstant : 419/319 ≤ sharpMenuConstant K 3` for every `K ≥ 3`, with the
non-admissibility corollaries below `419/319`.
`Trial/Rules/RoughCapThreeTwoLevelWitness.lean` proves two explicit two-level rational
coefficient-sum improvements and transfers them through the bridge to sharp lower bounds for
`K ≥ 3`: `(1, 44/15, 44/15)` at `s = 3` gives `72050681/54838631 ≤ sharpMenuConstant K 3`, strictly
above `419/319`, and `(1, 107/17, 107/17)` at `s = 2` gives
`729217/565269 ≤ sharpMenuConstant K 2`, strictly above `49/38`.

**New on main (three-action tilted mean: two-level optima, exponent chain, exponent-four upper bound, budget-two exponent limit).**
`Trial/Rules/RoughCapThreeTwoLevelBest.lean` gives exact two-level coefficient-sum formulas and
the strongest explicit witnesses `(1, 311/106, 311/106)` at exponent three and
`(1, 1026/163, 1026/163)` at exponent two, yielding
`5083713169247/3869274513759 ≤ sharpMenuConstant K 3` and
`241085119/186882566 ≤ sharpMenuConstant K 2` for `K ≥ 3`.
`RoughCapThreeTwoLevelExact.lean` proves the exact rational formulas for
`∑ |menuCoeff|` on `(1,r,r)` in the regimes `r ≥ 2` (s=3) and `r ≥ 3` (s=2), recovering the
old witnesses and certifying `44/15` and `44/7`.
`RoughCapThreeExponentBounds.lean` proves rational lower bounds for
`sharpMenuConstant K s` at `s = 2,3,4,5,6` with a strictly increasing witness chain, including
`297219203/225089047` at `s = 4`. `RoughCapThreeExponentFourUpper.lean` bounds every negative
coefficient at exponent four by `2187/16384` and yields
`sharpMenuConstant 3 4 ≤ 6283/4096`, strictly below the cardinality bound `5`.
`RoughCapThreeExponentLimit.lean` identifies the two-action sharp constant at exponent `s` with
the scalar `pairValue` at `s − 1`, proves rational witnesses at `s = 2,3,4` and the exact limit
`tendsto_sharpMenuConstant_two_atTop : Tendsto (sharpMenuConstant 2) atTop (𝓝 (yStar / 2))`.
`RoughCapThreeExponentRegularity.lean` derives the derivative of the exponential softmax weights
in the exponent.

**New on main (weighted cyclic rooms: variational soft theory, Fourier circulants, singular discount splitting, stochastic Shapley games).**
`Trial/Rules/EndlessWeightedCyclicSoftVariational.lean` proves monotonicity of `softSuccessor` and
the soft fixed point in the inverse temperature `β`, the residual-energy variational certificate
(`softResidualEnergy_nonneg`, `softResidualEnergy_eq_zero_iff`,
`softFixedPoint_isMinOn_residualEnergy`, `isMinOn_residualEnergy_iff_fixedPoint`,
`softResidualEnergy_existsUnique_minimizer`), and an explicit two-room comparison.
`EndlessWeightedCyclicNonlinearSoft.lean` proves fixed-point comparison for monotone contractions
(`fixedPoint_le_fixedPoint_of_pointwise_le`) and first-order derivative identities for the soft
successor and soft Bellman map in value coordinates. `EndlessWeightedCyclicCirculantFourier.lean`
builds complexified equal-discount cycles, primitive roots of unity, Fourier vectors, their linear
independence and basis, eigenvalues, and the complex harmonic-space classification for arbitrary
`n ≥ 1`. `EndlessWeightedCyclicSingularSplitting.lean` and
`EndlessWeightedCyclicSingularDiscount.lean` develop the projection/group-inverse splitting of a
matrix with eigenvalue one, the exact pole-plus-transverse resolvent decomposition and the finite
`(1 − r)⁻¹` stationary limit (`tendsto_one_sub_smul_discountValue`), with explicit two-room
examples. `EndlessWeightedCyclicStochasticShapley.lean` proves monotonicity and subsolution/
supersolution fixed-point comparison for lower/upper Shapley operators of multi-room stochastic
games. `EndlessWeightedCyclicStochasticShapleyContest.lean` identifies the security values with
those of `InfiniteContest`, transfers contraction, determinacy, stationary saddle policies and
convergence of finite horizons.

**New on main (three-action tilted mean: sharper negative-coefficient bound, global two-level maximum, variational continuity, higher-exponent witnesses).**
`Trial/Rules/RoughCapThreeNegativeBound.lean` sharpens the exponent-two negative coefficient
bound to `≤ 1/10` and then `≤ 1/11` (`neg_menuCoeff_two_le_one_tenth`,
`neg_menuCoeff_two_le_one_eleventh`), yielding `∑ |menuCoeff| ≤ 7/5` and then `≤ 15/11`
(`sum_abs_menuCoeff_two_le_seven_fifths`, `sum_abs_menuCoeff_two_le_fifteen_elevenths`), the
improved genuine menu bounds `MenuMeanBound (Fin 3) 3 2 (7/5)` and `MenuMeanBound (Fin 3) 3 2
(15/11)`, and `sharpMenuConstant 3 2 ≤ 15/11`, with rational witnesses. `RoughCapThreeTwoLevelClass.lean` gives the complete calculus classification of the
exponent-three two-level sum `twoLevelThreeF`: strict monotonicity of the shifted critical ratio,
existence and uniqueness of the critical root, sign of the derivative on both sides, and
`exists_twoLevelThree_unique_maximizer` with a tight rational interval and unique global
maximizer on `r ≥ 2`. `RoughCapThreeVariational.lean` proves continuity of menu weights,
coefficients, coefficient sums in `q` and in the exponent `s`, compactness/attainment on
normalized coordinate boxes, and the variational characterization of the sharp constant.
`RoughCapThreeHigherExponentWitness.lean` improves the two-level witnesses at exponents four,
five and six (`88/41`, `47/26`, `86/53`) with exact rational sums and strict lower bounds for
`sharpMenuConstant K s`.
`Trial/Rules/RoughCapThreeTwoLevelDerivatives.lean` gives the explicit derivative formulas for
the two-level coefficient sums at exponents two and three (`hasDerivAt_fTwo`,
`hasDerivAt_fThree`) and connects them with `RoughCapThreeTwoLevelExact`
(`coeffSum_eq_fTwo`, `coeffSum_eq_fThree`). The negative-bound, two-level classification and
variational modules were updated to their fuller versions in the same batch.
`Trial/Rules/RoughCapThreeSimplexVariational.lean` adds continuity of the coefficient sum in
the counts and in the exponent, scaling/relabeling invariance, and the compact `stdSimplex`
description of the three-action supremum with attainment.

**New on main (two-person ledger: horizon-four radial and optimal second offer, tail attainment).**
`Trial/Rules/LedgerTwoPersonOptimalSecondOffer.lean` proves that after the fair centered first
offer the remaining value equals `fourCandidate` and that `fourOffer` is optimal among all valid
second offers (`second_offer_le_fourOffer`, `fourOffer_optimal_second`), with rational interval
bounds for `fourB` and offer parameters. `LedgerTwoPersonHorizonFourRadial.lean` certifies the
horizon-four radial value at offset `1/2` by `7/9 ≤ radialValue 1 4 (1/2) ≤ 43/48`, proves
exact saturation `radialValue 1 4 h = |h|` for `|h| ≥ 2`, and evaluates `radialValue 1 4 2 = 2`.
`LedgerTwoPersonTailAttainment.lean` proves that any eventual tail bound strictly below a
bounded sequence's supremum forces finite attainment, applies it to `shiftedOriginRatio` and
`asymptoticConstantFromTwo < leastConstantFromTwo`, and gives the explicit `19/50` horizon-three
corollaries.

**New on main (three-action tilted mean: exponent-two two-level maximum and closer rational witnesses).**
`Trial/Rules/RoughCapThreeTwoLevelMaxTwo.lean` completes the exponent-two two-level calculus
classification: strict monotonicity of the shifted critical ratio, unique critical root on
`[3, ∞)`, derivative signs on both sides, unique global maximizer
(`exists_fTwo_unique_maximizer`), critical-value identity `fTwo = gTwo`, tight rational
maximizer/value bounds, and comparison with the `1026/163` witness. `RoughCapThreeBetterLower.lean`
gives closer rational two-level witnesses at exponents two and three (`70792/11247` and
`39030/13303`), exact rational coefficient sums and sharper `sharpMenuConstant` lower bounds.
`Trial/Rules/RoughCapThreeSignUpper.lean` proves that at exponent two every coefficient is at
most `23/20`, combines this with the `1/11` negative bound and exact sign-region analysis to obtain
`sum_abs_menuCoeff_two_le_thirteen_tenths : ∑ |menuCoeff t 2 q a| ≤ 13/10` for every menu of size
at most three, and packages it into `MenuMeanBound (Fin 3) 3 2 (13/10)`,
`universalMenuBound_three_two_thirteen_tenths` and
`sharpMenuConstant_three_two_le_thirteen_tenths : sharpMenuConstant 3 2 ≤ 13/10`, strictly beating
the earlier `4/3` and `15/11`. `RoughCapThreeFourThirds.lean` records the older `4/3` consequence.
`RoughCapThreeThreeDistinctLower.lean` certifies the genuinely three-distinct exponent-three
witness `(1, 666/227, 977/333)` with coefficient sum
`203810309061981183822381607637 / 155122448526090364507421274091`, slightly improving the
two-level `311/106` witness. `RoughCapThreeTwoLevelFour.lean` completes the exponent-four
two-level maximum classification: explicit rational `fFour`, critical polynomial `critFour` with
strictly increasing derivative on `[2,∞)`, unique maximizer in a rational interval, exact witness
`1013/472` and value bounds improving the old `88/41` witness.
`Trial/Rules/RoughCapThreeBetterLowerTwo.lean` certifies a genuinely three-distinct exponent-two
witness `(1, 70792/11247, 109225/17353)` improving the earlier two-level rational lower bounds.
`RoughCapThreeSingleNegativeSharp.lean` gives the sharp single negative exponent-two coefficient
bound: sign/zero criteria `menuCoeff_two_neg_iff`, `menuCoeff_two_pos_iff`,
`menuCoeff_two_eq_zero_iff`, the universal bound `neg_menuCoeff_two_le_4499_50000` (`4499/50000 <
1/11`), the two-action exact formula and the rational witness `21/4` giving
`single_negative_exponent_two_bracket` (`1028/11425` close to the bound).
`Trial/Rules/RoughCapThreeNegativeMassLemmas.lean` collects exponent-three negative-mass
estimates: rational polynomial positivity, normalized coefficient bounds `≤ 29/25`, power-mean
ratio inequalities, the two-element sum-square/cube inequality and the normalized exponent-three
coefficient formula, providing the foundation for a joint negative-mass cap.

**New on main (three-action tilted mean: exponent-three cap `33/25`, mediant witness, sharp maximizer bounds).**
`Trial/Rules/RoughCapThreeThreeTwoNegative.lean` completes the exponent-three joint negative-mass
argument: every coefficient is at most `29/25`, in the two-negative case the total negative mass is
at most `4/25`, and in the one-negative case at most `32/243`; hence
`sum_abs_menuCoeff_three_le_33_25 : ∑ |menuCoeff t 3 q a| ≤ 33/25`,
`menuMeanBound_fin_three_three_33_25 : MenuMeanBound (Fin 3) 3 3 (33/25)`,
`universalMenuBound_three_three_33_25` and `sharpMenuConstant_three_three_le_33_25`, strictly
below `371/243` (`sharpMenuConstant_three_three_lt_371_243`).
`RoughCapThreeMediantLower.lean` certifies mediant and continued-fraction diagonal witnesses,
including the diagonal value `1959175679946723191351849075/1491151894935844711644941471` and the
pairwise-distinct mediant witness improving the previous three-distinct exponent-three lower
bound. `RoughCapThreeMaxValueBounds.lean` localizes both the exponent-two and exponent-three
two-level maximizers to intervals of width `10⁻¹⁴` and proves correspondingly sharper rational
upper bounds for the maxima, with improved lower values via the upper root endpoints.
`Trial/Rules/RoughCapThreeBelowThirteenTenths.lean` sharpens the exponent-two pointwise
coefficient bound to `22901/20000`, derives the sign-region absolute-sum cap
`sum_abs_menuCoeff_two_le_12901_10000 : ∑ |menuCoeff| ≤ 12901/10000` (strictly below `13/10`),
and packages `MenuMeanBound (Fin 3) 3 2 (12901/10000)` and
`sharpMenuConstant_three_two_le_12901_10000 : sharpMenuConstant 3 2 ≤ 12901/10000`, with an
explicit lower witness strictly below the cap. `RoughCapThreeLowerThreeBetter.lean` certifies the
closer exponent-three two-level witness `257003/87597` with exact coefficient sum
`1959175679946723191351849075/1491151894935844711644941471`, improving the previous three-distinct
and two-level lower bounds.
`Trial/Rules/RoughCapThreeFourEntryLower.lean` certifies the symmetric four-entry witness
`(1, 19/6, 19/6, 19/6)` at exponent three with coefficient sum strictly above `7/5` and above the
old budget-three upper bound `371/243`, proving a genuine budget separation
(`sharpMenuConstant_three_three_lt_of_four_le`, `rational_separation_sharpMenuConstant_at_three`).
`RoughCapThreeExponentFourSharp.lean` proves the joint exponent-four negative-part bound `≤ 1/9`
via reciprocal-ratio certificates, yielding `sum_abs_menuCoeff_four_le_thirteen_ninths :
∑ |menuCoeff| ≤ 13/9`, `MenuMeanBound (Fin 3) 3 4 (13/9)`, `universalMenuBound_three_four_thirteen_ninths`
and `sharpMenuConstant_three_four_le_thirteen_ninths`, strictly below `6283/4096`.

**New on main (three-action tilted mean: tighter caps `322509/250000`, `657/500`, `10/7`, exact case cap and exponent chains).**
`Trial/Rules/RoughCapThreeBelow12901.lean` refines the exponent-two pointwise certificate to
`572509/500000` and gives `sum_abs_menuCoeff_two_le_322509_250000`, `MenuMeanBound (Fin 3) 3 2
(322509/250000)` and `sharpMenuConstant_three_two_le_322509_250000`, strictly below
`12901/10000`, with a close lower witness. `RoughCapThreeExactCaseCap.lean` identifies the exact
sign-case cap with `fTwo`, localizes its unique maximizer and proves the cap-to-maximizer gap
bounds. `RoughCapThreeBelow33_25.lean` and `RoughCapThreeBelow33_25Bracket.lean` improve the
exponent-three pointwise certificate to `1157/1000`, negative mass to `157/1000`, coefficient sum
to `657/500 = 1.314`, and package `MenuMeanBound (Fin 3) 3 3 (657/500)` with a tight bracket
against the three-level witness. `RoughCapThreeExponentFourTight.lean` improves the exponent-four
negative bound to `3/28` and yields `sum_abs_menuCoeff_four_le_ten_sevenths`,
`MenuMeanBound (Fin 3) 3 4 (10/7)`, strictly below `13/9`. `RoughCapThreeLowerWitness24.lean`
gives closer continued-fraction lower witnesses at exponents three and four.
`RoughCapThreeExponentChain2.lean` proves the rational exponent and budget ordering chains,
including `exponent_two_lt_exponent_three`, `exponent_three_lt_exponent_four` and budget
separations for `K ≥ 4`.

**New on main (three-action tilted mean: `12900355/10000000` and `357/250` caps, tight brackets, exact exponent-four case).**
`Trial/Rules/RoughCapThreeBelow322509.lean` refines the exponent-two square-factor certificate to
`114501775/100000000` and yields `sum_abs_menuCoeff_two_le_12900355_10000000`,
`MenuMeanBound (Fin 3) 3 2 (12900355/10000000)` and `sharpMenuConstant_three_two_le_12900355_10000000`,
strictly below `322509/250000`, with close lower witness. `RoughCapThreeBelowTenSevenths.lean`
sharpens the exponent-four negative-part certificate to `107/1000`, giving coefficient-sum cap
`357/250`, `MenuMeanBound (Fin 3) 3 4 (357/250)` and strict improvement below `10/7`.
`RoughCapThreeTightBrackets.lean` packages brackets of width `<10⁻⁵` at exponent two and `<10⁻³`
at exponent three, with explicit midpoints and budget separators for `K ≥ 4`.
`RoughCapThreeExactCaseFour.lean` identifies the exponent-four sign case with `caseCapFour`,
proves `caseCapFour_eq_fFour`, localizes the unique maximizer to an interval of width `10⁻⁸`, and
bounds its value within explicit rationals of the two-level witness.
`RoughCapThreeBelow322509.lean` was further extended with a tight exponent-two cap
`258007073/200000000`, and `RoughCapThreeTightBracketsM3.lean` provides a width-`10⁻⁶` bracket
at exponent two, a width-`10⁻³` bracket at exponent three, arithmetic midpoints, and ordering
against all four-entry budgets.

**New on main (three-action tilted mean: exponent-three cap `328467/250000` and exponent-four joint cap `661/500`).**
`Trial/Rules/RoughCapThreeBelow657_500.lean` improves the exponent-three pointwise certificate to
`578467/500000`, derives negative mass `≤78467/500000`, coefficient-sum cap
`328467/250000 = 1.313868` (only slightly above the best lower witness) and packages
`MenuMeanBound (Fin 3) 3 3 (328467/250000)`, `sharpMenuConstant_three_three_le_328467_250000`
and strict improvements below `657/500` and `13139/10000`.
`RoughCapThreeGlobalFourCap.lean` combines a positive-coefficient certificate `1161/1000` with the
negative-part bound to obtain `sum_abs_menuCoeff_four_le_661_500`,
`MenuMeanBound (Fin 3) 3 4 (661/500)`, `sharpMenuConstant_three_four_le_661_500` and
`sharpMenuConstant_three_four_lt_four_thirds`, sharply improving the previous `10/7` and `13/9`.

**New on main (three-action tilted mean: `12900353639/10000000000`, `66023/50000`, exponent-six `7/5`, four-entry sharpening).**
`Trial/Rules/RoughCapThreeBelow258007.lean` refines the exponent-two cap to
`12900353639/10000000000`, strictly below `258007073/200000000`, with packaged `MenuMeanBound` and
bracket. `RoughCapThreeBelow661.lean` sharpens the exponent-four positive certificate to
`116023/100000` and yields coefficient-sum cap `66023/50000 ≈ 1.32046`,
`MenuMeanBound (Fin 3) 3 4 (66023/50000)` and strict improvement below `661/500`.
`RoughCapThreeBelow661Bracket.lean` gives the slightly weaker `2641/2000` cap together with an
explicit bracket against the lower witness of width `<1/20000`. `RoughCapThreeBelowCardSix.lean`
extends the certificate method to exponent six with negative bound `(5/6)^11`, positive bound
`6/5`, coefficient-sum cap `7/5`, `MenuMeanBound (Fin 3) 3 6 (7/5)` and strict improvement below
`cardFactor 3 6`. `RoughCapThreeFourEntryBetter.lean` sharpens the four-entry exponent-three
lower bound with the symmetric witness `r = 1423/449`, improving the earlier `19/6` witness and
budget separations.

**New on main (three-action tilted mean: exponent-three cap `3284668193/2500000000` and exponent-five cap `331/250`).**
`Trial/Rules/RoughCapThreeBelow328467.lean` refines the degree-five exponent-three certificate
to `5784668193/5000000000`, giving negative mass `784668193/5000000000`, coefficient-sum cap
`3284668193/2500000000` (within `10⁻⁹` of the lower witness), packaged `MenuMeanBound (Fin 3) 3 3
(3284668193/2500000000)`, `sharpMenuConstant_three_three_le_3284668193_2500000000`, a
`<10⁻⁹` cap-to-witness gap and bracket. `RoughCapThreeBelowCardFive.lean` extends the method to
exponent five: positive bound `581/500`, negative bound `3/20`, coefficient-sum cap `331/250`,
`MenuMeanBound (Fin 3) 3 5 (331/250)`, strict comparison below `cardFactor 3 5`, and a bracket
against the exact lower witness.

**New on main (three-action tilted mean: exponent-four to six brackets and general power-mean propagation).**
`Trial/Rules/RoughCapThreeBrackets456.lean` gives rational brackets for exponents four, five and
six (widths `<1/200000`, `<1/1200`, `<19/250`), strict ordering
`C₄ < C₅ < C₆` and the full strict exponent chain from two through six.
`RoughCapThreePowerMeanPropagation.lean` isolates reusable general power-mean ratio propagation
and sign-case absolute-sum lemmas (`ratio_pos_le_of_power_mean_general`,
`normalized_pos_sum_le_of_power_mean_general`, `abs_sum_three_le_two_mul_sub_one`) and recovers
the exponent-four/five/six positive-sum bounds.

**New on main (three-action tilted mean: exponent-six cap `6623/5000` and exponent five/six case classification).**
`Trial/Rules/RoughCapThreeExponentSixPositiveSOS.lean` proves a sharper exponent-six Gram/SOS
certificate giving positive bound `11623/10000`, negative bound `27/200`, coefficient-sum cap
`6623/5000 = 1.3246`, `MenuMeanBound (Fin 3) 3 6 (6623/5000)`, strict improvement below `7/5`,
and an explicit bracket of width `<1/10000` against the lower witness.
`RoughCapThreeExactCaseFiveSix.lean` defines the exponent-five and exponent-six sign-case scalars,
proves their equality with `fFive`/`fSix` and with the two-level absolute sums, computes their
critical polynomials, proves their derivatives positive on the sign regimes and establishes
existence, uniqueness intervals and derivative signs for the critical roots.

**New on main (three-action tilted mean: exponent-four cap `6602279/5000000` and tight 4–6 brackets).**
`Trial/Rules/RoughCapThreeBelow66023.lean` refines the exponent-four positive certificate to
`11602279/10000000`, yielding coefficient-sum cap `6602279/5000000 ≈ 1.3204558`,
`MenuMeanBound (Fin 3) 3 4 (6602279/5000000)`, `sharpMenuConstant_three_four_le_6602279_5000000`,
strict improvement below `66023/50000`, and a bracket against the lower witness of width `<2×10⁻⁷`.
`RoughCapThreeBrackets456.lean` (M1 variant) yields brackets of widths `<10⁻⁵`, `<10⁻³`, `<10⁻²`
at exponents four, five and six respectively, an exponent-six cap `4/3`, and the complete strict
ordering chain `C₂ < C₃ < C₄ < C₅ < C₆`.

**New on main (three-action tilted mean: exponent-five/six maximum classifications, `827/625` and `264909/200000` caps, sharper witnesses).**
`Trial/Rules/RoughCapThreeTwoLevelMaxFive.lean` completes the exponent-five two-level maximum:
critical-value identity `fFive_eq_gFive_of_critFive_eq_zero`, strict decrease of the reduced
value, value bounds for the unique maximizer, comparison with `47/26`, and a sharp bracket below
`331/250`. `RoughCapThreeTwoLevelMaxSix.lean` completes the exponent-six two-level maximum with a
reduced critical-value function, strict monotonicity, width-`10⁻⁴` value bounds, comparison with
`86/53` and a tight bracket below `6623/5000`. `RoughCapThreeBelow331.lean` improves the
exponent-five positive certificate to `726/625`, yielding coefficient-sum cap `827/625 = 1.3232`,
`MenuMeanBound (Fin 3) 3 5 (827/625)` and a width-`<1/10000` bracket. `RoughCapThreeBelow6623.lean`
improves the exponent-six positive certificate to `464909/400000` and cap `264909/200000`, with a
width-`<10⁻⁶` witness bracket. `RoughCapThreeBetterWitness56.lean` gives closer continued-fraction
witnesses `481/266` (s=5) and improved s=6 witnesses, sharpening lower bounds and brackets.

**New on main (four-action budget: asymmetric exponent-two witness, exponent-three cap `145/81`, sandwiches).**
`Trial/Rules/RoughCapFourAsymmetricTwo.lean` certifies the asymmetric four-entry menu
`(1, 22/3, 7, 7)` at exponent two with exact coefficient sum `837149/611375 ≈ 1.36929`, strictly
improving the symmetric `(1,5,5,5)` witness `37/28`, with lower bounds and budget-four bracket
below `cardFactor 4 2 = 5/2`. `RoughCapFourThreeCap.lean` proves for four-entry menus at exponent
three that at most three coefficients are negative, giving absolute-sum cap
`1 + 6*(32/243) = 145/81`, `MenuMeanBound (Fin 4) 4 3 (145/81)`, `sharpMenuConstant_four_three_le_145_81`,
sandwich against the optimized four-entry witness and strict improvement below `cardFactor 4 3 = 4`.
`RoughCapFourChain.lean` proves monotonicity `sharpMenuConstant 3 s ≤ sharpMenuConstant 4 s ≤
cardFactor 4 s`, evaluates the cardinality factors at exponents two and three, and gives explicit
rational budget-four chains and separators.
`Trial/Rules/RoughCapFourGeneral.lean` proves that on the fixed action type `Fin 4` the cap
depends only on `min K 4` and saturates for `K ≥ 4` (`menuMeanBound_fin_four_min`,
`menuMeanBound_fin_four_of_four_le`), evaluates `cardFactor 4 2 = 5/2` and `cardFactor 4 3 = 4`,
and proves the limit/tendsto behaviour of `cardFactor` as the budget grows.

**New on main (four-action budget: exponent-two cap `137/100`, exponent-three cap `31/19`, K=5 witnesses, symmetric improvements).**
`Trial/Rules/RoughCapFourTwoCap.lean` proves a four-entry exponent-two pointwise bound `237/200`
via Cauchy `X² ≤ 3Y`, combines with the sharp negative bound to get
`sum_abs_menuCoeff_two_le_137_100`, packages `MenuMeanBound (Fin 4) 4 2 (137/100)` and
`sharpMenuConstant_four_two_le_137_100`, with a bracket around the asymmetric witness.
`RoughCapFourThreeOrder.lean` uses an order-statistic negative-mass estimate to prove
`sum_abs_menuCoeff_three_le_31_19`, `MenuMeanBound (Fin 4) 4 3 (31/19)`, strict improvement below
`5/3` and `145/81`, and a sandwich with the optimized four-entry witness.
`RoughCapFourFiveWitness.lean` certifies five-entry symmetric witnesses `(1,8,8,8,8)` and
`(1,10/3,10/3,10/3,10/3)` with sums `73/51` and `6941/4709`, strictly above all four-entry
witnesses, and gives conditional budget-4 < budget-5 separations. `RoughCapFourSymmetric.lean`
computes exact symmetric `(1,r,r,r)` values at exponent two (`36/5`) and exponent three
(`2640/833`), strictly improving the previous witnesses, and sets up the derivative/critical
ratio analysis for both exponents.
`Trial/Rules/RoughCapFourSeparateFive.lean` proves unconditionally
`sharpMenuConstant_four_two_lt_five : sharpMenuConstant 4 2 < sharpMenuConstant 5 2` by chaining the
four-action cap `137/100`, the gap `73/51 - 137/100 = 313/5100`, and the five-entry witness
`73/51 ≤ sharpMenuConstant 5 2`.
`Trial/Rules/RoughCapFourTwoTight.lean` sharpens the four-entry exponent-two pointwise bound to
`118471/100000`, yielding `sum_abs_menuCoeff_two_le_68471/50000`,
`MenuMeanBound (Fin 4) 4 2 (68471/50000)` and `sharpMenuConstant_four_two_le_68471_50000`,
strictly below `137/100`, with a bracket above the symmetric and asymmetric witnesses.
`Trial/Rules/RoughCapFourThreeHighSeparation.lean` embeds symmetric four-entry witnesses at
exponents five and six to prove strict budget-three < budget-four separations at those exponents
(`sharpMenuConstant_three_five_lt_four`, `sharpMenuConstant_three_six_lt_four`).
`RoughCapFourSymmetricMaxTwo.lean` completes the symmetric four-entry exponent-two maximum
classification: unique critical root, derivative signs, critical-value `gTwo`, rational
maximizer/value bounds, and a lower witness strictly improving `36/5`.
`Trial/Rules/RoughCapFourThreeHighRefined.lean` refines the exponent-five/six lower witnesses
using nine-decimal approximations to the certified two-level maximizers, proving strict
improvements and sharpened brackets at both exponents and the ordering
`sharpMenuConstant 3 5 < sharpMenuConstant 3 6`.

**New on main (four/five-action budget: tighter exponent-two cap, sharp symmetric-two bounds, sharper exponent-six/five-entry witnesses).**
`Trial/Rules/RoughCapFourTwoCapTighter.lean` refines the four-entry exponent-two positive
certificate to `94776759/80000000` and coefficient-sum cap `54776759/40000000`, strictly below
`68471/50000`, with packaged `MenuMeanBound (Fin 4) 4 2` and explicit bracket.
`RoughCapFourSymmetricTwoSharp.lean` localizes the symmetric four-entry exponent-two maximizer to
an interval of width `10⁻¹⁴`, improves the lower witness and upper bound, and brackets
`sharpMenuConstant 4 2` tightly. `RoughCapFourHighSixWitness.lean` certifies the improved
four-entry exponent-six witness `(1,42/25,42/25,42/25)` with clean milestone `17731/12500`,
strengthening the budget-three/budget-four separation at exponent six.
`RoughCapFourFiveThreeWitness.lean` certifies the sharper five-entry exponent-three witness
`(1,27/8,27/8,27/8,27/8)` with exact value `31553899/21405035 ≈ 1.474134`, improving `6941/4709`
and proving separator `199/135`.

**New on main (budget five cap and fixed-budget separation, sharper five-entry exponent-three witness, symmetric-three and two-cap refinements).**
`Trial/Rules/RoughCapFourFiveCap.lean` proves a five-entry exponent-two cap `29/20` with packaged
`MenuMeanBound (Fin 5) 5 2 (29/20)` and `unconditional sharpMenuConstant_five_two_lt_six` via the
six-entry witness. `RoughCapFourFiveThreeSharp.lean` refines the five-entry exponent-three witness
to `(1,1352/401,1352/401,1352/401,1352/401)`, strictly improving both `6941/4709` and the
`27/8` witness, and sets up the symmetric five-entry family. `RoughCapFourSymmetricThreeMax.lean`
localizes the symmetric four-entry exponent-three maximizer more tightly and improves its lower
and upper value bounds. `RoughCapFourTwoCapTighter.lean` was extended with a critical-point
upper bound on the symmetric maximizer and a tight bracket.

**New on main (four/five-action exponent two: high-precision cap and optimized five-entry separation).**
`Trial/Rules/RoughCapFourTwoCapSharp.lean` refines the exponent-two four-entry positive
certificate to `11847094873185809/10000000000000000` and coefficient-sum cap
`6847094873185809/5000000000000000`, with packaged `MenuMeanBound (Fin 4) 4 2`, universal and
sharp bounds, a matching near-maximizer lower witness and a tight bracket.
`RoughCapFourFiveTwoSeparation.lean` certifies the optimized five-entry witness
`(1,399/50,399/50,399/50,399/50)` with coefficient sum `145071799/101351399`, improving `73/51`
and giving the unconditional separation `sharpMenuConstant 4 2 < sharpMenuConstant 5 2` with a
positive gap certificate and five-entry bracket.

**New on main (four-action exponent three: cap `27/19` via three-negative case; exponent-two cap from exact symmetric maximum).**
`Trial/Rules/RoughCapFourThreeSign.lean` proves the three-term power-mean bound
`menuCoeff_three_le_23_19`, the four-coefficient sign-case inequality `abs_sum_four_le_27_19`,
and `sum_abs_menuCoeff_three_le_27_19` for four-entry exponent-three menus, giving a strict
improvement over the `31/19` cap. (Packaging-level continuation was not present in the member
file; the coefficient-sum theorem is complete.) `RoughCapFourTwoCapFromSymmetric.lean` derives the
four-entry exponent-two coefficient cap directly from the sharp symmetric maximum upper bound
`twoMaxUpper`, proving `sum_abs_menuCoeff_two_le_twoMaxUpper`, explicit rational cap,
`MenuMeanBound (Fin 4) 4 2`, universal and sharp bounds, and strict improvement over the previous
`54776759/40000000` cap.

**New on main (four-action budget: packaged exponent-three `27/19` bound and width-`<10⁻¹²` exponent-two bracket).**
`Trial/Rules/RoughCapFourThree27_19.lean` packages the `27/19` coefficient estimate via the
bridge into `MenuMeanBound (Fin 4) 4 3 (27/19)`, `universalMenuBound_four_three_27_19`,
`sharpMenuConstant_four_three_le_27_19`, and sandwiches against the symmetric four-entry witness
with width `<1/50`. `RoughCapFourTwoBracketSharp.lean` certifies a rational bracket for
`sharpMenuConstant 4 2` of width `<10⁻¹²`, proves comparison with the optimized five-entry witness
`145071799/101351399`, and yields the separation
`sharpMenuConstant_four_two_lt_sharpMenuConstant_five_two`.
`Trial/Rules/RoughCapFourFiveTwoTight.lean` tightens the five-entry exponent-two cap: positive
envelope `28/23`, negative two-smaller envelope `3627/50000`, common absolute-sum cap
`35881/25000 = 1.43524`, strictly below `29/20`, packaged as `MenuMeanBound (Fin 5) 5 2
(35881/25000)` and `sharpMenuConstant_five_two_le_35881_25000` with a bracket against the
optimized five-entry witness.

**New on main (four-entry exponent three: cap `351/250` via positive `601/500` and negative `1/10` certificates).**
`Trial/Rules/RoughCapFourThreeBelow27.lean` sharpens the four-entry exponent-three pointwise bound
to `601/500`, the negative-part order-statistic bound to `1/10`, and the sign-case coefficient-sum
cap to `351/250 = 1.404`, packaged as `MenuMeanBound (Fin 4) 4 3 (351/250)`,
`universalMenuBound_four_three_351_250`, `sharpMenuConstant_four_three_le_351_250`, with a
sandwich against the optimized symmetric witness and strict improvement below `27/19`.
`Trial/Rules/RoughCapFourTwoBracketUltra.lean` localizes the symmetric exponent-two maximizer to
a width-`10⁻¹⁶` interval, defines the resulting ultra cap and clean decimal cap, and packages
`MenuMeanBound (Fin 4) 4 2`, universal and sharp constant bounds with these caps.
**New on main (four-entry exponent-three cap `877/625`, four/five exponent-three separation, five-entry exponent-two cap `17939/12500`, six-entry witnesses and five/six separation).**
`Trial/Rules/RoughCapFourThreeBelow877.lean` sharpens the four-entry exponent-three positive bound from `601/500` to `751/625` by an exact square certificate and the four-entry sign lemma, giving the cap `877/625 = 1.4032`, strictly below `351/250` by `1/1250`, packaged as `MenuMeanBound (Fin 4) 4 3 (877/625)` with a width-below-`10⁻⁵` bracket against the symmetric witness.
`Trial/Rules/RoughCapFourThreeBracket.lean` records the previous `351/250` bracket with decimal-grid endpoints.
`Trial/Rules/RoughCapFourSeparateFiveThree.lean` proves unconditional `sharpMenuConstant 4 3 < sharpMenuConstant K 3` for all `K ≥ 5`, with explicit gap `7/100`, using the `31553899/21405035` witness and its refined `1352/401` comparison.
`Trial/Rules/RoughCapFourFiveTwoBelow17939.lean` sharpens the five-entry exponent-two negative envelope to `1813/25000` and the cap to `17939/12500 = 1.43512`, strictly below `35881/25000`, packaged as `MenuMeanBound (Fin 5) 5 2 (17939/12500)`.
`Trial/Rules/RoughCapFourFiveSixTwoOptimized.lean` gives the optimized symmetric six-entry exponent-two witness `(1,218/25,...)` with value `25747357/17372607`, strictly above the five-entry cap, strengthening the unconditional five/six separation and its explicit gap.
`Trial/Rules/RoughCapFourSixThreeWitness.lean` proves the symmetric six-entry exponent-three witness at `r = 174/49` with value `379597425899/247608909589`, and conditional five/six separation from any five-entry cap below it.
**New on main (unconditional five/six exponent-three separation via five-entry cap `3/2`; near-optimal four-entry exponent-three cap `35079820031/25000000000`).**
`Trial/Rules/RoughCapFourFiveThreeBelow.lean` proves the exponent-three sign-threshold representation and sign-location lemma, the four-ratio positive bound `5/4` by a sum-of-squares certificate, the two-large-ratio negative bound `2/25` via a sum-of-cubes bound and exact scalar certificate for `2z^5 - 46z^3 + 79z^2 + 58`, and assembles the five-entry sign cases into `sum_abs_menuCoeff_three_le_three_halves`. It packages `MenuMeanBound (Fin 5) 5 3 (3/2)` and `UniversalMenuBound 5 3 (3/2)`, proves unconditional `sharpMenuConstant 5 3 < sharpMenuConstant K 3` for every `K ≥ 6` with explicit gap `16368123031/495217819178`, and gives the bracket `[621373400129631/421517125610081, 3/2]`.
`Trial/Rules/RoughCapFourThreeNearOptimal.lean` sharpens the four-entry exponent-three positive scalar bound to `60079820031/50000000000`, giving cap `35079820031/25000000000` with a width-`≈1.22e-11` bracket against the optimized symmetric witness.
**New on main (five-entry exponent-three cap tightened from `3/2` to `59/40`).**
`Trial/Rules/RoughCapFourFiveThreeTight.lean` proves exact rational certificates for the positive scalar bound `99/80` (cubic square decomposition at `1483/5000`) and the two-large-ratio negative bound `3/38` (square decomposition at `73/25`), and assembles the five-entry sign cases into `sum_abs_menuCoeff_three_le_59_40`. It packages `MenuMeanBound (Fin 5) 5 3 (59/40)`, `UniversalMenuBound 5 3 (59/40)`, the bracket of width `14574405809539/16860685024403240`, and the improved five/six separation gap `574971370209/9904356383560`.
**New on main (near-optimal five-entry exponent-three cap and width-`1.98e-12` bracket; width-`3.92e-32` four-entry exponent-three bracket; six-entry exponent-two symmetric maximum bracket).**
`Trial/Rules/RoughCapFourFiveThreeNearOptimal.lean` certifies the positive scalar bound `1237067799121/1000000000000` and assembles the cap `737067799121/500000000000`, giving a bracket of width `417007080538801/210758562805040500000000000 ≈1.98e-12` against the five-entry witness and separation gap `7294158915985097328731/123804454794500000000000` below the six-entry witness.
`Trial/Rules/RoughCapFourThreeUltra2.lean` certifies the positive scalar bound `6801102457499959/5660055617696637`, giving the four-entry exponent-three cap `7942149297303281/5660055617696637` and a bracket width `≈3.92e-32` against the tighter symmetric witness.
`Trial/Rules/RoughCapFourSixTwoWitness.lean` proves the unique symmetric six-entry exponent-two maximizer, a value bracket of width below `10⁻¹⁹`, the high-precision witness lower bound `sharpWitnessValue`, and the improved five/six exponent-two gap `4944954187158340372141554419/105331911789289039965914737500`.
**New on main (five-entry exponent-two cap tightened to `7157/5000` via a normalized quadratic-minus-linear merge).**
`Trial/Rules/RoughCapFourFiveTwoMerged.lean` proves `sum_abs_normalized_two_le_of_scalar`: for any normalized probability vector on at most five entries, merging all nonnegative coefficients of `2 p_a^2/∑p^2 - p_a` reduces the absolute-coefficient sum to the scalar envelope `2/(1+Y) - 1/(1+X)`, and identifies exponent-two menu coefficients with this normalized form using reciprocal softmax weights. A new exact scalar certificate at `12157/10000` for `8/(4+X^2) - 1/(1+X)` yields `sum_abs_menuCoeff_two_le_7157_5000`, `MenuMeanBound (Fin 5) 5 2 (7157/5000)`, bracket width `12967643/506756995000` against the optimized five-entry witness, and improved five/six exponent-two separation gap `2134715559605798240325902897/42132764715715615986365895000`.
**New on main (near-optimal six-entry exponent-two cap and width-`1.2e-12` bracket).**
`Trial/Rules/RoughCapFourSixTwoMerged.lean` generalizes the normalized merge to menus of cardinality ≤6 (at most five negative entries), proves the scalar certificate `10/(5+X²) - 1/(1+X) ≤ 1241033200587/1000000000000` by an exact cubic square decomposition, and packages `sum_abs_menuCoeff_two_le_sixCap`, `MenuMeanBound (Fin 6) 6 2 (741033200587/500000000000)`, `UniversalMenuBound 6 2`, `sharpMenuConstant_six_two_le_sixCap`, a bracket of width `5040122173583925342156073/4213276471571561598636589500000000000 ≈1.2e-12` against `sharpWitnessValue`, and a near-optimal unconditional five/six exponent-two separation.
**New on main (five-entry exponent-two cap tightened to width `2.12e-9`).**
`Trial/Rules/RoughCapFourFiveTwoNearOptimal.lean` certifies the scalar bound `18995112598799/15625000000000` for `8/(4+X²) - 1/(1+X)` with an exact cubic square decomposition, and packages `MenuMeanBound (Fin 5) 5 2 (11182612598799/7812500000000)`, a bracket of width `1675804369801/791807804687500000000 ≈2.12e-9` against the optimized five-entry witness, and an improved five/six exponent-two separation gap.
**New on main (four-entry exponent-three bracket width `≈3.34e-62`; six-entry exponent-two bracket width below `6e-41`).**
`Trial/Rules/RoughCapFourThreeUltra3.lean` proves a further continued-fraction positive scalar certificate and packages the four-entry exponent-three cap with bracket width approximately `3.34e-62` against the reciprocal symmetric witness.
`Trial/Rules/RoughCapFourSixTwoNearOptimal.lean` certifies a 40-digit rational scalar bound for `10/(5+X²) - 1/(1+X)`, packages the six-entry exponent-two `MenuMeanBound (Fin 6) 6 2` cap and a bracket against `sharpWitnessValue` of width below `6e-41`, plus improved separation gaps.
**New on main (six-entry exponent-three cap and width-`3.11e-9` bracket).**
`Trial/Rules/RoughCapFourSixThreeBelow.lean` proves the positive five-ratio scalar bound `1266526187/1000000000`, a general order-statistic sum-of-cubes lemma by induction using the two-variable cube inequality, order-statistic negative bounds for `k=2,3,4,5` (`3/38`, `17/250`, `3/50`, `27/500`) with exact cubic certificates, and the negative-mass combinatorial induction. It assembles `sum_abs_menuCoeff_three_le_sixCap`, packages `MenuMeanBound (Fin 6) 6 3 (766526187/500000000)`, `UniversalMenuBound 6 3`, `sharpMenuConstant 6 3 ≤ 766526187/500000000`, and the bracket `[379597425899/247608909589, 766526187/500000000]` of width `384983907143/123804454794500000000 ≈3.11e-9`.
**New on main (five-entry exponent-three symmetric maximum classification; near-exact three-action caps).**
`Trial/Rules/RoughCapFourFiveSymmetricThreeMax.lean` proves the unique symmetric maximizer of `fiveValue` on `r ≥ 2`, via the strictly increasing critical ratio `symCritRatio` and monotonicity of the reduced value, gives a width-below-`10⁻¹⁹` value bracket, an improved symmetric witness lower bound for the sharp constant and five/six separation statements.
`Trial/Rules/RoughCapFourThreeActionExact.lean` transfers the classified two-level maxima on main to the three-action normalized envelopes, proves `MenuMeanBound (Fin 3) 3 2 twoCap` and `MenuMeanBound (Fin 3) 3 3 threeCap`, brackets of widths below `10⁻¹⁶` and `2·10⁻¹⁶`, and strict improvement over the previous three-action caps.
**New on main (five-entry exponent-three universal cap tightened to width `3.86e-14`).**
`Trial/Rules/RoughCapFourFiveThreeTighter.lean` certifies the positive scalar bound `123706779912003/100000000000000` by an exact cubic square certificate at `a = 148298799031903/500000000000000`, and assembles the five-entry cap `73706779912003/50000000000000`. It packages the bracket against the symmetric witness with width `813546869702243/21075856280504050000000000000 ≈3.86e-14` and improved separation gap `729415891622527797103233/12380445479450000000000000`.
**New on main (width-`1.54e-19` six-entry exponent-three bracket; symmetric five-entry exponent-two classification and width below `2e-15`).**
`Trial/Rules/RoughCapFourSixThreeNearOptimal.lean` certifies the positive scalar bound `316631546558560277/250000000000000000`, packages the six-entry exponent-three cap `191631546558560277/125000000000000000` and the symmetric witness at `r = 17754470370948371/5000000000000000`, giving an exact bracket of width approximately `1.54e-19` (below `10⁻¹⁸`).
`Trial/Rules/RoughCapFourFiveTwoSymmetricMax.lean` classifies the unique symmetric five-entry exponent-two maximizer on `r ≥ 4` via the shifted critical ratio, proves a symmetric value bracket of width below `10⁻¹⁹`, and packages a five-entry exponent-two sharp-constant bracket of width below `2·10⁻¹⁵`.
**New on main (two-person walk lower bound improved; fixed-exponent two-action characterization).**
`Trial/Rules/LedgerTwoPersonWalkEightScaled.lean` rescales the eighth-moment minorant at `a = (11/10)/√n`, proves the finite-horizon correction nonnegative for every `n ≥ 2`, and improves the two-person no-lot policy loss lower bound to `1284200049/8192000000`, strictly above `3/20`.
`Trial/Rules/RoughCapFourTwoActionFixed.lean` defines `fixedPairValueSet s` and proves `sharpMenuConstant 2 s = sSup (fixedPairValueSet s)` for every `s > 1`, with the corresponding two-action `MenuMeanBound` characterization.
**New on main (five-entry exponent-three bracket width below `10⁻¹⁹`).**
`Trial/Rules/RoughCapFourFiveThreeUltra.lean` certifies the positive scalar bound `123706779912001863698/100000000000000000000`, assembles the five-entry cap `36853389956000931849/25000000000000000000`, and packages the bracket against `fiveSymWitnessValue` with width below `10⁻¹⁹`, matching the classified symmetric five-entry maximum.
**New on main (four-entry exponent-two bracket width `≈2.07e-30`).**
`Trial/Rules/RoughCapFourTwoBracketNew.lean` localizes the critical root to the rational interval `[373579391087850/52025983366903, 28577870955224588/3979855084212567]`, proves that the unique maximizer lies inside, defines the reduced critical-value cap `newCapFrac = 248056463731414386767802759573/181139934764770517492044291009` and the endpoint witness `newWitnessFrac`, packages `MenuMeanBound (Fin 4) 4 2 newCap`, the universal and sharp-constant upper bounds, the witness lower bound for every `K ≥ 4`, and the exact bracket of width approximately `2.07e-30`.
**New on main (K=7 exponent-two cap and width-`≈5.58e-17` bracket; three-action exponent-five/six caps; ultra-tight two-action root arithmetic).**
`Trial/Rules/RoughCapFourSevenTwoMerge.lean` proves the parameterized exponent-two negative-coefficient merge and packages the seven-entry cap `1524876071/1000000000`, a symmetric witness lower bound, the bracket of width `73194014262971478450414708692624609219033777130708361/1311490081306799369971257511668242566861660676421782991000000000 ≈5.58e-17`, `MenuMeanBound (Fin 7) 7 2 sevenCap`, and five/six/seven separation statements.
`Trial/Rules/RoughCapFourThreeActionFiveSix.lean` transfers the classified two-level maxima for exponents five and six to near-exact three-action caps (`sixCap = 13245443/10000000`) with brackets and strict improvements over previous caps.
`Trial/Rules/RoughCapFourRootUltra.lean` adds order-eighteen Taylor certificates and ultra-tight rational enclosures for `exp 1`, `yStar`, `yStar/2`, the collapse threshold and the uniform two-action bounds.
**New on main (four-entry exponent-two bracket width `≈3.44e-81`; ultra-tight three-action exponent-five/six brackets).**
`Trial/Rules/RoughCapFourTwoUltra4.lean` brackets the symmetric exponent-two maximizer between consecutive continued-fraction convergents, defines the exact rational cap and witness at the endpoints, packages the `MenuMeanBound (Fin 4) 4 2` bounds, and certifies a value bracket of width approximately `3.44e-81`, below `10⁻⁸⁰`.
`Trial/Rules/RoughCapFourThreeActionUltraFiveSix.lean` sharpens the classified maxima intervals for exponents five and six to width `10⁻⁵⁰`, yielding three-action sharp-constant brackets of width below `10⁻⁴⁰` and improved universal caps.
**New on main (two-action exponent-three bracket width `≈1.73e-12`).**
`Trial/Rules/RoughCapFourTwoActionExpThree.lean` proves the rational formula for `pairU 2 w`, certifies `pairU 2 w ≤ 137039189931/125000000000` on `0 < w ≤ 1` by an exact cubic square decomposition, deduces `pairValue 2 w ≤ 74539189931/62500000000`, and packages the upper bound for `sharpMenuConstant 2 3` together with the rational lower witness at `w = 59080899/156295366`, value `133994144181079118556026080636014085671337/112352093161756908335683368150901528983415`, and exact bracket width `2431917266645928705392996662901906798873/1404401164521961354196042101886269112292687500000000 ≈1.73e-12`.
**New on main (K=8 exponent-two bracket below `10⁻¹⁵`; optimized walk lower bound; six-entry exponent-three symmetric classification).**
`Trial/Rules/RoughCapFourEightTwoMerge.lean` uses the parameterized merge to package the eight-entry exponent-two cap `1952327058793263/1250000000000000`, a symmetric witness, `MenuMeanBound (Fin 8) 8 2 eightCap`, and a bracket of width below `10⁻¹⁵`.
`Trial/Rules/LedgerTwoPersonWalkEightOptimized.lean` optimizes the scale to `219/200`, proves the new walk constant `1643836175452440081/2621440000000000000` and strictly improves the two-person no-lot policy lower bound.
`Trial/Rules/RoughCapFourSixSymmetricThreeUltra.lean` classifies the unique symmetric six-entry exponent-three maximizer on `r ≥ 3`, packages the symmetric value bracket, and tightens the six-entry exponent-three universal cap.
**New on main (two-action exponent-three unique maximizer and bracket below `10⁻¹⁵`; tighter K=8 exponent-two bracket).**
`Trial/Rules/RoughCapFourTwoActionThreeTight.lean` proves the derivative sign classification via the palindromic critical polynomial and the strictly monotone cubic in `y = w + 1/w - 2`, establishes a unique maximizer of `pairValue 2`, and packages explicit rational witness and cap fractions with an exact bracket of width below `10⁻¹⁵`.
`Trial/Rules/RoughCapFourEightTwoMergeTight.lean` packages the K=8 cap `15618616470346097089/10000000000000000000` and matching symmetric witness with bracket width below `10⁻²⁰`.
**Update on `RoughCapFourSixSymmetricThreeUltra.lean`:** it now closes the six-entry exponent-three sharp-constant bracket `[sixSymWitnessValue, sixSymMaxUpperBound]` with width below `10⁻²³`, proves the symmetric maximizer on `r ≥ 3` is unique, and shows the new universal cap lies strictly below the previous near-optimal cap.
**New on main (three-action exponent-four cap tightened to `264091133/200000000`).**
`Trial/Rules/RoughCapThreeFourTighter.lean` certifies the sharper scalar bound `4/(1+2t^4)-3/(1+2t^3) ≤ 11602278325/10000000000` by an exact cubic square decomposition at `a = 465942973009/1000000000000`, and packages the three-action exponent-four cap `264091133/200000000`, `MenuMeanBound (Fin 3) 3 4` / universal / sharp-constant bounds, and the bracket against `witnessValue4` of width below `10⁻⁹` (about `1.05e-10`).
**New on main (two-person walk scale optimized further to `3423/3125`).**
`Trial/Rules/LedgerTwoPersonWalkEight3423.lean` reevaluates the eighth-moment minorant at the closer rational scale `3423/3125`, proves the new walk constant `373765153464505915828250913/596046447753906250000000000` and policy constant, and strictly improves the previous no-lot lower bound.
**New on main (three-action exponent-four bracket below `10⁻³⁸`; nine-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapThreeFourUltra.lean` localizes the unique exponent-four two-level maximizer to a continued-fraction interval of width below `10⁻³⁶`, uses the strictly decreasing reduced value at a critical point for the upper bound and the upper root endpoint for the witness (bracket width below `10⁻³⁸`), then transfers the classified maximum through the normalized positive coefficient, the complementary-region bound `29/25`, the negative-part bound `3/28`, and power-mean/sign-case propagation to package near-exact `MenuMeanBound (Fin 3) 3 4` and sharp-constant bounds.
`Trial/Rules/RoughCapFourNineTwoMerge.lean` extends the general merge to nine entries, certifies the scalar envelope `16/(8+X²)-1/(1+X)` by an exact square-plus-linear certificate, and packages the nine-entry cap with a symmetric witness bracket of width below `10⁻³⁰`.
**New on main (ten-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourTenTwoMerge.lean` certifies the scalar envelope `18/(9+X²)-1/(1+X)` by an exact square-plus-linear certificate and packages the ten-entry exponent-two cap with a matching symmetric witness bracket of width below `10⁻³⁰`.
**New on main (two-action exponent-four bracket width `≈1.56e-10`).**
`Trial/Rules/RoughCapFourTwoActionExpFour.lean` proves the rational formula for `pairU 3 w`, certifies `pairU 3 w ≤ 10980436851/10000000000` by an exact degree-7 cubic-square decomposition at `a = 250725541469/500000000000`, deduces `pairValue 3 w ≤ 5980436851/5000000000`, and packages the `sharpMenuConstant 2 4` upper bound with the rational lower witness at `w = 464363986/926040449` and exact bracket width `36372862220334027720255312310889975453256121650131701478598869/233071304622156770651779308672766666203833674868828079007268595000000000 ≈1.56e-10`.
**New on main (two-action exponent-four unique maximizer and bracket below `10⁻²²`).**
`Trial/Rules/RoughCapFourTwoActionFourTight.lean` derives the palindromic derivative polynomial and the strictly monotone quartic in `y = w + 1/w - 2`, proves a unique maximizer of `pairValue 3`, and packages a rational bracket for `sharpMenuConstant 2 4` of width below `10⁻²²`.
**New on main (two-action exponent-six unique maximizer and bracket below `10⁻¹²`).**
`Trial/Rules/RoughCapFourTwoActionSixTight.lean` proves `pairU 5 w = (1 + 6w^5 - 5w^6)/((1 + w^5)(1 + w^6))`, factors the derivative critical polynomial as `w^6` times a strictly increasing sextic in `y = w + 1/w - 2`, localizes the unique maximizer to an interval of width `10⁻¹⁴`, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 6` with bracket width below `10⁻¹²`.
**New on main (walk scale refined to `118235/107942`).**
`Trial/Rules/LedgerTwoPersonWalkEight118235.lean` evaluates the eighth-moment minorant at the closer continued-fraction scale `118235/107942`, proves the new walk constant `548178363991387105910918012734433437593/874184667987942739871364416445933813760` and policy constant, and strictly improves the previous no-lot lower bound.
**New on main (walk scale refined to `1946702/1777231`).**
`Trial/Rules/LedgerTwoPersonWalkEight1946702.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1946702/1777231`, proves the new walk constant `877942096662978941421320944017453846170044332/1400061678275254147960458533292168121959162775` and policy constant `219485524165744735355330236004363461542511083/1400061678275254147960458533292168121959162775`, and strictly improves the `118235/107942` no-lot lower bound.
**New on main (eleven-entry exponent-two bracket below `10⁻⁴⁰`).**
`Trial/Rules/RoughCapFourElevenTwoMerge.lean` certifies the eleven-entry scalar envelope `20/(10+X²)-1/(1+X)` by an exact square-plus-linear certificate, constructs the symmetric eleven-entry witness, and packages the K=11 cap and sharp-constant bracket of width below `10⁻⁴⁰`.
**New on main (five-action exponent-four cap `8/5`).**
`Trial/Rules/RoughCapFiveFourCap.lean` proves for five-action exponent-four menus the positive coefficient bound `5/4` via the four-ratio power-mean polynomial certificate `20 t^7 + 17 t^4 - 11 t^3 + 1/4`, the universal negative bound `3/28` and the improved two-smaller-entry negative bound `1/10`, locates the sign threshold, and packages `sum_abs_menuCoeff_four_le_eight_fifths`, `menuMeanBound_fin_five_four_eight_fifths`, `universalMenuBound_five_four_eight_fifths` and `sharpMenuConstant_five_four_le_eight_fifths`. The symmetric witness lower bound is supplied by `RoughCapFiveFourSymmetricMax.lean` (see below).
**New on main (twelve-entry exponent-two bracket below `10⁻²⁶`).**
`Trial/Rules/RoughCapFourTwelveTwoMerge.lean` certifies the twelve-entry scalar envelope `22/(11+X²)-1/(1+X)` by an exact square-plus-nonnegative-linear certificate, constructs the symmetric twelve-entry witness, and packages the K=12 cap `20913948305829526116298827/12500000000000000000000000` and sharp-constant bracket of width below `10⁻²⁶`.
**New on main (four-action exponent-four cap `883/625` and first strict 3<4 separation).**
`Trial/Rules/RoughCapFourFourOrdered.lean` splits the at-most-four-action exponent-four coefficients into sign cases, bounds the positive coefficient by `754/625` via the three-ratio power-mean certificate `2262 t^7 + 2629 t^4 - 1746 t^3 + 43`, reuses the universal `3/28` and two-smaller-entry `1/10` negative bounds to obtain the cap `883/625`, gives the symmetric witness at `r = 2267/1000` with value `608715472565278952487923/430912662817900952487923`, bracket width below `1/5000`, and proves `sharpMenuConstant 3 4 < sharpMenuConstant K 4` for `K ≥ 4`.
**New on main (five-action exponent-four symmetric maximum and witness).**
`Trial/Rules/RoughCapFiveFourSymmetricMax.lean` derives the symmetric `(1,r,r,r,r)` exponent-four coefficients, factorizes the derivative critical polynomial `9 r^8 - 16 r^7 - 56 r^4 - 256 r + 144` via a strictly increasing ratio after `r = x + 2` to prove a unique maximizer on `r ≥ 2`, localizes the maximizer to width `10⁻⁸` and brackets its value (`fiveSymFourWitnessValue` to `fiveSymFourMaxUpperBound`) below `10⁻⁸`; it gives the rational milestone `743083/500000 ≤ sharpMenuConstant K 4` for `K ≥ 5` and a bracket against the `8/5` cap.
**New on main (four/five separation at exponent four).**
`Trial/Rules/RoughCapFourSeparateFourFour.lean` combines the four-action cap `883/625` and the five-action milestone `743083/500000` to prove `sharpMenuConstant 4 4 + 7/100 < sharpMenuConstant K 4` for every `K ≥ 5`, hence strict four/five separation at exponent four.
**New on main (two-action exponent-five unique maximizer and bracket below `10⁻¹²`).**
`Trial/Rules/RoughCapFourTwoActionFiveTight.lean` proves `pairU 4 w = (1 + 5w^4 - 4w^5)/((1 + w^4)(1 + w^5))`, factors the derivative critical polynomial as `w^3` times a palindromic degree-ten polynomial and via `y = w + 1/w - 2` into the quintic `16y^5 + 135y^4 + 360y^3 + 300y^2 - 36`, localizes the unique maximizer to an interval of width `10⁻¹⁵`, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 5` with bracket width below `10⁻¹²`.
**New on main (thirteen-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourThirteenTwoMerge.lean` certifies the thirteen-entry scalar envelope `24/(12+X²)-1/(1+X)` by an exact square-plus-nonnegative-linear certificate, constructs the symmetric thirteen-entry witness, and packages the K=13 cap and sharp-constant bracket of width below `10⁻³⁰`.
**New on main (fourteen-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourFourteenTwoMerge.lean` certifies the fourteen-entry scalar envelope `26/(13+X²)-1/(1+X)` by an exact square-plus-nonnegative-linear certificate, constructs the symmetric fourteen-entry witness, and packages the K=14 cap and sharp-constant bracket of width below `10⁻³⁰`.
**New on main (two-action exponent-seven unique maximizer and bracket below `10⁻¹²`).**
`Trial/Rules/RoughCapFourTwoActionSevenTight.lean` proves `pairU 6 w = (1 + 7w^6 - 6w^7)/((1 + w^6)(1 + w^7))`, factors the derivative critical polynomial as `w^5` times a palindromic degree-fourteen polynomial and via `y = w + 1/w - 2` into the septic `36y^7 + 455y^6 + 2184y^5 + 4914y^4 + 5096y^3 + 1911y^2 - 52`, localizes the unique maximizer to width `10⁻¹⁴`, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 7` with bracket width below `10⁻¹²`.
**New on main (symmetric five-action exponent-four value bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFiveFourSymmetricTight.lean` refines the unique critical root of `symValueFiveFour` to an interval of width `10⁻³⁰` around `2.368731198680515808204...`, proves strict sign changes and monotonicity there, and sharpens the symmetric maximizer value bracket to width below `10⁻³⁰`, with strictly improved witness and upper bound over `RoughCapFiveFourSymmetricMax.lean`.
**New on main (three-action exponent-seven cap and bracket width `10⁻⁹`).**
`Trial/Rules/RoughCapThreeSeven.lean` derives the exponent-seven two-level maximizer, proves the critical polynomial is strictly increasing on `[3/2, ∞)` and the reduced value strictly decreasing, localizes the maximum to `[1325335032/1000000000, 1325335033/1000000000]`, and packages `MenuMeanBound (Fin 3) 3 7 (1325335033/1000000000)`, `sharpMenuConstant_three_seven_bracket_explicit`, and the strict bound `sharpMenuConstant 3 7 < 7/5`.
**New on main (six-action exponent-four cap `43/25` and strict 5<6 separation).**
`Trial/Rules/RoughCapSixFourCap.lean` bounds the five-ratio positive scalar by `13/10` via the certificate `325 t^7 + 215 t^4 - 135 t^3 + 3`, combines the ordered sign cases with the negative bounds `3/28` and `9/100` to obtain `MenuMeanBound (Fin 6) 6 4 (43/25)`, and proves the symmetric witness at `r = 27/11` has value `6161023702/3981291587 > 77/50`, yielding `sharpMenuConstant 5 4 < sharpMenuConstant K 4` for every `K ≥ 6` and the bracket `6161023702/3981291587 ≤ sharpMenuConstant 6 4 ≤ 43/25`.
**New on main (four-action exponent-four cap refined to `706309567156737/500000000000000`).**
`Trial/Rules/RoughCapFourFourRefine.lean` sharpens the positive scalar certificate to `1206309567156737/1000000000000000`, refines the symmetric witness to `r = 22669707/10000000` with value `676298272739112642655778795501313163328285277755627/478754857775440299859688213899313163328285277755627`, and gives `sharpMenuConstant_four_four_explicit_bracket` of width below `10⁻¹⁵`.
**New on main (fifteen-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourFifteenTwoMerge.lean` certifies the fifteen-entry scalar envelope `28/(14+X²)-1/(1+X)` by an exact square-plus-nonnegative-linear certificate, constructs the symmetric fifteen-entry witness, and packages the K=15 cap and sharp-constant bracket of width below `10⁻³⁰`.
**New on main (two-action exponent-eight unique maximizer and bracket below `10⁻¹²`).**
`Trial/Rules/RoughCapFourTwoActionEightTight.lean` proves the pairU 7 rational formula, factors the derivative critical polynomial via `y = w + 1/w - 2`, localizes the unique maximizer to an interval of width `10⁻¹⁴`, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 8` with bracket width below `10⁻¹²`.
**New on main (six-action exponent-four symmetric maximum and refined witness).**
`Trial/Rules/RoughCapSixFourSymmetricMax.lean` derives the six-action symmetric exponent-four value and derivative, proves a unique critical root and global maximizer on `r ≥ 2`, localizes the maximizer to an interval of width `10⁻²⁰`, brackets the symmetric maximum within `10⁻²⁰`, and strictly improves the `r = 27/11` witness for `sharpMenuConstant 6 4`.
**New on main (walk scale refined to `6076576/5547577`).**
`Trial/Rules/LedgerTwoPersonWalkEight6076576.lean` evaluates the eighth-moment minorant at the closer continued-fraction scale `6076576/5547577`, proves the walk constant `362146294846457646641527481630402739750525188352/577517755750732796139016528458919690081466461975` and policy constant `90536573711614411660381870407600684937631297088/577517755750732796139016528458919690081466461975`, and strictly improves the `4011639/3662404` no-lot lower bound.
**New on main (three-action exponent-eight cap and bracket width `2·10⁻¹⁴`).**
`Trial/Rules/RoughCapThreeEight.lean` derives the exponent-eight two-level maximizer on `[4/3, ∞)`, proves the unique maximizer and decreasing reduced value, establishes the negative-part bound `(7/8)^15 ≤ 27/200`, and packages `MenuMeanBound (Fin 3) 3 8 (132583122143609/100000000000000)`, `sharpMenuConstant_three_eight_bracket_explicit` with interval `[132583122143607/100000000000000, 132583122143609/100000000000000]`, and `sharpMenuConstant 3 8 < 4/3`.
**New on main (sixteen- and seventeen-entry exponent-two brackets below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourSixteenTwoMerge.lean` certifies the sixteen-entry envelope `30/(15+X²)-1/(1+X)` and packages `MenuMeanBound (Fin 16) 16 2` with a symmetric witness bracket below `10⁻³⁰`; `Trial/Rules/RoughCapSeventeenTwoMerge.lean` does the same for `32/(16+X²)-1/(1+X)` and `Fin 17`, with symmetric witness ratios `15/scalarCenterSixteen` and `16/scalarCenterSeventeen`.
**New on main (two-action exponent-nine unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionNineTight.lean` proves the pairU 8 rational formula, factors the degree-18 critical polynomial into `w^9` times the stated degree-nine shifted polynomial, localizes the unique maximizer to an interval of width below `10⁻²⁰`, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 9` with bracket width below `10⁻²⁰`.
**New on main (three-action exponent-nine cap and bracket width `2·10⁻¹⁴`).**
`Trial/Rules/RoughCapThreeNine.lean` extends the exponent-eight classification to the exponent-nine two-level profile, proves the unique maximizer on `[4/3, ∞)` and decreasing reduced value, establishes the negative-part bound `(8/9)^17 ≤ 27/200`, and packages `MenuMeanBound (Fin 3) 3 9 (132616286271975/100000000000000)`, `sharpMenuConstant_three_nine_bracket_explicit` with interval `[132616286271973/100000000000000, 132616286271975/100000000000000]`, and `sharpMenuConstant 3 9 < 4/3`.
**New on main (six-action exponent-four cap tightened to `169/100`).**
`Trial/Rules/RoughCapSixFourOrdered.lean` proves the five-smaller-entry negative bound `3/40`, the four-negative/two-positive aggregate bound `69/200`, and the ordered sign-case estimate yielding `sum_abs_menuCoeff_four_le_sixAbsCapOrdered`, `MenuMeanBound (Fin 6) 6 4 (169/100)`, and `sharpMenuConstant_six_four_lt_43_25`.
**New on main (eighteen-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourEighteenTwoMerge.lean` certifies the eighteen-entry envelope `34/(17+X²)-1/(1+X)`, constructs the symmetric eighteen-entry witness, and packages `MenuMeanBound (Fin 18) 18 2` with a bracket below `10⁻³⁰`.
**New on main (two-action exponent-ten unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionTenTight.lean` proves the pairU 9 rational formula, factors the derivative critical polynomial into `w^10` times the stated degree-ten shifted polynomial, localizes the unique maximizer to an interval of width below `10⁻²⁰`, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 10` with bracket width below `10⁻²⁰`.
**New on main (first four-action exponent-five cap `71/50`).**
`Trial/Rules/RoughCapFourFourFiveCap.lean` proves the three-ratio positive scalar certificate `121/100`, the universal exponent-five negative bound `1/10`, and the ordered sign-case estimate giving `sum_abs_menuCoeff_five_le_absCap`, `MenuMeanBound (Fin 4) 4 5 (71/50)`, `UniversalMenuBound 4 5 (71/50)`, and `sharpMenuConstant 4 5 < cardFactor 4 5`. A symmetric exponent-five witness remains to be added.
**New on main (walk scale refined to `16164791/14757558`).**
`Trial/Rules/LedgerTwoPersonWalkEight16164791.lean` evaluates the eighth-moment minorant at the closer continued-fraction scale `16164791/14757558`, proves the walk constant `815715861148614189406040524053740832125075972540994467/1300828974822333552889382687724257757609145264875110400` and policy constant `815715861148614189406040524053740832125075972540994467/5203315899289334211557530750897031030436581059500441600`, and strictly improves the `6076576/5547577` no-lot lower bound.
**New on main (five-action exponent-four cap tightened to `3/2`).**
`Trial/Rules/RoughCapFiveFourThreeHalves.lean` proves ordered negative-entry bounds `9/100`, `83/1000`, and `77/1000` for two, three, and four smaller entries, sums the p=2/n=3 case to at most `1/4`, and packages `MenuMeanBound (Fin 5) 5 4 (3/2)`, `UniversalMenuBound 5 4 (3/2)`, and a bracket against `fiveSymFourWitnessValue` of width below `1/50`; this strictly improves the `77/50` cap.
**New on main (four-action exponent-five symmetric witness and bracket).**
`Trial/Rules/RoughCapFourFourFiveSymmetric.lean` derives the symmetric `(1,r,r,r)` exponent-five coefficients, proves `symValue` at `r = 1887/1000` equals `66444817211904072064391723303/46907293665085520064391723303`, gives a positive rational lower bound for `sharpMenuConstant K 5` for every `K ≥ 4`, and brackets `sharpMenuConstant 4 5` against the `71/50` cap with width below `7/2000`.
**New on main (nineteen-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourNineteenTwoMerge.lean` certifies the nineteen-entry envelope `36/(18+X²)-1/(1+X)`, constructs the symmetric nineteen-entry witness, and packages `MenuMeanBound (Fin 19) 19 2` with a bracket below `10⁻³⁰`.
**New on main (two-action exponent-eleven unique maximizer and bracket below `10⁻¹⁴`).**
`Trial/Rules/RoughCapFourTwoActionElevenTight.lean` proves the pairU 10 rational formula, factors the derivative critical polynomial into `w^11` times the stated shifted polynomial, localizes the unique maximizer, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 11` with bracket width below `10⁻¹⁴`.
**New on main (walk scale refined to `38406158/35062693`).**
`Trial/Rules/LedgerTwoPersonWalkEight38406158.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `38406158/35062693`, proves the walk constant `1021352362568022875364600589443302146911592659259503429/1628759240823040444617609757179449842127640075842313925` and policy constant `1021352362568022875364600589443302146911592659259503429/6515036963292161778470439028717799368510560303369255700`, and strictly improves the `16164791/14757558` no-lot lower bound.
**New on main (six-action exponent-four cap tightened to `33/20`).**
`Trial/Rules/RoughCapSixFourThirtyThreeTwentieth.lean` combines the five-smaller negative bound `3/40` with ordered bounds `77/1000`, `83/1000`, and `9/100` to bound the four-negative/two-positive case by `13/40`, yielding `MenuMeanBound (Fin 6) 6 4 (33/20)`, `UniversalMenuBound 6 4 (33/20)`, and `sharpMenuConstant_six_four_lt_169_100`.
**New on main (three-action exponent-ten cap and bracket width `2·10⁻¹⁴`).**
`Trial/Rules/RoughCapThreeTen.lean` derives the exponent-ten two-level classification, proves the negative coefficient bound `(9/10)^19 ≤ 17/125` (and shows it exceeds `27/200`), proves a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 10 (132639541686272/100000000000000)`, `sharpMenuConstant_three_ten_bracket_explicit` with interval `[132639541686270/100000000000000, 132639541686272/100000000000000]`, and `sharpMenuConstant 3 10 < 4/3`.
**New on main (twenty-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourTwentyTwoMerge.lean` certifies the twenty-entry envelope `38/(19+X²)-1/(1+X)`, constructs the symmetric twenty-entry witness, and packages `MenuMeanBound (Fin 20) 20 2` with a bracket below `10⁻³⁰`.
**New on main (two-action exponent-twelve unique maximizer and bracket below `10⁻¹⁴`).**
`Trial/Rules/RoughCapFourTwoActionTwelveTight.lean` proves the pairU 11 rational formula, factors the derivative critical polynomial into `w^12` times the stated shifted polynomial, localizes the unique maximizer, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 12` with bracket width below `10⁻¹⁴`.
**New on main (six-action exponent-four cap tightened to `411/250`).**
`Trial/Rules/RoughCapSixFourCap411250.lean` proves the improved five-smaller negative bound `9/125` and the aggregate bound `161/500` for the four-negative/two-positive case, yielding `MenuMeanBound (Fin 6) 6 4 (411/250)`, `UniversalMenuBound 6 4 (411/250)`, and `sharpMenuConstant_six_four_lt_33_20`.
**New on main (four-action exponent-five cap refined to `1417/1000`).**
`Trial/Rules/RoughCapFourFourFiveRefined.lean` sharpens the positive scalar cap to `2417/2000`, propagates it through the ordered sign cases to the absolute cap `1417/1000`, and gives the refined bracket against `witnessValue` with width below `1/1000`.
**New on main (walk scale refined to `54570949/49820251`).**
`Trial/Rules/LedgerTwoPersonWalkEight54570949.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `54570949/49820251`, proves the walk constant `12229256357327748368229040495888359019383638463870704208807/19502098424004865061817954474627810774084123092817388825600` and policy constant `12229256357327748368229040495888359019383638463870704208807/78008393696019460247271817898511243096336492371269555302400`, and strictly improves the `38406158/35062693` no-lot lower bound.
**New on main (first five-action exponent-five cap `8/5`).**
`Trial/Rules/RoughCapFiveFiveEightFifths.lean` proves the four-ratio positive scalar certificate `3 - 148 t^4 + 212 t^5 + 208 t^9 ≥ 0`, giving positive cap `13/10`, combines it with the universal negative cap `1/10` to obtain `MenuMeanBound (Fin 5) 5 5 (8/5)` and `UniversalMenuBound 5 5 (8/5)`, and packages a bracket against the existing exponent-five lower witness `646771187982277/488804488366149` of width below `3/10`.
**New on main (three-action exponent-eleven cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeEleven.lean` classifies the exponent-eleven two-level profile, proves the negative bound `(10/11)^21 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 11 (1326564757240972/1000000000000000)`, `sharpMenuConstant_three_eleven_bracket_explicit` with interval `[1326564757240971/1000000000000000, 1326564757240972/1000000000000000]`, and `sharpMenuConstant 3 11 < 4/3`.
**New on main (twenty-one-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourTwentyOneTwoMerge.lean` certifies the twenty-one-entry envelope `40/(20+X²)-1/(1+X)`, constructs the symmetric twenty-one-entry witness, and packages `MenuMeanBound (Fin 21) 21 2` with a bracket below `10⁻³⁰`.
**New on main (two-action exponent-thirteen unique maximizer and bracket below `10⁻¹⁴`).**
`Trial/Rules/RoughCapFourTwoActionThirteenTight.lean` proves the pairU 12 rational formula, factors the derivative critical polynomial, localizes the unique maximizer, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 13` with bracket width below `10⁻¹⁴`.
**New on main (six-action exponent-four cap tightened to `8219/5000`).**
`Trial/Rules/RoughCapSixFourCap8219.lean` sharpens the five-smaller negative bound to `719/10000` and the four-negative/two-positive aggregate bound to `3219/10000`, yielding `MenuMeanBound (Fin 6) 6 4 (8219/5000)`, `UniversalMenuBound 6 4 (8219/5000)`, and `sharpMenuConstant_six_four_lt_411_250`.
**New on main (three-action exponent-twelve cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwelve.lean` extends the classification to exponent twelve, proves `(11/12)^23 ≤ 17/125`, uniqueness of the maximizer, and packages `MenuMeanBound (Fin 3) 3 12 (1326691878818528/1000000000000000)`, `sharpMenuConstant_three_twelve_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 12 < 4/3`.
**New on main (five-action exponent-five cap tightened to `151/100`).**
`Trial/Rules/RoughCapFiveFiveRefined.lean` sharpens the four-ratio positive scalar bound to `5/4` (`orderedNormFiveFour_le_five_quarters`), proves ordered negative-mass bounds for one/two/three smaller entries and the aggregate bound `255/1000`, yielding `MenuMeanBound (Fin 5) 5 5 (151/100)`, `UniversalMenuBound 5 5 (151/100)`, and `sharpMenuConstant_five_five_lt_eight_fifths`.
**New on main (five-action exponent-five cap tightened to `3771/2500`).**
`Trial/Rules/RoughCapFiveFiveTightened.lean` strengthens the ordered three-entry negative mass to `1271/5000`, yielding `MenuMeanBound (Fin 5) 5 5 (3771/2500)`, `UniversalMenuBound 5 5 (3771/2500)`, `sharpMenuConstant_five_five_lt_151_100`, and a bracket against the existing lower witness of width below `1/5`.
**New on main (twenty-two-entry exponent-two bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourK22TwoMerge.lean` certifies the twenty-two-entry envelope `42/(21+X²)-1/(1+X)`, constructs the symmetric twenty-two-entry witness, and packages `MenuMeanBound (Fin 22) 22 2` with a bracket below `10⁻³⁰`.
**New on main (two-action exponent-fourteen unique maximizer and bracket below `10⁻¹⁹`).**
`Trial/Rules/RoughCapFourTwoActionFourteenTight.lean` proves the pairU 13 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 14` with bracket width below `10⁻¹⁹`.
**New on main (first four-action exponent-six cap `77/50`).**
`Trial/Rules/RoughCapFourFourSixCap.lean` proves the exponent-six positive scalar cap `127/100`, universal negative bound `27/200`, packages `MenuMeanBound (Fin 4) 4 6 (77/50)`, `UniversalMenuBound 4 6 (77/50)`, and `sign_case_cap_certificate`; no symmetric exponent-six witness yet.
**New on main (four-action exponent-six cap tightened to `38459/25000`).**
`Trial/Rules/RoughCapFourFourSixGlobalMajorantM8.lean` proves the positive scalar cap `5/4` and negative cap `13459/100000`, yielding `MenuMeanBound (Fin 4) 4 6 (38459/25000)`, `UniversalMenuBound 4 6 (38459/25000)`, `sharpMenuConstant_four_six_lt_77_50_m8`, and an improved bracket against the symmetric witness.
**New on main (four-action exponent-six cap tightened to `139527389/90699264`).**
`Trial/Rules/RoughCapFourFourSixExactNegativeM8.lean` replaces the negative bound by exact `(5/6)^11`, yielding `MenuMeanBound (Fin 4) 4 6 (139527389/90699264)`, `UniversalMenuBound 4 6 (139527389/90699264)`, `sharpMenuConstant_four_six_lt_38459_25000`, and a symmetric-witness bracket.
**New on main (four-action exponent-six cap tightened to `3/2`).**
`Trial/Rules/RoughCapFourFourSixJointNegativeM8.lean` retains both the selected negative entry and the minimum entry in the sixth-power normalizer, proving the universal negative-part bound `1/8`; combined with positive cap `5/4` this yields `MenuMeanBound (Fin 4) 4 6 (3/2)`, `UniversalMenuBound 4 6 (3/2)`, and `sharpMenuConstant_four_six_lt_139527389_90699264`.
**New on main (four-action exponent-six cap tightened to `29/20`).**
`Trial/Rules/RoughCapFourFourSixTightenM6.lean` sharpens the scalar bounds to positive `2419/2000`, single-negative `487/4000`, and two-negative joint `9/40`, yielding `MenuMeanBound (Fin 4) 4 6 (29/20)`, `UniversalMenuBound 4 6 (29/20)`, and `sharpMenuConstant_four_six_lt_three_halves_m6`.
**New on main (four-action exponent-six cap tightened to `7241/5000`).**
`Trial/Rules/RoughCapFourFourSixNextM2.lean` sharpens the two-negative joint ratio to `2241/10000`, yielding `MenuMeanBound (Fin 4) 4 6 (7241/5000)`, `UniversalMenuBound 4 6 (7241/5000)`, and `sharpMenuConstant_four_six_lt_29_20_next`.
**New on main (four-action exponent-six cap tightened to `362043/250000`).**
`Trial/Rules/RoughCapFourFourSixJointTightenM7.lean` sharpens the two-negative joint ratio to `112043/500000`, yielding `MenuMeanBound (Fin 4) 4 6 (362043/250000)`, `UniversalMenuBound 4 6 (362043/250000)`, and `sharpMenuConstant_four_six_lt_7241_5000_jointM7`.
**New on main (four-action exponent-six cap tightened to `36204299/25000000`).**
`Trial/Rules/RoughCapFourFourSixJointTightenM15.lean` sharpens the two-negative joint ratio to `11204299/50000000`, yielding `MenuMeanBound (Fin 4) 4 6 (36204299/25000000)`, `UniversalMenuBound 4 6 (36204299/25000000)`, `sharpMenuConstant_four_six_lt_362043_250000_jointM15`, and a symmetric-witness bracket.
**New on main (four-action exponent-six cap tightened to `36204298/25000000`).**
`Trial/Rules/RoughCapFourFourSixJointTightenM9.lean` sharpens the two-negative joint ratio to `11204298/50000000`, yielding `MenuMeanBound (Fin 4) 4 6 (36204298/25000000)`, `UniversalMenuBound 4 6 (36204298/25000000)`, `sharpMenuConstant_four_six_lt_362043_250000_jointM9`, and a symmetric-witness bracket.
**New on main (four-action exponent-six cap tightened to `7240859531/5000000000`).**
`Trial/Rules/RoughCapFourFourSixJointRefineM6.lean` sharpens the two-negative joint ratio to `2240859531/10000000000`, yielding `MenuMeanBound (Fin 4) 4 6 (7240859531/5000000000)`, `UniversalMenuBound 4 6 (7240859531/5000000000)`, and `sharpMenuConstant_four_six_lt_144817191_100000000_refineM6`.
**New on main (four-action exponent-six cap tightened to `28963438123/20000000000`).**
`Trial/Rules/RoughCapFourFourSixJointRefineNext.lean` sharpens the two-negative joint ratio to `8963438123/40000000000`, yielding `MenuMeanBound (Fin 4) 4 6 (28963438123/20000000000)`, `UniversalMenuBound 4 6 (28963438123/20000000000)`, and `sharpMenuConstant_four_six_lt_absCapRefineM6_refineNext`.
**New on main (four-action exponent-six cap tightened to `72408595307499/50000000000000`).**
`Trial/Rules/RoughCapFourFourSixJointRefineNextM1.lean` sharpens the two-negative joint ratio to `22408595307499/100000000000000`, yielding `MenuMeanBound (Fin 4) 4 6 (72408595307499/50000000000000)`, `UniversalMenuBound 4 6 (72408595307499/50000000000000)`, and `sharpMenuConstant_four_six_lt_absCapRefineNext_tightenM1`.
**New on main (four-action exponent-six cap tightened to `144817190614997/100000000000000`).**
`Trial/Rules/RoughCapFourFourSixJointRefineNextM8.lean` sharpens the two-negative joint ratio to `44817190614997/200000000000000`, yielding `MenuMeanBound (Fin 4) 4 6 (144817190614997/100000000000000)`, `UniversalMenuBound 4 6 (144817190614997/100000000000000)`, and `sharpMenuConstant_four_six_lt_absCapTightenM1_tightenM8`.
**New on main (four-action exponent-six cap tightened to `1448171906149957/1000000000000000`).**
`Trial/Rules/RoughCapFourFourSixJointRefineTightenM5.lean` sharpens the two-negative joint ratio to `448171906149957/2000000000000000`, yielding `MenuMeanBound (Fin 4) 4 6 (1448171906149957/1000000000000000)`, `UniversalMenuBound 4 6 (1448171906149957/1000000000000000)`, and `sharpMenuConstant_four_six_lt_absCapTightenM8_tightenM5`.
**New on main (four-action exponent-six cap tightened to `3620429765374891/2500000000000000`).**
`Trial/Rules/RoughCapFourFourSixExactScalarM8.lean` sharpens the two-negative joint ratio to `1120429765374891/5000000000000000`, yielding `MenuMeanBound (Fin 4) 4 6 (3620429765374891/2500000000000000)`, `UniversalMenuBound 4 6 (3620429765374891/2500000000000000)`, and `sharpMenuConstant_four_six_lt_absCapTightenM5_exactM8`.
**New on main (four-action exponent-six cap tightened to `3055798912369637735868320578076800402671219437467/2110107853489331409116070202397253891198472095897`).**
`Trial/Rules/RoughCapFourFourSixCentredScalarM8.lean` centres the scalar certificate at `z₀ = 3710536259/2483990077` with `a = 5/(6 z₀^5)`, yielding `MenuMeanBound (Fin 4) 4 6` with that cap, `UniversalMenuBound 4 6`, and `sharpMenuConstant_four_six_lt_absCapExactM8_centredM8`.
**New on main (four-action exponent-six cap tightened to `3008668655327499032977868366225795773018695859450203151/2077563197124993384625301805448999794302196239459970000`).**
`Trial/Rules/RoughCapFourFourSixTighterM2.lean` refines the two-negative joint scalar certificate using the rational point `z₁ = 92915163990/62201344831` with `a = 5/(6 z₁^5)`, yielding `MenuMeanBound (Fin 4) 4 6` with that absolute cap, `UniversalMenuBound 4 6`, and a rational bracket of width about `2.97e-26` against `shortWitnessLower`.
**New on main (four-action exponent-six cap tightened to `2100366041936350843164844675188573794693132308971609917/1450356848532083544909783015535170900165828476816178512`).**
`Trial/Rules/RoughCapFourFourSixCF18M9.lean` uses the rational tangency point `z₁ = 78073018954/52265384523` with `a = 5/(6 z₁^5)` and an exact square-plus-positive-constant decomposition on `z ≥ 6/5`, yielding `MenuMeanBound (Fin 4) 4 6` with that absolute cap, `UniversalMenuBound 4 6`, and a rational bracket against `shortWitnessLower` of width about `2.97e-26`.
**New on main (four-action exponent-six cap tightened to `3620387/2500000`).**
`Trial/Rules/RoughCapFourFourSixFourthEntryM9.lean` retains the fourth nonnegative entry in the two-negative/two-positive case: its minimum-scaled ratio is below `5`, so its contribution to the sixth-power denominator is at least `1/5^6`. Combining with the CF18 tangent-bound numerator lowers the four-action exponent-six cap to `3620387/2500000`, strictly below `2100366041936350843164844675188573794693132308971609917/1450356848532083544909783015535170900165828476816178512` by about `1.71e-5`, and packages `MenuMeanBound (Fin 4) 4 6 (3620387/2500000)`.
**New on main (four-action exponent-six cap tightened to `72407737/50000000`).**
`Trial/Rules/RoughCapFourFourSixDenominatorRebalanceM9.lean` rebalances the fourth-entry denominator certificate, lowering the two-negative cap to `22407737/100000000` and the absolute cap to `72407737/50000000`, strictly below `3620387/2500000` by `3/50000000`, and packaging `MenuMeanBound (Fin 4) 4 6 (72407737/50000000)`.
**New on main (four-action exponent-six cap tightened to `72407736463/50000000000`).**
`Trial/Rules/RoughCapFourFourSixThresholdM10.lean` further rebalances the fourth-entry denominator certificate, lowering the two-negative cap to `22407736463/100000000` and the absolute cap to `72407736463/50000000000`, strictly below `72407737/50000000` by `537/50000000000`, and packaging `MenuMeanBound (Fin 4) 4 6 (72407736463/50000000000)`.
**New on main (four-action exponent-six cap tightened to `28963/20000`).**
`Trial/Rules/RoughCapFourFourSixRatio2405M10.lean` retains the sharp fourth-entry ratio bound `24/5`, so its contribution to the sixth-power denominator is at least `1/(24/5)^6`, lowering the two-negative cap to `8963/40000` and the absolute cap to `28963/20000`, strictly below ThresholdM10, and packaging `MenuMeanBound (Fin 4) 4 6 (28963/20000)`.
**New on main (four-action exponent-six cap tightened to `72407499/50000000`).**
`Trial/Rules/RoughCapFourFourSixRatio2405TightenM9.lean` further rebalances the sharp `24/5` fourth-entry denominator estimate, lowering the two-negative cap to `22407499/100000000` and the absolute cap to `72407499/50000000`, strictly below `28963/20000` by `1/50000000`, and packaging `MenuMeanBound (Fin 4) 4 6 (72407499/50000000)`.
**New on main (four-action exponent-six cap tightened to `716363/500000`).**
`Trial/Rules/RoughCapFourFourSixFourthRatioM6.lean` sharpens the fourth nonnegative ratio bound in the two-negative/two-positive case to `8/5`, increasing the denominator contribution to `1/(8/5)^6`, lowering the two-negative cap to `216363/1000000` and the absolute cap to `716363/500000`, strictly below `72407499/50000000` by `771199/50000000`, and packaging `MenuMeanBound (Fin 4) 4 6 (716363/500000)`.
**New on main (four-action exponent-six cap tightened to `3581813601/2500000000`).**
`Trial/Rules/RoughCapFourFourSixFourthRatioRebalanceM7.lean` rebalances the fourth-entry denominator inequality to lower the two-negative cap to `1081813601/5000000000` and the absolute cap to `3581813601/2500000000`, strictly below `716363/500000`, and packages `MenuMeanBound (Fin 4) 4 6 (3581813601/2500000000)`.
**New on main (four-action exponent-six cap tightened to `35818136009/25000000000`).**
`Trial/Rules/RoughCapFourFourSixFourthRatioRebalanceM7Tighten.lean` lowers the two-negative scalar cap to `10818136009/50000000000` and the absolute cap to `35818136009/25000000000`, strictly below `3581813601/2500000000` by `1/25000000000`, and packages `MenuMeanBound (Fin 4) 4 6 (35818136009/25000000000)`.
**New on main (four-action exponent-six cap tightened to `143272544031/100000000000`).**
`Trial/Rules/RoughCapFourFourSixFourthRatioPrecisionM8.lean` refines the rational rounding to lower the two-negative cap to `43272544031/200000000000` and the absolute cap to `143272544031/100000000000`, strictly below `35818136009/25000000000` by `1/20000000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `1432725440309035667/1000000000000000000`).**
`Trial/Rules/RoughCapFourFourSixFourthRatioPrecisionTightenM9.lean` lowers the two-negative scalar cap to `432725440309035667/2000000000000000000`, giving absolute cap `1432725440309035667/1000000000000000000`, strictly below PrecisionM8 by `964333/1000000000000000000`, and packages `MenuMeanBound (Fin 4) 4 6` with bracket.
**New on main (four-action exponent-six cap tightened to `107/75`).**
`Trial/Rules/RoughCapFourFourSixSharpScalarM2.lean` replaces the CF18 tangent majorant and denominator maximum with a direct one-variable tangent majorant at `z₀ = 932/625`, yielding two-negative ratio bound `16/75` and absolute cap `107/75`, strictly below PrecisionTightenM9 by `18176320927107001/3000000000000000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `2139997/1500000`).**
`Trial/Rules/RoughCapFourFourSixPerturbM9.lean` perturbs the SharpScalarM2 tangent constants by `1/1000000` in opposite directions, yielding two-negative cap `639997/3000000` and absolute cap `2139997/1500000`, strictly below `107/75` by `1/500000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `42799661/30000000`).**
`Trial/Rules/RoughCapFourFourSixPerturbTightenM10.lean` sharpens the perturbation to `113/20000000`, yielding two-negative cap `12799661/60000000` and absolute cap `42799661/30000000`, strictly below PerturbM9 by `93/10000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `35665969/25000000`).**
`Trial/Rules/RoughCapFourFourSixPerturbOptimalM4.lean` optimizes the separable polynomial at `t0 = 25/(6*(6+B))` with `B = 10665969/50000000`, yielding two-negative cap `10665969/50000000` and absolute cap `35665969/25000000`, strictly below PerturbTightenM10 by `2491/150000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `7133193737/5000000000`).**
`Trial/Rules/RoughCapFourFourSixPerturbRootM10.lean` replaces `B` by the rounded-up root approximation `2133193737/10000000000`, yielding two-negative cap `2133193737/10000000000` and absolute cap `7133193737/5000000000`, strictly below PerturbOptimalM4 by `63/5000000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `7133193736887240176796481136082571422737/5000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourSixPerturbRootPrecisionM7.lean` replaces `B` by the closer rational `2133193736887240176796481136082571422737/10^40`, yielding absolute cap `7133193736887240176796481136082571422737/5000000000000000000000000000000000000000`, strictly below PerturbRootM10 by `112759823203518863917428577263/5000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `889/625`).**
`Trial/Rules/RoughCapFourFourSixRatio31TwentyM7.lean` strengthens the fourth-entry ratio from `8/5` to `31/20` and uses the separable scalar certificate at `B=132/625`, `t0=25/(6*(6+B))`, yielding two-negative cap `132/625` and absolute cap `889/625`, strictly below PerturbRootPrecisionM7 by `21193736887240176796481136082571422737/5000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `142239/100000`).**
`Trial/Rules/RoughCapFourFourSixRatio42239M7.lean` replaces the two-negative scalar parameter by `B=42239/200000` with positive exact certificate remainder, yielding two-negative cap `42239/200000` and absolute cap `142239/100000`, strictly below Ratio31TwentyM7 by `1/100000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `17779799964947/12500000000000`).**
`Trial/Rules/RoughCapFourFourSixRatio422384PrecisionM7.lean` replaces the two-negative scalar parameter by `B=5279799964947/25000000000000` with positive exact certificate remainder, yielding two-negative cap `5279799964947/25000000000000` and absolute cap `17779799964947/12500000000000`, strictly below Ratio42239M7 by `75035053/12500000000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `142077/100000`).**
`Trial/Rules/RoughCapFourFourSixRatio7667M7.lean` strengthens the fourth-entry ratio bound to `7667/5000`, replaces the two-negative scalar parameter by `B=42077/200000` with positive exact certificate remainder, yielding two-negative cap `42077/200000` and absolute cap `142077/100000`, strictly below Ratio422384PrecisionM7 by `20174964947/12500000000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `14197/10000`).**
`Trial/Rules/RoughCapFourFourSixRatio3807BootstrapM9.lean` bootstraps the fourth-entry ratio bound to `3807/2500`, replaces the two-negative scalar parameter by `B=4197/20000` with positive exact certificate remainder, yielding two-negative cap `4197/20000` and absolute cap `14197/10000`, strictly below Ratio7667M7 by `107/100000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `3549201/2500000`).**
`Trial/Rules/RoughCapFourFourSixRatio3807ExactTightenM8.lean` reuses the ratio bound `3807/2500` and sets `B=1049201/5000000` with positive exact scalar-certificate remainder, yielding two-negative cap `1049201/5000000` and absolute cap `3549201/2500000`, strictly below Ratio3807BootstrapM9 by `49/2500000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `709840159/500000000`).**
`Trial/Rules/RoughCapFourFourSixScalarSlackM10.lean` reuses the ratio bound `3807/2500` and sets `B=209840159/1000000000` with positive exact scalar-certificate remainder, yielding two-negative cap `209840159/1000000000` and absolute cap `709840159/500000000`, strictly below Ratio3807ExactTightenM8 by `41/500000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `2839/2000`).**
`Trial/Rules/RoughCapFourFourSixBootstrapM10.lean` bootstraps the fourth-entry ratio bound to `1521/1000`, sets `B=839/4000` with positive exact scalar-certificate remainder, yielding two-negative cap `839/4000` and absolute cap `2839/2000`, strictly below ScalarSlackM10 by `90159/500000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `709749/500000`).**
`Trial/Rules/RoughCapFourFourSixScalarRebalanceM11.lean` keeps the ratio bound `1521/1000` and rebalances `B=209749/1000000` with positive exact scalar-certificate remainder, yielding two-negative cap `209749/1000000` and absolute cap `709749/500000`, strictly below BootstrapM10 by `1/500000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `7093/5000`).**
`Trial/Rules/RoughCapFourFourSixRatioHalfScalarM12.lean` lowers the fourth-entry ratio bound to `3/2`, certifies the two-negative branch cap `3543/2500` from `B=1043/5000`, certifies the equalized positive scalar `12093/10000`, and yields absolute cap `7093/5000`, strictly below ScalarRebalanceM11 by `449/500000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `2837/2000`).**
`Trial/Rules/RoughCapFourFourSixShiftedCertificateM9.lean` proves equalized positive scalar `4837/4000` via shift `148823/250000` and yields absolute cap `2837/2000`, strictly below RatioHalfScalarM12 by `1/10000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `141849/100000`).**
`Trial/Rules/RoughCapFourFourSixStrictM7.lean` proves one-nonnegative scalar cap `241849/200000` and yields absolute cap `141849/100000`, strictly below ShiftedCertificateM9 by `1/100000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `7092449/5000000`).**
`Trial/Rules/RoughCapFourFourSixStrictM8.lean` proves positive scalar cap `12092449/10000000` via shifted certificate and yields absolute cap `7092449/5000000`, strictly below StrictM7 by `1/5000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (four-action exponent-six cap tightened to `70924423/50000000`).**
`Trial/Rules/RoughCapFourFourSixStrictM12.lean` proves positive scalar cap `120924423/100000000` via shifted certificate and yields absolute cap `70924423/50000000`, strictly below StrictM8 by `67/50000000`, with `MenuMeanBound (Fin 4) 4 6` and bracket packaged.
**New on main (walk scale refined to `1238967036/1131108215`).**
`Trial/Rules/LedgerTwoPersonWalkEight1238967036.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1238967036/1131108215`, proves the walk constant `297082997292268738055484645531663879737252712153309307005552276/473760765495818237113845669028935937883381394142860404686046875` and policy constant `74270749323067184513871161382915969934313178038327326751388069/473760765495818237113845669028935937883381394142860404686046875`, and strictly improves the `1184396087/1081287964` no-lot lower bound.
**New on main (twenty-four-entry exponent-two bracket below `10⁻³⁴`).**
`Trial/Rules/RoughCapFourK24TwoMerge.lean` certifies the twenty-four-entry envelope `46/(23+X²)-1/(1+X)`, constructs the symmetric twenty-four-entry witness, and packages `MenuMeanBound (Fin 24) 24 2` with a bracket below `10⁻³⁴`.
**New on main (two-action exponent-fifteen unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionFifteenTight.lean` proves the pairU 14 rational formula, critical polynomial classification, unique maximizer, and packages exact rational witness and cap fractions for `sharpMenuConstant 2 15` with bracket width below `10⁻²⁰`.
**New on main (four-action exponent-five cap refined to `35413/25000`).**
`Trial/Rules/RoughCapFourFourFiveTighter.lean` sharpens the positive scalar bound to `60413/50000`, propagates it through the sign cases to the absolute cap `35413/25000`, and gives a bracket against `FourFourFiveSymmetricM3.witnessValue` of width below `1/100000`.
**New on main (symmetric four-action exponent-six witness).**
`Trial/Rules/RoughCapFourFourSixSymmetric.lean` derives the exponent-six symmetric coefficients, proves the sign regime for `r ≥ 3/2`, evaluates the rational witness value `141068986612643040711592106370696310770305063201747424042081607014552377620393820780572565838451/99450219405039882027738285971048048051504172257718097870206607014552377620393820780572565838451`, and packages a bracket against `77/50` of width below `0.1215116`.
**New on main (symmetric four-action exponent-six maximum classified).**
`Trial/Rules/RoughCapFourFourSixSymmetricMax.lean` derives the critical polynomial `25r^12-36r^11-66r^6-324r+225`, proves its shifted ratio strictly increasing, locates the unique symmetric maximizer on `r ≥ 3/2`, gives a value bracket of width below `10⁻²⁰`, and improves the lower witness so the bracket against `77/50` has width below `0.1215116`.
**New on main (walk scale refined to `2423363123/2212396179`).**
`Trial/Rules/LedgerTwoPersonWalkEight2423363123.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `2423363123/2212396179`, proves the walk constant `198326009621969871165013748332257737817420859053509687434828052172077/316272162973362603718360176720398471560616413184434295263884986342400` and policy constant `198326009621969871165013748332257737817420859053509687434828052172077/1265088651893450414873440706881593886242465652737737181055539945369600`, and strictly improves the `1238967036/1131108215` no-lot lower bound.
**New on main (twenty-five-entry exponent-two bracket below `10⁻³⁴`).**
`Trial/Rules/RoughCapFourK25TwoMerge.lean` certifies the twenty-five-entry envelope `48/(24+X²)-1/(1+X)`, constructs the symmetric twenty-five-entry witness, and packages `MenuMeanBound (Fin 25) 25 2` with a bracket below `10⁻³⁴`.
**New on main (two-action exponent-sixteen unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixteenTight.lean` proves the pairU 15 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 16` with bracket width below `10⁻²⁰`.
**New on main (three-action exponent-fifteen cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeFifteen.lean` extends the classification to exponent fifteen, proves `(14/15)^29 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 15 (1326928226642521/1000000000000000)`, `sharpMenuConstant_three_fifteen_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 15 < 4/3`.
**New on main (four-action exponent-five cap refined to `14165137/10000000`).**
`Trial/Rules/RoughCapFourFourFivePositiveRefined.lean` sharpens the positive scalar certificate to `24165137/20000000`, propagates it to the absolute cap `14165137/10000000`, and gives a bracket against `FourFourFiveSymmetricM3.witnessValue` of width below `1/5000000`.
**New on main (four-action exponent-five cap refined to `35412841/25000000`).**
`Trial/Rules/RoughCapFourFourFiveNextM11.lean` sharpens the positive scalar certificate to `60412841/50000000`, propagates it through all sign cases to the absolute cap `35412841/25000000`, and improves the bracket against the symmetric witness by `3/50000000`.
**New on main (four-action exponent-five cap refined to `354128409/250000000`).**
`Trial/Rules/RoughCapFourFourFiveStandaloneM8.lean` sharpens the positive scalar certificate to `604128409/500000000`, propagates it through all sign cases to the absolute cap `354128409/250000000`, and improves the bracket against the symmetric witness by `1/250000000`.
**New on main (four-action exponent-five cap refined to `44266051/31250000`).**
`Trial/Rules/RoughCapFourFourFiveTighterM8.lean` sharpens the positive scalar certificate to `75516051/62500000`, propagates it through all sign cases to the absolute cap `44266051/31250000`, and improves the bracket against the symmetric witness by `1/250000000`.
**New on main (four-action exponent-five cap refined to `20055/14158`).**
`Trial/Rules/RoughCapFourFourFiveTighterM9.lean` sharpens the positive scalar certificate to `34213/28316`, propagates it through all sign cases to the absolute cap `20055/14158`, and improves the bracket against the symmetric witness.
**New on main (four-action exponent-five cap refined to `259943/183509`).**
`Trial/Rules/RoughCapFourFourFiveTighterM12.lean` sharpens the positive scalar certificate to `221726/183509`, propagates it through all sign cases to the absolute cap `259943/183509`, and improves the bracket against the symmetric witness by `1/2598120422`.
**New on main (four-action exponent-five cap refined to `239888/169351`).**
`Trial/Rules/RoughCapFourFourFiveTighterM13.lean` sharpens the positive scalar certificate to `409239/338702`, propagates it through all sign cases to the absolute cap `239888/169351`, and improves the bracket against the symmetric witness by `1/31077432659`.
**New on main (four-action exponent-five cap refined to `28330272629/20000000000`).**
`Trial/Rules/RoughCapFourFourFiveTighterM14.lean` sharpens the positive scalar certificate to `48330272629/40000000000`, propagates it through all sign cases to the absolute cap `28330272629/20000000000`, and yields a bracket against the symmetric witness of width below `10⁻¹⁰`.
**New on main (four-action exponent-five cap refined to `2618713/1848703`).**
`Trial/Rules/RoughCapFourFourFiveConvergentM10.lean` sharpens the positive scalar certificate to `2233708/1848703`, propagates it through all sign cases to the absolute cap `2618713/1848703` (strictly below `28330272629/20000000000` by `50187/36974060000000000`), and yields a bracket against the symmetric witness of width below `10⁻¹²`.
**New on main (four-action exponent-five cap refined to `7376363/5207407`).**
`Trial/Rules/RoughCapFourFourFiveConvergentM15.lean` sharpens the positive scalar certificate to `6291885/5207407`, propagates it through all sign cases to the absolute cap `7376363/5207407`, strictly below `2618713/1848703` by `2/9626948943121`, and yields a bracket against the symmetric witness of width below `10⁻¹³`.
**New on main (four-action exponent-five cap refined to `17131551/12094166`).**
`Trial/Rules/RoughCapFourFourFiveConvergentM16.lean` sharpens the positive scalar certificate to `29225717/24188332`, propagates it through all sign cases to the absolute cap `17131551/12094166`, strictly below `7376363/5207407` by `1/62979244687562`, and yields a bracket against the symmetric witness of width below `10⁻¹³`.
**New on main (four-action exponent-five cap refined to `95412943/67357589`).**
`Trial/Rules/RoughCapFourFourFiveConvergentM17.lean` sharpens the positive scalar certificate to `81385266/67357589`, propagates it through all sign cases to the absolute cap `95412943/67357589`, strictly below `17131551/12094166` by `1/814633862725774`, and yields a bracket against the symmetric witness of width below `10⁻¹³`.
**New on main (four-action exponent-five cap refined to `78281392/55263423`).**
`Trial/Rules/RoughCapFourFourFiveConvergentM18.lean` sharpens the positive scalar certificate to `133544815/110526846`, propagates it through all sign cases to the absolute cap `78281392/55263423`, strictly below `95412943/67357589` by `1/3722410933167147`, and yields a bracket against the symmetric witness of width below `10⁻¹³`.
**New on main (four-action exponent-five cap refined to `139431233/98432680`).**
`Trial/Rules/RoughCapFourFourFiveConvergentM19.lean` sharpens the positive scalar certificate to `237863913/196865360`, propagates it through all sign cases to the absolute cap `139431233/98432680`, strictly below `78281392/55263423` by `1/5439726831863640`, and yields a bracket against the symmetric witness of width below `10⁻¹³`.
**New on main (four-action exponent-five cap refined to `1176599705/830630697`).**
`Trial/Rules/RoughCapFourFourFiveMediantM10.lean` proves the positive cap `1003615201/830630697` and absolute cap `1176599705/830630697`, strictly below `139431233/98432680` by `1/81761205595977960`, with a bracket against the symmetric witness of width below `10⁻¹³`.
**New on main (four-action exponent-five cap refined to `897737239/633765337`).**
`Trial/Rules/RoughCapFourFourFiveTighterM20.lean` proves the positive cap `765751288/633765337` and absolute cap `897737239/633765337`, strictly below `1176599705/830630697` by `1/526424943606749889`, with a bracket against the symmetric witness.
**New on main (four-action exponent-five cap refined to `7800772685/5507022673`).**
`Trial/Rules/RoughCapFourFourFiveNextM3.lean` proves the positive cap `6653897679/5507022673` and absolute cap `7800772685/5507022673`, strictly below `897737239/633765337` by `2/3490160080220485801`, with a bracket against the symmetric witness.
**New on main (four-action exponent-five cap refined to `11252290408/7943651341`).**
`Trial/Rules/RoughCapFourFourFiveTighterM4Next.lean` proves the positive cap `19195941749/15887302682` and absolute cap `11252290408/7943651341`, strictly below `7800772685/5507022673` by `1/43745868041293854493`, with a bracket against the symmetric witness.
**New on main (four-action exponent-five cap refined to `217245035475/153366004147`).**
`Trial/Rules/RoughCapFourFourFiveTighterM3Next.lean` proves the positive cap `185305519811/153366004147` and absolute cap `217245035475/153366004147`, strictly below `11252290408/7943651341` by `1/1218286064506128111127`, with a bracket against the symmetric witness.
**New on main (four-action exponent-five cap refined to `1453201505877/1025900120983`).**
`Trial/Rules/RoughCapFourFourFiveTighterM3NextNext.lean` proves the positive cap `1239550813430/1025900120983` and absolute cap `1453201505877/1025900120983`, strictly below `217245035475/153366004147` by `6/157338202209086579716501`, with a bracket against the symmetric witness.
**New on main (four-action exponent-five cap refined to `12644323481943/8926369080553`).**
`Trial/Rules/RoughCapFourFourFiveTighterM5NextNext.lean` proves the positive cap `10785346281248/8926369080553` and absolute cap `12644323481943/8926369080553`, strictly below `1453201505877/1025900120983` by `12/9157563119678233172543599`, with a bracket of width below `10⁻¹³` against the existing symmetric witness.
**New on main (four-action exponent-five cap refined to `291231425574823/205597333558331`).**
`Trial/Rules/RoughCapFourFourFiveTighterM6NextNext.lean` proves the positive cap `248414379566577/205597333558331` and absolute cap `291231425574823/205597333558331`, strictly below `12644323481943/8926369080553` by `14/1835237681319227540263237043`, with a bracket of width below `10⁻¹³` against the existing symmetric witness.
**New on main (four-action exponent-five cap refined to `3402536468532253/2402049929482911`).**
`Trial/Rules/RoughCapFourFourFiveTighterM6NextNextNextM1.lean` proves the positive cap `2902293199007582/2402049929482911` and absolute cap `3402536468532253/2402049929482911`, strictly below `291231425574823/205597333558331` by `10/493855060575663509854486181541`, with a bracket of width below `10⁻¹³` against the existing symmetric witness.
**New on main (four-action exponent-five cap refined to `11452131422779731/8084730826818565`).**
`Trial/Rules/RoughCapFourFourFiveScalarDualM9.lean` proves the positive cap `9768431124799148/8084730826818565` and absolute cap `11452131422779731/8084730826818565`, strictly below `3402536468532253/2402049929482911` by `4/19419927112447850802441665042715`, with a bracket of width below `10⁻¹³` against the existing symmetric witness.
**New on main (four-action exponent-five cap tightened by `2e-34`).**
`Trial/Rules/RoughCapFourFourFiveMarginM8.lean` perturbs the exact two-square certificate by `10⁻³⁴`, lowering the positive cap by `10⁻³⁴` and the absolute cap to `11452131422779730999999999999999998383053834636287/8084730826818565000000000000000000000000000000000`, strictly below `11452131422779731/8084730826818565` by `1/5000000000000000000000000000000000`, with bracket width below `10⁻¹³`.
**New on main (four-action exponent-five cap tightened to `1431516427847466374999999999999985447484511726583/1010591353352320625000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM1Next.lean` lowers the positive scalar cap by `71/10^34` (absolute cap by `142/10^34`) using a larger margin on the same two-square certificate, strictly below MarginM8, and packages `MenuMeanBound (Fin 4) 4 5` with that absolute cap and a bracket of width below `10^-13`.
**New on main (four-action exponent-five cap tightened to `28630328556949327499999999999999707/20211827067046412500000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM7Tighten.lean` enlarges the margin certificate to `586/10^19`, yielding the positive cap `48842155623995739999999999999999707/40423654134092825000000000000000000` and absolute cap `28630328556949327499999999999999707/20211827067046412500000000000000000`, strictly below MarginM1Next by `97484511726583/1010591353352320625000000000000000000000000000000`, and packages `MenuMeanBound (Fin 4) 4 5` plus bracket.
**New on main (four-action exponent-five cap tightened to `229042628455594619999999999999997652179/161694616536371300000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM3Next.lean` enlarges the margin to `58695525/10^24`, lowering the absolute cap to `229042628455594619999999999999997652179/161694616536371300000000000000000000000`, strictly below MarginM7Tighten by `3821/161694616536371300000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `5726065711389865499999999999999941304474541/4042365413409282500000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM4Refine.lean` enlarges the margin to `58695525459/10^27`, lowering the absolute cap to `5726065711389865499999999999999941304474541/4042365413409282500000000000000000000000000`, strictly below MarginM3Next by `459/4042365413409282500000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `57260657113898654999999999999999413/40423654134092825000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM5Tighten.lean` enlarges the margin to `587/10^19`, lowering the absolute cap to `57260657113898654999999999999999413/40423654134092825000000000000000000`, strictly below M4Refine by `4474541/4042365413409282500000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `1431516427847466374999999999999985323/1010591353352320625000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM5Further.lean` strengthens the two-square certificate with shift bound `1599/10^23` and inner denominator bound `1391944/10^6`, raising the margin to `58708/10^21`, lowering the absolute cap to `1431516427847466374999999999999985323/1010591353352320625000000000000000000`, strictly below M5Tighten by `1/505295676676160312500000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and a strictly narrower bracket of width below `10^-13` packaged.
**New on main (four-action exponent-five cap tightened to `5726065711389865499999999999999941291/4042365413409282500000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM9InnerSlack.lean` increases the perturbation margin to `58709/10^21`, lowering the absolute cap to `5726065711389865499999999999999941291/4042365413409282500000000000000000000`, strictly below M5Further by `1/4042365413409282500000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and a narrower bracket of width below `10^-13` packaged.
**New on main (four-action exponent-five cap tightened to `2863032855694932749999999999999970645313/2021182706704641250000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM10Precision.lean` raises the perturbation margin to `58709374/10^24`, lowering the absolute cap to `2863032855694932749999999999999970645313/2021182706704641250000000000000000000000`, strictly below M9InnerSlack by `187/2021182706704641250000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `143151642784746637499999999999998532265639993/101059135335232062500000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM11Precision.lean` raises the perturbation margin to `5870937440028/10^29`, lowering the absolute cap to `143151642784746637499999999999998532265639993/101059135335232062500000000000000000000000000`, strictly below M10Precision by `10007/101059135335232062500000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `715758213923733187499999999999992661325126601/505295676676160312500000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM12Precision.lean` strengthens the inner quadratic coefficient bound to `1601727086654` with exact shifted minimum `800863543327/50016017270866540000000000000000` and inner denominator bound `1391943794204255/10^15`, raising the margin to `58709398987192/10^30`, lowering the absolute cap to `715758213923733187499999999999992661325126601/505295676676160312500000000000000000000000000`, strictly below M11Precision by `768341/126323919169040078125000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `1431516427847466374999999999999985322650100739/1010591353352320625000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM13Precision.lean` strengthens the inner quadratic certificate with `certQ t ≥ 5991873202896376`, inner-denominator left endpoint `5300209642319017/10^16` and denominator cap `1391943794204226113960935259321/10^30`, raising the margin to `58709399597044/10^30`, lowering the absolute cap to `1431516427847466374999999999999985322650100739/1010591353352320625000000000000000000000000000`, strictly below M12Precision by `152463/1010591353352320625000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `2863032855694932749999999999999970645298795021/2021182706704641250000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM14Precision.lean` strengthens the inner quadratic bound to `certQ t ≥ 70263583849181000` on the inner interval with exact shifted minimum `56271542728308865226965187/3513259278813382700000000000000000000000000000`, raising the margin to `58709402409958/10^30`, lowering the absolute cap to `2863032855694932749999999999999970645298795021/2021182706704641250000000000000000000000000000`, strictly below M13Precision by `1406457/2021182706704641250000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `2863032855694932749999999999999970645298795020971251/2021182706704641250000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM15Precision36.lean` removes M14Precision's inner-margin rounding by taking the exact margin `(certV + innerShift)/innerDenCap` floored at precision 36, raising the margin by `57498/10^36`, lowering the absolute cap to `2863032855694932749999999999999970645298795020971251/2021182706704641250000000000000000000000000000000000`, strictly below M14Precision by `28749/2021182706704641250000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `286303285569493274999999999999997064529879502097111821/202118270670464125000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM16ExactC.lean` sharpens the inner quadratic coefficient to `innerBCap = 1601727086654036876/10^6`, raising the margin to `2935470120497902888179/50000000000000000000000000000000000000` and lowering the absolute cap to `286303285569493274999999999999997064529879502097111821/202118270670464125000000000000000000000000000000000000`, strictly below M15Precision36 by `13279/202118270670464125000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `28630328556949327499999999999999706452987950209151436169/20211827067046412500000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM17Narrow.lean` narrows the inner interval right endpoint to `53002096423190093619/10^20`, improves the margin to `293547012049790848563831/(5*10^39)` (increase `559745931/(5*10^39)`), and lowers the absolute cap to `28630328556949327499999999999999706452987950209151436169/20211827067046412500000000000000000000000000000000000000`, strictly below M16ExactC by `559745931/202118270670464125000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `28630328556949327499999999999999706452987950209067260263/20211827067046412500000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM19ImprovedM3.lean` keeps the inner right endpoint `5300209642319009316714/10^22`, replaces the inner denominator estimate by a split monotone/Lipschitz bound, raises the margin to `293547012049790932739737/(5*10^39)`, and lowers the absolute cap to `28630328556949327499999999999999706452987950209067260263/20211827067046412500000000000000000000000000000000000000`, strictly below M17Narrow by `42087953/10105913533523206250000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `14315164278474663749999999999999853226493975104533581093/10105913533523206250000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM20M5.lean` sharpens the inner denominator slope bound to `4`, raises the margin to `293547012049790932837814/(5*10^39)`, and lowers the absolute cap to `14315164278474663749999999999999853226493975104533581093/10105913533523206250000000000000000000000000000000000000`, strictly below M19ImprovedM3 by `98077/20211827067046412500000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `572606571138986549999999999999994129059759004181343239/404236541340928250000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM3Tighten.lean` sharpens the denominator slope bound to `1751/500`, raises the margin to `293547012049790932838050/(5*10^39)`, and lowers the absolute cap to `572606571138986549999999999999994129059759004181343239/404236541340928250000000000000000000000000000000000000`, strictly below M20M5 by `59/5052956766761603125000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (four-action exponent-five cap tightened to `5726065711389865499999999999999941290597590041813432389/4042365413409282500000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFourFourFiveMarginM3TightenNext.lean` sharpens the denominator slope bound to `349/100`, raises the margin by `1/10^39`, and lowers the absolute cap to `5726065711389865499999999999999941290597590041813432389/4042365413409282500000000000000000000000000000000000000`, strictly below M3Tighten by `1/4042365413409282500000000000000000000000000000000000000`, with `MenuMeanBound (Fin 4) 4 5` and bracket packaged.
**New on main (walk scale refined to `3662330159/3343504394`).**
`Trial/Rules/LedgerTwoPersonWalkEight3662330159.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `3662330159/3343504394`, proves the walk constant `74984579160955775584388003659860856940632740223268056277309169897369057/119578541846765867580996099990319268144570580737552143996462545020518400` and policy constant `74984579160955775584388003659860856940632740223268056277309169897369057/478314167387063470323984399961277072578282322950208575985850180082073600`, and strictly improves the `2423363123/2212396179` no-lot lower bound.
**New on main (five-action exponent-four cap tightened to `749/500`).**
`Trial/Rules/RoughCapFiveFourSharperCap.lean` combines the sharpened positive cap `311/250` with ordered negative bounds `56/625`, `413/5000`, `48/625` summing to `249/1000`, yielding `MenuMeanBound (Fin 5) 5 4 (749/500)`, `UniversalMenuBound 5 4 (749/500)`, `sharpMenuConstant_five_four_lt_three_halves_again`, and a bracket against `fiveSymFourWitnessValue` of width below `1/50`.
**New on main (first six-action exponent-five cap `9/5`).**
`Trial/Rules/RoughCapSixFiveFirst.lean` proves the five-ratio positive coefficient cap `13/10`, universal negative bound `1/10`, packages `MenuMeanBound (Fin 6) 6 5 (9/5)` and `UniversalMenuBound 6 5 (9/5)`, and bounds the symmetric witness at `r = 2` with value `1207/777`, giving a bracket against `9/5` of width below `1/4`.
**New on main (six-action exponent-five cap tightened to `1033477/625000`).**
`Trial/Rules/RoughCapSixFiveOrdered.lean` introduces ordered negative bounds for the four-negative/two-positive and lower sign cases, yielding `MenuMeanBound (Fin 6) 6 5 (1033477/625000)`, `UniversalMenuBound 6 5 (1033477/625000)`, `sharpMenuConstant_six_five_lt_nine_fifths_ordered`, and a bracket against `sixFiveWitnessValue` of width below `1/8`.
**New on main (twenty-six- and twenty-seven-entry exponent-two brackets).**
`Trial/Rules/RoughCapFourK26TwoMerge.lean` certifies the K=26 envelope `50/(25+X²)-1/(1+X)` with symmetric witness and bracket below `10⁻³⁸`; `Trial/Rules/RoughCapFourK27TwoMerge.lean` certifies `52/(26+X²)-1/(1+X)` with symmetric witness and bracket below `10⁻³⁴`.
**New on main (two-action exponent-seventeen unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventeenTight.lean` proves the pairU 16 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 17` with bracket width below `10⁻²⁰`.
**New on main (walk scale refined to `9748023441/8899404967`).**
`Trial/Rules/LedgerTwoPersonWalkEight9748023441.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `9748023441/8899404967`, proves the walk constant `70971740972791974983987924951640491689677848257231758105493920065913816051/113179234888229236469689814278864597352223627303735431679876957841203788800` and policy constant `70971740972791974983987924951640491689677848257231758105493920065913816051/452716939552916945878759257115458389408894509214941726719507831364815155200`, and strictly improves the `3662330159/3343504394` no-lot lower bound.
**New on main (five-action exponent-five cap tightened to `753183/500000`).**
`Trial/Rules/RoughCapFiveFiveFurtherM9.lean` sharpens the ordered negative mass to `253183/1000000`, yielding `MenuMeanBound (Fin 5) 5 5 (753183/500000)`, `UniversalMenuBound 5 5 (753183/500000)`, and `sharpMenuConstant_five_five_lt_1506367_1000000_m9`.
**New on main (twenty-eight-entry exponent-two bracket below `10⁻³⁴`).**
`Trial/Rules/RoughCapFourK28TwoMerge.lean` certifies the K=28 envelope `54/(27+X²)-1/(1+X)`, constructs the symmetric 28-entry witness, and packages `MenuMeanBound (Fin 28) 28 2` with a bracket below `10⁻³⁴`.
**New on main (two-action exponent-eighteen unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionEighteenTight.lean` proves the pairU 17 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 18` with bracket width below `10⁻²⁰`.
**New on main (walk scale refined to `62150470805/56739934196`).**
`Trial/Rules/LedgerTwoPersonWalkEight62150470805.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `62150470805/56739934196`, proves the walk constant `6078696504860571639157467299260792563632869929448856354896131873343054122569031/9693748668242765616102430465048460697510995733878042542978475979260389406801920` and policy constant `6078696504860571639157467299260792563632869929448856354896131873343054122569031/38774994672971062464409721860193842790043982935512170171913903917041557627207680`, and strictly improves the `9748023441/8899404967` no-lot lower bound.
**New on main (five-action exponent-five cap tightened to `1882957/1250000`).**
`Trial/Rules/RoughCapFiveFiveFurtherTight.lean` sharpens the ordered negative bounds again and packages `MenuMeanBound (Fin 5) 5 5 (1882957/1250000)`, `UniversalMenuBound 5 5 (1882957/1250000)`, `sharpMenuConstant_five_five_lt_753183_500000_tight`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `3012731/2000000`).**
`Trial/Rules/RoughCapFiveFiveM9Next.lean` sharpens the middle ordered negative bound to `1680921/20000000`, giving ordered sum `1012731/4000000`, yielding `MenuMeanBound (Fin 5) 5 5 (3012731/2000000)`, `UniversalMenuBound 5 5 (3012731/2000000)`, `sharpMenuConstant_five_five_lt_1882957_1250000_m9_next`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `75318273/50000000`).**
`Trial/Rules/RoughCapFiveFiveM9Tighten.lean` lowers the first and third ordered negative bounds by `1/100000000` each, giving ordered sum `25318273/100000000`, yielding `MenuMeanBound (Fin 5) 5 5 (75318273/50000000)`, `UniversalMenuBound 5 5 (75318273/50000000)`, `sharpMenuConstant_five_five_lt_3012731_2000000`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `9414783/6250000`).**
`Trial/Rules/RoughCapFiveFiveScalarTightenM9.lean` sharpens the first ordered negative bound to `907217/10000000`, giving ordered sum `3164783/12500000`, yielding `MenuMeanBound (Fin 5) 5 5 (9414783/6250000)`, `UniversalMenuBound 5 5 (9414783/6250000)`, `sharpMenuConstant_five_five_lt_75318273_50000000`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `75318239/50000000`).**
`Trial/Rules/RoughCapFiveFiveScalarNextM6.lean` lowers all three ordered bounds, giving ordered sum `25318239/100000000`, yielding `MenuMeanBound (Fin 5) 5 5 (75318239/50000000)`, `UniversalMenuBound 5 5 (75318239/50000000)`, `sharpMenuConstant_five_five_lt_9414783_6250000`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `1882955971/1250000000`).**
`Trial/Rules/RoughCapFiveFiveScalarSwarmM9.lean` sharpens all three ordered negative bounds, giving ordered sum `632955971/2500000000`, yielding `MenuMeanBound (Fin 5) 5 5 (1882955971/1250000000)`, `UniversalMenuBound 5 5 (1882955971/1250000000)`, `sharpMenuConstant_five_five_lt_scalarNextM6`, and a bracket against the existing witness of width below `1/5`.
**New on main (twenty-nine-entry exponent-two bracket below `10⁻⁴³`).**
`Trial/Rules/RoughCapFourK29TwoMerge.lean` certifies the K=29 envelope `56/(28+X²)-1/(1+X)`, constructs the symmetric 29-entry witness, and packages `MenuMeanBound (Fin 29) 29 2` with a bracket below `10⁻⁴³`.
**New on main (thirty-entry exponent-two bracket below `10⁻⁴³`).**
`Trial/Rules/RoughCapFourK30TwoMerge.lean` certifies the K=30 envelope `58/(29+X²)-1/(1+X)`, constructs the symmetric 30-entry witness, and packages `MenuMeanBound (Fin 30) 30 2` with a bracket below `10⁻⁴³`.
**New on main (thirty-one-entry exponent-two bracket below `10⁻⁴³`).**
`Trial/Rules/RoughCapFourK31TwoMerge.lean` certifies the K=31 envelope `60/(30+X²)-1/(1+X)`, constructs the symmetric 31-entry witness, and packages `MenuMeanBound (Fin 31) 31 2` with a bracket below `10⁻⁴³`.
**New on main (thirty-two-entry exponent-two bracket below `10⁻⁴³`).**
`Trial/Rules/RoughCapFourK32TwoMerge.lean` certifies the K=32 envelope `62/(31+X²)-1/(1+X)`, constructs the symmetric 32-entry witness, and packages `MenuMeanBound (Fin 32) 32 2` with a bracket below `10⁻⁴³`.
**New on main (thirty-three-entry exponent-two bracket below `10⁻⁴³`).**
`Trial/Rules/RoughCapFourK33TwoMerge.lean` certifies the K=33 envelope `64/(32+X²)-1/(1+X)`, constructs the symmetric 33-entry witness, and packages `MenuMeanBound (Fin 33) 33 2` with a bracket below `10⁻⁴³`.
**New on main (thirty-four-entry exponent-two bracket below `10⁻⁴³`).**
`Trial/Rules/RoughCapFourK34TwoMerge.lean` certifies the K=34 envelope `66/(33+X²)-1/(1+X)`, constructs the symmetric 34-entry witness, and packages `MenuMeanBound (Fin 34) 34 2` with a bracket below `10⁻⁴³`.
**New on main (thirty-five-entry exponent-two bracket below `10⁻⁴⁵`).**
`Trial/Rules/RoughCapFourK35TwoMerge.lean` certifies the K=35 envelope `68/(34+X²)-1/(1+X)`, constructs the symmetric 35-entry witness, and packages `MenuMeanBound (Fin 35) 35 2` with a bracket below `10⁻⁴⁵`.
**New on main (thirty-six-entry exponent-two bracket below `10⁻⁴⁶`).**
`Trial/Rules/RoughCapFourK36TwoMerge.lean` certifies the K=36 envelope `70/(35+X²)-1/(1+X)`, constructs the symmetric 36-entry witness, and packages `MenuMeanBound (Fin 36) 36 2` with a bracket below `10⁻⁴⁶`.
**New on main (thirty-seven-entry exponent-two bracket below `10⁻⁴⁷`).**
`Trial/Rules/RoughCapFourK37TwoMerge.lean` certifies the K=37 envelope `72/(36+X²)-1/(1+X)`, constructs the symmetric 37-entry witness, and packages `MenuMeanBound (Fin 37) 37 2` with a bracket below `10⁻⁴⁷`.
**New on main (thirty-eight-entry exponent-two bracket below `10⁻⁴⁹`).**
`Trial/Rules/RoughCapFourK38TwoMerge.lean` certifies the K=38 envelope `74/(37+X²)-1/(1+X)`, constructs the symmetric 38-entry witness, and packages `MenuMeanBound (Fin 38) 38 2` with a bracket below `10⁻⁴⁹`.
**New on main (thirty-nine-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK39TwoMerge.lean` certifies the K=39 envelope `76/(38+X²)-1/(1+X)`, constructs the symmetric 39-entry witness, and packages `MenuMeanBound (Fin 39) 39 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK40TwoMerge.lean` certifies the K=40 envelope `78/(39+X²)-1/(1+X)`, constructs the symmetric 40-entry witness, and packages `MenuMeanBound (Fin 40) 40 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-one-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK41TwoMerge.lean` certifies the K=41 envelope `80/(40+X²)-1/(1+X)`, constructs the symmetric 41-entry witness, and packages `MenuMeanBound (Fin 41) 41 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-two-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK42TwoMerge.lean` certifies the K=42 envelope `82/(41+X²)-1/(1+X)`, constructs the symmetric 42-entry witness, and packages `MenuMeanBound (Fin 42) 42 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-three-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK43TwoMerge.lean` certifies the K=43 envelope `84/(42+X²)-1/(1+X)`, constructs the symmetric 43-entry witness, and packages `MenuMeanBound (Fin 43) 43 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-four-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK44TwoMerge.lean` certifies the K=44 envelope `86/(43+X²)-1/(1+X)`, constructs the symmetric 44-entry witness, and packages `MenuMeanBound (Fin 44) 44 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-five-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK45TwoMerge.lean` certifies the K=45 envelope `88/(44+X²)-1/(1+X)`, constructs the symmetric 45-entry witness, and packages `MenuMeanBound (Fin 45) 45 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-six-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK46TwoMerge.lean` certifies the K=46 envelope `90/(45+X²)-1/(1+X)`, constructs the symmetric 46-entry witness, and packages `MenuMeanBound (Fin 46) 46 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-seven-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK47TwoMerge.lean` certifies the K=47 envelope `92/(46+X²)-1/(1+X)`, constructs the symmetric 47-entry witness, and packages `MenuMeanBound (Fin 47) 47 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-eight-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK48TwoMerge.lean` certifies the K=48 envelope `94/(47+X²)-1/(1+X)`, constructs the symmetric 48-entry witness, and packages `MenuMeanBound (Fin 48) 48 2` with a bracket below `10⁻⁵⁰`.
**New on main (forty-nine-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK49TwoMerge.lean` certifies the K=49 envelope `96/(48+X²)-1/(1+X)`, constructs the symmetric 49-entry witness, and packages `MenuMeanBound (Fin 49) 49 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK50TwoMerge.lean` certifies the K=50 envelope `98/(49+X²)-1/(1+X)`, constructs the symmetric 50-entry witness, and packages `MenuMeanBound (Fin 50) 50 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-one-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK51TwoMerge.lean` certifies the K=51 envelope `100/(50+X²)-1/(1+X)`, constructs the symmetric 51-entry witness, and packages `MenuMeanBound (Fin 51) 51 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-two-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK52TwoMerge.lean` certifies the K=52 envelope `102/(51+X²)-1/(1+X)`, constructs the symmetric 52-entry witness, and packages `MenuMeanBound (Fin 52) 52 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-three-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK53TwoMerge.lean` certifies the K=53 envelope `104/(52+X²)-1/(1+X)`, constructs the symmetric 53-entry witness, and packages `MenuMeanBound (Fin 53) 53 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-four-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK54TwoMerge.lean` certifies the K=54 envelope `106/(53+X²)-1/(1+X)`, constructs the symmetric 54-entry witness, and packages `MenuMeanBound (Fin 54) 54 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-five-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK55TwoMerge.lean` certifies the K=55 envelope `108/(54+X²)-1/(1+X)`, constructs the symmetric 55-entry witness, and packages `MenuMeanBound (Fin 55) 55 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-six-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK56TwoMerge.lean` certifies the K=56 envelope `110/(55+X²)-1/(1+X)`, constructs the symmetric 56-entry witness, and packages `MenuMeanBound (Fin 56) 56 2` with a bracket below `10⁻⁵⁰`.
**New on main (independent K=56 centered certificate, bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK56TwoMergeM10.lean` gives an independent K=56 centered scalar certificate and symmetric witness, packaging `MenuMeanBound (Fin 56) 56 2` with a bracket of width about `3.14 * 10⁻⁵⁶`. This confirms the K=56 result but is wider than the existing `RoughCapFourK56TwoMerge.lean` bracket (width about `8.02 * 10⁻⁶¹`).
**New on main (fifty-seven-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK57TwoMerge.lean` certifies the K=57 envelope `112/(56+X²)-1/(1+X)`, constructs the symmetric 57-entry witness, and packages `MenuMeanBound (Fin 57) 57 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-eight-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK58TwoMerge.lean` certifies the K=58 envelope `114/(57+X²)-1/(1+X)`, constructs the symmetric 58-entry witness, and packages `MenuMeanBound (Fin 58) 58 2` with a bracket below `10⁻⁵⁰`.
**New on main (fifty-nine-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK59TwoMerge.lean` certifies the K=59 envelope `116/(58+X²)-1/(1+X)`, constructs the symmetric 59-entry witness, and packages `MenuMeanBound (Fin 59) 59 2` with a bracket below `10⁻⁵⁰` (width about `8.63 * 10⁻⁵⁶`).
**New on main (sixty-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK60TwoMergeM5.lean` certifies the K=60 envelope `118/(59+X²)-1/(1+X)`, constructs the symmetric 60-entry witness, and packages `MenuMeanBound (Fin 60) 60 2` with a bracket below `10⁻⁵⁰` (width about `7.44 * 10⁻⁵⁵`).
**New on main (sixty-one-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK61TwoMergeM1.lean` certifies the K=61 envelope `120/(60+X²)-1/(1+X)`, constructs the symmetric 61-entry witness, and packages `MenuMeanBound (Fin 61) 61 2` with a bracket below `10⁻⁵⁰`.
**New on main (sixty-two-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK62TwoMergeM1.lean` certifies the K=62 envelope `122/(61+X²)-1/(1+X)`, constructs the symmetric 62-entry witness, and packages `MenuMeanBound (Fin 62) 62 2` with a bracket below `10⁻⁵⁰` (width about `4.40 * 10⁻⁶⁵`).
**New on main (sixty-three-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK63TwoMergeM9.lean` certifies the K=63 envelope `124/(62+X²)-1/(1+X)`, constructs the symmetric 63-entry witness, and packages `MenuMeanBound (Fin 63) 63 2` with a bracket below `10⁻⁵⁰`.
**New on main (sixty-four-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK64TwoMergeM9.lean` certifies the K=64 envelope `126/(63+X²)-1/(1+X)`, constructs the symmetric 64-entry witness, and packages `MenuMeanBound (Fin 64) 64 2` with a bracket below `10⁻⁵⁰`.
**New on main (sixty-five-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK65TwoMergeM3.lean` certifies the K=65 envelope `128/(64+X²)-1/(1+X)`, constructs the symmetric 65-entry witness, and packages `MenuMeanBound (Fin 65) 65 2` with a bracket below `10⁻⁵⁰`.
**New on main (sixty-six-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK66TwoMergeM1.lean` certifies the K=66 envelope `130/(65+X²)-1/(1+X)`, constructs the symmetric 66-entry witness, and packages `MenuMeanBound (Fin 66) 66 2` with a bracket below `10⁻⁵⁰`.
**New on main (sixty-seven-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK67TwoMergeM1.lean` certifies the K=67 envelope `132/(66+X²)-1/(1+X)`, constructs the symmetric 67-entry witness, and packages `MenuMeanBound (Fin 67) 67 2` with a bracket below `10⁻⁵⁰`.
**New on main (sixty-eight-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK68TwoMergeM10.lean` certifies the K=68 envelope `134/(67+X²)-1/(1+X)`, constructs the symmetric 68-entry witness, and packages `MenuMeanBound (Fin 68) 68 2` with a bracket below `10⁻⁵⁰`.
**New on main (sixty-nine-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK69TwoMergeM10.lean` certifies the K=69 envelope `136/(68+X²)-1/(1+X)`, constructs the symmetric 69-entry witness, and packages `MenuMeanBound (Fin 69) 69 2` with a bracket below `10⁻⁵⁰`.
**New on main (seventy-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK70TwoMergeM1.lean` certifies the K=70 envelope `138/(69+X²)-1/(1+X)`, constructs the symmetric 70-entry witness, and packages `MenuMeanBound (Fin 70) 70 2` with a bracket below `10⁻⁵⁰`.
**New on main (seventy-one-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK71TwoMergeM1.lean` certifies the K=71 envelope `140/(70+X²)-1/(1+X)`, constructs the symmetric 71-entry witness, and packages `MenuMeanBound (Fin 71) 71 2` with a bracket below `10⁻⁵⁰`.
**New on main (seventy-two-entry exponent-two bracket below `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourK72TwoMergeM1.lean` certifies the K=72 envelope `142/(71+X²)-1/(1+X)`, constructs the symmetric 72-entry witness, and packages `MenuMeanBound (Fin 72) 72 2` with a bracket below `10⁻⁵⁰`.
**New on main (seventy-three-entry exponent-two bracket below `10⁻⁵⁹`).**
`Trial/Rules/RoughCapFourK73TwoMergeM1.lean` certifies the K=73 envelope `144/(72+X²)-1/(1+X)`, constructs the symmetric 73-entry witness, and packages `MenuMeanBound (Fin 73) 73 2` with a bracket below `10⁻⁵⁹`.
**New on main (seventy-four-entry exponent-two bracket below `10⁻⁵⁹`).**
`Trial/Rules/RoughCapFourK74TwoMergeM8.lean` certifies the K=74 envelope `146/(73+X²)-1/(1+X)`, constructs the symmetric 74-entry witness, and packages `MenuMeanBound (Fin 74) 74 2` with a bracket below `10⁻⁵⁹`.
**New on main (seventy-five-entry exponent-two bracket below `10⁻⁵⁹`).**
`Trial/Rules/RoughCapFourK75TwoMergeM4.lean` certifies the K=75 envelope `148/(74+X²)-1/(1+X)`, constructs the symmetric 75-entry witness, and packages `MenuMeanBound (Fin 75) 75 2` with a bracket below `10⁻⁵⁹`.
**New on main (seventy-six-entry exponent-two bracket below `10⁻⁶⁰`).**
`Trial/Rules/RoughCapFourK76TwoMergeM6.lean` certifies the K=76 envelope `150/(75+X²)-1/(1+X)`, constructs the symmetric 76-entry witness, and packages `MenuMeanBound (Fin 76) 76 2` with a bracket below `10⁻⁶⁰`.
**New on main (seventy-seven-entry exponent-two bracket below `10⁻⁶⁰`).**
`Trial/Rules/RoughCapFourK77TwoMergeM6.lean` certifies the K=77 envelope `152/(76+X²)-1/(1+X)`, constructs the symmetric 77-entry witness, and packages `MenuMeanBound (Fin 77) 77 2` with a bracket below `10⁻⁶⁰`.
**New on main (seventy-eight-entry exponent-two bracket below `10⁻⁶⁰`).**
`Trial/Rules/RoughCapFourK78TwoMergeM1.lean` certifies the K=78 envelope `154/(77+X²)-1/(1+X)`, constructs the symmetric 78-entry witness, and packages `MenuMeanBound (Fin 78) 78 2` with a bracket below `10⁻⁶⁰`.
**New on main (seventy-nine-entry exponent-two bracket below `10⁻⁶⁰`).**
`Trial/Rules/RoughCapFourK79TwoMergeM1.lean` certifies the K=79 envelope `156/(78+X²)-1/(1+X)`, constructs the symmetric 79-entry witness, and packages `MenuMeanBound (Fin 79) 79 2` with a bracket below `10⁻⁶⁰`.
**New on main (eighty-entry exponent-two bracket below `10⁻⁶¹`).**
`Trial/Rules/RoughCapFourK80TwoMergeM1.lean` certifies the K=80 envelope `158/(79+X²)-1/(1+X)`, constructs the symmetric 80-entry witness, and packages `MenuMeanBound (Fin 80) 80 2` with a bracket below `10⁻⁶¹`.
**New on main (eighty-one-entry exponent-two bracket below `10⁻⁶¹`).**
`Trial/Rules/RoughCapFourK81TwoMergeM4.lean` certifies the K=81 envelope `160/(80+X²)-1/(1+X)`, constructs the symmetric 81-entry witness, and packages `MenuMeanBound (Fin 81) 81 2` with a bracket below `10⁻⁶¹`.
**New on main (eighty-two-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK82TwoMergeM10.lean` certifies the K=82 envelope `162/(81+X²)-1/(1+X)`, constructs the symmetric 82-entry witness, and packages `MenuMeanBound (Fin 82) 82 2` with a bracket below `10⁻⁶²`.
**New on main (eighty-three-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK83TwoMergeM10.lean` certifies the K=83 envelope `164/(82+X²)-1/(1+X)`, constructs the symmetric 83-entry witness, and packages `MenuMeanBound (Fin 83) 83 2` with a bracket below `10⁻⁶²`.
**New on main (eighty-four-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK84TwoMergeM11.lean` certifies the K=84 envelope `166/(83+X²)-1/(1+X)`, constructs the symmetric 84-entry witness, and packages `MenuMeanBound (Fin 84) 84 2` with a bracket below `10⁻⁶²`.
**New on main (eighty-five-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK85TwoMergeM1.lean` certifies the K=85 envelope `168/(84+X²)-1/(1+X)`, constructs the symmetric 85-entry witness, and packages `MenuMeanBound (Fin 85) 85 2` with a bracket below `10⁻⁶²`.
**New on main (eighty-six-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK86TwoMergeM7.lean` certifies the K=86 envelope `170/(85+X²)-1/(1+X)`, constructs the symmetric 86-entry witness, and packages `MenuMeanBound (Fin 86) 86 2` with a bracket below `10⁻⁶²`.
**New on main (eighty-seven-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK87TwoMergeM5.lean` certifies the K=87 envelope `172/(86+X²)-1/(1+X)`, constructs the symmetric 87-entry witness, and packages `MenuMeanBound (Fin 87) 87 2` with a bracket below `10⁻⁶²`.
**New on main (eighty-eight-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK88TwoMergeM2.lean` certifies the K=88 envelope `174/(87+X²)-1/(1+X)`, constructs the symmetric 88-entry witness, and packages `MenuMeanBound (Fin 88) 88 2` with a bracket below `10⁻⁶²`.
**New on main (eighty-nine-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK89TwoMergeM5.lean` certifies the K=89 envelope `176/(88+X²)-1/(1+X)`, constructs the symmetric 89-entry witness, and packages `MenuMeanBound (Fin 89) 89 2` with a bracket below `10⁻⁶²`.
**New on main (ninety-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK90TwoMergeM6.lean` certifies the K=90 envelope `178/(89+X²)-1/(1+X)`, constructs the symmetric 90-entry witness, and packages `MenuMeanBound (Fin 90) 90 2` with a bracket below `10⁻⁶²`.
**New on main (ninety-one-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK91TwoMergeM1.lean` certifies the K=91 envelope `180/(90+X²)-1/(1+X)`, constructs the symmetric 91-entry witness, and packages `MenuMeanBound (Fin 91) 91 2` with a bracket below `10⁻⁶²`.
**New on main (ninety-two-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK92TwoMergeM2.lean` certifies the K=92 envelope `182/(91+X²)-1/(1+X)`, constructs the symmetric 92-entry witness, and packages `MenuMeanBound (Fin 92) 92 2` with a bracket below `10⁻⁶²`.
**New on main (ninety-three-entry exponent-two bracket below `10⁻⁶²`).**
`Trial/Rules/RoughCapFourK93TwoMergeM4.lean` certifies the K=93 envelope `184/(92+X²)-1/(1+X)`, constructs the symmetric 93-entry witness, and packages `MenuMeanBound (Fin 93) 93 2` with a bracket below `10⁻⁶²`.
**New on main (two-action exponent-nineteen unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionNineteenTight.lean` proves the pairU 18 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 19` with bracket width below `10⁻²⁰`.
**New on main (two-action exponent-twenty unique maximizer and bracket below `10⁻²⁰`).**
`Trial/Rules/RoughCapFourTwoActionTwentyTight.lean` proves the pairU 19 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 20` with bracket width below `10⁻²⁰`.
**New on main (two-action exponent-twenty-one unique maximizer and bracket below `10⁻²¹`).**
`Trial/Rules/RoughCapFourTwoActionTwentyOneTight.lean` proves the pairU 20 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 21` with bracket width below `10⁻²¹`.
**New on main (two-action exponent-twenty-two unique maximizer and bracket below `10⁻²³`).**
`Trial/Rules/RoughCapFourTwoActionTwentyTwoTight.lean` proves the pairU 21 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 22` with bracket width below `10⁻²³`.
**New on main (two-action exponent-twenty-three unique maximizer and bracket below `10⁻²³`).**
`Trial/Rules/RoughCapFourTwoActionTwentyThreeTight.lean` proves the pairU 22 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 23` with bracket width below `10⁻²³`.
**New on main (two-action exponent-twenty-four unique maximizer and bracket below `10⁻²⁴`).**
`Trial/Rules/RoughCapFourTwoActionTwentyFourTight.lean` proves the pairU 23 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 24` with bracket width below `10⁻²⁴`.
**New on main (two-action exponent-twenty-five unique maximizer and bracket below `10⁻²⁴`).**
`Trial/Rules/RoughCapFourTwoActionTwentyFiveTight.lean` proves the pairU 24 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 25` with bracket width below `10⁻²⁴`.
**New on main (two-action exponent-twenty-six unique maximizer and bracket below `10⁻²⁵`).**
`Trial/Rules/RoughCapFourTwoActionTwentySixTight.lean` proves the pairU 25 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 26` with bracket width below `10⁻²⁵`.
**New on main (two-action exponent-twenty-seven unique maximizer and bracket below `10⁻²⁶`).**
`Trial/Rules/RoughCapFourTwoActionTwentySevenTight.lean` proves the pairU 26 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 27` with bracket width below `10⁻²⁶`.
**New on main (two-action exponent-twenty-eight unique maximizer and bracket below `10⁻²⁸`).**
`Trial/Rules/RoughCapFourTwoActionTwentyEightTight.lean` proves the pairU 27 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 28` with bracket width below `10⁻²⁸`.
**New on main (two-action exponent-twenty-nine unique maximizer and bracket below `10⁻²⁹`).**
`Trial/Rules/RoughCapFourTwoActionTwentyNineTight.lean` proves the pairU 28 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 29` with bracket width below `10⁻²⁹`.
**New on main (two-action exponent-thirty unique maximizer and bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourTwoActionThirtyTight.lean` proves the pairU 29 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 30` with bracket width below `10⁻³⁰`.
**New on main (two-action exponent-thirty-one unique maximizer and bracket below `10⁻³⁰`).**
`Trial/Rules/RoughCapFourTwoActionThirtyOneTight.lean` proves the pairU 30 rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 31` with bracket width below `10⁻³⁰`.
**New on main (walk scale refined to `134048965051/122379273359`).**
`Trial/Rules/LedgerTwoPersonWalkEight134048965051.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `134048965051/122379273359`, proves the walk constant `942791637669708186839412059707750516025138735599546222537759506270912950912927679/1503477789158150641476026085773226756563277930543757567151622460992522768061875200` and policy constant `942791637669708186839412059707750516025138735599546222537759506270912950912927679/6013911156632602565904104343092907026253111722175030268606489843970091072247500800`, and strictly improves the `62150470805/56739934196` no-lot lower bound.
**New on main (walk scale refined to `464297365958/423877754273`).**
`Trial/Rules/LedgerTwoPersonWalkEight464297365958.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `464297365958/423877754273`, proves the walk constant `38542784524833709310563901757306174726189399403421003541096638475759090260720123799/61464504085575257789071575230285024683917469510826862867934149819456546520764642425` and policy constant `38542784524833709310563901757306174726189399403421003541096638475759090260720123799/245858016342301031156286300921140098735669878043307451471736599277826186083058569700`, and strictly improves the `134048965051/122379273359` no-lot lower bound.
**New on main (walk scale refined to `2455535794841/2241768044724`).**
`Trial/Rules/LedgerTwoPersonWalkEight2455535794841.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `2455535794841/2241768044724`, proves the walk constant `1522552004136045206569168179267167986812643181046298667647389729856944233153127097574123741/2428026543293047289307503682287818264474132260031875311459584099017008955703768021519564800` and policy constant `1522552004136045206569168179267167986812643181046298667647389729856944233153127097574123741/9712106173172189157230014729151273057896529040127501245838336396068035822815072086078259200`, and strictly improves the `464297365958/423877754273` no-lot lower bound.
**New on main (walk scale refined to `2919833160799/2665645798997`).**
`Trial/Rules/LedgerTwoPersonWalkEight2919833160799.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `2919833160799/2665645798997`, proves the walk constant `15352381746938990264381687011542105759835735438261620758684826625659660490510840024703568669/24482572866525756144826291391715354085000312645265992809317470666331519370958469357947212800` and policy constant `15352381746938990264381687011542105759835735438261620758684826625659660490510840024703568669/97930291466103024579305165566861416340001250581063971237269882665326077483833877431788851200`, and strictly improves the `2455535794841/2241768044724` no-lot lower bound.
**New on main (walk scale refined to `81291031136414/74214204617643`).**
`Trial/Rules/LedgerTwoPersonWalkEight81291031136414.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `81291031136414/74214204617643`, proves the walk constant `64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597/103330377286924281419569838973763089080500025152227350270137525910473643831625299607026831844399225` and policy constant `64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597/413321509147697125678279355895052356322000100608909401080550103641894575326501198428107327377596900`, and strictly improves the `2919833160799/2665645798997` no-lot lower bound.
**New on main (walk scale refined to `165501895433627/151094055034283`).**
`Trial/Rules/LedgerTwoPersonWalkEight165501895433627.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `165501895433627/151094055034283`, proves the walk constant `28859600075386448884509847442419133443450141792414282741045585749709037166590632942823662224341043722169/46022648041911588976484834309403604574140968078459284391206397265758898640362186280405357169393874611200` and policy constant `28859600075386448884509847442419133443450141792414282741045585749709037166590632942823662224341043722169/184090592167646355905939337237614418296563872313837137564825589063035594561448745121621428677575498444800`, and strictly improves the `81291031136414/74214204617643` no-lot lower bound.
**New on main (walk scale refined to `246792926570041/225308259651926`).**
`Trial/Rules/LedgerTwoPersonWalkEight246792926570041.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `246792926570041/225308259651926`, proves the walk constant `473149582469945863174885768348393140814565477174665611098179776184281637068771445325866267823993138777223/754535636263495602506985167514856383716900154976442173557010793742645071450515004898373925994367768985600` and policy constant `473149582469945863174885768348393140814565477174665611098179776184281637068771445325866267823993138777223/3018142545053982410027940670059425534867600619905768694228043174970580285802060019593495703977471075942400`, and strictly improves the `165501895433627/151094055034283` no-lot lower bound.
**New on main (walk scale refined to `412294822003668/376402314686209`).**
`Trial/Rules/LedgerTwoPersonWalkEight412294822003668.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `412294822003668/376402314686209`, proves the walk constant `2397323662075293125996542778607821555095091785304365491961603926510018472885665148715633524404896092404/3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175` and policy constant `599330915518823281499135694651955388773772946326091372990400981627504618221416287178908381101224023101/3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175`, and strictly improves the `246792926570041/225308259651926` no-lot lower bound.
**New on main (walk scale refined to `1071382570577377/978112889024344`).**
`Trial/Rules/LedgerTwoPersonWalkEight1071382570577377.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1071382570577377/978112889024344`, proves the walk constant `13749330240743737745417890602637603506498892537355079456346228601856286318485376251897451559648597702052682143/21926173087250836863252966621963097261481411827872054513085845134134658226840902143648431249522293188486758400` and policy constant `13749330240743737745417890602637603506498892537355079456346228601856286318485376251897451559648597702052682143/87704692349003347453011866487852389045925647311488218052343380536538632907363608574593724998089172753947033600`, and strictly improves the `412294822003668/376402314686209` no-lot lower bound.
**New on main (walk scale refined to `1483677392581045/1354515203710553`).**
`Trial/Rules/LedgerTwoPersonWalkEight1483677392581045.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1483677392581045/1354515203710553`, proves the walk constant `26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611/42830895024941451750579696243536773154678874593645837925287433904859626283619224173095113478129800900973245440` and policy constant `26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611/171323580099765807002318784974147092618715498374583351701149735619438505134476896692380453912519203603892981760`, and strictly improves the `1071382570577377/978112889024344` no-lot lower bound.
**New on main (walk scale refined to `2555059963158422/2332628092734897`).**
`Trial/Rules/LedgerTwoPersonWalkEight2555059963158422.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `2555059963158422/2332628092734897`, proves the walk constant `1963613326837873724622735050356963639197623094461110146002359062830356008557201493466248431368735096511675747/3131390760627387096372613611608485665998099357192949582461457262591452323953177554181860864684235843801354275` and policy constant `1963613326837873724622735050356963639197623094461110146002359062830356008557201493466248431368735096511675747/12525563042509548385490454446433942663992397428771798329845829050365809295812710216727443458736943375205417100`, and strictly improves the `1483677392581045/1354515203710553` no-lot lower bound.
**New on main (walk scale refined to `6593797318897889/6019771389180347`).**
`Trial/Rules/LedgerTwoPersonWalkEight6593797318897889.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `6593797318897889/6019771389180347`, proves the walk constant `4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619/7333308491665664392800388786151331778520305005059697817577911533694163919880411017008554785959762063839771682892800` and policy constant `4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619/29333233966662657571201555144605327114081220020238791270311646134776655679521644068034219143839048255359086731571200`, and strictly improves the `2555059963158422/2332628092734897` no-lot lower bound.
**New on main (walk scale refined to `154212398297809869/140787370043882878`).**
`Trial/Rules/LedgerTwoPersonWalkEight154212398297809869.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `154212398297809869/140787370043882878`, proves the walk constant `17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219/28066343681485692213283720721759152396369288903122546463370319620076725755076199886184696520032352665842341501773691220787200` and policy constant `17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219/112265374725942768853134882887036609585477155612490185853481278480306903020304799544738786080129410663369366007094764883148800`, and strictly improves the `6593797318897889/6019771389180347` no-lot lower bound.
**New on main (walk scale refined to `160806195616707758/146807141433063225`).**
`Trial/Rules/LedgerTwoPersonWalkEight160806195616707758.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `160806195616707758/146807141433063225`, proves the walk constant `61440921757129940239744860516306576014754695614490376618891054701558105252634378355423900880338298424910220678293037914/97980356970042142528929632201432396427741468772513999549798649232549623901384948101986847400148812094261590091552734375` and policy constant `30720460878564970119872430258153288007377347807245188309445527350779052626317189177711950440169149212455110339146518957/195960713940084285057859264402864792855482937545027999099597298465099247802769896203973694800297624188523180183105468750`, and strictly improves the `154212398297809869/140787370043882878` no-lot lower bound.
**New on main (walk scale refined to `93904224442838432783/85729350825519743053`).**
`Trial/Rules/LedgerTwoPersonWalkEight93904224442838432783.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `93904224442838432783/85729350825519743053`, proves the walk constant `546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381/871257863866643876288701712756744185801113742200998745057830083904389475864910109278044029258123124611762161208436154137831754763235764962227200` and policy constant `546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381/3485031455466575505154806851026976743204454968803994980231320335617557903459640437112176117032492498447048644833744616551327019052943059848908800`, and strictly improves the `160806195616707758/146807141433063225` no-lot lower bound.
**New on main (five-action exponent-four cap tightened to `936/625`).**
`Trial/Rules/RoughCapFiveFourTighterM2.lean` improves the ordered negative bounds to `1791/20000`, `1651/20000`, `767/10000` summing to `311/1250`, yielding `MenuMeanBound (Fin 5) 5 4 (936/625)`, `UniversalMenuBound 5 4 (936/625)`, and `sharpMenuConstant_five_four_lt_749_500_m2`.
**New on main (five-action exponent-four cap tightened to `859619/574000`).**
`Trial/Rules/RoughCapFiveFourTighterM9.lean` improves the first ordered negative bound to `257/2870`, giving ordered negative mass `285619/1148000`, yielding `MenuMeanBound (Fin 5) 5 4 (859619/574000)`, `UniversalMenuBound 5 4 (859619/574000)`, `sharpMenuConstant_five_four_lt_936_625_m9`, and a bracket against the symmetric witness of width below `3/250`.
**New on main (five-action exponent-four cap tightened to `442703211/295610000`).**
`Trial/Rules/RoughCapFiveFourTighterM9Refined.lean` improves the third ordered negative bound to `79/1030`, giving ordered negative mass `147093211/591220000`, yielding `MenuMeanBound (Fin 5) 5 4 (442703211/295610000)`, `UniversalMenuBound 5 4 (442703211/295610000)`, `sharpMenuConstant_five_four_lt_859619_574000_m9_refined`, and a bracket against the symmetric witness of width below `11426/1000000`.
**New on main (five-action exponent-four cap tightened to `262183057/175070000`).**
`Trial/Rules/RoughCapFiveFourFurtherM9.lean` improves the third ordered negative bound to `131/1708`, giving ordered negative mass `87113057/350140000`, yielding `MenuMeanBound (Fin 5) 5 4 (262183057/175070000)`, `UniversalMenuBound 5 4 (262183057/175070000)`, `sharpMenuConstant_five_four_lt_442703211_295610000_m9_further`, and a bracket against the symmetric witness of width below `11426/1000000`.
**New on main (five-action exponent-four cap tightened to `107451801/71750000`).**
`Trial/Rules/RoughCapFiveFourM4Tight.lean` improves the third ordered negative bound to `9587/125000`, giving ordered negative mass `35701801/143500000`, yielding `MenuMeanBound (Fin 5) 5 4 (107451801/71750000)`, `UniversalMenuBound 5 4 (107451801/71750000)`, `sharpMenuConstant_five_four_lt_262183057_175070000_m4`, and a bracket against the symmetric witness of width below `11426/1000000`.
**New on main (five-action exponent-four cap tightened to `93599/62500`).**
`Trial/Rules/RoughCapFiveFourM4TightenM3.lean` improves the first ordered negative bound to `44773/500000`, giving ordered negative mass `31099/125000`, yielding `MenuMeanBound (Fin 5) 5 4 (93599/62500)`, `UniversalMenuBound 5 4 (93599/62500)`, `sharpMenuConstant_five_four_lt_107451801_71750000_m3`, and a bracket against the symmetric witness of width below `11426/1000000`.
**New on main (five-action exponent-four cap tightened to `7487907/5000000`).**
`Trial/Rules/RoughCapFiveFourM3MoreTight.lean` improves the first ordered negative bound to `895447/10000000`, giving ordered negative mass `2487907/10000000`, yielding `MenuMeanBound (Fin 5) 5 4 (7487907/5000000)`, `UniversalMenuBound 5 4 (7487907/5000000)`, `sharpMenuConstant_five_four_lt_93599_62500_m3_more`, and a bracket against the symmetric witness of width below `11426/1000000`.
**New on main (five-action exponent-four cap tightened to `149757677/100000000`).**
`Trial/Rules/RoughCapFiveFourCrossReuseM9.lean` reuses three compatible scalar bounds to give ordered negative mass `49757677/200000000`, yielding `MenuMeanBound (Fin 5) 5 4 (149757677/100000000)`, `UniversalMenuBound 5 4 (149757677/100000000)`, `sharpMenuConstant_five_four_lt_7487907_5000000_crossReuse`, and an explicit bracket `[1486166/1000000, 149757677/100000000]` of width `1141077/100000000`.
**New on main (five-action exponent-four cap tightened to `7487883849/5000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM10.lean` improves the first ordered negative bound to `895440749/10000000000`, giving ordered negative mass `2487883849/10000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (7487883849/5000000000)`, `UniversalMenuBound 5 4 (7487883849/5000000000)`, `sharpMenuConstant_five_four_lt_149757677_100000000_m10`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `7487883799/5000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM11.lean` sharpens the second ordered negative bound to `82548605/1000000000`, giving ordered negative mass `2487883799/10000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (7487883799/5000000000)`, `UniversalMenuBound 5 4 (7487883799/5000000000)`, `sharpMenuConstant_five_four_lt_7487883849_5000000000_m11`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `74878837/50000000`).**
`Trial/Rules/RoughCapFiveFourTightenM12M2.lean` sharpens all three ordered negative bounds, giving ordered negative mass `248788370/1000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (74878837/50000000)`, `UniversalMenuBound 5 4 (74878837/50000000)`, `sharpMenuConstant_five_four_lt_7487883799_5000000000_m12`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `467992731/312500000`).**
`Trial/Rules/RoughCapFiveFourTightenM9R1.lean` sharpens the first ordered negative bound to `895440736/10000000000`, giving ordered negative mass `155492731/625000000`, yielding `MenuMeanBound (Fin 5) 5 4 (467992731/312500000)`, `UniversalMenuBound 5 4 (467992731/312500000)`, `sharpMenuConstant_five_four_lt_74878837_50000000_m9`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `74878836929/50000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM4.lean` sharpens the three ordered scalar bounds to `8954407359/100000000000`, `825486028/10000000000`, and `766956929/10000000000`, giving ordered negative mass `24878836929/100000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (74878836929/50000000000)`, `UniversalMenuBound 5 4 (74878836929/50000000000)`, `sharpMenuConstant_five_four_lt_467992731_312500000_m4`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `748788369263/500000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM13.lean` sharpens the three ordered scalar bounds to `89544073589/1000000000000`, `82548602778/1000000000000`, and `76695692896/1000000000000`, giving ordered negative mass `248788369263/1000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (748788369263/500000000000)`, `UniversalMenuBound 5 4 (748788369263/500000000000)`, `sharpMenuConstant_five_four_lt_74878836929_50000000000_m13`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `7487883692629/5000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM14.lean` sharpens the first ordered scalar bound to `895440735889/10000000000000`, keeping the other two, giving ordered negative mass `2487883692629/10000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692629/5000000000000)`, `UniversalMenuBound 5 4 (7487883692629/5000000000000)`, `sharpMenuConstant_five_four_lt_748788369263_500000000000_m14`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `74878836926287/50000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM15.lean` sharpens the three ordered scalar bounds to `8954407358889/100000000000000`, `8254860277799/100000000000000`, and `7669569289599/100000000000000`, giving ordered negative mass `24878836926287/100000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (74878836926287/50000000000000)`, `UniversalMenuBound 5 4 (74878836926287/50000000000000)`, `sharpMenuConstant_five_four_lt_7487883692629_5000000000000_m15`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `74878836926120/50000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM16M10.lean` sharpens the three ordered scalar bounds to `8954407358820/100000000000000`, `8254860277733/100000000000000`, and `7669569289567/100000000000000`, giving ordered negative mass `24878836926120/100000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (74878836926120/50000000000000)`, `UniversalMenuBound 5 4 (74878836926120/50000000000000)`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `748788369261199/500000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM17M8.lean` sharpens the first ordered scalar bound to `89544073588199/1000000000000000`, giving ordered negative mass `248788369261199/1000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (748788369261199/500000000000000)`, `UniversalMenuBound 5 4 (748788369261199/500000000000000)`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `748788369261196/500000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM18M7.lean` sharpens the first ordered scalar bound to `89544073588196/1000000000000000`, giving ordered negative mass `248788369261196/1000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (748788369261196/500000000000000)`, `UniversalMenuBound 5 4 (748788369261196/500000000000000)`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `467992730788247/312500000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM19M9.lean` sharpens the first ordered scalar bound to `27982522996311/312500000000000`, giving ordered negative mass `155492730788247/625000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (467992730788247/312500000000000)`, `UniversalMenuBound 5 4 (467992730788247/312500000000000)`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `14975767385223903/10000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM20M8.lean` sharpens the first ordered scalar bound to `1790881471763903/20000000000000000`, giving ordered negative mass `4975767385223903/20000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (14975767385223903/10000000000000000)`, `UniversalMenuBound 5 4 (14975767385223903/10000000000000000)`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `149757673852239029/100000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM21M7.lean` sharpens the first ordered scalar bound to `17908814717639029/200000000000000000`, giving ordered negative mass `49757673852239029/200000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (149757673852239029/100000000000000000)`, `UniversalMenuBound 5 4 (149757673852239029/100000000000000000)`, and an explicit symmetric-witness bracket.
**New on main (five-action exponent-four cap tightened to `1497576738522380963/1000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM22M5.lean` tightens all three ordered scalar bounds (to `179088147176390283/2000000000000000000`, `1650972055546561/20000000000000000`, and `7669569289566729/100000000000000000`), giving negative sum `497576738522380963/2000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (1497576738522380963/1000000000000000000)`, `UniversalMenuBound 5 4 (1497576738522380963/1000000000000000000)`, strictly below the previous cap by `9327/1000000000000000000`.
**New on main (five-action exponent-four cap tightened to `37439418463059522411/25000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM23M5.lean` tightens all three ordered scalar bounds to `8954407358819514019/100000000000000000000`, `8254860277732803419/100000000000000000000`, and `958696161195840923/12500000000000000000`, giving negative sum `12439418463059522411/50000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (37439418463059522411/25000000000000000000)`, `UniversalMenuBound 5 4 (37439418463059522411/25000000000000000000)`, strictly below M22M5 by `13/195312500000000000`.
**New on main (five-action exponent-four cap tightened to `374394184630595224109/250000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM5Cap.lean` sharpens the third ordered scalar bound to `38347846447833636919/500000000000000000000`, giving negative sum `124394184630595224109/500000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (374394184630595224109/250000000000000000000)`, `UniversalMenuBound 5 4 (374394184630595224109/250000000000000000000)`, strictly below M23M5 by `1/250000000000000000000`.
**New on main (five-action exponent-four cap tightened to `14975767385223808964133015087/10000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM5Precision30.lean` sharpens the three ordered negative-menu bounds to thirty decimal places, giving ordered negative mass `4975767385223808964133015087/20000000000000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (14975767385223808964133015087/10000000000000000000000000000)`, `UniversalMenuBound 5 4 (14975767385223808964133015087/10000000000000000000000000000)`, strictly below M5Cap by `226984913/10000000000000000000000000000`.
**New on main (five-action exponent-four cap tightened to `7487883692611904482066507543499/5000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM9Precision31.lean` lowers the first ordered scalar bound by `1/10^31`, giving ordered negative mass `2487883692611904482066507543499/10000000000000000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692611904482066507543499/5000000000000000000000000000000)`, `UniversalMenuBound 5 4 (7487883692611904482066507543499/5000000000000000000000000000000)`, strictly below Precision30 by `1/5000000000000000000000000000000`.
**New on main (five-action exponent-four cap tightened to `3743941846305952241033253771749/2500000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM9Precision32.lean` lowers the first ordered scalar bound by a further `1/10^31`, giving ordered negative mass `1243941846305952241033253771749/5000000000000000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (3743941846305952241033253771749/2500000000000000000000000000000)`, `UniversalMenuBound 5 4`, strictly below Precision31 by `1/5000000000000000000000000000000`.
**New on main (five-action exponent-four cap tightened to `7487883692611904482066507543497/5000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM9Precision33.lean` lowers the first ordered scalar bound by a further `1/10^31` to `895440735881951401850571617337/10000000000000000000000000000000`, giving ordered negative mass `2487883692611904482066507543497/10000000000000000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692611904482066507543497/5000000000000000000000000000000)`, `UniversalMenuBound 5 4`, strictly below Precision32 by `1/5000000000000000000000000000000`.
**New on main (five-action exponent-four cap tightened to `74878836926119044820665075434947/50000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM9Precision34Exact.lean` lowers the first ordered scalar bound by `23/10^32` to `8954407358819514018505716173347/10^32`, giving ordered negative mass `24878836926119044820665075434947/10^32`, yielding `MenuMeanBound (Fin 5) 5 4 (74878836926119044820665075434947/50000000000000000000000000000000)`, strictly below Precision33 by `23/50000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `74878836926119044820665075434864607/50000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM6Precision35.lean` lowers all three ordered negative scalar bounds to 35-digit ceilings, giving ordered negative mass `24878836926119044820665075434864607/100000000000000000000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (74878836926119044820665075434864607/50000000000000000000000000000000000)`, strictly below Precision34Exact by `82393/50000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `74878836926119044820665075434864605495548913676839/50000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM1Precision50.lean` lowers all three ordered negative scalar bounds to 50-digit ceilings, giving ordered negative mass `24878836926119044820665075434864605495548913676839/10^50`, yielding `MenuMeanBound (Fin 5) 5 4 (74878836926119044820665075434864605495548913676839/50000000000000000000000000000000000000000000000000)`, strictly below Precision35 by `1504451086323161/50000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `748788369261190448206650754348646054955489136768379489284246/500000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM3Precision60.lean` lowers all three ordered negative scalar bounds to 60-digit ceilings, giving ordered negative mass `248788369261190448206650754348646054955489136768379489284246/10^60`, yielding `MenuMeanBound (Fin 5) 5 4 (748788369261190448206650754348646054955489136768379489284246/500000000000000000000000000000000000000000000000000000000000)`, strictly below Precision50 by `5255357877/250000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `74878836926119044820665075434864605495548913676837948928424430294245590213095691/50000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM3Precision80.lean` lowers all three ordered negative scalar bounds to 80-digit ceilings, giving ordered negative mass `24878836926119044820665075434864605495548913676837948928424430294245590213095691/10^80`, yielding `MenuMeanBound (Fin 5) 5 4 (74878836926119044820665075434864605495548913676837948928424430294245590213095691/50000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below Precision60 by `169705754409786904309/50000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `3743941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourTightenM3Precision100.lean` lowers all three ordered negative scalar bounds to 100-digit ceilings, giving ordered negative mass `1243941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, yielding `MenuMeanBound (Fin 5) 5 4 (3743941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below Precision80 by `57868976226816680041/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `37439418463059522410332537717432302747774456838418974464212215147122795106547844921310237731833199589/25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourPrecision101M10.lean` keeps the first two ordered scalar bounds and lowers the third to a 101-digit ceiling, yielding `MenuMeanBound (Fin 5) 5 4 (37439418463059522410332537717432302747774456838418974464212215147122795106547844921310237731833199589/25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below Precision100 by `4/10^101`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `29951534770447617928266030173945842198219565470735179571369772117698236085238275937048190185466559671/20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourPrecision102M9.lean` keeps the first two ordered scalar bounds and lowers the third by `5/10^102`, yielding `MenuMeanBound (Fin 5) 5 4 (29951534770447617928266030173945842198219565470735179571369772117698236085238275937048190185466559671/20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below Precision101 by `1/10^101`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `748788369261190448206650754348646054955489136768379489284244302942455902130956898426204754636663991774243900266410900207/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourPrecision120M1.lean` keeps the first two ordered scalar bounds and lowers the third to a 120-digit ceiling, yielding `MenuMeanBound (Fin 5) 5 4 (748788369261190448206650754348646054955489136768379489284244302942455902130956898426204754636663991774243900266410900207/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below Precision102 by `756099733589099793/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917742439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourAnalyticOptimizationM1.lean` derives the five-action stationary-point equation and all three ordered scalar bounds from scratch via exact rational polynomial certificates, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917742439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below Precision120 by `20000000001/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917542439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourAnalyticTightenedM9.lean` lowers the first two normalized analytic boundary caps by `10^-101` each and recomputes the certificates, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917542439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below AnalyticOptimizationM1 by `1/25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourAnalyticTightenedM3.lean` lowers the boundary caps again and recomputes certificates, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below AnalyticTightenedM9 by `19/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002048999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourAnalyticTightenedM8.lean` lowers the third normalized analytic scalar by `1/10^121` and recomputes certificates, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002048999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below AnalyticTightenedM3 by `1/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (five-action exponent-four cap tightened to `7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002047999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFourAnalyticTightenedNextM8.lean` lowers the third normalized analytic scalar by another `1/10^121` and recomputes certificates, yielding `MenuMeanBound (Fin 5) 5 4 (7487883692611904482066507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002047999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)`, strictly below AnalyticTightenedM8 by `1/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with bracket packaged.
**New on main (six-action exponent-five cap tightened to `41339021/25000000`).**
`Trial/Rules/RoughCapSixFiveFurther.lean` refines the four ordered negative bounds further, yielding `MenuMeanBound (Fin 6) 6 5 (41339021/25000000)`, `sharpMenuConstant_six_five_lt_ordered`, and a bracket against `sixFiveWitnessValue` of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `2066951/1250000`).**
`Trial/Rules/RoughCapSixFiveTightM10.lean` sharpens the first ordered negative bound to `9072163/100000000`, giving four-negative sum `16339020/50000000`, yielding `MenuMeanBound (Fin 6) 6 5 (2066951/1250000)`, `UniversalMenuBound 6 5 (2066951/1250000)`, `sharpMenuConstant_six_five_lt_previous`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `413390179/250000000`).**
`Trial/Rules/RoughCapSixFiveTightM12.lean` sharpens all four ordered negative bounds, giving four-negative sum `163390179/500000000`, yielding `MenuMeanBound (Fin 6) 6 5 (413390179/250000000)`, `UniversalMenuBound 6 5 (413390179/250000000)`, `sharpMenuConstant_six_five_lt_previous`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `82678035799/50000000000`).**
`Trial/Rules/RoughCapSixFiveTightM13.lean` sharpens the first ordered negative bound to `9072161899/100000000000`, giving four-negative sum `32678035799/100000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (82678035799/50000000000)`, `UniversalMenuBound 6 5 (82678035799/50000000000)`, `sharpMenuConstant_six_five_lt_tightM12`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `4133901781/2500000000`).**
`Trial/Rules/RoughCapSixFiveTightM14.lean` sharpens all four ordered negative bounds, giving four-negative sum `1633901781/5000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (4133901781/2500000000)`, `UniversalMenuBound 6 5 (4133901781/2500000000)`, `sharpMenuConstant_six_five_lt_tightM13`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `8267803561/5000000000`).**
`Trial/Rules/RoughCapSixFiveTightM15.lean` sharpens the second ordered negative bound to `420230141/5000000000`, giving four-negative sum `3267803561/10000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (8267803561/5000000000)`, `UniversalMenuBound 6 5 (8267803561/5000000000)`, `sharpMenuConstant_six_five_lt_tightM14`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `82678035609/50000000000`).**
`Trial/Rules/RoughCapSixFiveScalarCertificateM7.lean` sharpens the second ordered negative bound to `8404602819/100000000000`, giving four-negative sum `32678035609/100000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (82678035609/50000000000)`, `UniversalMenuBound 6 5 (82678035609/50000000000)`, `sharpMenuConstant_six_five_lt_tightM15`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `82678035608/50000000000`).**
`Trial/Rules/RoughCapSixFiveScalarCertificateM8.lean` sharpens the second ordered negative bound to `8404602818/100000000000`, giving four-negative sum `32678035608/100000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (82678035608/50000000000)`, `UniversalMenuBound 6 5 (82678035608/50000000000)`, `sharpMenuConstant_six_five_lt_tightM7`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `82678035603/50000000000`).**
`Trial/Rules/RoughCapSixFiveRootIsolationM9.lean` sharpens the second ordered negative bound to `8404602813/100000000000`, giving four-negative sum `32678035603/100000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (82678035603/50000000000)`, `UniversalMenuBound 6 5 (82678035603/50000000000)`, `sharpMenuConstant_six_five_lt_tightM8`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `82678035589/50000000000`).**
`Trial/Rules/RoughCapSixFiveRefinedM4.lean` sharpens three ordered negative bounds, giving four-negative sum `32678035589/100000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (82678035589/50000000000)`, `UniversalMenuBound 6 5 (82678035589/50000000000)`, `sharpMenuConstant_six_five_lt_m9_cap`, and a bracket against the existing witness of width below `1/8`.
**New on main (three-action exponent-sixteen cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeSixteen.lean` extends the classification to exponent sixteen, proves `(15/16)^31 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 16 (1326978267481830/1000000000000000)`, `sharpMenuConstant_three_sixteen_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 16 < 4/3`.
**New on main (three-action exponent-seventeen cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeSeventeen.lean` derives the exponent-seventeen two-level profile on `[7/6, ∞)`, proves `(16/17)^33 ≤ 17/125`, establishes a unique maximizer and packages `MenuMeanBound (Fin 3) 3 17 (1327019489181929/1000000000000000)`, `sharpMenuConstant_three_seventeen_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 17 < 4/3`.
**New on main (three-action exponent-eighteen cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeEighteen.lean` derives the exponent-eighteen two-level profile on `[8/7, ∞)`, proves `(17/18)^35 ≤ 17/125`, establishes a unique maximizer and packages `MenuMeanBound (Fin 3) 3 18 (1327053848603393/1000000000000000)`, `sharpMenuConstant_three_eighteen_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 18 < 4/3`.
**New on main (three-action exponent-nineteen cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeNineteen.lean` derives the exponent-nineteen two-level profile on `[9/8, ∞)`, proves `(18/19)^37 ≤ 17/125`, establishes a unique maximizer and packages `MenuMeanBound (Fin 3) 3 19 (1327082788499089/1000000000000000)`, `sharpMenuConstant_three_nineteen_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 19 < 4/3`.
**New on main (five-action exponent-five cap tightened to `1507/1000`).**
`Trial/Rules/RoughCapFiveFiveShrink.lean` sharpens the ordered negative bounds and the three-entry negative mass to `507/2000`, yielding `MenuMeanBound (Fin 5) 5 5 (1507/1000)`, `UniversalMenuBound 5 5 (1507/1000)`, and `sharpMenuConstant_five_five_lt_151_100`.
**New on main (five-action exponent-five cap tightened to `1883/1250`).**
`Trial/Rules/RoughCapFiveFiveShrinkFloor.lean` further sharpens the ordered negative-mass estimate to `633/2500`, yielding `MenuMeanBound (Fin 5) 5 5 (1883/1250)`, `UniversalMenuBound 5 5 (1883/1250)`, and `sharpMenuConstant_five_five_lt_151_100`.
**New on main (five-action exponent-five cap tightened to `23537/15625`).**
`Trial/Rules/RoughCapFiveFiveShrinkRefined.lean` sharpens the ordered negative bounds further, yielding `MenuMeanBound (Fin 5) 5 5 (23537/15625)`, `UniversalMenuBound 5 5 (23537/15625)`, `sharpMenuConstant_five_five_lt_1883_1250`, and a bracket against the existing exponent-five lower witness.
**New on main (five-action exponent-five cap tightened to `1506367/1000000`).**
`Trial/Rules/RoughCapFiveFiveFurther.lean` uses the refined ordered negative bounds `453609/5000000`, `210117/2500000`, and `784149/10000000` summing to `506367/2000000`, yielding `MenuMeanBound (Fin 5) 5 5 (1506367/1000000)`, `sharpMenuConstant_five_five_lt_23537_15625`, and a bracket against the existing lower witness of width below `1/5`.
**New on main (six-action exponent-four cap tightened to `8205127/5000000`).**
`Trial/Rules/RoughCapSixFourTighter.lean` refines all four ordered negative scalar bounds via degree-7 rational certificates, yielding aggregate bound `3205127/10000000`, `MenuMeanBound (Fin 6) 6 4 (8205127/5000000)`, strict improvement over `8219/5000`, and a bracket against `sixSymFourWitnessValue` of width below `47/500`.
**New on main (six-action exponent-four cap tightened to `82051253/50000000`).**
`Trial/Rules/RoughCapSixFourFurther.lean` sharpens the five- and three-smaller negative bounds further, reducing the aggregate to `32051253/100000000` and yielding `MenuMeanBound (Fin 6) 6 4 (82051253/50000000)`, `UniversalMenuBound 6 4 (82051253/50000000)`, and `sharpMenuConstant_six_four_lt_8205127_5000000`.
**New on main (six-action exponent-four cap tightened to `82051251/50000000`).**
`Trial/Rules/RoughCapSixFourSymOrderedM7.lean` lowers the two-smaller-entry bound to `8954408/100000000`, giving negative mass `32051251/100000000`, yielding `MenuMeanBound (Fin 6) 6 4 (82051251/50000000)`, `UniversalMenuBound 6 4 (82051251/50000000)`, `sharpMenuConstant_six_four_lt_82051253_50000000`, and a symmetric-witness bracket of width below `47/500`.
**New on main (six-action exponent-four cap tightened to `164102501/100000000`).**
`Trial/Rules/RoughCapSixFourSymOrderedM8.lean` lowers the two-smaller-entry bound to `17908815/200000000`, giving negative mass `64102501/200000000`, yielding `MenuMeanBound (Fin 6) 6 4 (164102501/100000000)`, `UniversalMenuBound 6 4 (164102501/100000000)`, `sharpMenuConstant_six_four_lt_82051251_50000000`, and a symmetric-witness bracket of width below `47/500`.
**New on main (three-action exponent-fourteen cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeFourteen.lean` extends the classification to exponent fourteen, proves `(13/14)^27 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 14 (1326866659109868/1000000000000000)`, `sharpMenuConstant_three_fourteen_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 14 < 4/3`.
**New on main (three-action exponent-thirteen cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeThirteen.lean` extends the classification to exponent thirteen, proves `(12/13)^25 ≤ 17/125`, establishes uniqueness of the maximizer, and packages `MenuMeanBound (Fin 3) 3 13 (1326789732560054/1000000000000000)`, `sharpMenuConstant_three_thirteen_bracket_explicit` with interval width `10⁻¹⁵`, and `sharpMenuConstant 3 13 < 4/3`.
**New on main (twenty-three-entry exponent-two bracket below `10⁻³⁴`).**
`Trial/Rules/RoughCapFourTwentyThreeTwoMerge.lean` certifies the twenty-three-entry envelope `44/(22+X²)-1/(1+X)`, constructs the symmetric twenty-three-entry witness, and packages `MenuMeanBound (Fin 23) 23 2` with a bracket below `10⁻³⁴`.
**New on main (walk scale refined to `1184396087/1081287964`).**
`Trial/Rules/LedgerTwoPersonWalkEight1184396087.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1184396087/1081287964`, proves the walk constant `27742669754340645916644961330634071816422242018289195511555867814073/44241469823275377606090759067273918475078769452846475528018224742400` and policy constant `27742669754340645916644961330634071816422242018289195511555867814073/176965879293101510424363036269095673900315077811385902112072898969600`, and strictly improves the `54570949/49820251` no-lot lower bound.
**New on main (four-action exponent-four cap sharpened to `882887/625000`).**
`Trial/Rules/RoughCapFourFourSharpen.lean` certifies the sharper positive bound `1507887/1250000` by a square-plus-linear scalar certificate, propagates it through the three-ratio power-mean reduction and the ordered sign cases, and sharpens the four-action exponent-four cap to `882887/625000` with bracket width below `10⁻⁷` against the existing symmetric witness.
**New on main (five-action exponent-four cap tightened to `77/50`).**
`Trial/Rules/RoughCapFiveFourTighter.lean` proves the improved two-smaller-entry negative bound `9/100`, splits the at-most-five-entry exponent-four coefficients by sign cases, and derives `sum_abs_menuCoeff_four_le_seventySeven_fiftieths`, `MenuMeanBound (Fin 5) 5 4 (77/50)` and a bracket against `fiveSymFourWitnessValue` of width below `1/10`.
**New on main (walk scale refined to `4011639/3662404`).**
`Trial/Rules/LedgerTwoPersonWalkEight4011639.lean` evaluates the eighth-moment minorant at the closer continued-fraction scale `4011639/3662404`, proves the walk constant `141880404522084842179170179120799841648175984587257/226257879676335570657835564141472008411734763110400` and policy constant `141880404522084842179170179120799841648175984587257/905031518705342282631342256565888033646939052441600`, and strictly improves the `1946702/1777231` no-lot lower bound.
**New on main (coherence of the finite-chain layers).** `Trial/Rules/EndlessChainScalarCoherence.lean`
packs scalar chain data into the product-contraction data (`toProductData`) and proves that the
backward scalar nested fixed points, the product map fixed points and the list-based recursion
agree (`roomMap_eq_generalChainRoomMap`, `nestedFixedPoints_iff_isFixedPt`,
`isFixedPt_of_nestedFixedPoints`, `nestedFixedPoints_of_isFixedPt`), transfers positivity,
existence and uniqueness between the scalar and product layers
(`exists_positive_nestedFixedPoints_iff_exists_productFixedPoint`,
`nestedFixedPoints_unique_of_productContraction`,
`generalChainProductMap_fixedPoint_unique_of_contractionOn`, `_of_roomUnique`,
`_of_strictMono_sub`, `nestedFixedPoints_unique_of_roomLipschitz`), and identifies the uniform
ladder with the scalar nested fixed point and product fixed point
(`uniformNestedFixedPoints_iff_nestedFixedPoints`, `ladderValue_nestedFixedPoints`,
`ladderValue_isFixedPt`, `eq_ladderValue_of_nestedFixedPoints`).
**New on main (walk scale refined to `187969255081293573324/171605508792472549331`).**
`Trial/Rules/LedgerTwoPersonWalkEight187969255081293573324.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `187969255081293573324/171605508792472549331`, proves the walk constant `68703251368089428303951435929312527622075470437972048374288280522445468273355467700570665569390965069410708334611131162468572031373893054963988/109561655351740720355278342545750666984031198622162339003083384756641813646985312937170620315906307794150844084515492854476324005205583230430275` and policy constant `17175812842022357075987858982328131905518867609493012093572070130611367068338866925142666392347741267352677083652782790617143007843473263740997/109561655351740720355278342545750666984031198622162339003083384756641813646985312937170620315906307794150844084515492854476324005205583230430275`, and strictly improves the `93904224442838432783/85729350825519743053` no-lot lower bound.
**New on main (walk scale refined to `281873479524132006107/257334859617992292384`).**
`Trial/Rules/LedgerTwoPersonWalkEight281873479524132006107.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `281873479524132006107/257334859617992292384`, proves the walk constant `399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151/637689198770354379125291758270120522512937858982910117294494092188251016133255287166439401529276959789090447489381117309893312101478646581873868800` and policy constant `399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151/2550756795081417516501167033080482090051751435931640469177976368753004064533021148665757606117107839156361789957524469239573248405914586327495475200`, and strictly improves the `187969255081293573324/171605508792472549331` no-lot lower bound.

**New on main (walk scale refined to `751716214129557585538/686275228028457134099`).**
`Trial/Rules/LedgerTwoPersonWalkEight751716214129557585538.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `751716214129557585538/686275228028457134099`, proves the walk constant `1123949952119184767255853727956353684619263689159530144011140737994697735570620921323916492338533928079807455137465677242225132152951099772014381163/1792372483609752955553388064116142749404955799047515935415575956012300150344221440526373198407368332389221021555444552081294264424217233034898217475` and policy constant `1123949952119184767255853727956353684619263689159530144011140737994697735570620921323916492338533928079807455137465677242225132152951099772014381163/7169489934439011822213552256464570997619823196190063741662303824049200601376885762105492793629473329556884086221778208325177057696868932139592869900`, and strictly improves the `281873479524132006107/257334859617992292384` no-lot lower bound.

**New on main (walk scale refined to `27343657188188205085475/24963243068642449119948`).**
`Trial/Rules/LedgerTwoPersonWalkEight27343657188188205085475.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `27343657188188205085475/24963243068642449119948`, proves the walk constant `184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121/294569447667073666003376077905636354903277101039405894349729925351558339141797436904691069313187380987478978977252631863683430829771056888421406255650038611968` and policy constant `184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121/1178277790668294664013504311622545419613108404157623577398919701406233356567189747618764277252749523949915915909010527454733723319084227553685625022600154447872`, and strictly improves the `751716214129557585538/686275228028457134099` no-lot lower bound.

**New on main (walk scale refined to `28095373402317762671013/25649518296670906254047`).**
`Trial/Rules/LedgerTwoPersonWalkEight28095373402317762671013.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `28095373402317762671013/25649518296670906254047`, proves the walk constant `117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471/186979700151780291401992838513686826860339825574275263687664630725864874200165456516772971761556047593315097448242893862268397784581793482083861027272910911052800` and policy constant `117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471/747918800607121165607971354054747307441359302297101054750658522903459496800661826067091887046224190373260389792971575449073591138327173928335444109091643644211200`, and strictly improves the `27343657188188205085475/24963243068642449119948` no-lot lower bound.

**New on main (walk scale refined to `55439030590505967756488/50612761365313355373995`).**
`Trial/Rules/LedgerTwoPersonWalkEight55439030590505967756488.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `55439030590505967756488/50612761365313355373995`, proves the walk constant `106701107747953217163784139986610595725841268800157157597296675908382659478120317259366776159883261267826224278733784815701094257721750394339336110051837959552/170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375` and policy constant `26675276936988304290946034996652648931460317200039289399324168977095664869530079314841694039970815316956556069683446203925273564430437598584834027512959489888/170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375`, and strictly improves the `28095373402317762671013/25649518296670906254047` no-lot lower bound.

**New on main (walk scale refined to `83534403992823730427501/76262279661984261628042`).**
`Trial/Rules/LedgerTwoPersonWalkEight83534403992823730427501.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `83534403992823730427501/76262279661984261628042`, proves the walk constant `240839187317155987687224312315153465265762098047514348477146105547112158792210001864255956669827169335428013443620529695432027321574688490402215031615661953257415051/384068286589001342901000393150339935153634104042319899013290560348654681424545105119251345071256622155168959656643801468782750850318290023863501201347000882105548800` and policy constant `240839187317155987687224312315153465265762098047514348477146105547112158792210001864255956669827169335428013443620529695432027321574688490402215031615661953257415051/1536273146356005371604001572601359740614536416169279596053162241394618725698180420477005380285026488620675838626575205875131003401273160095454004805388003528422195200`, and strictly improves the `55439030590505967756488/50612761365313355373995` no-lot lower bound.

**New on main (walk scale refined to `1726127110446980576306508/1575858354604998587934835`).**
`Trial/Rules/LedgerTwoPersonWalkEight1726127110446980576306508.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1726127110446980576306508/1575858354604998587934835`, proves the walk constant `3026697028960396422310434607009421260014253464334810509992753776888225920390251244496209726907192977731527800352014681912119541322582341054809203956161318537000752567332/4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375` and policy constant `756674257240099105577608651752355315003563366083702627498188444222056480097562811124052431726798244432881950088003670478029885330645585263702300989040329634250188141833/4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375`, and strictly improves the `83534403992823730427501/76262279661984261628042` no-lot lower bound.

**New on main (walk scale refined to `6988042845780746035653533/6379695698081978613367382`).**
`Trial/Rules/LedgerTwoPersonWalkEight6988042845780746035653533.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `6988042845780746035653533/6379695698081978613367382`, proves the walk constant `6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971/11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800` and policy constant `6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971/44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200`, and strictly improves the `1726127110446980576306508/1575858354604998587934835` no-lot lower bound.
**New on main (walk scale refined to `15702212802008472647613574/14335249750768955814669599`).**
`Trial/Rules/LedgerTwoPersonWalkEight15702212802008472647613574.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `15702212802008472647613574/14335249750768955814669599`, proves the walk constant `1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743/3110117912101539239983816909327255560173713260475019184695949232161696528297402565402823054865764909623737911512983308613139780197550587087612269190672093667183225047700383179975` and policy constant `1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743/12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900`, and strictly improves the `6988042845780746035653533/6379695698081978613367382` no-lot lower bound.

**New on main (walk scale refined to `69796894053814636626107829/63720694701157801872045778`).**
`Trial/Rules/LedgerTwoPersonWalkEight69796894053814636626107829.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `69796894053814636626107829/63720694701157801872045778`, proves the walk constant `68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219/109195182633419793210739392568175361281751100759586333636803352415870163428973361390915183155874681088607204443953478049012423041447744852022397520865885998494767563149818906644083507200` and policy constant `68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219/436780730533679172842957570272701445127004403038345334547213409663480653715893445563660732623498724354428817775813912196049692165790979408089590083463543993979070252599275626576334028800`, and strictly improves the `15702212802008472647613574/14335249750768955814669599` no-lot lower bound.

**New on main (walk scale refined to `155296000909637745899829232/141776639153084559558761155`).**
`Trial/Rules/LedgerTwoPersonWalkNine155296000909637745899829232.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `155296000909637745899829232/141776639153084559558761155`, proves the walk constant `20629248167273822245471233700362689806630183816410299387203440414193142478519261458321380840202087655658850284776647106931154959125481828316056943378070183558073822231095881278249344/32897636325231702159603791887259810209750381507713163379071270474916786995876873908653636174522597052774624617015066931310351534551871080350609873152929424267985042451936426766765625` and policy constant `5157312041818455561367808425090672451657545954102574846800860103548285619629815364580345210050521913914712571194161776732788739781370457079014235844517545889518455557773970319562336/32897636325231702159603791887259810209750381507713163379071270474916786995876873908653636174522597052774624617015066931310351534551871080350609873152929424267985042451936426766765625`, and strictly improves the `69796894053814636626107829/63720694701157801872045778` no-lot lower bound.

**New on main (walk scale refined to `380388895873090128425766293/347273973007326920989568088`).**
`Trial/Rules/LedgerTwoPersonWalkTen380388895873090128425766293.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `380388895873090128425766293/347273973007326920989568088`, proves the walk constant `3259440557873373476586872423333761917270610358455453300978159201293156367150587608944314666253734414747147548527098629378698043963570275738104522058761337401320892188650048284671279197212257/5197857392919174845808470561696157622652877731790631048045715154060620223241036676848618985639558573457218553453627628501282470563693601182302767547970664397064616488589836254785850205798400` and policy constant `3259440557873373476586872423333761917270610358455453300978159201293156367150587608944314666253734414747147548527098629378698043963570275738104522058761337401320892188650048284671279197212257/20791429571676699383233882246784630490611510927162524192182860616242480892964146707394475942558234293828874213814510514005129882254774404729211070191882657588258465954359345019143400823193600`, and strictly improves the `155296000909637745899829232/141776639153084559558761155` no-lot lower bound.

**New on main (walk scale refined to `916073792655818002751361818/836324585167738401537897331`).**
`Trial/Rules/LedgerTwoPersonWalkEleven916073792655818002751361818.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `916073792655818002751361818/836324585167738401537897331`, proves the walk constant `4486242655157632671827741763027549661919964197100518479753871654886457674314530280489254540895758841968092704339537043047049331654728948918507083963580679662914781110002464759810127821469518/7154249061303595337896309001268338892050227309543085522025946236194067088512723384861538978008768876847636066268731445269976934784646547347247971125122153888570090603951700706137990598330275` and policy constant `2243121327578816335913870881513774830959982098550259239876935827443228837157265140244627270447879420984046352169768521523524665827364474459253541981790339831457390555001232379905063910734759/14308498122607190675792618002536677784100454619086171044051892472388134177025446769723077956017537753695272132537462890539953869569293094694495942250244307777140181207903401412275981196660550`, and strictly improves the `380388895873090128425766293/347273973007326920989568088` no-lot lower bound.

**New on main (walk scale refined to `1296462688528908131177128111/1183598558175065322527465419`).**
`Trial/Rules/LedgerTwoPersonWalkTwelve1296462688528908131177128111.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1296462688528908131177128111/1183598558175065322527465419`, proves the walk constant `52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133/83304978650854342727416207453228975875597082564921843572433032285239990015435944470886868740325625763410218093018223435222826335495314350180048083087724250265876487014200817196695789302618598400` and policy constant `52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133/333219914603417370909664829812915903502388330259687374289732129140959960061743777883547474961302503053640872372072893740891305341981257400720192332350897001063505948056803268786783157210474393600`, and strictly improves the `916073792655818002751361818/836324585167738401537897331` no-lot lower bound.
**New on main (walk scale refined to `2212536481184726133928489929/2019923143342803724065362750`).**
`Trial/Rules/LedgerTwoPersonWalkThirteen2212536481184726133928489929.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `2212536481184726133928489929/2019923143342803724065362750`, proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the `1296462688528908131177128111/1183598558175065322527465419` no-lot lower bound.
**New on main (walk scale refined to `3508999169713634265105618040/3203521701517869046592828169`).**
`Trial/Rules/LedgerTwoPersonWalkFourteen3508999169713634265105618040.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `3508999169713634265105618040/3203521701517869046592828169`, proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the `2212536481184726133928489929/2019923143342803724065362750` no-lot lower bound.
**New on main (walk scale refined to `16248533160039263194350962089/14834009949414279910436675426`).**
`Trial/Rules/LedgerTwoPersonWalkFifteen16248533160039263194350962089.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `16248533160039263194350962089/14834009949414279910436675426` (partial quotient `4` from Fourteen and Thirteen), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Fourteen no-lot lower bound.
**New on main (walk scale refined to `68503131809870687042509466396/62539561499174988688339529873`).**
`Trial/Rules/LedgerTwoPersonWalkSixteen68503131809870687042509466396.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `68503131809870687042509466396/62539561499174988688339529873` (partial quotient `4`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Fifteen no-lot lower bound.
**New on main (walk scale refined to `84751664969909950236860428485/77373571448589268598776205299`).**
`Trial/Rules/LedgerTwoPersonWalkSeventeen84751664969909950236860428485.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `84751664969909950236860428485/77373571448589268598776205299` (partial quotient `1`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Sixteen no-lot lower bound.
**New on main (walk scale refined to `238006461749690587516230323366/217286704396353525885891940471`).**
`Trial/Rules/RoughCapFourLedgerWalkEighteen238006461749690587516230323366.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `238006461749690587516230323366/217286704396353525885891940471` (partial quotient `2`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Seventeen no-lot lower bound.
**New on main (walk scale refined to `322758126719600537753090751851/294660275844942794484668145770`).**
`Trial/Rules/RoughCapFourLedgerWalkNineteen322758126719600537753090751851.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `322758126719600537753090751851/294660275844942794484668145770` (partial quotient `1`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Eighteen no-lot lower bound.
**New on main (walk scale refined to `560764588469291125269321075217/511946980241296320370560086241`).**
`Trial/Rules/RoughCapFourLedgerWalkTwenty560764588469291125269321075217.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `560764588469291125269321075217/511946980241296320370560086241` (partial quotient `1`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Nineteen no-lot lower bound.
**New on main (walk scale refined to `883522715188891663022411827068/806607256086239114855228232011`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentyOne883522715188891663022411827068.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `883522715188891663022411827068/806607256086239114855228232011` (partial quotient `1`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty no-lot lower bound.
**New on main (walk scale refined to `1444287303658182788291732902285/1318554236327535435225788318252`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentyTwo1444287303658182788291732902285.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1444287303658182788291732902285/1318554236327535435225788318252` (partial quotient `1`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-One no-lot lower bound.
**New on main (walk scale refined to `2327810018847074451314144729353/2125161492413774550081016550263`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentyThree2327810018847074451314144729353.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `2327810018847074451314144729353/2125161492413774550081016550263` (partial quotient `1`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-Two no-lot lower bound.
**New on main (walk scale refined to `3772097322505257239605877631638/3443715728741309985306804868515`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentyFour3772097322505257239605877631638.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `3772097322505257239605877631638/3443715728741309985306804868515` (partial quotient `1`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-Three no-lot lower bound.
**New on main (walk scale refined to `9872004663857588930525899992629/9012592949896394520694626287293`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentyFive9872004663857588930525899992629.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `9872004663857588930525899992629/9012592949896394520694626287293` (partial quotient `2`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-Four no-lot lower bound.
**New on main (walk scale refined to `33388111314078024031183577609525/30481494578430493547390683730394`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentySix33388111314078024031183577609525.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `33388111314078024031183577609525/30481494578430493547390683730394` (partial quotient `3`), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, strictly improves the Twenty-Five no-lot lower bound, and also certifies that the partial-quotient-one mediant `(p25+p24)/(q25+q24)` is strictly worse than Twenty-Five.
**New on main (walk scale refined to `43260115977935612961709477602154/39494087528326888068085310017687`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentySeven43260115977935612961709477602154.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `43260115977935612961709477602154/39494087528326888068085310017687` (partial quotient `1`, verified at high precision by rational bisection rather than assumed), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-Six no-lot lower bound.
**New on main (walk scale refined to `119908343269949249954602532813833/109469669635084269683561303765768`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentyEight119908343269949249954602532813833.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `119908343269949249954602532813833/109469669635084269683561303765768` (partial quotient `2`, confirmed between the k=2 and k=3 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-Seven no-lot lower bound.
**New on main (walk scale refined to `163168459247884862916312010415987/148963757163411157751646613783455`).**
`Trial/Rules/RoughCapFourLedgerWalkTwentyNine163168459247884862916312010415987.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `163168459247884862916312010415987/148963757163411157751646613783455` (partial quotient `1`, confirmed between the k=2 and k=1 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-Eight no-lot lower bound.
**New on main (walk scale refined to `772582180261488701619850574477781/705324698288728900690147758899588`).**
`Trial/Rules/RoughCapFourLedgerWalkThirty772582180261488701619850574477781.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `772582180261488701619850574477781/705324698288728900690147758899588` (partial quotient `4`, confirmed between the k=4 and k=5 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Twenty-Nine no-lot lower bound.
**New on main (walk scale refined to `935750639509373564536162584893768/854288455452140058441794372683043`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtyOne935750639509373564536162584893768.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `935750639509373564536162584893768/854288455452140058441794372683043` (partial quotient `1`, confirmed between the k=2 and k=1 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty no-lot lower bound.
**New on main (walk scale refined to `2644083459280235830692175744265317/2413901609193009017573736504265674`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtyTwo2644083459280235830692175744265317.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `2644083459280235830692175744265317/2413901609193009017573736504265674` (partial quotient `2`, confirmed between the k=2 and k=3 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-One no-lot lower bound.
**New on main (walk scale refined to `6223917558069845225920514073424402/5682091673838158093589267381214391`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtyThree6223917558069845225920514073424402.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `6223917558069845225920514073424402/5682091673838158093589267381214391` (partial quotient `2`, confirmed between the k=3 intermediate and the new scale by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Two no-lot lower bound.
**New on main (walk scale refined to `8868001017350081056612689817689719/8095993283031167111163003885480065`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtyFour8868001017350081056612689817689719.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `8868001017350081056612689817689719/8095993283031167111163003885480065` (partial quotient `1`, confirmed between the new scale and the k=2 mediant by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Three no-lot lower bound.
**New on main (walk scale refined to `23959919592770007339145893708803840/21874078239900492315915275152174521`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtyFive23959919592770007339145893708803840.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `23959919592770007339145893708803840/21874078239900492315915275152174521` (partial quotient `2`, confirmed between the next intermediate and the new scale by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Four no-lot lower bound.
**New on main (walk scale refined to `32827920610120088395758583526493559/29970071522931659427078279037654586`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtySix32827920610120088395758583526493559.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `32827920610120088395758583526493559/29970071522931659427078279037654586` (partial quotient `1`, confirmed between the new scale and the next intermediate by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Five no-lot lower bound.
**New on main (walk scale refined to `56787840202890095734904477235297399/51844149762832151742993554189829107`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtySeven56787840202890095734904477235297399.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `56787840202890095734904477235297399/51844149762832151742993554189829107` (partial quotient `1`, confirmed between the next intermediate and the new scale by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Six no-lot lower bound.
**New on main (walk scale refined to `316767121624570567070280969702980554/289190820337092418142046049986800121`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtyEight316767121624570567070280969702980554.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `316767121624570567070280969702980554/289190820337092418142046049986800121` (partial quotient `5`, confirmed between the quotient-6 mediant and the new scale by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Seven no-lot lower bound.
**New on main (walk scale refined to `1007089205076601796945747386344239061/919416610774109406169131704150229470`).**
`Trial/Rules/RoughCapFourLedgerWalkThirtyNine1007089205076601796945747386344239061.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1007089205076601796945747386344239061/919416610774109406169131704150229470` (partial quotient `3`, confirmed between the k=4 intermediate fraction and the new scale by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Eight no-lot lower bound.
**New on main (walk scale refined to `1323856326701172364016028356047219615/1208607431111201824311177754137029591`).**
`Trial/Rules/RoughCapFourLedgerWalkForty1323856326701172364016028356047219615.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `1323856326701172364016028356047219615/1208607431111201824311177754137029591` (partial quotient `1`, confirmed between the k=1 and k=2 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Thirty-Nine no-lot lower bound.
**New on main (walk scale refined to `6302514511881291253009860810533117521/5753846335218916703413842720698347834`).**
`Trial/Rules/RoughCapFourLedgerWalkFortyOne6302514511881291253009860810533117521.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `6302514511881291253009860810533117521/5753846335218916703413842720698347834` (partial quotient `4`, confirmed between the k=5 and k=4 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty no-lot lower bound.
**New on main (walk scale refined to `7626370838582463617025889166580337136/6962453766330118527725020474835377425`).**
`Trial/Rules/RoughCapFourLedgerWalkFortyTwo7626370838582463617025889166580337136.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `7626370838582463617025889166580337136/6962453766330118527725020474835377425` (partial quotient `1`, confirmed between the k=1 and k=2 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-One no-lot lower bound.
**New on main (walk scale refined to `13928885350463754870035749977113454657/12716300101549035231138863195533725259`).**
`Trial/Rules/RoughCapFourLedgerWalkFortyThree13928885350463754870035749977113454657.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `13928885350463754870035749977113454657/12716300101549035231138863195533725259` (partial quotient `1`, confirmed between the k=2 intermediate fraction and the new scale by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-Two no-lot lower bound.
**New on main (walk scale refined to `49413026889973728227133139097920701107/45111354070977224221141610061436553202`).**
`Trial/Rules/RoughCapFourLedgerWalkFortyFour49413026889973728227133139097920701107.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `49413026889973728227133139097920701107/45111354070977224221141610061436553202` (partial quotient `3`, confirmed between the k=3 and k=4 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-Three no-lot lower bound.
**New on main (walk scale refined to `63341912240437483097168889075034155764/57827654172526259452280473256970278461`).**
`Trial/Rules/RoughCapFourLedgerWalkFortyFive63341912240437483097168889075034155764.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `63341912240437483097168889075034155764/57827654172526259452280473256970278461` (partial quotient `1`, confirmed between the k=2 and k=1 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-Four no-lot lower bound.
**New on main (walk scale refined to `556148324813473593004484251698193947219/507732587451187299839385396117198780890`).**
`Trial/Rules/RoughCapFourLedgerWalkFortySix556148324813473593004484251698193947219.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `556148324813473593004484251698193947219/507732587451187299839385396117198780890` (partial quotient `8`, confirmed between the k=8 and k=9 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-Five no-lot lower bound.
**New on main (walk scale refined to `11186308408509909343186853923038913100144/10212479403196272256239988395600945896261`).**
`Trial/Rules/RoughCapFourLedgerWalkFortySeven11186308408509909343186853923038913100144.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `11186308408509909343186853923038913100144/10212479403196272256239988395600945896261` (partial quotient `20`, confirmed between the k=20 and k=21 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-Six no-lot lower bound.
**New on main (walk scale refined to `67673998775872929652125607789931672548083/61782609006628820837279315769722874158456`).**
`Trial/Rules/RoughCapFourLedgerWalkFortyEight67673998775872929652125607789931672548083.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `67673998775872929652125607789931672548083/61782609006628820837279315769722874158456` (partial quotient `6`, confirmed between the k=6 and k=7 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-Seven no-lot lower bound.
**New on main (walk scale refined to `281882303512001627951689285082765603292476/257342915429711555605357251474492442530085`).**
`Trial/Rules/RoughCapFourLedgerWalkFortyNine281882303512001627951689285082765603292476.lean` evaluates the eighth-moment minorant at the next continued-fraction scale `281882303512001627951689285082765603292476/257342915429711555605357251474492442530085` (partial quotient `4`, confirmed between the k=5 and k=4 intermediate fractions by exact derivative signs), proves the exact rational `walkConstant` and `policyConstant = walkConstant/4`, and strictly improves the Forty-Eight no-lot lower bound.

**New on main (three-action exponent twenty cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwenty.lean` extends the two-level classification to exponent twenty on `[9/8,∞)`, proves `(19/20)^39 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 20 (1327107391470230/1000000000000000)`, `sharpMenuConstant_three_twenty_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 20 < 4/3`.
**New on main (three-action exponent twenty-one cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentyOne.lean` extends the two-level classification to exponent twenty-one on `[9/8,∞)`, proves `(20/21)^41 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 21 (1327128482701167/1000000000000000)`, `sharpMenuConstant_three_twentyOne_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 21 < 4/3`.
**New on main (three-action exponent twenty-two cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentyTwo.lean` extends the two-level classification to exponent twenty-two on `[9/8,∞)`, proves `(21/22)^43 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 22 (1327146700061821/1000000000000000)`, `sharpMenuConstant_three_twentyTwo_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 22 < 4/3`.
**New on main (three-action exponent twenty-three cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentyThree.lean` extends the two-level classification to exponent twenty-three on `[9/8,∞)`, proves `(22/23)^45 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 23 (1327162542907731/1000000000000000)`, `sharpMenuConstant_three_twentyThree_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 23 < 4/3`.
**New on main (three-action exponent twenty-four cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentyFour.lean` extends the two-level classification to exponent twenty-four on `[10/9,∞)`, proves `(23/24)^47 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 24 (1327176406666891/1000000000000000)`, `sharpMenuConstant_three_twentyFour_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 24 < 4/3`.
**New on main (three-action exponent twenty-five cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentyFive.lean` extends the two-level classification to exponent twenty-five on `[10/9,∞)`, proves `(24/25)^49 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 25 (1327188607754804/1000000000000000)`, `sharpMenuConstant_three_twentyFive_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 25 < 4/3`.
**New on main (three-action exponent twenty-six cap and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentySix.lean` extends the two-level classification to exponent twenty-six on `[11/10,∞)`, proves `(25/26)^51 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 26 (1327199401789620/1000000000000000)`, `sharpMenuConstant_three_twentySix_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 26 < 4/3`.
**New on main (three-action exponent-twenty-seven classification and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentySevenM8.lean` extends the two-level classification to exponent twenty-seven on `[11/10,∞)`, proves `(26/27)^53 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 27 (1327208997089989/1000000000000000)`, `sharpMenuConstant_three_twentySeven_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 27 < 4/3`.
**New on main (three-action exponent-twenty-eight classification and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentyEightM10.lean` extends the two-level classification to exponent twenty-eight on `[11/10,∞)`, proves `(27/28)^55 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 28 (1327217564801889/1000000000000000)`, `sharpMenuConstant_three_twentyEight_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 28 < 4/3`.
**New on main (three-action exponent-twenty-nine classification and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeTwentyNineM7.lean` extends the two-level classification to exponent twenty-nine on `[12/11,∞)`, proves `(28/29)^57 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 29 (1327225246583320/1000000000000000)`, `sharpMenuConstant_three_twentyNine_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 29 < 4/3`.
**New on main (three-action exponent-thirty classification and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeThirtyM10.lean` extends the two-level classification to exponent thirty on `[12/11,∞)`, proves `(29/30)^59 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 30 (1327232160497492/1000000000000000)`, `sharpMenuConstant_three_thirty_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 30 < 4/3`.
**New on main (three-action exponent-thirty-one classification and bracket width `10⁻¹⁵`).**
`Trial/Rules/RoughCapThreeThirtyOneM7.lean` extends the two-level classification to exponent thirty-one on `[12/11,∞)`, proves `(30/31)^61 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 31 (1327238405576360/1000000000000000)`, `sharpMenuConstant_three_thirtyOne_bracket_explicit` of width `10⁻¹⁵`, and `sharpMenuConstant 3 31 < 4/3`.
**New on main (three-action exponent-thirty-two classification and bracket width `10⁻¹⁷`).**
`Trial/Rules/RoughCapThreeThirtyTwoM3.lean` extends the two-level classification to exponent thirty-two on the shifted domain `[13/12,∞)`, proves `(31/32)^63 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 32 (132724406538665193/100000000000000000)`, `sharpMenuConstant_three_thirtyTwo_bracket_explicit` of width `10⁻¹⁷`, and `sharpMenuConstant 3 32 < 4/3`.
**New on main (three-action exponent-thirty-three classification and bracket width `6 * 10⁻¹⁸`).**
`Trial/Rules/RoughCapThreeThirtyThreeM3.lean` extends the two-level classification to exponent thirty-three on `[13/12,∞)`, proves `(32/33)^65 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 33 (1327249210840007403/1000000000000000000)`, `sharpMenuConstant_three_thirtyThree_bracket_explicit` of width `6 * 10⁻¹⁸`, and `sharpMenuConstant 3 33 < 4/3`.
**New on main (three-action exponent-thirty-four classification and bracket width `6 * 10⁻¹⁸`).**
`Trial/Rules/RoughCapThreeThirtyFourM9.lean` extends the two-level classification to exponent thirty-four on the shifted domain `[27/25,∞)`, proves `(33/34)^67 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 34 (1327253902424941506/1000000000000000000)`, `sharpMenuConstant_three_thirtyFour_bracket_explicit` of width `6 * 10⁻¹⁸`, and `sharpMenuConstant 3 34 < 4/3`.
**New on main (three-action exponent-thirty-five classification and bracket width `6 * 10⁻¹⁸`).**
`Trial/Rules/RoughCapThreeThirtyFiveM10.lean` extends the two-level classification to exponent thirty-five on the shifted domain `[1079/1000,∞)`, proves `(34/35)^69 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 35 (1327258191992699415/1000000000000000000)`, `sharpMenuConstant_three_thirtyFive_bracket_explicit` of width `6 * 10⁻¹⁸`, and `sharpMenuConstant 3 35 < 4/3`.
**New on main (three-action exponent-thirty-six classification and bracket width `6 * 10⁻¹⁸`).**
`Trial/Rules/RoughCapThreeThirtySixM10.lean` extends the two-level classification to exponent thirty-six on the shifted domain `[1077/1000,∞)`, proves `(35/36)^71 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 36 (1327262124196066364/1000000000000000000)`, `sharpMenuConstant_three_thirtySix_bracket_explicit` of width `6 * 10⁻¹⁸`, and `sharpMenuConstant 3 36 < 4/3`.
**New on main (three-action exponent-thirty-seven classification and bracket width `57 * 10⁻¹⁹`).**
`Trial/Rules/RoughCapThreeThirtySevenTightM2.lean` extends the two-level classification to exponent thirty-seven on the shifted domain `[43/40,∞)`, proves `(36/37)^73 ≤ 18/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 37 (13272657376561228634/10000000000000000000)`, explicit bracket width `57/10^19`, and `sharpMenuConstant 3 37 < 4/3`.
**New on main (three-action exponent-thirty-eight classification and bracket width `58 * 10⁻¹⁹`).**
`Trial/Rules/RoughCapThreeThirtyEightTightM4.lean` extends the two-level classification to exponent thirty-eight on the shifted domain `[107/100,∞)`, proves `(37/38)^75 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 38 (13272690659141849138/10000000000000000000)`, explicit bracket width `58/10^19`, and `sharpMenuConstant 3 38 < 4/3`.
**New on main (three-action exponent-thirty-nine classification and bracket width `59 * 10⁻¹⁹`).**
`Trial/Rules/RoughCapThreeThirtyNineTightM3.lean` extends the two-level classification to exponent thirty-nine on `[107/100,∞)`, proves `(38/39)^77 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 39 (13272721382129687941/10000000000000000000)`, explicit bracket width `59/10^19`, and `sharpMenuConstant 3 39 < 4/3`.
**New on main (three-action exponent-forty classification and bracket width `17 * 10⁻¹⁹`).**
`Trial/Rules/RoughCapThreeFortyTightM8.lean` extends the two-level classification to exponent forty on `[53/50,∞)`, proves `(39/40)^79 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 40 (13272749801411168944/10000000000000000000)`, explicit bracket width `17/10^19`, and `sharpMenuConstant 3 40 < 4/3`.
**New on main (three-action exponent-forty-one classification and bracket width `5 * 10⁻²⁵`).**
`Trial/Rules/RoughCapThreeFortyOneM4.lean` extends the two-level classification to exponent forty-one on `[53/50,∞)`, proves `(40/41)^81 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 41 (13272776141677321766258690/10000000000000000000000000)`, explicit bracket width `5/10^25`, and `sharpMenuConstant 3 41 < 4/3`.
**New on main (three-action exponent-forty-two classification and bracket width `4 * 10⁻³⁰`).**
`Trial/Rules/RoughCapThreeFortyTwoM8Precision30.lean` extends the two-level classification to exponent forty-two on `[53/50,∞)`, proves `(41/42)^83 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 42 (1327280060087861743191993465763/1000000000000000000000000000000)`, explicit bracket width `4/10^30`, and `sharpMenuConstant 3 42 < 4/3`.
**New on main (three-action exponent-forty-three classification and bracket width `2 * 10⁻⁴⁰`).**
`Trial/Rules/RoughCapThreeFortyThreeM8Precision40.lean` extends the two-level classification to exponent forty-three on `[53/50,∞)`, proves `(42/43)^85 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 43 (13272823353954894177760986634431532966035/10000000000000000000000000000000000000000)`, explicit bracket width `2/10^40`, and `sharpMenuConstant 3 43 < 4/3`.
**New on main (three-action exponent-forty-four classification and bracket width `10⁻⁴⁰`).**
`Trial/Rules/RoughCapThreeFortyFourM8Precision40.lean` extends the two-level classification to exponent forty-four on `[53/50,∞)`, proves `(43/44)^87 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 44 (13272844555972116820678098117352826734417/10000000000000000000000000000000000000000)`, explicit bracket width `1/10^40`, and `sharpMenuConstant 3 44 < 4/3`.
**New on main (three-action exponent-forty-five classification and bracket width `10⁻⁴⁰`).**
`Trial/Rules/RoughCapThreeFortyFiveM10Precision40.lean` extends the two-level classification to exponent forty-five on `[53/50,∞)`, proves `(44/45)^89 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 45 (13272864344771376789994372750647410630270/10000000000000000000000000000000000000000)`, explicit bracket width `1/10^40`, and `sharpMenuConstant 3 45 < 4/3`.
**New on main (three-action exponent-forty-six classification and bracket width `10⁻⁴⁰`).**
`Trial/Rules/RoughCapThreeFortySixFreshM7.lean` extends the two-level classification to exponent forty-six on `[53/50,∞)`, proves `(45/46)^91 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 46 (13272882843214926355931516624948101351769/10000000000000000000000000000000000000000)`, explicit bracket width `1/10^40`, and `sharpMenuConstant 3 46 < 4/3`.
**New on main (three-action exponent-forty-seven classification and bracket width `10⁻⁴⁰`).**
`Trial/Rules/RoughCapThreeFortySevenFreshM6.lean` extends the two-level classification to exponent forty-seven on `[21/20,∞)`, proves `(46/47)^93 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 47 (13272900161097810494174686371142599179190/10000000000000000000000000000000000000000)`, explicit bracket width `1/10^40`, and `sharpMenuConstant 3 47 < 4/3`.
**New on main (three-action exponent-forty-eight classification and bracket width `10⁻⁵⁰`).**
`Trial/Rules/RoughCapThreeFortyEightFreshM2.lean` extends the two-level classification to exponent forty-eight on `[21/20,∞)`, proves `(47/48)^95 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 48 (132729163967808095335090381927109211774498336689480/100000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^50`, and `sharpMenuConstant 3 48 < 4/3`.
**New on main (three-action exponent-forty-nine classification and bracket width `10⁻⁵¹`).**
`Trial/Rules/RoughCapThreeFortyNineM7.lean` extends the two-level classification to exponent forty-nine on `[21/20,∞)`, proves `(48/49)^97 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 49 (1327293163859017677519133054180402950574711802482683/1000000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^51`, and `sharpMenuConstant 3 49 < 4/3`.
**New on main (three-action exponent-fifty classification and bracket width `10⁻⁵²`).**
`Trial/Rules/RoughCapThreeFiftyM5.lean` extends the two-level classification to exponent fifty on `[21/20,∞)`, proves `(49/50)^99 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 50 (13272945966021471238473428343382768042442733418681567/10000000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^52`, and `sharpMenuConstant 3 50 < 4/3`.
**New on main (three-action exponent-fifty-one classification and bracket width `10⁻⁵³`).**
`Trial/Rules/RoughCapThreeFiftyOneM6.lean` extends the two-level classification to exponent fifty-one on `[21/20,∞)`, proves `(50/51)^101 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 51 (1327295945077820571243415105859007925838452277377682900/1000000000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^53`, and `sharpMenuConstant 3 51 < 4/3`.
**New on main (three-action exponent-fifty-two classification and bracket width `10⁻⁵⁴`).**
`Trial/Rules/RoughCapThreeFiftyTwoM1.lean` extends the two-level classification to exponent fifty-two on `[21/20,∞)`, proves `(51/52)^103 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 52 (1327297215767071520576187323592559699923016168475729152/1000000000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^54`, and `sharpMenuConstant 3 52 < 4/3`.
**New on main (three-action exponent-fifty-three classification and bracket width `10⁻⁵⁶`).**
`Trial/Rules/RoughCapThreeFiftyThreeM2.lean` extends the two-level classification to exponent fifty-three on `[21/20,∞)`, proves `(52/53)^105 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 53 (132729841453963382684885698183854836697127986357116094672/100000000000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^56`, and `sharpMenuConstant 3 53 < 4/3`.
**New on main (three-action exponent-fifty-four classification and bracket width `10⁻⁵⁷`).**
`Trial/Rules/RoughCapThreeFiftyFourM4.lean` extends the two-level classification to exponent fifty-four on `[21/20,∞)`, proves `(53/54)^107 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 54 (1327299546721848938705572317455783315678056986946222308653/1000000000000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^57`, and `sharpMenuConstant 3 54 < 4/3`.
**New on main (three-action exponent-fifty-five classification and bracket width `10⁻⁶⁰`).**
`Trial/Rules/RoughCapThreeFiftyFiveM10.lean` extends the two-level classification to exponent fifty-five on cutoff `1049/1000`, proves `(54/55)^109 ≤ 17/125`, establishes a unique maximizer, and packages `MenuMeanBound (Fin 3) 3 55 (1327300617155932511854244402351068596366195316485892415703887/1000000000000000000000000000000000000000000000000000000000000)`, explicit bracket width `1/10^60`, and `sharpMenuConstant 3 55 < 4/3`.

**New on main (six-action exponent-five cap tightened to `826780355887/500000000000`).**
`Trial/Rules/RoughCapSixFiveJointM16.lean` sharpens the `k=2` scalar bound to `84046028127/1000000000000`, giving ordered negative sum `326780355887/1000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355887/500000000000)`, `UniversalMenuBound 6 5 (826780355887/500000000000)`, `sharpMenuConstant_six_five_lt_refinedM4`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `8267803558869/5000000000000`).**
`Trial/Rules/RoughCapSixFiveK2TightenM17.lean` sharpens the `k=2` scalar bound to `840460281269/10000000000000`, giving the cap `8267803558869/5000000000000`, strictly below `826780355887/500000000000` by `1/5000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (8267803558869/5000000000000)`, `UniversalMenuBound 6 5 (8267803558869/5000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `8267803558844/5000000000000`).**
`Trial/Rules/RoughCapSixFiveK2TightenM19.lean` sharpens the `k=2` scalar bound to `840460281244/10000000000000`, giving the cap `8267803558844/5000000000000`, strictly below `8267803558869/5000000000000` by `25/5000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (8267803558844/5000000000000)`, `UniversalMenuBound 6 5 (8267803558844/5000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355884399/500000000000000`).**
`Trial/Rules/RoughCapSixFiveK2TightenM20M9.lean` sharpens the `k=2` scalar bound to `84046028124399/1000000000000000`, giving the cap `826780355884399/500000000000000`, strictly below `8267803558844/5000000000000` by `1/500000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355884399/500000000000000)`, `UniversalMenuBound 6 5 (826780355884399/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355854399/500000000000000`).**
`Trial/Rules/RoughCapSixFiveTightenM6.lean` sharpens the `k=1`, `k=3`, and `k=4` scalar bounds to `4536080921/50000000000`, `3920734739/50000000000`, and `7359801453/100000000000`, giving four-negative sum `326780355854399/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355854399/500000000000000)`, `UniversalMenuBound 6 5 (826780355854399/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355828599/500000000000000`).**
`Trial/Rules/RoughCapSixFiveTightenM22M3.lean` sharpens the `k=1`, `k=3`, and `k=4` scalar bounds to `14175252877/156250000000`, `784146947677/10000000000000`, and `735980145237/10000000000000`, giving four-negative sum `326780355828599/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828599/500000000000000)`, `UniversalMenuBound 6 5 (826780355828599/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355828489/500000000000000`).**
`Trial/Rules/RoughCapSixFiveTightenM4.lean` sharpens the four ordered scalar bounds to `362886473651/4000000000000`, `8404602812439/100000000000000`, `3920734738383/50000000000000`, and `73598014523689/1000000000000000`, giving four-negative sum `326780355828489/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828489/500000000000000)`, `UniversalMenuBound 6 5 (826780355828489/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355828488/500000000000000`).**
`Trial/Rules/RoughCapSixFiveTightenM10.lean` sharpens the first ordered scalar bound to `90721618412749/1000000000000000`, giving four-negative sum `326780355828488/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828488/500000000000000)`, `UniversalMenuBound 6 5 (826780355828488/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355828487/500000000000000`).**
`Trial/Rules/RoughCapSixFiveTightenM11.lean` sharpens the first ordered scalar bound to `90721618412748/1000000000000000`, giving four-negative sum `326780355828487/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828487/500000000000000)`, `UniversalMenuBound 6 5 (826780355828487/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355828486/500000000000000`).**
`Trial/Rules/RoughCapSixFiveProfileM7.lean` sharpens the first ordered scalar bound to `90721618412747/1000000000000000`, giving four-negative sum `326780355828486/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828486/500000000000000)`, `UniversalMenuBound 6 5 (826780355828486/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `826780355828485/500000000000000`).**
`Trial/Rules/RoughCapSixFiveProfileM9.lean` sharpens the third ordered scalar bound to `78414694767659/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828485/500000000000000)`, `UniversalMenuBound 6 5 (826780355828485/500000000000000)`, and a bracket against the audited symmetric witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `1653560711656969/1000000000000000`).**
`Trial/Rules/RoughCapSixFiveCrossProfileM7.lean` sharpens the ordered `k = 2` scalar bound by `5/10^16` and gives four-negative aggregate bound `653560711656969/2000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (1653560711656969/1000000000000000)`, `UniversalMenuBound 6 5 (1653560711656969/1000000000000000)`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `2066950889571211/1250000000000000`).**
`Trial/Rules/RoughCapSixFiveCrossProfileM8.lean` lowers the ordered `k = 2` scalar bound to `420230140621947/5000000000000000`, giving four-negative aggregate bound `816950889571211/2500000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (2066950889571211/1250000000000000)`, `UniversalMenuBound 6 5 (2066950889571211/1250000000000000)`, and a bracket against the existing witness of width below `1/8`.
**New on main (six-action exponent-five cap tightened to `82678035582848439/50000000000000000`).**
`Trial/Rules/RoughCapSixFiveTightenM3.lean` lowers the ordered `k = 1` scalar bound to `9072161841274699/100000000000000000` and gives four-negative aggregate `32678035582848439/100000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (82678035582848439/50000000000000000)`, `UniversalMenuBound 6 5 (82678035582848439/50000000000000000)`, strictly below CrossProfileM8 by `1/50000000000000000`.
**New on main (six-action exponent-five cap tightened to `4133901779142237/2500000000000000`).**
`Trial/Rules/RoughCapSixFiveTightenM4Next.lean` lowers the ordered `k = 1` scalar bound to `9072161841271/100000000000000`, giving four-negative aggregate `1633901779142237/5000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (4133901779142237/2500000000000000)`, `UniversalMenuBound 6 5 (4133901779142237/2500000000000000)`, strictly below TightenM3 by `3699/50000000000000000`.
**New on main (six-action exponent-five cap tightened to `4133901779142207/2500000000000000`).**
`Trial/Rules/RoughCapSixFiveCrossReuseM8.lean` cross-reuses the five-action `k = 3` scalar certificate to lower that bound by `6/10^15`, giving four-negative sum `1633901779142207/5000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (4133901779142207/2500000000000000)`, `UniversalMenuBound 6 5 (4133901779142207/2500000000000000)`, strictly below the preceding cap by `3/250000000000000`.
**New on main (six-action exponent-five cap tightened to `826780355828379/500000000000000`).**
`Trial/Rules/RoughCapSixFiveScalarTightenM1.lean` tightens all four ordered scalar bounds simultaneously to `90721618412705/1000000000000000`, `84046028124382/1000000000000000`, `78414694767612/1000000000000000`, and `73598014523680/1000000000000000`, giving negative sum `326780355828379/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828379/500000000000000)`, `UniversalMenuBound 6 5 (826780355828379/500000000000000)`, strictly below CrossReuseM8 by `39/312500000000000`.
**New on main (six-action exponent-five cap tightened to `826780355828378/500000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedSlackM10.lean` lowers the `k = 1` ordered scalar bound to `90721618412704/1000000000000000`, giving negative sum `326780355828378/1000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828378/500000000000000)`, `UniversalMenuBound 6 5 (826780355828378/500000000000000)`, strictly below ScalarTightenM1 by `1/500000000000000`.
**New on main (six-action exponent-five cap tightened to `826780355828377999999/500000000000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedSlackNextM10.lean` lowers the `k = 1` ordered scalar bound by `10⁻²¹` to `90721618412703999999/1000000000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828377999999/500000000000000000000)`, `UniversalMenuBound 6 5 (826780355828377999999/500000000000000000000)`, strictly below OrderedSlackM10 by `1/500000000000000000000`.
**New on main (six-action exponent-five cap tightened to `8267803558283739/5000000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedSlackM1Tighten.lean` lowers all four ordered scalar bounds with fresh exact square-plus-linear certificates, giving negative sum `3267803558283739/10000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (8267803558283739/5000000000000000)`, `UniversalMenuBound 6 5 (8267803558283739/5000000000000000)`, strictly below OrderedSlackNextM10 by `41/5000000000000000`.
**New on main (six-action exponent-five cap tightened to `41339017791418670321/25000000000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedSlackM1Refine.lean` sharpens all four ordered scalar bounds to 20-decimal rational ceilings with exact positive square-plus-linear certificates, giving cap `41339017791418670321/25000000000000000000`, strictly below OrderedSlackM1Tighten by `24679/25000000000000000000`, and packaging `MenuMeanBound (Fin 6) 6 5` with that cap.
**New on main (six-action exponent-five cap tightened to `826780355828373406419/500000000000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedSlackM10Root.lean` lowers the `k = 2` ordered scalar ceiling by `10^-21` to `84046028124381306919/1000000000000000000000`, using new exact square-plus-linear certificates, giving four-negative sum `326780355828373406419/1000000000000000000000`, yielding `MenuMeanBound (Fin 6) 6 5 (826780355828373406419/500000000000000000000)`, strictly below M1Refine by `1/500000000000000000000`.
**New on main (six-action exponent-five cap tightened to `8267803558283734063856659/5000000000000000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedSharpM2.lean` sharpens all four ordered scalar ceilings to 25 digits with exact positive square-plus-linear certificates, giving four-negative sum `3267803558283734063856659/10000000000000000000000000` and cap `8267803558283734063856659/5000000000000000000000000`, strictly below M10Root by `333341/5000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 5` and bracket packaged.
**New on main (six-action exponent-five cap tightened to `826780355828373406385665899/500000000000000000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedPrecisionM8.lean` lowers only the `k = 1` ordered scalar ceiling by `10^-27` to `90721618412703390574226999/10^27` with exact positive square-plus-linear certificates, giving four-negative sum `326780355828373406385665899/1000000000000000000000000000` and cap `826780355828373406385665899/500000000000000000000000000`, strictly below SharpM2 by `1/500000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 5` and bracket packaged.
**New on main (six-action exponent-five cap tightened to `8267803558283734063856658989/5000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFiveK1TightenM7.lean` lowers only the `k = 1` ordered scalar ceiling by `10^-28` to `907216184127033905742269989/10^28` with exact positive square-plus-linear certificates, giving four-negative sum `3267803558283734063856658989/10000000000000000000000000000` and cap `8267803558283734063856658989/5000000000000000000000000000`, strictly below OrderedPrecisionM8 by `1/5000000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 5` and bracket packaged.
**New on main (six-action exponent-five cap tightened to `4133901779141867031928328642559223731679/2500000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFiveOrderedUltraM5.lean` lowers all four ordered scalar bounds to 40-digit ceilings with exact positive square-plus-linear certificates, giving four-negative sum `1633901779141867031928328642559223731679/5000000000000000000000000000000000000000` and cap `4133901779141867031928328642559223731679/2500000000000000000000000000000000000000`, strictly below K1TightenM7 by `851940776268321/2500000000000000000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 5` and bracket packaged.
**New on main (six-action exponent-five cap tightened to `826780355828373406385665728511844746335720576165663727469857/500000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFiveIntervalSplitM10.lean` subdivides the `k=1` scalar certificate at `209633044190102490525/121293608844224211022`, lowering the `k=1` ceiling to sixty digits with exact positive left/right quotient certificates, giving four-negative sum `326780355828373406385665728511844746335720576165663727469857/10^60` and cap `826780355828373406385665728511844746335720576165663727469857/500000000000000000000000000000000000000000000000000000000000`, strictly below UltraM5 by `79423834336272530143/500000000000000000000000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 5` and bracket packaged.
**New on main (six-action exponent-five cap tightened to `4133901779141867031928328642559223731677937114611172307110074751774452940609761726832997436726876239/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFiveAllPrecM11.lean` lowers all four ordered scalar ceilings to 100-digit split certificates, giving four-negative sum `1633901779141867031928328642559223731677937114611172307110074751774452940609761726832997436726876239/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000` and cap `4133901779141867031928328642559223731677937114611172307110074751774452940609761726832997436726876239/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, strictly below IntervalSplitM10 by `665766217146330239210248225547059390238273167002563273123761/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 5` and bracket packaged.

**New on main (two-action exponent-thirty-two unique maximizer and bracket below `10⁻³²`).**
`Trial/Rules/RoughCapFourTwoActionThirtyTwoTight.lean` proves the `pairU 31` rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 32` with bracket width below `10⁻³²` (`pairThirtyTwo_bracket_width_certificate_1e32`).
**New on main (two-action exponent-thirty-three unique maximizer and bracket below `10⁻³³`).**
`Trial/Rules/RoughCapFourTwoActionThirtyThreeTight.lean` proves the `pairU 32` rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 33` with bracket width below `10⁻³³` (`pairThirtyThree_bracket_width_certificate_1e33`).
**New on main (two-action exponent-thirty-four unique maximizer and bracket below `10⁻³⁴`).**
`Trial/Rules/RoughCapFourTwoActionThirtyFourTight.lean` proves the `pairU 33` rational formula, critical polynomial classification, unique maximizer, and packages rational witness and cap fractions for `sharpMenuConstant 2 34` with bracket width below `10⁻³⁴`.
**New on main (two-action exponent-thirty-five unique maximizer and compact bracket below `10⁻³⁵`).**
`Trial/Rules/RoughCapFourTwoActionThirtyFiveTight.lean` proves the `pairU 34` rational formula, critical polynomial classification, unique maximizer, and packages a compact rational bracket for `sharpMenuConstant 2 35` of width below `10⁻³⁵`.
**New on main (two-action exponent-thirty-six unique maximizer and compact bracket below `10⁻³⁶`).**
`Trial/Rules/RoughCapFourTwoActionThirtySixM2.lean` proves the `pairU 35` rational formula, critical polynomial classification, unique maximizer, and packages exact rational bracket fractions and compact endpoints for `sharpMenuConstant 2 36` of width below `10⁻³⁶`.
**New on main (two-action exponent-thirty-seven unique maximizer and compact bracket below `10⁻³⁷`).**
`Trial/Rules/RoughCapFourTwoActionThirtySevenM5.lean` proves the `pairU 36` rational formula, critical polynomial classification, unique maximizer, and packages a compact rational bracket for `sharpMenuConstant 2 37` of width below `10⁻³⁷`.
**New on main (two-action exponent-thirty-eight unique maximizer and compact bracket below `10⁻³⁸`).**
`Trial/Rules/RoughCapFourTwoActionThirtyEightM5.lean` proves the `pairU 37` rational formula, critical polynomial classification, unique maximizer, and packages exact rational bracket fractions and compact endpoints for `sharpMenuConstant 2 38` of width below `10⁻³⁸`.
**New on main (two-action exponent-thirty-nine unique maximizer and compact bracket below `10⁻³⁹`).**
`Trial/Rules/RoughCapFourTwoActionThirtyNineM5.lean` proves the `pairU 38` rational formula, critical polynomial classification, unique maximizer, and packages exact rational bracket fractions and compact endpoints for `sharpMenuConstant 2 39` of width below `10⁻³⁹`.
**New on main (two-action exponent-forty unique maximizer and compact bracket below `10⁻⁴⁰`).**
`Trial/Rules/RoughCapFourTwoActionFortyM9.lean` proves the `pairU 39` rational formula, critical polynomial classification, unique maximizer, and packages exact rational bracket fractions and compact endpoints for `sharpMenuConstant 2 40` of width below `10⁻⁴⁰`.
**New on main (two-action exponent-forty-one unique maximizer and compact bracket width `10⁻⁴⁶`).**
`Trial/Rules/RoughCapFourTwoActionFortyOneM10.lean` proves the `pairU 40` rational formula, critical polynomial classification, unique maximizer, and packages rational bracket fractions and compact endpoints for `sharpMenuConstant 2 41` with width exactly `10⁻⁴⁶`.
**New on main (two-action exponent-forty-two unique maximizer and compact bracket width `10⁻⁴⁸`).**
`Trial/Rules/RoughCapFourTwoActionFortyTwoM7.lean` proves the `pairU 41` rational formula, critical polynomial classification, unique maximizer, and packages rational bracket fractions and compact endpoints for `sharpMenuConstant 2 42` with width exactly `10⁻⁴⁸`.
**New on main (two-action exponent-forty-three unique maximizer and compact bracket width `10⁻⁴⁸`).**
`Trial/Rules/RoughCapFourTwoActionFortyThreeM6.lean` proves the `pairU 42` rational formula, critical polynomial classification, unique maximizer, and packages rational bracket fractions and compact endpoints for `sharpMenuConstant 2 43` with width exactly `10⁻⁴⁸`.
**New on main (two-action exponent-forty-four unique maximizer and compact bracket width `10⁻⁴⁸`).**
`Trial/Rules/RoughCapFourTwoActionFortyFourM6.lean` proves the `pairU 43` rational formula, critical polynomial classification, unique maximizer, and packages rational bracket fractions and compact endpoints for `sharpMenuConstant 2 44` with width exactly `10⁻⁴⁸`.
**New on main (two-action exponent-forty-five unique maximizer and compact bracket width `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourTwoActionFortyFiveM6.lean` proves the `pairU 44` rational formula, critical polynomial classification, unique maximizer, and packages rational bracket fractions and compact endpoints for `sharpMenuConstant 2 45` with width exactly `10⁻⁵⁰`.
**New on main (two-action exponent-forty-six unique maximizer and compact bracket width `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourTwoActionFortySixM10.lean` proves the `pairU 45` rational formula, critical polynomial classification, unique maximizer, and packages rational bracket fractions and compact endpoints for `sharpMenuConstant 2 46` with width exactly `10⁻⁵⁰`.
**New on main (two-action exponent-forty-seven unique maximizer and compact bracket width `10⁻⁵⁰`).**
`Trial/Rules/RoughCapFourTwoActionFortySevenM7.lean` proves the `pairU 46` rational formula, critical polynomial classification, unique maximizer, and packages rational bracket fractions and compact endpoints for `sharpMenuConstant 2 47` with width exactly `10⁻⁵⁰`.
**New on main (two-action exponent-forty-seven bracket tightened to width `10⁻⁵⁴`).**
`Trial/Rules/RoughCapFourTwoActionFortySevenM6.lean` proves the `pairU 46` formula and unique maximizer and refines the compact bracket to `1199658331975460472994774150900820147593770273115205196/10^54 <= sharpMenuConstant 2 47 <= 1199658331975460472994774150900820147593770273115205197/10^54`, width exactly `10⁻⁵⁴`.
**New on main (two-action exponent-forty-eight unique maximizer and compact bracket width `10⁻⁵⁴`).**
`Trial/Rules/RoughCapFourTwoActionFortyEightM1.lean` proves the `pairU 47` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `1199659178068658358370247106322987569279491577883189773/10^54` and `1199659178068658358370247106322987569279491577883189774/10^54` for `sharpMenuConstant 2 48` with width exactly `10⁻⁵⁴`.
**New on main (two-action exponent-forty-nine unique maximizer and compact bracket width `3 * 10⁻⁵⁵`).**
`Trial/Rules/RoughCapFourTwoActionFortyNineM2.lean` proves the `pairU 48` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `11996599723669757990447443181429176539448452191152519978/10^55` and `...981/10^55` for `sharpMenuConstant 2 49` with width exactly `3 * 10⁻⁵⁵`.
**New on main (two-action exponent-fifty unique maximizer and compact bracket width `3 * 10⁻⁵⁵`).**
`Trial/Rules/RoughCapFourTwoActionFiftyM4.lean` proves the `pairU 49` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `11996607190133491881960614033940319931166751132907628226/10^55` and `...2829/10^55` for `sharpMenuConstant 2 50` with width exactly `3 * 10⁻⁵⁵`.
**New on main (two-action exponent-fifty-one unique maximizer and compact bracket width `2 * 10⁻⁵⁹`).**
`Trial/Rules/RoughCapFourTwoActionFiftyOneM1.lean` proves the `pairU 50` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `119966142174461934831363244465519229121152968356177248977192/10^59` and `...194/10^59` for `sharpMenuConstant 2 51` with width exactly `2 * 10⁻⁵⁹`.
**New on main (two-action exponent-fifty-two unique maximizer and compact bracket width `3 * 10⁻⁶³`).**
`Trial/Rules/RoughCapFourTwoActionFiftyTwoM1.lean` proves the `pairU 51` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `1199662083938378954644879244151165730490306637349723656580227438/10^63` and `...441/10^63` for `sharpMenuConstant 2 52` with width exactly `3 * 10⁻⁶³`.
**New on main (two-action exponent-fifty-three unique maximizer and compact bracket width `3 * 10⁻⁶⁷`).**
`Trial/Rules/RoughCapFourTwoActionFiftyThreeM7.lean` proves the `pairU 52` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `11996627086536339937150004090850408166691361952826050376795705609282/10^67` and `...285/10^67` for `sharpMenuConstant 2 53` with width exactly `3 * 10⁻⁶⁷`.
**New on main (two-action exponent-fifty-four unique maximizer and compact bracket width `21 * 10⁻⁷⁵`).**
`Trial/Rules/RoughCapFourTwoActionFiftyFourM4.lean` proves the `pairU 53` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `1199663298666195464460994902966702601856572937894712955017889506187144579457/10^75` and `...478/10^75` for `sharpMenuConstant 2 54` with width exactly `21 * 10⁻⁷⁵`.
**New on main (two-action exponent-fifty-five unique maximizer and compact bracket width `21 * 10⁻⁸⁰`).**
`Trial/Rules/RoughCapFourTwoActionFiftyFiveM7.lean` proves the `pairU 54` rational formula, critical polynomial classification, unique maximizer, and packages compact rational endpoints for `sharpMenuConstant 2 55` with width exactly `21 * 10⁻⁸⁰`.
**New on main (two-action exponent-fifty-six unique maximizer and compact bracket width `22 * 10⁻⁸⁵`).**
`Trial/Rules/RoughCapFourTwoActionFiftySixM3.lean` proves the `pairU 55` rational formula, critical polynomial classification, unique maximizer, and packages compact endpoints `11996643844519761261697496131309688794252634201842083272734419422508978578792540242075/10^85` and `...097/10^85` for `sharpMenuConstant 2 56` with width exactly `22 * 10⁻⁸⁵`.
**New on main (two-action exponent-fifty-seven unique maximizer and compact bracket width `22 * 10⁻⁹⁰`).**
`Trial/Rules/RoughCapFourTwoActionFiftySevenM9.lean` proves the `pairU 56` rational formula, critical polynomial classification, unique maximizer, and packages compact rational endpoints for `sharpMenuConstant 2 57` with width exactly `22 * 10⁻⁹⁰`.
**New on main (two-action exponent-fifty-eight unique maximizer and compact bracket width `23 * 10⁻⁹²`).**
`Trial/Rules/RoughCapFourTwoActionFiftyEightM6.lean` proves the `pairValue 57`/`pairFiftyEightU` rational formula, critical polynomial classification, unique maximizer, and packages compact rational endpoints for `sharpMenuConstant 2 58` with width exactly `23 * 10⁻⁹²`.
**New on main (two-action exponent-fifty-nine unique maximizer and compact bracket width `23 * 10⁻⁹²`).**
`Trial/Rules/RoughCapFourTwoActionFiftyNineM7.lean` proves the `pairValue 58`/`pairFiftyNineU` rational formula, critical polynomial classification, unique maximizer, and packages compact rational endpoints for `sharpMenuConstant 2 59` with width exactly `23 * 10⁻⁹²`.
**New on main (two-action exponent-sixty unique maximizer and compact bracket width `23 * 10⁻⁹²`).**
`Trial/Rules/RoughCapFourTwoActionSixtyM7.lean` proves the `pairValue 59`/`pairSixtyU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 60` and compact rational endpoints for `sharpMenuConstant 2 60` with width exactly `23 * 10⁻⁹²`.
**New on main (two-action exponent-sixty-one unique maximizer and compact bracket width `24 * 10⁻⁹²`).**
`Trial/Rules/RoughCapFourTwoActionSixtyOneM7.lean` proves the `pairValue 60`/`pairSixtyOneU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 61` and compact rational endpoints for `sharpMenuConstant 2 61` with width exactly `24 * 10⁻⁹²`.
**New on main (two-action exponent-sixty-two unique maximizer and compact bracket width `24 * 10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtyTwoM3.lean` proves the `pairValue 61`/`pairSixtyTwoU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 62` and compact rational endpoints for `sharpMenuConstant 2 62` with width exactly `24 * 10⁻¹⁰⁰`.
**New on main (two-action exponent-sixty-three unique maximizer and compact bracket width `25 * 10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtyThreeM3.lean` proves the `pairValue 62`/`pairSixtyThreeU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 63` and compact rational endpoints for `sharpMenuConstant 2 63` with width exactly `25 * 10⁻¹⁰⁰`.
**New on main (two-action exponent-sixty-four unique maximizer and compact bracket width `25 * 10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtyFourM9.lean` proves the `pairValue 63`/`pairSixtyFourU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 64` and compact rational endpoints for `sharpMenuConstant 2 64` with width exactly `25 * 10⁻¹⁰⁰`.
**New on main (two-action exponent-sixty-five unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtyFiveM5.lean` proves the `pairValue 64`/`pairSixtyFiveU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 65` and compact rational endpoints for `sharpMenuConstant 2 65` with width exactly `1/10^100`.
**New on main (two-action exponent-sixty-six unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtySixM1.lean` proves the `pairValue 65`/`pairSixtySixU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 66` and compact rational endpoints for `sharpMenuConstant 2 66` with width exactly `1/10^100`.
**New on main (two-action exponent-sixty-seven unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtySevenM8.lean` proves the `pairValue 66`/`pairSixtySevenU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 67` and compact rational endpoints for `sharpMenuConstant 2 67` with width exactly `1/10^100`.
**New on main (two-action exponent-sixty-eight unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtyEightM8.lean` proves the `pairValue 67`/`pairSixtyEightU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 68` and compact rational endpoints for `sharpMenuConstant 2 68` with width exactly `1/10^100`.
**New on main (two-action exponent-sixty-nine unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSixtyNineM4.lean` proves the `pairValue 68`/`pairSixtyNineU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 69` and compact rational endpoints for `sharpMenuConstant 2 69` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyM8.lean` proves the `pairValue 69`/`pairSeventyU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 70` and compact rational endpoints for `sharpMenuConstant 2 70` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-one unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyOneM8.lean` proves the `pairValue 70`/`pairSeventyOneU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 71` and compact rational endpoints for `sharpMenuConstant 2 71` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-two unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyTwoM6.lean` proves the `pairValue 71`/`pairSeventyTwoU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 72` and compact rational endpoints for `sharpMenuConstant 2 72` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-three unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyThreeM2.lean` proves the `pairValue 72`/`pairSeventyThreeU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 73` and compact rational endpoints for `sharpMenuConstant 2 73` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-four unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyFourM6.lean` proves the `pairValue 73`/`pairSeventyFourU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 74` and compact rational endpoints for `sharpMenuConstant 2 74` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-five unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyFiveM6.lean` proves the `pairValue 74`/`pairSeventyFiveU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 75` and compact rational endpoints for `sharpMenuConstant 2 75` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-six unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventySixM6.lean` proves the `pairValue 75`/`pairSeventySixU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 76` and compact rational endpoints for `sharpMenuConstant 2 76` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-seven unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventySevenM4.lean` proves the `pairValue 76`/`pairSeventySevenU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 77` and compact rational endpoints for `sharpMenuConstant 2 77` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-eight unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyEightM10.lean` proves the `pairValue 77`/`pairSeventyEightU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 78` and compact rational endpoints for `sharpMenuConstant 2 78` with width exactly `1/10^100`.
**New on main (two-action exponent-seventy-nine unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionSeventyNineM7.lean` proves the `pairValue 78`/`pairSeventyNineU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 79` and compact rational endpoints for `sharpMenuConstant 2 79` with width exactly `1/10^100`.
**New on main (two-action exponent-eighty unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionEightyM9.lean` proves the `pairValue 79`/`pairEightyU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 80` and compact rational endpoints for `sharpMenuConstant 2 80` with width exactly `1/10^100`.
**New on main (two-action exponent-eighty-one unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionEightyOneM9.lean` proves the `pairValue 80`/`pairEightyOneU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 81` and compact rational endpoints for `sharpMenuConstant 2 81` with width exactly `1/10^100`.
**New on main (two-action exponent-eighty-two unique maximizer and compact bracket width `10⁻¹⁰⁰`).**
`Trial/Rules/RoughCapFourTwoActionEightyTwoM9.lean` proves the `pairValue 81`/`pairEightyTwoU` rational formula, critical polynomial classification, unique maximizer, and packages `MenuMeanBound (Fin 2) 2 82` and compact rational endpoints for `sharpMenuConstant 2 82` with width exactly `1/10^100`.
**New on main (six-action exponent-four cap tightened to `102564063/62500000`).**
`Trial/Rules/RoughCapSixFourTightenM8.lean` lowers the five-smaller-entry bound to `71724119/1000000000`, giving negative mass `40064063/125000000`, yielding `MenuMeanBound (Fin 6) 6 4 (102564063/62500000)`, `UniversalMenuBound 6 4 (102564063/62500000)`, and `sharpMenuConstant_six_four_lt_164102501_100000000`.
**New on main (six-action exponent-four cap tightened to `820512503/500000000`).**
`Trial/Rules/RoughCapSixFourTightenM10.lean` lowers the five-smaller-entry bound to `71724118/1000000000`, giving negative mass `320512503/1000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (820512503/500000000)`, `UniversalMenuBound 6 4 (820512503/500000000)`, and `sharpMenuConstant_six_four_lt_102564063_62500000`.
**New on main (six-action exponent-four cap tightened to `820512481343/500000000000`).**
`Trial/Rules/RoughCapSixFourTightenM11.lean` keeps the first three ordered scalar bounds and sharpens the `k=4` bound to `71724112080/1000000000000`, giving negative mass `320512481343/1000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (820512481343/500000000000)`, `UniversalMenuBound 6 4 (820512481343/500000000000)`, and `sharpMenuConstant_six_four_lt_820512503_500000000_m11`.
**New on main (six-action exponent-four cap tightened to `8205124813429/5000000000000`).**
`Trial/Rules/RoughCapSixFourTightenM3.lean` sharpens the five-smaller-entry bound to `717241120799/10000000000000`, giving negative mass `3205124813429/10000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (8205124813429/5000000000000)`, `UniversalMenuBound 6 4 (8205124813429/5000000000000)`, and `sharpMenuConstant_six_four_lt_820512481343_500000000000`.
**New on main (six-action exponent-four cap tightened to `82051248134289/50000000000000`).**
`Trial/Rules/RoughCapSixFourPolyCertificateM7.lean` lowers the five-smaller-entry scalar bound by `1/10^14`, yielding `MenuMeanBound (Fin 6) 6 4 (82051248134289/50000000000000)`, `UniversalMenuBound 6 4 (82051248134289/50000000000000)`, and `sharpMenuConstant_six_four_lt_8205124813429_5000000000000`.
**New on main (six-action exponent-four cap tightened to `164102496268217029/100000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM10.lean` combines the five-smaller-entry scalar bound `7172411207989/100000000000000` with ordered scalar certificates from `RoughCapFiveFourTightenM16M10.lean` and `RoughCapFiveFourTightenM21M7.lean`, giving negative sum `64102496268217029/200000000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (164102496268217029/100000000000000000)`, `UniversalMenuBound 6 4 (164102496268217029/100000000000000000)`, and a bracket `[154749741/100000000, 164102496268217029/100000000000000000]`.
**New on main (six-action exponent-four cap tightened to `164102496268139029/100000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM11.lean` lowers the five-smaller-entry scalar bound to `143448224159/2000000000000000`, giving negative sum `64102496268139029/200000000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (164102496268139029/100000000000000000)`, `UniversalMenuBound 6 4 (164102496268139029/100000000000000000)`, strictly below M10 by `39/50000000000000`.
**New on main (six-action exponent-four cap tightened to `164102496268125829/100000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM12.lean` lowers the five-smaller-entry scalar bound to `35862056039717/500000000000000`, giving negative sum `64102496268125829/200000000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (164102496268125829/100000000000000000)`, `UniversalMenuBound 6 4 (164102496268125829/100000000000000000)`, strictly below M11 by `33/250000000000000`.
**New on main (six-action exponent-four cap tightened to `164102496268125729/100000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM13.lean` lowers the five-smaller-entry scalar bound to `717241120794335/10000000000000000`, giving negative sum `64102496268125729/200000000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (164102496268125729/100000000000000000)`, `UniversalMenuBound 6 4 (164102496268125729/100000000000000000)`, strictly below M12 by `1/1000000000000000`.
**New on main (six-action exponent-four cap tightened to `164102496268124793/100000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM14.lean` lowers three of the four ordered scalar bounds with exact quotient-plus-remainder certificates, giving negative sum `64102496268124775/200000000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (164102496268124775/100000000000000000)`, `UniversalMenuBound 6 4 (164102496268124775/100000000000000000)`, strictly below M13 by `954/100000000000000000`.
**New on main (six-action exponent-four cap tightened to `41025624067031192911/25000000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM15.lean` reuses the three tighter ordered scalar certificates from FiveFourTightenM23M5 with M14's five-smaller-entry bound, giving four-negative sum `16025624067031192911/50000000000000000000`, yielding `MenuMeanBound (Fin 6) 6 4 (41025624067031192911/25000000000000000000)`, `UniversalMenuBound 6 4 (41025624067031192911/25000000000000000000)`, strictly below M14 by `839/25000000000000000000`, with bracket packaged.
**New on main (six-action exponent-four cap tightened to `82051248134062385141/50000000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM16.lean` replaces the one-piece five-smaller-entry certificate with a two-sided exact rational split at `105832100258150183639/50000000000000000000`, lowering the five-smaller bound to `7172411207943340319/100000000000000000000`, giving four-negative sum `32051248134062385141/100000000000000000000` and cap `82051248134062385141/50000000000000000000`, strictly below M15 by `681/50000000000000000000`, with `MenuMeanBound (Fin 6) 6 4` and bracket packaged.
**New on main (six-action exponent-four cap tightened to `820512481340623851409/500000000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReuseM17M10.lean` lowers the five-smaller-entry bound to `71724112079433403189/1000000000000000000000` with regenerated exact boundary/derivative certificates at the same split points, giving four-negative sum `320512481340623851409/1000000000000000000000` and cap `820512481340623851409/500000000000000000000`, strictly below M16 by `1/500000000000000000000`, with `MenuMeanBound (Fin 6) 6 4` and bracket packaged.
**New on main (six-action exponent-four cap tightened to `410256240670311925697825377174323027477744568384189744642123/250000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReusePrecision60M10.lean` keeps the five-smaller-entry bound and applies the ordered-three theorem from FiveFourTightenM3Precision60 to the other three negative entries, giving four-negative sum `160256240670311925697825377174323027477744568384189744642123/500000000000000000000000000000000000000000000000000000000000` and cap `410256240670311925697825377174323027477744568384189744642123/250000000000000000000000000000000000000000000000000000000000`, strictly below M17 by `6674622825676972522255431615810255357877/250000000000000000000000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 4` and bracket packaged.
**New on main (six-action exponent-four cap tightened to `4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFourCrossReusePrecision100M10.lean` applies the precision-100 ordered-three theorem from `FiveFourTightenM3Precision100` to the three negative entries and keeps the five-smaller-entry bound `71724112079433403189/10^21`, giving four-negative sum `1602562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959/(5*10^99)` and cap `4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959/(25*10^98)`, strictly below Precision60M10 by `8485287720489345215507868976226816680041/(25*10^98)`, with `MenuMeanBound (Fin 6) 6 4` and bracket packaged.
**New on main (six-action exponent-four cap tightened to `4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFourPrecisionTightenB3.lean` lowers the largest-negative five-smaller-entry bound from `71724112079433403189/10^21` to `71724112079433403185/10^21`, giving four-negative sum `1602562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959/(5*10^99)` and cap `4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, strictly below Precision100M10 by `1/125000000000000000000`, with `MenuMeanBound (Fin 6) 6 4` and bracket packaged.
**New on main (six-action exponent-four cap tightened to `8205124813406238513916507543486460549554891367683794892842443029424559021309568984262047546366639917742439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFourPrecisionTightenC1.lean` reuses the analytic ordered-three theorem from `FiveFourAnalyticOptimizationM1`, giving four-negative sum and cap `8205124813406238513916507543486460549554891367683794892842443029424559021309568984262047546366639917742439002664109002049999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, strictly below PrecisionTightenB3 by `257560997335890997950000000001/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 4` and bracket packaged.
**New on main (six-action exponent-four cap tightened to `8205124813406238513916507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002048999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapSixFourPrecisionTightenC2M4.lean` replaces the ordered-three bound by the tighter `FiveFourAnalyticTightenedM8` theorem, yielding cap `8205124813406238513916507543486460549554891367683794892842443029424559021309568984262047546366639917162439002664109002048999999999/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, strictly below PrecisionTightenC1 by `580000000000000000001/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 6) 6 4` and bracket packaged.
**New on main (five-action exponent-five cap tightened to `376591173/250000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualM9.lean` sharpens the three ordered negative bounds to `4536081/50000000`, `8404603/100000000`, and `9801837/125000000`, giving ordered sum `126591173/500000000`, yielding `MenuMeanBound (Fin 5) 5 5 (376591173/250000000)`, `UniversalMenuBound 5 5 (376591173/250000000)`, `sharpMenuConstant_five_five_lt_scalarSwarmM9`, and a bracket against the existing witness `646771187982277/488804488366149` of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `1506364689/1000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualM2.lean` sharpens the three ordered negative bounds to `907216195/10000000000`, `840460292/10000000000`, and `784146958/10000000000`, giving ordered sum `506364689/2000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (1506364689/1000000000)`, `UniversalMenuBound 5 5 (1506364689/1000000000)`, `sharpMenuConstant_five_five_lt_scalarDualM9`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `1506364687/1000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualM3.lean` sharpens the first ordered negative bound to `907216185/10000000000`, giving ordered sum `506364687/2000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (1506364687/1000000000)`, `UniversalMenuBound 5 5 (1506364687/1000000000)`, `sharpMenuConstant_five_five_lt_scalarDualM2`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `15063646851/10000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualM10K2.lean` sharpens the second ordered negative bound to `336184113/4000000000`, giving ordered sum `5063646851/20000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (15063646851/10000000000)`, `UniversalMenuBound 5 5 (15063646851/10000000000)`, `sharpMenuConstant_five_five_lt_scalarDualM3`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `15063646831/10000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualM9K3Tighten.lean` sharpens the third ordered negative bound to `784146948/10000000000`, giving ordered sum `5063646831/20000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (15063646831/10000000000)`, `UniversalMenuBound 5 5 (15063646831/10000000000)`, `sharpMenuConstant_five_five_lt_dual_m10k2`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `2353694817/1562500000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualM2Tighten.lean` sharpens the three ordered negative bounds to `9072161845/100000000000`, `8404602820/100000000000`, and `7841469479/100000000000`, giving ordered sum `791194817/3125000000`, yielding `MenuMeanBound (Fin 5) 5 5 (2353694817/1562500000)`, `UniversalMenuBound 5 5 (2353694817/1562500000)`, `sharpMenuConstant_five_five_lt_dual_m9k3tighten`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `376591170653/250000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualRefineM2.lean` sharpens the three ordered negative bounds to `90721618413/1000000000000`, `84046028125/1000000000000`, and `78414694768/1000000000000`, giving ordered sum `126591170653/500000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (376591170653/250000000000)`, `UniversalMenuBound 5 5 (376591170653/250000000000)`, `sharpMenuConstant_five_five_lt_dual_refine_m2`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `1506364682611/1000000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualRefineM2Next.lean` sharpens the three ordered negative bounds to `907216184129/10000000000000`, `26264383789/312500000000`, and `392073473839/5000000000000`, giving ordered sum `506364682611/2000000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (1506364682611/1000000000000)`, `UniversalMenuBound 5 5 (1506364682611/1000000000000)`, `sharpMenuConstant_five_five_lt_dual_next`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `753182341305439/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualRefineM4.lean` sharpens the three ordered negative bounds to `22680404603221/250000000000000`, `21011507031193/250000000000000`, and `78414694767783/1000000000000000`, giving ordered sum `253182341305439/1000000000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (753182341305439/500000000000000)`, `UniversalMenuBound 5 5 (753182341305439/500000000000000)`, `sharpMenuConstant_five_five_lt_dual_m4`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `753182341305339/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualRefineM7.lean` sharpens the second ordered negative bound to `164152398681/1953125000000` and gives ordered sum `253182341305339/1000000000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (753182341305339/500000000000000)`, `UniversalMenuBound 5 5 (753182341305339/500000000000000)`, strict improvement by `1/5000000000000`, and a bracket against the existing witness of width below `1/5`.
**New on main (five-action exponent-five cap tightened to `753182341305089/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualTightenM2.lean` lowers the three ordered negative scalar bounds to `90721618412814/1000000000000000`, `84046028124582/1000000000000000`, and `78414694767693/1000000000000000`, giving sum `253182341305089/1000000000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (753182341305089/500000000000000)`, `UniversalMenuBound 5 5 (753182341305089/500000000000000)`, and strict improvement by `1/2000000000000`.
**New on main (five-action exponent-five cap tightened to `753182341304889/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveScalarDualTightenM2Next.lean` lowers the three ordered negative scalar bounds to `90721618412754/1000000000000000`, `84046028124482/1000000000000000`, and `78414694767653/1000000000000000`, giving sum `253182341304889/1000000000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (753182341304889/500000000000000)`, `UniversalMenuBound 5 5 (753182341304889/500000000000000)`, and strict improvement by `1/2500000000000`.
**New on main (five-action exponent-five cap tightened to `753182341304888/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveVariationalM8.lean` lowers the middle ordered negative scalar envelope by `10⁻¹⁵` to `84046028124481/1000000000000000` with exact square-plus-linear certificates, yielding `MenuMeanBound (Fin 5) 5 5 (753182341304888/500000000000000)`, `UniversalMenuBound 5 5 (753182341304888/500000000000000)`, and strict improvement by `1/500000000000000`.
**New on main (five-action exponent-five cap tightened to `753182341304887/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialM8.lean` lowers the middle ordered negative scalar envelope by a further `10⁻¹⁵` to `84046028124480/1000000000000000` with exact square-plus-linear certificates, yielding `MenuMeanBound (Fin 5) 5 5 (753182341304887/500000000000000)` and strict improvement by `1/500000000000000` over VariationalM8.
**New on main (five-action exponent-five cap tightened to `753182341304847/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialM8RefineM2.lean` lowers the middle ordered negative scalar envelope by a further `40/10^15` to `84046028124440/1000000000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (753182341304847/500000000000000)` and strict improvement by `40/500000000000000` over DualPotentialM8.
**New on main (five-action exponent-five cap tightened to `753182341304842/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialM8RefineM3.lean` lowers the middle ordered negative scalar envelope by `5/10^15` to `16809205624887/200000000000000`, yielding `MenuMeanBound (Fin 5) 5 5 (753182341304842/500000000000000)` and strict improvement by `5/500000000000000` over RefineM2.
**New on main (five-action exponent-five cap tightened to `753182341304752/500000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialM8RefineM5.lean` lowers all three ordered negative scalar envelopes by `3/10^14`, giving the cap `753182341304752/500000000000000`, strictly below RefineM3 by `90/500000000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `917473321522450994375051/609064545999021901987055`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialTightenM6.lean` lowers all three ordered negative scalar envelopes to `12744507/140479273`, `12304818/146405705`, and `25543665/325750997`, summing to `154204387761714546193998/609064545999021901987055`, giving the explicit cap `917473321522450994375051/609064545999021901987055`, strictly below M5Refine by `420514795638240876424817/3806653412493886887419093750000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `22936833038061270352298634607237925295793/15226613649975547549676375000000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialTightenM8.lean` lowers the three ordered negative scalar envelopes to `1593063374999999859520727/17559909125000000000000000`, `61524089999999970718859/732028525000000000000000`, and `255436649999999674249003/3257509970000000000000000`, summing to `7710219388085722802622259607237925295793/30453227299951095099352750000000000000000`, giving cap `22936833038061270352298634607237925295793/15226613649975547549676375000000000000000`, strictly below TightenM6 by `37/125000000000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `75318234130469483/50000000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialTightenM4.lean` lowers the three ordered negative scalar envelopes to `453608092063517/5000000000000000`, `8404602812438131/100000000000000000`, and `1960367369190253/25000000000000000`, summing to `25318234130469483/100000000000000000`, giving cap `75318234130469483/50000000000000000`, strictly below TightenM8 by `108889489089695678112049021/30453227299951095099352750000000000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `753182341304694821/500000000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialTightenM4M3.lean` lowers the three ordered negative scalar envelopes to `22680404603175849/250000000000000000`, `84046028124381309/1000000000000000000`, and `19603673691902529/250000000000000000`, summing to `253182341304694821/1000000000000000000`, giving cap `753182341304694821/500000000000000000`, strictly below TightenM4 by `9/500000000000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `7531823413046948207/5000000000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialTightenM9M9.lean` lowers each ordered negative scalar envelope by `1/10^19`, giving sum `2531823413046948207/10000000000000000000` and cap `7531823413046948207/5000000000000000000`, strictly below M4M3 by `3/5000000000000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `7531823413046948127/5000000000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialCertificateM9.lean` lowers the three ordered negative scalar envelopes to `907216184127033919/10^19`, `840460281243813079/10^19`, and `784146947676101129/10^19`, summing to `2531823413046948127/10^19`, giving cap `7531823413046948127/5000000000000000000`, strictly below M9M9 by `80/5000000000000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `37659117065234740621/25000000000000000000`).**
`Trial/Rules/RoughCapFiveFiveDualPotentialCertificateM9Tighten.lean` lowers the three ordered negative scalar envelopes by `7/10^20`, `6/10^20`, and `15/10^20`, giving sum `12659117065234740621/50000000000000000000` and cap `37659117065234740621/25000000000000000000`, strictly below CertificateM9 by `28/50000000000000000000`, and packages `MenuMeanBound (Fin 5) 5 5` with that cap.
**New on main (five-action exponent-five cap tightened to `753182341304694809325059366678064856359120576165663727469857/500000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFiveCrossReusePrecisionM10.lean` replaces all three five-action ordered negative envelopes with smaller bounds already proved in `RoughCapSixFiveIntervalSplitM10`, giving sum `253182341304694809325059366678064856359120576165663727469857/10^60` and cap `753182341304694809325059366678064856359120576165663727469857/500000000000000000000000000000000000000000000000000000000000`, strictly below M9Tighten by `3094940633321935143640879423834336272530143/500000000000000000000000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 5) 5 5` and bracket packaged.
**New on main (five-action exponent-five cap tightened to `7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`).**
`Trial/Rules/RoughCapFiveFiveAllPrecisionReuseM10.lean` reuses the three smaller scalar certificates from SixFiveAllPrecM11, giving sum `2531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089/10^100` and cap `7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, strictly below CrossReusePrecisionM10 by `814515977656219571937658127683811582737454362508176076777911/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`, with `MenuMeanBound (Fin 5) 5 5` and bracket packaged.

### 7.2 When it is uncertain which of several models holds

Let there be finitely many models, and let `p(m)` be the probability that the model `m` holds. In
the model `m` the player `h` reaches the goal `g`, a path of waypoints, with the chance `c(m, h, g)`
when aiming at it, and has the power `I(m, h)`. How much power do all have now if nobody says which
model holds? The belief `p` is that of whoever computes the number, for example the robot. What the
players know belongs to each model: it decides how well they do there. All statements of this
section are **[Lean]** (`Trial/Power/Uncertain*.lean`, `RemarksUncertain.lean`,
`RemarksBeliefs.lean`).

**Three versions.**

* *Chances first* (`chancesFirst`): average the chance of each goal over the models, then compute
  the power as if this were one model.
* *Models last*, of the order `λ` (`modelsLast`): compute the power of all in each model, `P(m)`;
  then `−(1/λ) log₂ ∑_m p(m) 2^(−λ P(m))`.
* *Persons last*, of the order `λ` (`personsLast`): for each player the mean of the order `λ` of the
  own powers, `−(1/λ) log₂ ∑_m p(m) 2^(−λ I(m, h))`; then the power of all from these numbers.

**Demands and verdicts**, for at least two players and at least two goals, and `λ > 0`.

| Demand | chances first | models last | persons last |
|---|---|---|---|
| if all models agree, the number is the known one | yes | yes | yes |
| what gives all at least as much power in each model gives them at least as much | no | yes | exactly if `λ = ξ` |
| only the prospects of each player, taken alone, count: with which probability the player has which power | exactly if `ζ = 1` | exactly if `λ = ξ` | yes |
| only the averaged chances of the goals count | yes | no | no |
| a look that changes nothing for the players changes nothing on average: `2^(−λ U)` before it is the mean of those after it (see below) | no | yes, for its own `λ` | exactly if `λ = ξ` |

**What the demands leave.** The first demand is always asked.

* *Each model and each player*, the second and the third demand together, hold for exactly one
  version (`eachModel_eachPerson_iff`, for at least two players):
  `2^(−ξ U) = ∑_m p(m) ∑_h ω_h 2^(−ξ I(m, h))`. It is "models last" and "persons last" at once, with
  `λ = ξ`. No continuity is asked. The powers may be restricted to an interval, for example to the
  numbers from 0 on.
* *Only the chances*, the fourth demand, holds for "chances first" and for no other version
  (`onlyChances_iff`).
* *Each model and only the chances* exclude each other, even if the second demand is weakened to "if
  the power of all is `x` whichever model holds, then it is `x`". The only exception is a single
  player with `ζ = 1` (`sameInEach_onlyChances_iff`).
* *Each player and only the chances* go together exactly if `ζ = 1` (`eachPerson_onlyChances_iff`),
  and then for "chances first".

The idea of the first theorem: a rule that gives a sure number for each drawn number is the mean if
a sure number is its own equivalent, if more in every case is not less, and if of a sum of two parts
only the laws of the parts count, not how they go together (`exchange_iff_mean`). For `X` may then
be replaced by `(1 − β) X + β X′` with an independent copy `X′`; after many such steps the number is
near its mean but for a rare event, and a rare event counts little. The parts are here the lacks of
power of the players. For the third theorem let a player reach surely the one goal in the one model
and the other goal in the other model. The power is the same in both. The averaged chances are 1/2
and 1/2, and `2 · (1/2)^ζ ≠ 1` for `ζ ≠ 1`. For `ζ = 1` take two players, one of whom has a goal in
the one model, and the other one in the other model.

**A look.** An observation changes the belief by Bayes' rule. Let us call it a *look* if it changes
nothing else: the chances of the players in each model stay the same. For "models last" the number
`2^(−λ U)` before a look is the mean of those after it (`modelsLast_learn`). This property singles
the version out. Let `f` be any known metric of what a model contains, and let a version `U` give
`f` if one model is certain. Then `2^(−λ U)` is unchanged on average by every look exactly for
`U = −(1/λ) log₂ ∑_m p(m) 2^(−λ f(m))` (`look_iff`, `λ ≠ 0`; for the power of all
`modelsLast_look_iff`). The proof looks at the observation that tells the model. "Chances first" has
the property for no `λ > 0` (`chancesFirst_not_look`, at least two goals). For this version and
`ζ ≥ 1` the count of the goals of a player before the observation is at most the mean of the counts
after it, and for `ζ ≤ 1` at least this mean (`count_before_le`, `count_after_le`). So for `ζ > 1`
this version can give more power, on average, only because whoever computes it has learnt something,
although nothing has changed for the players.

**A look and a loss.** This matters for a robot that is not to lower the power of all, since such a
robot can also look.

* *Models last, `λ > 0`.* A look never makes up for a loss. If an act leaves all at most as much
  power as before in each model, then `2^(−λ P)` is on average not smaller after the act and any
  look (`look_never_pays`), and greater if the act takes something away in a model that is possible
  (`look_never_pays_strict`).
* *Chances first, `ζ > 1`.* A look can make up for a loss. Let there be one player and `k` equally
  likely models, in each of them one goal that is reached surely, another one in each, all with the
  volume 1. An act shows which model
  holds and leaves only the chance `δ` of the goal there. For every `δ > 0` there is a `k` for which
  the count does not fall (`look_pays`). For `ζ = 2` and `k = 4` the chance `δ = 1/2` is enough: the
  count is 1.25 before and after the act (`look_pays_four`).
* *Chances first, `ζ < 1`.* A mere look can lower the count, here from `1 + k^(1 − ζ)` to 2,
  although it takes nothing away (`look_costs`).

**How far apart the versions are.** For `ζ ≥ 1` and `k` equally likely models the power of a player
from the averaged chances is at most `(1/ζ) log₂` of the mean count, and at most `(1 − 1/ζ) log₂ k`
bits less (`even_models_bits`). This is the least bound that depends only on `ζ` and `k`
(`even_models_least`): with `n` open doors in each model, different ones in each, the counts are
`1 + n` and `1 + n k^(1 − ζ)`, and for many doors the difference comes as near to the bound as one
likes. Let a player surely reach one goal in each of `k` equally likely models, another one in each.
Then the power is `1/ζ` in each model, and `(1/ζ) log₂ (1 + k^(1 − ζ))` from the averaged chances
(`own_goals`). With many models this goes to 0 for `ζ > 1` and grows without bound for `ζ < 1`. For
two models and `ζ = 2` these are 0.5 and 0.29 bits, and only for `ζ = 1` the two numbers agree
(`Remarks.two_doors_bits`, `.two_doors_iff`; `Trial/Power/RemarksUncertain.lean`).

**Over time.** The metric of Section 1 can be used in two ways if the model is uncertain, and they
give the two versions.

* *The situations tell which model holds.* Nature draws the model in a first move without duration,
  and the players are not told. Then the formula of Section 1 gives
  `2^(−η L) = ∑_m p(m) 2^(−η L(m))`: "models last" with `λ = η` (`Remarks.model_drawn_first`). This
  number obeys the rule for `L` on beliefs, too (`beliefs_timeRule`, for finitely many situations
  and waits that are the same in all models): the present power is "models last" with `λ = η`, and
  what is seen next changes the belief. So if the axioms of Section 6 are asked for such a play as
  well, they fix the order `λ`; the third demand holds then exactly if `η = ξ`.
* *The situations are what has been seen, and the belief is a part of them.* Then the chances `q` of
  the waypoints are averages under the belief. The count of the goals is the one of "chances first"
  for the paths of what is seen (`Remarks.seenCount_eq` for trees of what can be seen, with any
  volumes; `RoundModel.beliefCount_rec` for rounds and goals of volume 1,
  `Trial/Power/CountInfoBelief.lean`). The belief after a waypoint is the one if `h` aims at it. If
  only nature's part of the laws is uncertain, this is the belief after this waypoint whoever acts
  how, since a waypoint contains the actions (`Uncertain.belief_whoever`,
  `Trial/Power/RemarksBeliefs.lean`).

**A model-dependent wait.** The discount `a(m, s)` may depend on the model
(`Trial/Power/UncertainModelDiscount.lean`). The mean of the order `η` over the models then no
longer obeys the rule above with one common discount. It splits into the mass that stays with the
present power and the wait chances: with `B = ∑_m p(m)(1 − a(m, s))`, the survival belief
`p⁰(m) = p(m)(1 − a(m, s))/B`, `W(s′) = ∑_m p(m) a(m, s) T(m, s, s′)` and the belief after `s′`,
`q_{s′}(m) = p(m) a(m, s) T(m, s, s′)/W(s′)`,

`2^(−η L) = κ B ∑_m p⁰(m) 2^(−η P(m, s)) + ∑_{s′} W(s′) ∑_m q_{s′}(m) 2^(−η L(m, s′))`

(`beliefs_timeRule_modelDiscount`), with `∑_{s′} W(s′) = ∑_m p(m) a(m, s)` and
`B = 1 − ∑_m p(m) a(m, s)` (`sum_waitChance`, `survivalMass_eq`). Zero masses need no case
distinction, by the convention of `beliefAfter`. For a discount common to the models this is the
rule above (`beliefs_timeRule_modelDiscount_constant`). The old form fails for every common
discount: two equally likely models, one of which waits and one of which moves on
(`ModelDiscountCounterexample.old_rule_fails`).

**An observation-dependent loss.** A look never makes up for a loss also when what the act leaves
depends on the observation as well as on the model (`levelP_look_never_pays`,
`modelsLast_look_never_pays`, and their strict forms;
`Trial/Power/UncertainLookLoss.lean`). Two successive observations compose into one observation
with the joint likelihood, also when one of them has probability 0 (`seenChance_seq`,
`beliefAfter_seq`, `seqLikelihood_law`; `Trial/Power/UncertainSequentialLooks.lean`).

**Whole hierarchies.** Let finitely many hierarchies have the same shape, metric parameters,
discount and numbers of humans. If each one's metric powers obey the rule `TimeRule` on a finite
set of observations, then their mean of the order `η` obeys it on beliefs
(`beliefs_hierarchy_timeRule`, `Trial/Power/UncertainHierarchies.lean`). The rule in each
hierarchy is assumed there; when the counts of a hierarchy with a random wait give it is
partly answered below (independent waits, and the exact observed covariance criterion), and the
general factorized case is open.

**New on main.** The common-discount hypothesis is relaxed to model-dependent waits:
`Trial/Power/UncertainHierarchyModelDiscount.lean` lifts `beliefs_timeRule_modelDiscount` to
finitely many hierarchies of the same shape (`beliefs_hierarchy_timeRule_modelDiscount`), with the
survival belief and the discount-weighted posterior at each transition. For one hierarchy,
`Trial/Power/UncertainTimeRuleFixedPoint.lean` views `TimeRule` in powerlessness coordinates as
the affine equation `V = b + A V` (`bellman`): if every discount is below one and each row is a
law, the operator is a contraction in the sup metric (`bellman_contracting`) and has a unique
nonnegative fixed point (`exists_pos_bellman_fixedPoint`, `exists_unique_timeRule`), with no
acyclicity assumption. The mean-discount step fails for a correlated wait and landing:
`Trial/Power/UncertainCorrelatedWait.lean` pairs `(D, L') = (0, 0)` and `(sure 1, 1)` equally,
where the count rule `lowRuleUnit` gives `lowOf 1 correlatedL = 1 − q/4` with
`q = RandTime.disc 1 (sure 1)`, a reversed pairing gives `3/4`, and the marginals agree
(`same_meanDiscount`, `same_landingLowMean`) while the counts differ (`correlatedL_ne_oppositeL`),
so `TimeRule 1 1` with `a = E[e^{−D}]` fails (`correlated_meanDiscount_not_timeRule`).
`Trial/Power/UncertainRandomCountBridge.lean` gives finite multiset laws `pairsLaw` with their
probability and support lemmas, and the independent random-wait move `independentRandMove` with
its expectation formula (`expect_independentRandMove`). For independent waits the rule does follow
from the counts: `Trial/Power/UncertainIndependentWait.lean` factors the product expectation
(`expect_independentRandMove_kernel`), identifies `meanDiscount ω D = E[RandTime.disc ω]`
(`meanDiscount_eq_expect_waitRand`) and proves `TimeRule η κ (fun s => meanDiscount ω (D s)) T P L`
from the count step alone (`timeRule_of_independentCountStep`, converse
`timeRule_iff_independentCountStep`), unique solution `exists_unique_independentCountStep`, and the
belief rule with model-dependent discounts (`beliefs_timeRule_modelDiscount_of_independentCountStep`).
`Trial/Power/UncertainIndependentHierarchy.lean`: on the random-duration `Hierarchy`, when the next
law off the edge is the product of a wait law and a landing law, the count-derived metric `randomL`
obeys `TimeRule n.η n.κ (meanWaitDiscount n.ωr W) (transitionOf N)` (`timeRule_randomL_of_independent`,
edge-free `timeRule_randomL_of_independent_noEdge`). `Trial/Power/UncertainIndependentWaitCap.lean`:
the event/cap route (`expect_independentRandMove_lowRuleUnit`,
`lowOf_lowRuleUnit_independentRandMove_eq_eventRule`).

**New on main (random waits: degenerate discounts, observed covariance, aggregation, non-factorized rule).**
`Trial/Power/UncertainDegenerateWait.lean`: if the wait discount is constant on the support of
the joint wait–landing law, the count step factors without independence
(`expect_jointKernel_of_const`, `meanDiscount_eq_of_const`, `lowOf_countStep_of_const`,
`timeRule_of_jointCountStep_of_const`); at rate zero every finite joint law has discount one
(`disc_zero_rate`, `meanDiscount_zero_rate`), so `TimeRule` follows for arbitrary joint laws
(`timeRule_of_jointCountStep_zero_rate`, `timeRule_of_jointCountStep_zero_rate_meanDiscount`).
`Trial/Power/UncertainRandomWaitObserved.lean`: on a finite observation type with joint
wait–landing laws `J`, the count-derived powerlessness at an off-edge observation is the
expectation under `J` (`landingMarginal`, `observedMeanDiscount`, `observedTransition`,
`lowOf_randomL_observedStep`), and the situation-only `TimeRule` equation holds there iff the
wait discount and the continuation powerlessness are uncorrelated under `J`
(`DiscountContinuationUncorrelated`, `expect_observedStep_iff`,
`timeRuleAt_randomL_observed_iff`); hence the rule holds iff this holds at every off-edge
observation (`timeRule_randomL_of_observedUncorrelated`, necessity
`observedUncorrelated_of_timeRule_randomL`).
`Trial/Power/UncertainAggregateRandom.lean`: independent waits with common kernels on a finite
observation type aggregate the count-derived hierarchy powers to the integral `TimeRule` over an
arbitrary probability space of models (`meanWaitDiscount_nonneg`, `meanWaitDiscount_le_one`,
`timeRule_aggregateRandomL_of_independent`), and with model-dependent kernels the conclusion is
the Bayesian survival and discount-weighted posterior formula
(`randomModelP`, `randomModelL`, `randomModelDiscount`, `randomModelTransition`,
`beliefs_timeRule_aggregateRandomL_of_independent`).
`Trial/Power/UncertainGeneralizedFixedPoint.lean`: for a possibly non-factorized continuation
kernel `A` with row sums `a s < 1`, the affine Bellman operator `affineBellman` is a contraction
(`abs_affine_sub_le`, `affineBellman_contracting`), has a positive fixed point
(`exists_pos_affineBellman_fixedPoint`), the general `JointTimeRule` has a unique solution
(`exists_unique_jointTimeRule`), and fixed points of two such operators are Lipschitz stable
(`dist_fixedPoint_fixedPoint_le`). No reduction of the non-factorized rule to the factorized
`TimeRule` is claimed.

**Infinitely many models.** The statements above ask for finitely many models. The model type may
be any type, even infinite, if its belief is supported on a finite set `S` of models (`IsLawOn S
p`; `Trial/Power/UncertainSupport.lean`): every sum over the models is taken over `S`, the
probabilities of the observations (`seenChanceFin`) and the belief after one (`beliefAfterFin`)
are laws on `S` again (`seenChanceFin_law`, `beliefAfterFin_law`), a look leaves the lack of
power unchanged on average (`modelsLast_learnFin`) and long-term power on beliefs obeys the same
rule (`beliefs_timeRule_fin`, also with `(Function.support p).Finite`,
`beliefs_timeRule_support`). With `S` all of a finite model type this is the theorem above
(`beliefs_timeRule_fin_univ`); a belief on `ℕ` supported on two models is a worked example
(`isLawOn_nat_pair`). Countably many models use `tsum` (`Trial/Power/UncertainCountable.lean`):
with a summable law `p` (`IsLawTsum`), positivity of the seen chance makes `p m * l m o`
summable (`summable_mul_likelihood_of_seenChanceTsum_pos`), the posterior is again a summable law
(`beliefAfterTsum_law`), and the weighted Bayes identity holds when `∑' m, p m * l m o * f m`
converges (`seen_mul_afterTsum_of_pos`). Without summability a `tsum` is zero
(`Trial/Power/UncertainCountableObstruction.lean`: `normalization_collapse_of_not_summable`), and
`Trial/Power/UncertainCountableExample.lean` evaluates a non-vacuous geometric example
(`geometric_bayes_example`). For countably many models the time rule holds too
(`Trial/Power/UncertainCountableTime.lean`): with `IsLawTsum p`, each `T m s` a law and a common
discount `a`, if in each model `TimeRule η κ a (T m) (levelP ξ w (I m ·)) (L m)` and the weighted
series `∑' m, p m * lowOf η (L m s)` and `∑' m, p m * lowOf η (levelP ξ w (I m s))` are summable,
then the order-η mean over the models `levelPCount η p f = levelL η (∑' m, p m * lowOf η (f m))`
obeys the belief rule with `tsum` (`beliefs_timeRule_tsum`). The boundary case `η = 0` is in
`Trial/Power/UncertainCountableZero.lean`: `levelPCount 0 p f = 0`, `TimeRule 0` says
`1 = κ (1 − a s) + a s` when the rows are laws (`timeRule_zero_iff`), and the aggregate equation
is equivalent to this scalar identity (`etaZero_aggregate_iff`, `beliefs_timeRule_tsum_zero`),
with the finite analogues (`beliefs_timeRule_zero`, `beliefs_timeRule_modelDiscount_zero`). With
a model-dependent discount, `Trial/Power/UncertainCountableModelDiscount.lean` proves the
countable analogue of `beliefs_timeRule_modelDiscount` (`beliefs_timeRule_modelDiscount_tsum`).
The weighted summability hypotheses are necessary: `Trial/Power/UncertainCountableSummability.lean`
gives a geometric counterexample where every other hypothesis of `seen_mul_lowOf_levelPCount`
holds but its conclusion fails (`seen_mul_lowOf_levelPCount_fails_without_weighted_summability`).
The full time rule too fails without its summability hypotheses:
`Trial/Power/UncertainCountableTimeCounterexample.lean` has a geometric prior on `ℕ`, one
situation, zero discount and `κ = 2`, all per-model `TimeRule` holding, and both weighted series
constant and non-summable, so the conclusion fails
(`beliefs_timeRule_tsum_fails_without_weighted_summability`).

**Uncountable models.** `Trial/Power/UncertainMeasure.lean`: on a measurable model space `M` with
likelihood `l : M → O → ℝ≥0`, the seen chance `seenChanceIntegral μ l o = ∫⁻ m, l m o ∂μ` and the
posterior `posteriorIntegral μ l o = μ.withDensity (fun m => l m o / Z o)`; a zero seen chance gives
the zero measure (`posteriorIntegral_eq_zero_of_seenChance_eq_zero`,
`not_isProbabilityMeasure_posteriorIntegral_of_seenChance_eq_zero`), a positive one a probability
measure (`isProbabilityMeasure_posteriorIntegral`), with the Bayes identity `integral_posteriorIntegral`,
`seenChance_mul_integral_posteriorIntegral`, and composition of two observations
(`seqLikelihoodIntegral`, `seenChance_seqIntegral`, `posteriorIntegral_seq`); a bounded likelihood is
integrable (`integrable_likelihood_of_le_one`). `Trial/Power/UncertainMeasureMetric.lean`: the
integral order-`η` level `levelPMeasure η μ f` (`lowOf_levelPMeasure`, `levelPMeasure_const`,
`levelPMeasure_mono`, `levelPMeasure_zero_exponent`), agreeing with the finite and countable cases
(`levelPMeasure_fintype`, `levelPMeasure_countable`), and the weighted distance `weightedDist` with
the metric laws and monotonicity in the weight (`weightedDist_self`, `weightedDist_triangle`,
`weightedDist_congr_ae`, `weightedDist_mono`). `Trial/Power/UncertainAtomicMeasure.lean`: an atomic
prior `atomicMeasure S₀ p` on a countable subset of an arbitrary measurable space
(`integral_atomicMeasure`, `isProbabilityMeasure_atomicMeasure`) and its bridges to the `tsum`
definitions (`seenChanceMeasure_atomicMeasure`, `levelPMeasure_atomicMeasure`,
`seenChanceMeasure_mul_integral_atomicPosterior`). `Trial/Power/UncertainMeasureCounterexample.lean`:
the non-integrable likelihood `invLikelihood` on `[0, 1]` has `naiveSeen = 0`, so the naive Bayes
identity fails (`naive_bayes_identity_counterexample`), a zero lintegral `withDensity` is zero
(`withDensity_eq_zero_of_lintegral_eq_zero`), and integral linearity fails without integrability
(`integral_add_without_integrability_counterexample`). The aggregate time rule over a general
measurable model space is on main as well. `Trial/Power/UncertainAggregateMeasure.lean`: with
`aggregateLevel η μ X s = levelPMeasure η μ (fun m => X m s)`, an almost-everywhere per-model
`TimeRule` integrates to `TimeRule η κ a T (aggregateLevel η μ P) (aggregateLevel η μ L)`
(`integral_timeRule_of_ae`, `timeRule_aggregateLevel_of_ae`, the arbitrary-measure form
`timeRule_aggregateLevel_of_ae_of_pos`, and the forall corollary
`timeRule_aggregateLevel_of_forall`). `Trial/Power/UncertainPosteriorTime.lean`: after a Bayesian
update the rule holds for `posteriorIntegral` (`timeRule_posteriorIntegral`,
`seenChance_mul_lowOf_levelPMeasure_posterior`, `seenChance_mul_timeRule_posterior`).
`Trial/Power/UncertainMeasureModelDiscount.lean`: model-dependent discounts with survival masses
and posteriors (`survivalLikelihood`, `waitLikelihood`, `survivalMassIntegral`,
`survivalPosteriorIntegral`, `waitChanceIntegral`, `waitPosteriorIntegral`,
`beliefs_timeRule_modelDiscount_integral`). `Trial/Power/UncertainAtomicTimeRule.lean`: the atomic
bridge (`timeRule_levelPMeasure_atomicMeasure_common`,
`timeRule_levelPMeasure_atomicPosterior_common`, `timeRule_levelPCount_common`).
`Trial/Power/UncertainMeasureSharpness.lean`: without integrability the aggregate identity fails
(`badPresent`, `badLong`, `bad_model_timeRule`, `aggregate_timeRule_failure`).

### 7.3 Which chance counts if others act, too

The metric reads, for each waypoint, the chance to reach it when aiming at it, discounted by the
time that this takes. In most situations this number depends on what the others do meanwhile, that
is, the other people and the robot. The models say what it is, and no axiom in Sections 3 to 6 asks
where it comes from. This section lists ways to get it, and says which demands leave which way. All
statements are **[Lean]** (`Trial/AxiomPool/Others*.lean`; `Trial/Power/RemarksBeliefs.lean`).

**One goal as a game.** Fix a person, a situation and a goal. The person has a finite list `A` of
options, and all others together have a finite list `B` of options. If the person takes `a` and the
others take `b`, the goal is reached with the chance `M(a, b)`. A *reading* turns each such table
into one number between 0 and 1.

| reading | number | matching pennies |
|---|---|---|
| a belief `β` about the others (`believed β`) | `max_a ∑_b β_b M(a, b)` | `max(β, 1 − β)` |
| sure when seen: the others see the option of the person first (`shown`) | `max_a min_b M(a, b)` | 0 |
| sure with secret lots: nobody sees the lot of the other side (`hidden`) | `max_x min_b ∑_a x_a M(a, b)`, `x` a lot over `A` | 1/2 |
| sure when seeing: the person sees the option of the others first (`seeing`) | `min_b max_a M(a, b)` | 1 |

In *matching pennies* both sides show heads or tails, and the person wants both to show the same
(`pennies_values`, and `Pool.pennies_belief` for a belief). In every game the three sure chances
stand in this order (`sureShown_le_hidden`), and the one with secret lots is at most the number for
any belief (`believed_countsSure`).

**Demands and verdicts.** The full table with fifteen axioms is in `OthersTable.lean`.

| Demand | belief | seen | secret | seeing |
|---|---|---|---|---|
| (1) a chance that is the same whatever anybody does counts as it is; higher chances never lower the number; fewer own options never raise it | yes | yes | yes | yes |
| (2) fewer options of the others never lower it | no | yes | yes | yes |
| (3) if the person has one option only, the number for "one of two goals that exclude each other" is the sum of the two numbers | yes | no | no | no |
| (4) one own option gives as much as all of them | yes | yes | no | no |
| (5) one option of the others prevents as much as all of them | only if the belief is certain | no | no | yes |
| (6) an own option that is a lot over other ones adds nothing | yes | no | yes | yes |
| (7) an option of the others that is a lot over other ones adds nothing | no | yes | yes | no |
| (8) what some lot of the person makes sure of is counted | yes | no | yes | yes |
| (9) for any two goals, one of the person and one of the others, some common behaviour gives both sides at least their numbers | no | yes | yes | no |

**What the demands leave.**

* (1), (3) and (4) hold exactly if there is a law `β` on each list of options of the others for
  which the reading is the best mean chance (`believed_iff`). So the belief need not be assumed; it
  follows from the sum in (3).
* (2) and (3) exclude each other (`not_adds_of_others`). With a belief the number can fall if the
  others lose an option. Nor can a belief be read off the list of options of the others: if names
  and repetitions in this list do not matter, (3) fails (`not_adds_of_list`), and for one own option
  only the least and the greatest chance count (`list_pair`, after Arrow and Hurwicz).
* (1) and (2) leave the numbers between "seen" and "seeing" (`between`). With (4) the reading is
  "seen" (`shown_iff`), with (5) "seeing" (`seeing_iff`), and with (6) and (7) "secret"
  (`hidden_iff`, a version of a theorem of Vilkas, 1963).
* (8) and (9) together hold for "secret" and for nothing else, without any other demand
  (`atOnce_iff`).
* No axiom in these lists can be left out (`OthersNeeded.lean`).

**Goals that name the own action.** A waypoint is an action of the person together with the state
that comes next. Such a goal is reached only with one option `a`. Then "seen", "secret" and "seeing"
agree, and every reading with (1) and (2) gives `min_b M(a, b)`, the least chance over what the
others may do (`named_goal`). A belief gives the mean `∑_b β_b M(a, b)` (`named_believed`). So for
the waypoints of the metric there are two cases only, a belief or the least chance, and it does not
matter who sees what.

**Whole plays.** Let both sides choose at the same time in each move, let chance pick the next
situation, and let both remember everything (`Contest`). The greatest number that some plan of the
person makes sure of, against every plan of the others, is found from the end backwards, with
"secret" in each move (`Contest.sureIn_isGreatest`). For a goal that is a path of situations it is
the product of the sure chances of the moves (`Contest.sureAlong_isGreatest`). The metric multiplies
the chances of waypoints in the same way. So the count of all paths keeps its form with sure chances
`s(y)`: `V = 1 + ∑_y s(y)^ζ V(after y)` (`Contest.total_move`). With volumes and discounting each
path has a weight in addition, and the count is still found move by move (`Contest.count_move`).

**New options of others.** If the others have fewer options in some moves, this count does not fall,
with any weights of the paths (`Contest.count_fewer`, `ζ ≥ 0`; without weights
`Contest.total_fewer`). So with sure chances no new option of another person or of the robot raises
the power of a person, and new options of the robot never raise the power of all
(`Contest.everybody_fewer`). With a belief, whatever it is, a new option of the others raises the
power of a person in some cases (`not_adds_of_others`) and lowers it in others (`new_option_moves`,
`Trial/Power/RemarksBeliefs.lean`).

**Several persons at once.** Let each person have one goal, and let each number be the sure chance
with secret lots against all others together. Then some common behaviour gives everybody at least
the own number (`everybody_atOnce`), and in a whole play the same holds for a person and the others
(`Contest.both_in_play`). With three persons or more there can be more to share out: if three
persons vote, nobody can make anything sure (`vote_sure`), and yet both results can have the chance
1/2 (`vote_atOnce`). So (8) and (9) fix the number for two sides, a person or a group against all
others.

**Several beliefs.** Between one belief and "secret" lies a family: the best chance that some lot
gives under each belief of a given set (`FromBeliefs`, after Gilboa and Schmeidler, 1989). It has
five axioms: higher chances never lower the number; (6); some own lot gives as much as all options;
known chances mix as chances do; and a coin that decides which of two goals counts is worth at least
the mean of the two numbers (`beliefs_iff`, `beliefs_needed`). In this family (2) leaves "secret"
(`beliefs_others`), and (3) leaves one belief (`beliefs_adds`).

**A belief about the people, caution about the robot.** In a paper of Heitzig and Potham (2025,
arXiv:2508.00159, equation (1)) a person assesses an option by the mean over what the other people
do and, inside of it, the least chance over what the robot may do. For three sides this is
`max_a ∑_p β_p min_r M(a, p, r)` (`cautious`). It holds exactly under (1) and (4), "fewer options of
the robot never lower the number", "one fixed reply of the robot to what the people do prevents as
much as all its options", and (3) where the robot has no choice (`cautious_iff`). In that paper this
number predicts what the person does. The chance that counts as power there is then the one under
the rule that the robot really follows.

**A robot that does not see what the other people do** (31 December 2026).
`Trial/AxiomPool/OthersRobotBlind.lean` treats the reading in which the robot fixes its action
before the choice of the people: `cautiousBlind β M = max_a min_r ∑_p β_p M a p r`. For `β.Ok` it
satisfies `TrioSure`, `TrioRise`, `TrioOwn`, `TrioShown`, `TrioAdds`, the `p`-independent robot
restriction `TrioRobotBlind` and the constant pure reply `TrioReplyBlind`, and these seven axioms
characterise it (`cautiousBlind_iff`). The seeing robot prevents at least as much
(`cautious_le_cautiousBlind`), and the reverse inequality is false (`matchingTable_not_le`): on
the matching table with `A = Unit`, `P = R = Bool` and the uniform belief its value is `1/2`
against `0`. The axiom `TrioRobot` of `OthersRobot.lean`, whose restriction may depend on the
people's action, fails for it (`not_trioRobot_cautiousBlind_uniform`); `TrioReply` holds
(`cautiousBlind_reply`). Its basic facts are there too: a constant table gives the constant, it is
monotone in the entries and lies in `[0, 1]` on tables of chances, with one robot action it is
`believed` (`cautiousBlind_no_robot`), with no other people it is `sureShown`
(`cautiousBlind_no_people`).

**Several sides, infinitely many options, plays that need not end.**
`Trial/AxiomPool/OthersTrioPlay.lean` adds a third side to a finite play (`TrioContest`): the
backward value `sureIn`, which treats the other two sides as one, is still guaranteed by one plan
of the first side against all independent plans of the two others (`sureIn_guaranteed`), and in an
explicit one-move example the greatest independent guarantee is `1/2` (`gap_greatest`), while
every independent pair of opponent plans permits a response worth at least `3/4` (`gap_response`),
so no saddle value exists with independent opponents (`gap_no_value`, `gap_main`).
`OthersThreeSides.lean` treats one simultaneous move with three independent sides on the table
that is `1` unless all three agree: the independent minimax value is `3/4`, different from the
two-sided value with a joint opponent (`no_three_sided_value`,
`independent_minimax_eq_three_quarters`). `OthersVoteWholePlay.lean` lifts the three-person vote
of this section to whole plays of any finite number of rounds (`tallyTree`, `votePlay`).

With infinitely many options, the finite attainment of the least chance can fail:
`OthersInfiniteOptions.lean` gives the table `1 − 1/(n+1)` whose guaranteed values have least
upper bound `1` but no greatest element (`infinite_shown_counterexample`). With compact option
spaces and joint continuity the extrema are attained, agree with the finite values on finite
discrete spaces and are stable under small changes of the table
(`OthersInfiniteOptionsCompact.lean`: `sureShownInf_spec`, `sureSeeingInf_spec`,
`sureShownInf_eq_finite`, `abs_sureShownInf_sub_le`).

For plays that need not end, `OthersDiscountedContest.lean` defines a finite-state stochastic game
with a discount `δ`; its one-step Shapley operator is a `δ`-contraction for `0 ≤ δ < 1`
(`bellman_contracting`), so there is exactly one value (`exists_unique_value`), the finite-horizon
values converge to it (`tendsto_iterate_bellman`), and at `δ = 1` the zero-reward self-loop has
every constant as a fixed point (`constantLoop_one_zero_not_unique`). `OthersInfiniteReach.lean`
treats an undiscounted reachability arena: the attractor with its rank is exactly the set of
states from which a memoryless plan forces the target against all independent responses
(`winning_iff_forcing_strategy`), and the two-state self-loop has a play that never ends and never
reaches its target (`loopArena.false_never_target`).

**New on main.** `Trial/AxiomPool/OthersManyPlay.lean`: `ManyContest k Ω` with `k` independently
acting sides whose finite action types depend on the side; `piLot` and `piLot_law` build the
independent product lot; `sureIn` on `k + 1` sides is the coalition backward value of side `0`
against the other `k`, and `sureIn_guaranteed` proves that one behavioural plan of side 0
guarantees it against every independent profile of plans (`sureIn_guaranteed_four` for four
sides), generalising `TrioContest.sureIn_guaranteed`. `Trial/AxiomPool/OthersInfiniteOptionsMany.lean`:
with infinitely many options of side 0 and `k + 2` independent binary opponents, the table is
`quality n = 1 − 1/(n+1)` when all opponents agree and `1` otherwise; every pure `n` guarantees
`quality n` (`pure_guarantees`) while all-`false` opponents keep every finitely supported mixture
below `1` (`guaranteed_lt_one`), so there is no greatest independent guarantee
(`no_greatest_independent_guarantee`, four sides `no_greatest_independent_guarantee_four_sides`).
`Trial/AxiomPool/OthersManyInfiniteReach.lean`: a many-sided reachability arena (`ManyArena`,
distinguished side and `k` independent opponents, public-history strategies); the attractor
`Winning` is the least fixed point of the one-step controllable predecessor (`winning_iff_pre`,
`winning_least`), and side 0 reaches the target from the attractor and only from there against
independent opponent strategies (`winning_iff_forcing_strategy`,
`not_winning_iff_independent_avoidance`), with a four-side example
(`FourSideExample.oneStep_winning`, `locked_not_winning`). `Trial/AxiomPool/OthersManyVotePlay.lean`:
the vote game over `k` sides and arbitrary finite rounds (`VoteContestK`, `tallyK`, `votePlayK`,
coalition plans `CoalitionPlan`, `reachSplit`, pure plans `purePlan_ok`).

**New on main (infinite plays).** `Trial/AxiomPool/OthersInfiniteSafety.lean`: safety dual to
reachability; `SafePre`, `BadPre`, `BadWinning`, `SafeWinning` is the greatest fixed point of the
safe predecessor (`safeWinning_iff_pre`, `safeWinning_greatest`) with the forcing-strategy
characterisation (`safeWinning_iff_forcing_strategy`, `safeWinning_play`,
`safeWinning_never_target`, `badWinning_iff_forcing_strategy`) and finite-horizon `BadStage`/`SafeFor`
(`safeFor_iff_not_badStage`, `badWinning_iff_exists_badStage`).
`Trial/AxiomPool/OthersAbsorbingTotalReward.lean`: a finite deterministic total-reward contest with
absorbing terminal states (`Contest`, `bellman`, `valueIter`, monotone `valueIter_mono`,
`valueIter_le_fixed`); proper ranks (`RankedProper`) give a unique fixed point and value
(`bellman_value`, `fixed_unique`, `exists_unique_value`, `value_independent`), the value is the
greatest infinite total reward (`totalReward_le_value`, `value_isGreatest_totalReward`) and a
memoryless strategy attains it (`exists_memoryless_optimal_strategy`); the zero-reward loop has
every constant as a fixed point (`zeroLoop.bellman_constant`, `not_exists_unique_fixed`) and no
proper rank (`not_rankedProper`), while `repairContest` is proper with a unique fixed point and
value 2 (`rankedProper`, `exists_unique_fixed`, `value_false`). `Trial/AxiomPool/OthersDiscountedLimit.lean`:
for `δ_n = 1 − 2^{-n}` (`discountSeq`) the constant loop has value `r/(1−δ)`
(`value_constantLoop_eq`), `(1−δ_n) V_{δ_n} → r` (`tendsto_normalized_loopSeqValue`) while `V_{δ_n}`
diverges for `r ≠ 0` (`not_exists_finite_limit_loopSeqValue`); the absorbing game has value `r`
(`value_absorbingContest`, `absorbing_normalized_limit_ne_totalReward`,
`absorbing_normalized_limit_eq_meanPayoff`). `Trial/AxiomPool/OthersOnePlayerBuchi.lean`:
one-player Büchi on a finite arena: `buchi_iff_reachable_return`, `exists_positional_buchi_iff`,
`buchi_iff_exists_positional`; examples `oneWay_reachable_but_not_buchi`,
`withLoop_start_positional_buchi`. `Trial/AxiomPool/OthersMeanPayoff.lean`: a deterministic
discounted arena (`Arena`, `bellman_max`, `bellman_min`, `bellman_contracting`, `exists_unique_value`)
with `dist_sup'_le`, `dist_inf'_le`.

**New on main (four sides and beyond).** `Trial/AxiomPool/OthersFourSides.lean`: the all-agree
table on four independent binary sides (`table4`, `mix4`); the greatest independent guarantee is
`1/2` (`independent_greatest_guarantee_four`), the independent dual bound is exactly `7/8`
(`independent_minimax_eq_seven_eighths`), so no four-sided value exists (`no_four_sided_value`);
with one correlated opponent the value is again `1/2` (`sureHidden_pair4_eq_half`,
`correlated_prevents_at_sureHidden_four`) and no independent triple prevents at that value
(`no_independent_prevention_four`, `comparison_four_sides`).
`Trial/AxiomPool/OthersTernarySides.lean`: ternary actions (`Fin 3`) on three and four sides give
greatest independent guarantee `2/3` and independent dual bounds `8/9` and `26/27`
(`tern_three_independent_greatest_guarantee`, `tern_four_independent_greatest_guarantee`,
`tern_three_independent_minimax_eq_eight_ninths`, `tern_four_independent_minimax_eq_26_27`), so
no ternary saddle value exists (`no_ternary_three_sided_value`, `no_ternary_four_sided_value`).
`Trial/AxiomPool/OthersMajority.lean`: the strict-majority table with `2 * m + 1` independent
binary opponents has independent value `1/2` (`independent_greatest_guarantee_even`,
`independent_least_prevention_even`, `isMajorityValue_even`; four sides
`four_sided_strict_majority_value`). `Trial/AxiomPool/OthersDummySides.lean`: dummy sides in a
binary projection game sum out (`mix_eq_twoMix`), the independent value stays `1/2` with an
explicit saddle (`independent_greatest_guarantee`, `independent_saddle_value`, `dummy_sides_main`),
and correlated joint opponents give the same value (`joint_value_eq_half`).
`Trial/AxiomPool/OthersFourVotePlay.lean`: whole-play vote game for four voters — three voters
force `false` or `true` from tally zero (`four_others_force_false_votePlay`,
`four_others_force_true_votePlay`, `four_three_voters_force_either`);
`OthersFourVoteAtOnce.lean`: a correlated joint plan of all four voters gives both results
probability `1/2` in every positive number of rounds (`four_vote_atOnce`).
`Trial/AxiomPool/OthersCorrelatedMany.lean`: with `k ≥ 1` binary opponents on the all-agree table
a correlated joint opponent gives value `1/2` (`correlated_sureHidden_eq_half`), while
independent opponents separate: every product law leaves a pure reply at least `1 − (1/2)^k`
(`independent_response`, `independent_minimax_eq`) and fair product laws attain that bound
(`fair_independent_mix`).
`Trial/AxiomPool/OthersIndependentVertex.lean`: for any finite table `M : A → (∀ i, B i) → ℝ`
with independent opponent laws (`ManyContest.piLot`), the expectation is the mean of `ownMix`
over joint profiles (`expectation_eq_mean`), a bound at every pure profile is equivalent to the
independent guarantee (`guarantee_iff_pure`), and the greatest independent guarantee is
`sureHidden M` (`independent_greatest_guarantee`). `OthersParityTables.lean`: the binary parity
table (own bit equals the XOR of `k + 1` opponent bits) has greatest guarantee and least
prevention both `1/2`, an explicit fair saddle and correlated value `1/2` for every positive
number of opponents (`independent_saddle_value`, `parity_main`). `OthersGeneralDummy.lean`:
arbitrary finite dummy sides (`D i`) in a finite table sum out (`extendedMix_eq_baseMix`),
preserving the independent guarantee, prevention, saddle and `sureHidden` (`dummy_projection_main`),
with a three-dummy matching-pennies example. `OthersVoteMajorityK.lean`: in the `k`-voter
whole-play tally game a coalition `S` with `2 |S| > k` forces either terminal result from tally
zero (`majority_force_either`; five voters: `five_three_voters_force_either`), non-majorities
cannot force `true` and strict minorities cannot force `false` (`nonmajority_not_force_true`,
`minority_not_force_false`), and a correlated joint plan gives `1/2` for every `k ≥ 1`
(`many_vote_atOnce`, `five_vote_atOnce`). `OthersEnergyGames.lean`: on a finite state space the
orbit of a self-map `f` with weights `w` is eventually periodic and some nonnegative credit
keeps the cumulative energy nonnegative forever exactly when every repeated-state cycle has
nonnegative total weight (`exists_credit_orbitSafe_iff`), while a negative cycle exhausts every
credit (`not_orbitSafe_of_cycleWeight_neg`).
`Trial/AxiomPool/OthersManySides.lean`: the all-agree table with `k ≥ 1` independent binary
opponents — greatest independent guarantee `1/2` (`independent_greatest_guarantee`), independent
dual `1 − (1/2)^k` with fair opponents attaining it (`independent_minimax_eq_one_sub_half_pow`),
correlated value `1/2` (`sureHidden_jointTable_eq_half`), no independent prevention at `1/2` and
no independent saddle for `k ≥ 2` (`no_independent_prevention`, `no_many_sided_value`).
`OthersTwoStateMeanPayoff.lean`: a two-state max/min arena (`false` max, `true` min, reward 1 on
action `true`); the discounted Bellman value is explicit (`discValue_eq_value`) with
`(1 − δ) discValue → 1/2` (`tendsto_normalizedDiscValue_false`,
`tendsto_normalizedDiscValue_true`); the memoryless strategy `maxCycle` keeps every Cesàro
average above `1/2 − 1/(2n)` and `minCycle` below `1/2 + 1/(2n)` (`cesaro_maxCycle_lower`,
`cesaro_minCycle_upper`), so `liminf` is at least `1/2` under `maxCycle` and `limsup` at most
`1/2` under `minCycle` (`maxCycle_liminf_ge`, `minCycle_limsup_le`, `meanPayoff_main`).

**New on main (mean-payoff and energy games on arenas).**
`Trial/AxiomPool/OthersPotentialMeanPayoff.lean`: plays `Play G s`, cumulative reward and Cesàro
average (`Play.rewardSum`, `Play.cesaro`); an edge identity `reward = μ + V s − V (step)` forces
the Cesàro limit `μ` along every play (`tendsto_cesaro_of_edgeIdentity`); a Max lower certificate
and Min upper certificate give `liminf` at least `μ` and `limsup` at most `μ`
(`liminf_cesaro_ge_of_maxCertificate`, `limsup_cesaro_le_of_minCertificate`), hence mean-payoff
determinacy when upper and lower potentials agree (`meanPayoff_determinacy_of_potentials`,
`profile_liminf_eq_and_limsup_eq_of_potentials`), with the two-state arena recovered
(`twoState_meanPayoff_determinacy`, `twoState_meanPayoff_main`).
`OthersOnePlayerMeanPayoff.lean`: memoryless policies on a finite arena, Cesàro averages converge
along a repeated orbit (`tendsto_cesaro_iter_of_repeat`), every memoryless policy has equal
`liminf` and `limsup` (`liminf_eq_limsup_cesaro`), the maximum reachable cycle mean
`maxReachableCycleMean` bounds every policy (`limsup_cesaro_le_maxReachableCycleMean`,
`cycleMean_le_maxReachableCycleMean`) and is attained by a memoryless policy whose Cesàro averages
converge to it (`exists_policy_tendsto_cesaro_eq_maxReachableCycleMean`,
`exists_policy_liminf_ge_iff`). `OthersOnePlayerEnergy.lean`: memoryless strategy orbits and
credit-constrained energy (`SafeOrbit`, `Safe`), the exact cycle-weight criterion
(`exists_safe_memoryless_iff`, `exists_credit_safeOrbit_iff`, `not_safeOrbit_of_cycleWeight_neg`),
shifted rewards and the implication energy → mean-payoff lower bound
(`cumulative_ge_of_safe_shiftReward`, `cesaro_ge_of_safe_shiftReward`,
`le_liminf_cesaro_of_safe_shiftReward`, `le_liminf_cesaro_of_safe_shiftReward_finite`), examples
`prefix_positive_credit_required`, `negative_no_safe_memoryless`, and every simple nonnegative
cycle gives a valid memoryless strategy and credit (`SimpleCycle.exists_safe_of_cycle`).
`OthersProfileEnergy.lean`: joint memoryless profiles on an arena (`MaxValid`, `MinValid`,
`MinResponse`, `Safe`, `UniformSafe`); a fixed Max strategy has one credit safe against every
memoryless Min response iff every induced repeated-state cycle is nonnegative
(`exists_uniform_credit_safe_iff`), with examples `positiveCreditArena`
(`one_le_of_positiveCredit_uniformSafe`) and `noWinningArena_no_winning_strategy`.
`OthersEnergyPotential.lean`: `MaxPotential` gives a valid memoryless Max strategy and a
nonnegative credit keeping every partial energy sum nonnegative against every valid memoryless Min
strategy (`exists_credit_energySafe_of_maxPotential`, `potential_telescope`).
`OthersHistoryMeanPayoff.lean`: arbitrary reward sequences, Cesàro averages of periodic sequences
converge (`tendsto_cesaro_periodic`), a dyadic switching sequence has Cesàro averages with two
limit points (`not_tendsto_cesaro_switch`), and the same in an arena (`switchReward`,
`not_tendsto_historyCesaro_switch`). `OthersFiniteHorizonMeanPayoff.lean`: finite-horizon
backward induction `horizonValue` and greedy time-dependent strategies
(`greedyMaxStrategy`, `greedyMinStrategy`), finite-horizon determinacy
(`finite_horizon_determinacy`) and the greedy profile value (`greedy_profile_rewardSum`).

**New on main (mean-payoff classes and history-dependent energy).**
`Trial/AxiomPool/OthersHistoryEnergy.lean`: for a valid memoryless Max strategy `σ` on a finite
arena, a nonnegative credit works against every infinite play following `σ` (arbitrary
history-dependent Min responses) exactly when every reachable nonempty closed walk in the
fixed-Max graph has nonnegative weight (`HistorySafe`, `PathSafe`, `exists_credit_pathSafe_iff`,
`exists_credit_historySafe_iff`), with the explicit finite credit `(card S) * totalAbsReward`.
`OthersUniformCycleMean.lean`: if every directed simple cycle has the same mean `μ`
(`AllCyclesMean`), every valid infinite play has Cesàro limit `μ`
(`tendsto_cesaro_of_allCyclesMean`, `liminf_eq_and_limsup_eq_of_allCyclesMean`) and the
mean-payoff game is determined without potentials (`meanPayoff_determinacy_of_allCyclesMean`); the
proof uses a simple-cycle deletion bound on shifted edge sums (`exists_abs_shiftedEdgeSum_le`).
`OthersRewardOnlyMeanPayoff.lean`: in successor-independent arenas (`SuccessorIndependent`, the
next state depends only on the present state) all plays share one state sequence; the owner-wise
extremal strategies give an exact value `value G s`, with `value_le_liminf_cesaro_of_followsMax`,
`limsup_cesaro_le_value_of_followsMin`, `meanPayoff_determinacy_of_successorIndependent`, and the
joint extremal profile converges to the value (`tendsto_profilePlay_cesaro_value`,
`profile_liminf_eq_and_limsup_eq_value`). `OthersMemorylessMeanPayoff.lean`: finite enumeration
of memoryless strategies (`maxStrategies`, `minStrategies`), exact Cesàro limit of each profile
(`tendsto_profileCesaro`, `profileValue`), `maxMinValue`, `minMaxValue`,
`maxMinValue_le_minMaxValue`, and the equivalence of determinacy with equality
(`maxMinValue_eq_minMaxValue_of_determined`, `determined_of_maxMinValue_eq_minMaxValue`).
`OthersTwoStateFiniteEnumeration.lean`: for the two-state arena the four profiles are computed
and `finite_memoryless_minimax` proves `maxMinValue s = minMaxValue s = 1/2` from either state,
attained by `maxCycle` and `minCycle` (`exists_memoryless_optimal_strategies`).

**New on main (mean-payoff games: one-controller arenas, two-state cycle formula, discounted
limits).** `Trial/AxiomPool/OthersOneControllerMeanPayoff.lean`: if every state is owned by Max,
the infimum over Min's memoryless strategies collapses and the game is determined without a cycle
argument (`maxMinValue_eq_sup_of_allMax`, `minMaxValue_eq_sup_of_allMax`,
`maxMinValue_eq_minMaxValue_of_allMax`, `memorylessDetermined_of_allMax`), with explicit value
`maxReachableCycleMean` (`maxMinValue_eq_maxReachableCycleMean_of_allMax`,
`minMaxValue_eq_maxReachableCycleMean_of_allMax`) and dual results for all-Min arenas
(`maxMinValue_eq_minMaxValue_of_allMin`, `memorylessDetermined_of_allMin`,
`maxMinValue_eq_minReachableCycleMean_of_allMin`). `Trial/AxiomPool/OthersOneOwnerMeanPayoff.lean`:
a single-owner finite arena has finite memoryless determinacy with value the maximum (or minimum)
reachable cycle mean (`finite_memoryless_minimax_of_single_owner`,
`maxMinValue_eq_of_single_owner`), built from the liminf cycle-mean results for Min
(`minReachableCycleMean_le_liminfCesaro`, `exists_policy_liminf_eq_minReachableCycleMean`) and
`maxMinValue_eq_maxReachableCycleMean_of_owner_max`,
`finite_memoryless_minimax_of_owner_max`. `Trial/AxiomPool/OthersTwoStateGeneral.lean`: for the
canonical two-state ownership (`false` Max, `true` Min) and arbitrary finite action type, the
profile value is the explicit cycle mean of the chosen actions at the two states
(`profileValue_eq_cycleMeanOf_of_orbit`, `profileValue_eq_cycleMeanOf`).
`Trial/AxiomPool/OthersDiscountedDeterminacy.lean`: analytical input for a vanishing-discount
proof — discounted sums of bounded streams are summable (`summable_discounted`), the value of an
eventually periodic reward stream is explicit (`discountedValue_periodic`), its normalised
discounted value tends to the period mean (`tendsto_normalized_discountedValue_periodic`,
`tendsto_normalized_discountedValue_of_periodic_tail`).

**New on main (two-state mean-payoff games: full finite memoryless determinacy).**
`Trial/AxiomPool/OthersTwoStateDeterminacy.lean`: for any finite arena `G : Arena Bool A` with
arbitrary transitions and rewards, `G.owner false = .max` and `G.owner true = .min`, the game is
memorylessly determined from either state (`maxMinValue_eq_minMaxValue`, `memorylessDetermined`,
`finite_memoryless_minimax`). The proof is a pure saddle of the cycle-mean table (`falsePayoff`,
`IsSaddle`, `exists_falsePayoff_saddle`, `exists_truePayoff_saddle`,
`exists_memorylessDeterminedAt`). `Trial/AxiomPool/OthersTwoStateSaddle.lean`: an independent
finite-saddle proof from the state `false` (`exists_false_saddle`, `rowFromTrue`).
`Trial/AxiomPool/OthersBlockSaddle.lean`: the exact block formula in the four successor classes —
with extremal rewards `r₀, r₁` of Max and `q₀, q₁` of Min, the values are
`max r₀ (min ((r₁ + q₀)/2) q₁)` at `false` and `min (max r₀ ((r₁ + q₀)/2)) q₁` at `true`
(`BlockGame.falseValue`, `BlockGame.trueValue`, `determined_false_of_extremal`,
`determined_true_of_extremal`, `exists_determined_of_finite`).
`Trial/AxiomPool/OthersTwoStateExamples.lean`: checked arenas with values `7/2` and `3`, `−2`
(`choiceArena`, `absorbingArena`, `maxMinValue_eq_sevenHalves`, `maxMinValue_absorbing`).
`Trial/AxiomPool/OthersFiniteMatrixObstruction.lean`: matching pennies has no pure saddle
(`matchingPayoff_no_pureSaddle`, `finiteMaxMin_lt_finiteMinMax_matchingPayoff`), so the pure
saddle uses the cycle-mean structure rather than finiteness alone.

**New on main (general finite mean-payoff determinacy).**
`Trial/AxiomPool/OthersMeanPayoffDeterminacy.lean`: for every finite arena `G : Arena S A` with
arbitrary ownership, transitions and rewards, the memoryless max-min and min-max values coincide
and both players have memoryless optimal strategies (`maxMinValue_eq_minMaxValue`,
`memorylessDetermined`, `finite_memoryless_minimax`). The proof passes through the
vanishing-discount construction: `Trial/AxiomPool/OthersDiscountedSaddle.lean` defines the
discounted value of a memoryless profile (`profileDiscounted`), greedy discounted strategies
(`greedyMaxAction`, `greedyMinAction`, `value_le_profileDiscounted_greedyMax`,
`profileDiscounted_greedyMin_le_value`), normalized bounds (`abs_normalized_value_le`), the
discount sequence values (`seqValue`, `seqMax`, `seqMin`, `normalizedSeqValue`), convergence of
normalized discounted profile values to the cycle-mean value
(`tendsto_normalized_profileDiscounted`) and the frozen subsequence with constant greedy
strategies (`exists_frozen_subsequence`). `Trial/AxiomPool/OthersVanishingDiscount.lean`: the
normalized discounted value equals the value of the greedy profile
(`normalizedValue_eq_normalizedProfileDiscounted_greedy`), normalized bounds
(`abs_normalizedValue_le`) and one-step potential comparisons
(`le_normalizedProfileDiscounted_of_edge_lower`, `normalizedProfileDiscounted_le_of_edge_upper`).
`Trial/AxiomPool/OthersOneExceptionalMeanPayoff.lean`: if all states except one are self-loops,
the explicit exit values give determinacy (`SelfLoopsExcept`,
`maxMinValue_eq_minMaxValue_of_selfLoopsExcept`, `memorylessDetermined_of_selfLoopsExcept`).
`Trial/AxiomPool/OthersIrrelevantOpponentMeanPayoff.lean`: if one player's actions are irrelevant
at its states — or only at states reachable from the start — the game is determined
(`MinEdgeIrrelevant`, `MaxEdgeIrrelevant`, `MinEdgeIrrelevantFrom`, `MaxEdgeIrrelevantFrom`,
`maxMinValue_eq_minMaxValue_of_minEdgeIrrelevant`,
`maxMinValue_eq_minMaxValue_of_minEdgeIrrelevantFrom` and the Max duals,
`finite_memoryless_minimax_of_minEdgeIrrelevant`).

**New on main (mean-payoff potentials, certificate domains and joint optimal profiles).**
`Trial/AxiomPool/OthersPathPotential.lean`: one-sided potentials as infima and suprema of shifted
finite-path totals (`lowerPotential`, `upperPotential`, `lowerPotential_edge`,
`maxLowerCertificate_of_bddBelow`, `minUpperCertificate_of_bddAbove`), the closed-walk criterion
(`maxLowerCertificate_of_closedWalks`, `minUpperCertificate_of_closedWalks`,
`meanPayoff_determinacy_of_closedWalks`), and potential determinacy on a common-cycle-mean domain
against arbitrary history-dependent plays (`meanPayoff_determinacy_of_potentials_of_allCyclesMean`).
`Trial/AxiomPool/OthersJointProfile.lean`: any play following both optimal memoryless strategies
is the finite profile orbit (`state_eq_play_of_followsBoth`, `action_eq_profileAction_of_followsBoth`,
`cesaro_eq_profileCesaro_of_followsBoth`), so its Cesàro averages converge to `maxMinValue` and
its liminf and limsup equal it (`exists_optimal_memoryless_profile_cesaro`,
`exists_optimal_memoryless_strategy_profile_cesaro`). `Trial/AxiomPool/OthersPotentialDomainAudit.lean`:
matching lower and upper certificates give liminf = limsup = μ for every play following both
(`liminf_eq_and_limsup_eq_of_certificates`), and an explicit strongly connected arena has
`maxMinValue false = 1`, `maxMinValue true = 0` (`m8SCCArena`, `m8SCC_maxMinValue_false_ne_true`)
with no matching global certificates (`m8SCC_no_matching_certificates`), so strong connectivity
alone is not a constant-value domain. `Trial/AxiomPool/OthersRestrictedArena.lean`: restriction
to a subset `D` keeping valid edges inside `D` (`m8RestrictArena`) transports confined plays with
identical Cesàro averages and transports one-sided and combined certificate guarantees
(`meanPayoff_determinacy_of_restricted_potentials`,
`meanPayoff_determinacy_of_restricted_potentials_at_maxMinValue`).
`Trial/AxiomPool/OthersHistoryOptimality.lean`: a reachable negative closed walk yields a
compatible simple negative cycle disjoint from a shortest prefix (`CompatibleNegativeCycle`,
`exists_compatibleNegativeCycle`, `exists_simpleNegativeReachableClosedWalk`).

**New on main (mean-payoff potentials: uniform optimality, gauge invariance and per-start
domains).** `Trial/AxiomPool/OthersUniformPotential.lean`: one frozen discounted greedy strategy
pair is optimal from every start simultaneously (`exists_uniformMemorylessOptimal`); on a finite
arena with constant `maxMinValue` the global infimum and supremum path potentials give matching
certificates at that value (`exists_global_pathPotential_certificates_of_constant_maxMinValue`,
and history determinacy `exists_history_determinacy_of_constant_maxMinValue`).
`Trial/AxiomPool/OthersGaugePotential.lean`: state-dependent gauge changes telescope in
finite-path weights and preserve one-sided certificates (`maxLowerCertificate_gaugeArena`,
`exists_maxLowerCertificate_gaugeArena_iff`, and Min dual) and boundedness
(`bddBelow_pathValues_shiftGaugeArena_iff`), so no gauge can create matching certificates on
`m8SCCArena` (`m8SCC_no_matching_certificates_gaugeArena`); at the extreme reward bound
`±totalAbsReward` one-sided certificates exist for every finite arena
(`exists_oneSidedCertificates_of_finite`). `Trial/AxiomPool/OthersReachablePathPotential.lean`:
a one-sided memoryless profile-value bound supplies the closed-walk signs
(`allReachableClosedWalksNonNeg_shift_of_profileValue_ge`, and Min dual); the fixed-Max and
fixed-Min reachable restrictions carry bounded path potentials and certificates at `maxMinValue G s`
(`exists_maxLowerPotential_fixedMaxReachable`, `exists_minUpperPotential_fixedMinReachable`).
`Trial/AxiomPool/OthersLocalReachablePotentials.lean`: exact infimum/supremum duality under
reward negation (`lowerPotential_negArena`, `maxMinValue_swapNegArena`) and explicit per-start
certificates on the fixed-Max and fixed-Min reachable domains
(`exists_maxLowerCertificate_fixedMaxReachable`, `exists_minUpperCertificate_fixedMinReachable`,
`exists_maxLocalPotential_and_history_optimal`). `Trial/AxiomPool/OthersGlobalCertificateCharacterization.lean`:
matching global lower and upper certificates at `μ` exist exactly when `maxMinValue` is constant
`μ` on every state (`exists_matching_certificates_iff_constant_maxMinValue`), so the strongly
connected obstruction is precisely the value gap (`not_exists_matching_certificates_of_value_ne`).
`Trial/AxiomPool/OthersOneSidedCertificateCharacterization.lean`: a global Max lower certificate at
`μ` exists exactly when `μ ≤ maxMinValue G s` on every state
(`exists_maxLowerCertificate_iff_le_maxMinValue`), and a global Min upper certificate exactly when
`maxMinValue G s ≤ μ` on every state (`exists_minUpperCertificate_iff_maxMinValue_le`).
`Trial/AxiomPool/OthersValueTightGlobal.lean`: with state-dependent mean `maxMinValue G s`, every
finite arena admits explicit value-tight global Max lower and Min upper certificates
(`exists_valueTight_global_certificates`, via `valueLowerPotential`/`valueUpperPotential` and
uniform memoryless optimality), with visited-state telescoping. `Trial/AxiomPool/OthersValueTightSemantics.lean`:
the same inequalities telescope with the sum of `maxMinValue` over visited states, and a two-state
arena shows a value-tight certificate need not give the start state's liminf/limsup value guarantee
(`exists_valueTightMaxCertificate_without_startValue_guarantee`,
`exists_valueTightMinCertificate_without_startValue_guarantee`); on a subsingleton state type it
does.

**New on main (mean-payoff games: optimality against arbitrary history-dependent opponents).**
`Trial/AxiomPool/OthersClosedWalkOptimality.lean`: if a memoryless lower value bound
`μ ≤ profileValue G σ τ s` holds for every memoryless Min-valid `τ`, then every reachable closed
walk compatible with `σ` in `shiftArena G μ` has nonnegative weight
(`m8allReachableClosedWalksNonNeg_shift_of_le_profileValue`), turning a simple negative cycle and
a shortest prefix into a memoryless response. `Trial/AxiomPool/OthersFixedReachable.lean`: the
fixed-strategy reachable domain (`FixedMaxReachable`, `fixedMaxReachableArena`) restricts the
arena to states reachable with `σ` fixed at Max states; certificates there transport to every
original play following `σ` (`liminf_cesaro_ge_of_fixedMaxReachable_maxCertificate`).
`Trial/AxiomPool/OthersCesaroDual.lean`: Cesàro and profile algebra under reward negation and
owner swap (`profileValue_negArena`, `profileValue_swapArena`, `profileValue_swapNegArena`,
`liminf_cesaro_negPlay`, `limsup_cesaro_negPlay`). `Trial/AxiomPool/OthersReachableDomainAudit.lean`:
on the two-state strongly connected arena the optimal Max strategy has a certificate on its
singleton strategy-reachable domain (`m9SCC_restricted_maxLowerCertificate`,
`m9SCC_max_optimality_against_history`). `Trial/AxiomPool/OthersMeanPayoffHistoryOptimality.lean`:
for every finite arena `G` and start `s` there are memoryless `σ` (Max-valid) and `τ` (Min-valid)
such that every play following `σ` at Max states satisfies `maxMinValue G s ≤ liminf` of its
Cesàro averages, and every play following `τ` at Min states satisfies `limsup ≤ maxMinValue G s`
(`exists_max_strategy_history_optimal`, `exists_min_strategy_history_optimal`). So the memoryless
strategies are optimal against arbitrary history-dependent opponents.

**New on main (energy games against arbitrary history-dependent opponents).**
`Trial/AxiomPool/OthersEnergyHistoryDeterminacy.lean`: finite-history strategy API
(`HistoryStrategy`, `FollowsHistory`, `HistoryMaxSafe`, `HistoryMinForce`, `HistoryMaxWinning`,
`MemorylessMaxWinning`, `HistoryMinWinning`, `MemorylessMinWinning`); history-dependent Max
winning implies memoryless Max winning (`memorylessMaxWinning_of_historyMaxWinning`,
`historyMaxWinning_iff_memorylessMaxWinning`) and equals `0 ≤ maxMinValue G s`
(`memorylessMaxWinning_iff_nonneg_maxMinValue`); dually, history-dependent Min forcing of
arbitrarily negative partial sums implies memoryless Min forcing
(`memorylessMinWinning_of_historyMinWinning`, `historyMinWinning_iff_memorylessMinWinning`) and
equals `maxMinValue G s < 0` (`memorylessMinWinning_iff_neg_maxMinValue`); hence the energy game
is determined with memoryless strategies (`memoryless_energy_determinacy`,
`history_energy_determinacy`, exclusivity `memoryless_energy_winners_exclusive`,
`history_energy_winners_exclusive`). `Trial/AxiomPool/OthersEnergyHistoryMax.lean`: the earlier
Max-only form (`exists_memoryless_historySafe_of_historySafe`,
`exists_memoryless_safe_against_historyMin`). `Trial/AxiomPool/OthersEnergyPotentialHistory.lean`:
potentials and certificates (`maxPotential_iff_exists_maxLowerCertificate_zero`,
`strictMinPotential_iff_exists_minUpperCertificate_neg`,
`exists_global_historySafe_of_maxPotential`, `exists_maxPotential_iff_exists_global_historySafe`),
including the fixed-strategy reachable arena (`allReachableClosedWalksNonNeg_fixedMaxReachableArena`,
`exists_maxPotential_fixedMaxReachableArena_of_historySafe`).
`Trial/AxiomPool/OthersHistoryStrategySemantics.lean`: start-history semantics and residual
strategies (`historyMaxSafe_toStartHistory_iff`, `startHistoryMinValid_toStartHistory`,
`residualHistory_append`, `startHistoryMaxValidFrom_residualHistory`).


### 7.4 A model that is only roughly right

A robot computes the metric from its models, and no model is quite right. This section says how far
off the metric and the behaviour are then. All statements are **[Lean]**
(`Trial/Power/RoughNumbers.lean`, `RoughShift.lean`; `Trial/Rules/RoughHier.lean`, `RoughRule.lean`,
`RoughFixed.lean`, `RoughFixedGrows.lean`, `RoughSharp.lean`, `RoughBoth.lean`, `RoughTrees.lean`,
`RoughBothLeast.lean`, `RoughGrowsFactor.lean`, `RoughGrowsLevel.lean`, `RoughGrowsLeast.lean`,
`RoughEven.lean`, `RoughEvenGrows.lean`, `RoughSteps.lean`, `RoughMissing.lean`,
`RoughMissingLeast.lean`). Models that are cut or discretised are in `notes/error-bounds.md`.

**Two kinds of errors.** Either the chances are wrong by a small factor: two numbers are *right up
to the factor* `2^ε` if neither is more than `2^ε` times the other (`Upto`). Or some chance is in
the wrong place, for example because the model misses an outcome altogether. The two behave quite
differently.

**A small factor, and the robot does the same.** Take two hierarchies with the same models, states,
menus, waypoints, volumes and numbers (`Near`). Let the following be right up to `2^ε`: the
discounted chance of each waypoint when the person aims at it, for each action of the robot, and
what each move of the robot leads to, with and without discounting. The chances with which a finer
model is entered or left enter the count linearly, so let them be right up to `2^(min(ζ,1) ε)`. At
the edge of the hierarchy let the values be right up to `ε₀` bits. Then in a situation with at most
`n` steps left every `I_h` and `P` are right up to `ε₀ + n ε` bits, and `L` up to `1 + 1/η` times as
much (`near_fixed`). So the errors of the single steps add up, whatever `ζ` and `ξ` are.

* If only the durations are wrong, each by a factor between 1 and `1 + τ`, and if none of them is
  longer than `D`, the condition on the robot's moves holds for `ε ≥ log₂(1 + τ)` and
  `ε ≥ ω_r τ D / ln 2` (`stretched`).
* If the numbers of humans are right up to the factor `2^(ξ d)`, this adds at most `d` bits to the
  error of `P` (`levelP_upto`).

**The least bounds if the robot does the same.** Let `L` at the edge be right up to `ε₀` bits, too.
Then with at most `n ≥ 1` steps left `L` is right up to `ε₀ + max(n + 1/η, 1 + n/η) ε` bits
(`near_lasting`). For all positive numbers of the metric, this bound for `L` and the bound
`ε₀ + n ε` for `P` are the least ones that depend only on these numbers, on `ε`, `ε₀` and `n`
(`fixedBounds_iff`). One person, one model and a robot with a single action are enough to show it.

*Why the bound for `L`.* In `V_L` the present power counts for the time of the move, and the later
value is discounted. So the error of `L` is at most the larger one of two errors, the one of the
present `P` and the one of `L` after the move, plus `ε/η` for the time of the move.

*The two examples.* In the first one (`longWay`) each move succeeds with a small chance, which is a
little larger in the second model, and at the end there is great power. Then `P` is lowest before
the first move, and `L` depends only on this power and on the time of the first move. The chances
add `n ε` bits and the time adds `ε/η`. In the second one (`shortWay`) `P` is lowest before the last
move. Then `L` depends on this power, on the time of the last move and on the discounts of the moves
before it. The chance of the last move adds `ε`, and each of the `n` times adds `ε/η`.

**A small factor, and the robot follows the rule of the note.** Let the robot follow
`π_r(a|s) ∝ 2^{β Q_r(s,a)}` in each of the two hierarchies, with the values of that hierarchy. Now
errors in later values change the behaviour as well. At the edge let `L` be right up to `ε₀` bits,
too. With `λ = 1 + 2β max(1, 1/η)` every `I_h`, `P` and `L` are right up to
`λ^n (ε₀ + n (1 + 1/η) ε)` bits, and each probability of the robot up to the factor 2 to the power
of this bound (`near_rule_sharp`). A simpler estimate has the factor `1 + 2β(1 + 1/η)`
(`near_rule`). If the errors go to 0, the behaviour goes to the one in the right model
(`rule_tendsto`). A robot that always takes the action of the greatest value has no such bound (by
hand): where two actions are worth the same, the smallest error decides between them.

**Better bounds if chances or times are wrong, too** (`near_both` in `RoughBoth.lean`). Let `λ` be
as above, let `n ≥ 1` moves be left, and let `S = 1 + λ + … + λ^(n−1)`. Then the errors are at most

* for `η ≥ 1`: `λ^n ε₀ + S ε + (λ^n + λ^(n−1) − 2) ε/η` bits for `P`, and `ε/η` more for `L`
  (`rule_slow`);
* for `η ≤ 1`: `(1 + η (λ^n − 1)) ε₀ + λ S ε + η (λ^(n−1) − 1) ε` bits for `P`, and
  `λ^n ε₀ + λ^(n−1) ε + λ S ε/η` bits for `L` (`rule_fast`).

So for `β > 0` an error of `ε` bits in every move counts like `λ^n ε`, up to a constant factor, and
no longer like `n λ^n ε`.

**These are the least bounds**, for all errors `ε ≥ 0` and `ε₀ ≥ 0` and for all positive numbers of
the metric (`bothBounds_iff` in `RoughBothLeast.lean`). One pair of hierarchies comes as close to
them as one likes, for all `n` (`both_grow`). It has one person, one model and a robot with two
actions with two outcomes each. Its situations are finite trees, so that each error can be given its
worst direction (`RoughTrees.lean`). The cases `ε = 0` and `β = 0` were known before (`bounds_iff`,
`fixedBounds_iff`).

**This factor cannot be avoided.** Let all chances and times be right, and only the values at the
edge a little wrong (`ε = 0`), and let `λ` be as above. Which bounds depend only on the numbers of
the metric, on `ε₀` and on the number `n` of moves left? For all positive numbers of the metric the
least ones are (`bounds_iff`)

* `λ^n ε₀` bits for `L`, and
* `(1 + min(1, η) (λ^n − 1)) ε₀` bits for `P`.

For every pair of numbers below these two there are two hierarchies in which both errors are
greater, with one person, one model and two actions of the robot (`pace_grows`). For `η ≥ 1` both
bounds are `(1 + 2β)^n ε₀` (`bound_iff`): for `β = 1/2`, for example, the errors can double with
every move, while they do not grow at all if the behaviour is fixed. For `η < 1` the errors of `L`
can grow faster, by the factor `1 + 2β/η`, and those of `P` stay smaller by about the factor `η`. If
chances and times are a little wrong, too, there is a bound for `P` of the same kind (`near_power`);
it is not the least one when `β, ε > 0` (below).

**New on main (the least power bound with chances and times wrong).**
`Trial/Rules/RoughPowerLeast.lean`: `ruleP` is the least power bound: `ruleP_le_powerSharp` says
`ruleP ≤ powerSharp` everywhere, the two agree at horizons `0` and `1`, and
`sharp_one_sub_ruleL_one` gives the exact one-step gap `sharp₁ − ruleL₁ = 2β max(1, 1/η) ε`;
hence `ruleP_lt_powerSharp_add_two` gives a strictly smaller valid bound at every horizon `k + 2`
when `β, ε > 0`, `near_power_ruleP` transfers `near_both` to `ruleP` for all hierarchies, and
`powerBounds_iff` characterises all valid power bounds on the finite-tree class (with
`powerSharp_not_least`, while `powerSharp_least_zero_one` says `powerSharp` is exact at horizons
0 and 1). `RoughNearPowerSharpness.lean`: the same characterisation via `nearPowerBounds_iff` and
`near_power_not_least`. `RoughPowerLeastStrict.lean`: `ruleP_lt_powerSharp` for every `n ≥ 2`,
`gap_succ` (the gap does not decrease), `ruleP_beta_zero`/`powerSharp_beta_zero` (`ε₀ + n ε` for
`β = 0`) and `powerSharp_eq_ruleP_of_eps_zero`. `RoughPowerSharpAudit.lean`: exact identity for
`powerSharp_succ − ruleP_succ`, `ruleP_eq_powerSharp_iff` and `near_power_strictly_improved`.
`RoughPowerSharpCompare.lean`: `powerSharp − ruleP = 2β ∑_{k<n} (sharp k − ruleL k)` and
`powerBoundsAll_iff`. `RoughPowerZeroBeta.lean`: when `β = 0` the least power bound is
`powerSharp` itself (`powerSharp_least_of_beta_eq_zero`, `rulePowerBounds_iff`).

*The example for `η ≥ 1`* (`error_grows`). In each place the robot can help the person on, or turn
away. If it turns away, the play goes on at a mirrored place. Turning away is worth about `j` bits
more in the long run, so the robot helps with a chance of about `2^(−βj)`. In bits, the power of the
person is the power after help, less `β` times the difference between the two long-term levels, plus
a constant. If the levels are wrong by `a` bits after help and by `−a` bits after turning away, this
difference is wrong by `2a`, and the power before the move by `(1 + 2β) a`. So is `L`, which follows
the present power, since all later powers are much greater. At the mirrored place the errors have
the opposite signs, so the same happens again with every move. The factor holds in the limit of
large `j`.

*The example for `η ≤ 1`* (`errors_grow`) uses that the rule of the note leaves out how long a move
takes. If the robot helps, the person can go to the next place at once, but does so only with the
chance `2^(−j)`; else the play goes on at the mirrored place after a very long time. If the robot
turns away, the play goes on after a very long time, too, and at the next place itself. So in the
robot's rating of help the mirrored place counts, since this is what probably happens. In `L` only
the next place counts, since what comes so late is discounted. Let the levels be wrong by `a` bits
at the next place and by `−a` bits at the mirrored one. Then the chance of help is wrong by `−2βa`
bits, `L` before the move by `a + (2β/η) a`, and `P` by `−2βa` in addition to what it is wrong by
after the move.

**If all moves of a situation take equally long.** Take a model with time steps, or let the time
differ only between situations and not between the moves of one situation (`EvenMoves`). Then the
example for `η ≤ 1` does not work. Now let `g = max(1 + 2β, 2β/η − 1)`. For all positive numbers of
the metric, and if the robot may have any number of actions, the least bounds are (`evenBounds_iff`)

* `g^n ε₀` bits for `L`, and
* `(1 + 2β/(g − 1) (g^n − 1)) ε₀` bits for `P`.

For `β ≤ η (1 + β)`, so for all `η ≥ 1` and for all `β ≤ η`, both are `(1 + 2β)^n ε₀`, and a robot
with two actions is enough to come as close to them as one likes (`evenBounds_two`). For smaller `η`
the factor is `2β/η − 1`, which is 2 less than with moves of different length.

*Why.* If all moves take equally long, `L` before the move depends only on `P` and on a mean of the
numbers `q_a = E_a[V_L]` after the actions `a`, with weights in proportion to `q_a^(−β/η)`
(`VL_even`). If each `q_a` is wrong by at most `b` bits, this mean is wrong by at most
`max(1, 2β/η − 1) b` bits (`tiltedMean_upto`).

*The example for `β ≥ η (1 + β)`* (`copies_grow`). The robot can turn away or help, and it has `K`
actions that all help in the same way. Help leads to the mirrored place. Turning away makes the
long-term level higher by about `x` bits, and `K` is about `2^((β − η/2) x)`. Then the robot almost
surely turns away, but the mean comes almost only from help. Let the levels be wrong by `a` bits
after turning away and by `−a` bits after help. Then `L` before the move is wrong by
`(β/η) a + (β/η − 1) a`, and the chance of help by `−2βa` bits. The factor holds in the limit of
large `K`.

*If the robot has at most `K` actions* (2 January 2027; `Trial/Rules/RoughFewActions.lean`,
`RoughFewActionsLog.lean`). Let `K ≥ 2` and `a = ln (K − 1)`. Then the errors grow with each move by
at most the factor `max(1 + 2β, 6/5 + a/2)`, **whatever `η` is** (`evenBoundsAtMost_log`). So the
factor `2β/η − 1`, which has no bound for small `η`, needs very many actions.

The reason is the exact factor for the mean. Let `s = β/η > 1` and `N = K − 1`. If each `q_a` is
wrong by at most `b` bits, the mean is wrong by at most `C b` bits, and the least `C` that works for
all `b` and all menus of at most `K` actions is (`sharpMenuConstant_eq`)

    C_K(s) = 1 + 2 · max over 0 < t < 1 of (s−1) N t^(s−1)/(1 + N t^(s−1)) − s N t^s/(1 + N t^s).

* The worst menu is the one of the example above: one action with `q = 1`, and `N` equal ones with
  `q = 1/t`.
* `C_K(s) < 6/5 + a/2` for every `s` (`sharpMenuConstant_le_log`), and
  `C_K(s) ≥ s a/(2 (s − 1) + a)` (`le_sharpMenuConstant_log`), so the logarithm is needed. For a
  fixed `s` and many actions `C_K(s)` tends to `2 s − 1` (`tendsto_sharpMenuConstant`).
* A given factor `c` works if and only if `1 + 2 (…) ≤ c` for all `t` between 0 and 1
  (`menuMeanBound_iff`). So each numerical bound is an inequality in one variable.

| `C_K(s)` **[computed]** | `s = 1.5` | `s = 2` | `s = 3` | `s = 5` | `s = 10` | large `s` |
|---|---|---|---|---|---|---|
| 2 actions | 1.155 | 1.180 | 1.193 | 1.198 | 1.199 | 1.200 |
| 3 actions | 1.244 | 1.290 | 1.314 | 1.323 | 1.326 | 1.327 |
| 10 actions | 1.486 | 1.623 | 1.702 | 1.734 | 1.746 | 1.749 |
| 100 actions | 1.796 | 2.192 | 2.483 | 2.621 | 2.673 | 2.688 |
| any number | 2 | 3 | 5 | 9 | 19 | no bound |

**[open]** Whether `max(1 + 2β, C_K(β/η))` is the least factor per move that works for errors of all
sizes together. For errors of a given size the least bounds should be smaller, since only one shape
of menu has the factor `C_K`.

**New on main (the walk and the general menu bound).** `Trial/Rules/LedgerWalkExact.lean` proves the
exact mean distance of the fair ledger walk, `walk n 0 = 2 m · C(2m, m)/4^m` with `m = (n + 1)/2`
(`walk_exact`), the lower bound `√(n/2) ≤ walk n 0` for every `n` (`walk_sqrt_two`), and the
two-person no-lot bound with factor `1/(4√2)` (`two_person_no_lot_lower_bound_sqrt_two`).
`Trial/Rules/RoughMenuGeneralLeast.lean` proves that the pace `max(1 + 2β) (sharpMenuConstant K
(β/η))` gives valid level and power bounds for every `K`-action budget (`sharpMenu_evenBoundsAtMost`),
sandwiches the exact least sequences between the two-action lower bound and this pace
(`leastInf_sharpMenu_sandwich`), and identifies the least sequences with the self-paced ones whenever
`sharpMenuConstant K (β/η) ≤ 1 + 2β` (`leastInf_eq_selfPace_of_sharpMenuConstant_le`); the opposite
regime is not asserted here. `Trial/Rules/RoughMenuProfileLower.lean` computes the one-versus-many
profile's coefficient sum as `1 + 2M` when `M ≥ 0` and proves the lower-bound half
`1 + 2 · profileSup (K − 1) s ≤ sharpMenuConstant K s`
(`one_add_two_mul_profileSup_le_sharpMenuConstant_of_two_le`).

**New on main (equal-length rough models: boundary factor, action budgets, two-action tilted-mean estimates).**
`Trial/Rules/RoughEvenBoundary.lean`: on the critical line `β = η (1 + β)` the tilted-mean factor
equals `1 + 2β` (`tilt_eq_boundary`, `ratio_eq_boundary`), and the two branches of `evenPace` are
selected exactly by the sign of `β − η (1 + β)` (`tilt_le_iff`, `tilt_lt_iff`, `tilt_ge_iff`,
`evenPace_eq_left_iff`, `evenPace_eq_right_iff`, `evenPace_eq_right_of_gt`,
`evenPace_boundary_eq`). `Trial/Rules/RoughActionBudget.lean`: the menu-size budget `MenuCardLe K N`
(`menuCardLe_mono`, `situationMenuCardLe_iff`, `menuCardLe_of_card_le`,
`not_moves_of_menuCardLe_zero`), the bounds restricted to at most `K` actions `EvenBoundsMenu Ar m K
ε₀ E F` and `EvenBoundsAtMost m K ε₀ E F` (`evenBounds_imp_menu`,
`evenBoundsMenu_mono_budget`, `evenBoundsMenu_iff_evenBounds_of_card_le`,
`evenBoundsAtMost_of_forall`, `evenBoundsAtMost_two_iff`), and the exact menu sizes of the copying
hierarchies (`copying_menuCard`, `copying_menuCardLe`, `copying_not_menuCardLe`,
`copying_menuCardLe_iff`, `copyAt_menuCard`, `copyAt_menuCardLe`, `copyAt_menuCardLe_iff`).
`Trial/Rules/RoughTwoActionTilted.lean`: two-action weight ordering and coefficient bound
`|s·d − (s−1)·n| + |s·(1−d) − (s−1)·(1−n)| ≤ s` for `s ≥ 1` and `n ≥ d` in the ordered range
(`abs_pair_coeff_le_of_ordered`, `pair_weights_ordered`, `pair_weights_rpow_ordered`,
`twoCoeff_bound_ordered`, `twoCoeff_bound`), the logarithmic tilted-mean identity
(`pairLogTilted_log`) and the derivative of the log path (`hasDerivAt_pairLogPath_raw`).
`Trial/Rules/RoughPairTilted.lean`: scalar bounds on the two-action softmax component (`pairU`,
`pairU_lower`, `pairU_sub_one_le`, `pairU_upper`, `abs_pairU_add_abs_one_sub_pairU_le_two`) and its
identification with the logarithmic derivative components (`gradFst_eq_pairU`).

**New on main (equal-length rough models with few actions: one-action exact bounds, two-action scalar estimates, paced iteration, budget gap).**
`Trial/Rules/RoughOneActionBounds.lean`: with at most one robot action the soft rule is deterministic
(`softRule_eq_of_card_le_one`), consistent policies agree (`consistent_eq_of_menuCardLe_one`), and
the exact least one-action bounds are the constants `ε₀` (`evenBoundsMenu_one_const`,
`evenBoundsAtMost_one_const`, `evenBoundsAtMost_one_lower`, `evenBoundsAtMost_one_iff`,
`oneAction_const_lt_unrestricted`). `Trial/Rules/RoughMenuCoeff.lean`: general finite-menu softmax
weights and coefficients (`menuDenWeight`, `menuNumWeight`, `menuCoeff`), their sums and bounds
(`sum_menuDenWeight`, `sum_menuNumWeight`, `sum_menuCoeff`, `one_div_card_le_weight_of_min`,
`sum_abs_menuCoeff_le`), and the logarithmic tilted-mean path derivative
(`hasDerivAt_menuLogPath_raw`). `Trial/Rules/RoughTwoActionScalar.lean`: scalar two-action
tilted-mean estimates (`m10_twoCoeff_bound_two`, `m10_twoCoeff_bound_min`,
`m10_abs_pairLogTilted_sub_le`, `m10_pairTilted_upto`, `m10_tiltedMean_pair`,
`m10_tiltedMean_upto_of_card_le_two`), the explicit two-action factor `m10Factor = min (β/η) 2`
and pace `m10Pace = max (1 + 2β) (m10Factor)`; in the high-`β` regime this pace is strictly below
`evenPace` (`m10_one_lt_ratio_of_high`, `m10_powerFeedback_lt_generic`, `m10Factor_lt_generic`,
`m10Pace_lt_evenPace`) and gives an improved lower bound for a fixed two-action budget
(`m10_evenBoundsAtMost_lower_bound`). `Trial/Rules/RoughPacedEven.lean`: an iteration layer from
an explicit menu-wise mean bound (`MenuMeanBound`, `menuMeanBound_generic`) to power and long-term
bounds (`pacedPower`, `pacedPower_succ`, `pacedPower_le`, `meanPace`, `meanPace_spec`,
`pacedCore`, `near_paced`, `evenBoundsMenu_paced`, `evenBoundsAtMost_paced`,
`evenBoundsAtMost_meanPace`, `meanPace_lt_evenPace_of_high`, `meanPace_le_evenPace_of_high`).
`Trial/Rules/RoughActionBudgetGap.lean`: structural bounds for every budget `K ≥ 2`
(`evenBounds_bool_of_atMost`, `evenBoundsAtMost_lower_of_two_le`,
`evenBoundsAtMost_generic_upper`), the high-`β` upper pace `2β/η − 1` (`evenPower_eq_of_high`,
`evenBoundsAtMost_high_upper`, `evenBoundsAtMost_high_sandwich`) and the gap between the lower and
upper paces (`high_lowerPace_lt_upperPace`).

**New on main (sharper two-action high-β bounds).** `Trial/Rules/RoughPacedTwoAction.lean`:
the finite two-action tilted-mean estimate gives a `MenuMeanBound` for budget two
(`menuMeanBound_two`) and hence certified upper bounds at pace `m10Pace`
(`evenBoundsAtMost_m10Pace`, `evenBoundsAtMost_high_m10_upper`).
`Trial/Rules/RoughUniformTwoAction.lean`: a regime-independent factor
`uniformTwoFactor = max 1 (min s 2)` gives `EvenBoundsAtMost m 2` in every regime
(`menuMeanBound_two_uniform`, `evenBoundsAtMost_two_uniform`), recovering exactly the least
low-softness sequences (`evenBoundsAtMost_two_low_uniform`) and the `m10Pace` high-softness bound
(`evenBoundsAtMost_two_high_uniform`, `pacedPower_m10Pace_le_evenPower`).
`Trial/Rules/RoughDualScalar.lean`: the two logarithmic coefficients of a two-point tilted mean
sum to one and `y exp(−y) ≤ exp(−1)` bounds one side, giving the exponent-independent cap
`dualScalarCap = 1 + 2/e < 2` (`dualScalar_pairU_upper`, `dualScalar_cap_lt_two`), the factor
`dualScalarFactor = min (min s 2) dualScalarCap` and pace `dualScalarPace`; this yields a
certified two-action bound whenever the tilt exponent is at least one
(`dualScalar_evenBoundsAtMost_two`, `dualScalar_evenBoundsAtMost_two_of_high`), never worse than
`m10Pace` and strictly better when the cap is below `min s 2`
(`dualScalarPace_lt_m10Pace_of_cap_lt`, `dualScalarPace_lt_m10Pace_of_ratio_ge_two`). Whether
the least two-action high-β sequences equal `(1 + 2β)^n ε₀` or one of these upper bounds is now
settled for `β ≥ (yStar − 2)/4` by the exact scalar supremum (`RoughExactCap`); the range
`β < (yStar − 2)/4` remains open.

**New on main (two-action high-β bounds: rational cap, budget obstruction, tilt threshold, least sequences).**
`Trial/Rules/RoughRationalTwoAction.lean`: the degree-five exponential truncation gives the
rational cap `rationalCap = 39/25` (`rational_exponential_bound`,
`abs_pairU_add_abs_one_sub_pairU_le_rational`, `twoCoeff_bound_rational`), with
`rationalFactor s = min (min s 2) rationalCap`, `rationalPace`, and certified two-action bounds
`rational_evenBoundsAtMost_two`, `rational_evenBoundsAtMost_two_of_high`.
`Trial/Rules/RoughCopyingBudgetObstruction.lean`: the copying worlds have exact least menu budgets
`copying_isLeast_menuCard` (`K + 1`) and `copyAt_isLeast_menuCard` (`j + 3`), and every copying
approximant pair outgrows any fixed budget (`copies_grow_beyond_budget`,
`copies_grow_beyond_two`, both `¬ MenuCardLe K`); hence the copying lower-bound family cannot
refute fixed-budget upper bounds. `Trial/Rules/RoughTiltOnlyHigh.lean`: at fixed tilt `s > 1`,
for the family `tiltPar s β` (`η = β/s`) the uniform high-regime exponential paces are exactly
those `C ≥ 2s − 1` (`tiltOnlyHighBound_iff`, `strictTiltOnlyHighBound_iff`,
`isLeast_tiltOnlyHighBound`), so any pointwise improvement must depend on `β` as well as `s`.
`Trial/Rules/RoughLeastInfimum.lean`: the pointwise least valid two-action sequences are infima
`leastLevelBound`, `leastPowerBound` (`isLeastEvenBoundsAtMost_inf`, `evenBoundsAtMost_iff_leastInf`,
`leastInf_mono_budget`, `leastInf_two_sandwich_of_high`), and the least two-action power error at
horizon one is exactly `(1 + 2β) ε₀` (`leastPowerBound_two_one_of_high`, beside the exact horizon
zero `leastInf_two_zero`).
**New on main (sharp rational cap, pace collapse, coordinate bridge, horizon one).**
`Trial/Rules/RoughSharpCap.lean` sharpens the two-action coefficient cap to `sharpCap = 9/7`
(`pairU_sub_one_le_seventh`, `abs_pairU_add_abs_one_sub_pairU_le_ninths`,
`twoCoeff_bound_ninths`, `sharpCap_lt_rationalCap`), from a quartic Taylor estimate and the
logarithmic-mean inequality. `Trial/Rules/RoughPaceCollapse.lean`: if a certified menu-mean factor
`c ≤ 1 + 2β`, both pointwise least two-action sequences equal `(1 + 2β)^n ε₀`
(`isLeastEvenBoundsAtMost_two_of_meanFactor_le`, `leastInf_two_eq_selfPace_of_meanFactor_le`);
for the rational cap this gives the exact regimes `β/η ≤ 1 + 2β` and `β ≥ 7/25`
(`leastInf_two_eq_selfPace_of_high_of_ratio_le`,
`leastInf_two_eq_selfPace_of_high_of_seven_div_25_le`).
`Trial/Rules/RoughCoordinateBridge.lean` identifies the two coordinate value sets and their
suprema (`pairValueSet_eq_twoCoeffValueSet`, `sSup_pairValueSet_eq_sSup_twoCoeffValueSet`) and
transports bounds. `Trial/Rules/RoughHorizonOne.lean`: the exact least two-action level and power
at horizon one in the low-softness regime (`leastInf_two_one_of_low`), the exact power in every
regime (`leastPowerBound_two_one_all_regimes`), rational pace comparisons and the high-regime
level sandwich (`leastLevelBound_two_one_high_sandwich_of_factor_lt`).
**New on main (sharp cap propagation and exact supremum candidate).**
`Trial/Rules/RoughSharpCollapse.lean` propagates the `9/7` scalar cap into a two-action
`MenuMeanBound` (`sharpFactor`, `sharpPace`, `sharp_menuMeanBound`, `sharp_evenBoundsAtMost_two`)
and gives exact least two-action sequences `(1 + 2β)^n ε₀` in the high regime for `β ≥ 1/7`
(`leastInf_two_eq_selfPace_of_high_of_one_div_seven_le`), with exact horizon-two example
`leastLevelBound_two_eq_49_div_25_example` at β = 1/5, η = 1/100, and the β = 1/10 sandwich
`36/25 ε₀ ≤ leastLevelBound ≤ 81/49 ε₀` with strict improvement over the old rational upper bound
(`leastLevelBound_two_sharp_sandwich_example`, `leastLevelBound_two_lt_1521_div_625_example`).
`Trial/Rules/RoughExactSupremum.lean`: the unique root `yStar ∈ (2, 12/5)` of
`exp y * (y − 2) = y + 2` (`exists_rootEq_eq_zero`, `rootEq_eq_zero_unique`), the boundary path
`(t_n, w_n) = (n + 3, 1 − yStar/(n + 3))` with `pairValue (t_n) (w_n) → yStar/2`
(`tendsto_pairValue_seq`), and the lower bound `yStar/2 ≤ sSup PairValueSet`
(`yStar_half_le_sSup_pairValueSet`, `yStar_half_le_sSup_twoCoeffValueSet`), with
`yStar/2 < 6/5`.
**New on main (root arithmetic, exponential toolkit, boundary layer).**
`Trial/Rules/RoughRootArithmetic.lean` certifies tight rational enclosures for the exact root
(`47987/20000 < yStar < 11997/5000`, `47987/40000 < yStar/2 < 11997/10000`,
`7987/80000 < (yStar − 2)/4 < 1997/20000`, `7987/87987 < exp(−yStar) < 1997/21997`) and generic
rootEq sign tests. `Trial/Rules/RoughExponentialLib.lean` collects equality-aware exponential and
AM–GM inequalities (`exp_tangent_lt`, `exp_combo_lt`, `mul_exp_neg_lt_exp_neg_one`,
`rpow_mul_rpow_lt_weighted`, `two_mul_one_sub_lt_one_add_mul_neg_log`).
`Trial/Rules/RoughBoundaryLayer.lean` gives the piecewise boundary layer for `pairValue`
(`pairValue_eq_two_mul_pairU_sub_one_of_one_le`, `pairValue_le_yStar_half_iff`,
`pairValue_lt_yStar_half_iff_boundaryU`, `pairValue_boundary`, `twoCoeffValue_diag`).
**New on main (boundary profile, conditional exact cap and obstructions).**
`Trial/Rules/RoughBoundaryProfile.lean` proves the boundary profile derivative
`hasDerivAt_boundaryU`, strict increase on `[0, yStar]` and strict decrease on `[yStar, ∞)`,
hence `boundaryU y ≤ (yStar + 2)/4` and `boundaryValue y ≤ yStar/2`, strict away from `yStar`.
`Trial/Rules/RoughExactCollapse.lean` ports the exact-cap transfer with the scalar inequality as
the explicit hypothesis `ExactCap`: `exactFactor`, `exactPace`, `exact_evenBoundsAtMost_two`,
collapse when `exactFactor ≤ 1+2β`, the threshold `β ≥ (yStar − 2)/4`, and conditionally
`36/25 ε₀` at horizon two for `β = 1/10, η = 1/100`.
`Trial/Rules/RoughSupremumAssembly.lean` gives the conditional supremum equalities
`sSup PairValueSet = sSup TwoCoeffValueSet = yStar/2` and strict non-attainment equivalents.
`Trial/Rules/RoughReductionCounterexamples.lean` and `RoughRelaxationCounterexample.lean` record
that same-`y` boundary domination and the relaxation `0 < A ≤ exp(−y)` alone are false (an
explicit `(t, w) = (2, 1/2)` counterexample and a rational relaxed triple).
**New on main (generic cap transfer, root certificates, exp intervals, sharpness lower bounds).**
`Trial/Rules/RoughGenericCollapse.lean` and `Trial/Rules/RoughGenericCapTransfer.lean` turn any
proved scalar cap `C` (`ScalarCap C` or `CapUAt M` with `capAt_iff_capUAt`) into the
`capFactor`/`capPace` derivative–menu–pace chain and exact least two-action sequences at
`β ≥ (C − 1)/2`, with conditional `36/25 ε₀` at `β = 1/10, η = 1/100` from `C ≤ 6/5`.
`Trial/Rules/RoughRootCertificates.lean`: `boundaryU yStar < 11/10`, `boundaryValue y ≤ 6/5`
and conditional supremum equalities. `Trial/Rules/RoughExpInterval.lean`: certified Taylor
intervals for `Real.exp` (`taylorLower_le_exp`, `exp_le_taylorUpper`,
`exp_mem_scaled_taylor_Icc_of_mem_Icc`). `Trial/Rules/RoughPathDerivativeReduction.lean`:
`pairValue_cap_of_pathDerivCap`, so uniform path-derivative caps reduce to the scalar cap.
`Trial/Rules/RoughSharpnessLowerBound.lean` certifies `599839/500000 < sSup PairValueSet` and
`< sSup TwoCoeffValueSet` at explicit rational points.
**New on main (cubic cap `5/4` and collapse for `β ≥ 1/8`).** `Trial/Rules/RoughCubicCap.lean`
proves the cubic logarithmic-mean bound `1 - w ≤ cubicBound w * (-log w)`
(`cubicBound w = 1/3 + w − w²/2 + w³/6`), uses Bernstein-basis quartic certificates for the
resulting normalized estimate, and obtains the strict scalar cap `pairU t w − 1 ≤ 1/8` and
`pairValue t w ≤ 5/4 < 9/7` (`pairU_sub_one_le_eighth`, `pairValue_le_five_fourths`).
`Trial/Rules/RoughCubicCapCollapse.lean` puts it in `CapAt (5/4)` form and concludes exact least
two-action level and power sequences `(1 + 2β)^n ε₀` in the high regime for `β ≥ 1/8`
(`cubicCap_leastInf_two_eq_selfPace_of_high_of_threshold_le`), lowering the previous threshold
`1/7`.
**New on main (reduction of the `6/5` cap to a compact quadratic certificate).**
`Trial/Rules/RoughLogMeanBound.lean` proves the sharp algebraic logarithmic-mean bound
`logMeanUpper w = ((1+w)/2 + 2√w)/3` (`three_mul_one_sub_le_logMeanUpper_mul_neg_log`) and reduces
`pairValue ≤ 6/5` to the nonnegativity of the explicit two-variable function `quadraticCertificate`
on the compact strip `0 ≤ x ≤ 12/5`, `0 ≤ u ≤ 1`
(`pairValue_le_six_div_five_of_bounded_strip`); outside the strip it follows from the `u = 1`
boundary estimate (`quadraticCertificate_nonneg_of_twelve_div_five_le`).
**New on main (the `6/5` cap is proved).** `Trial/Rules/RoughStripCertificate.lean` discharges the
strip certificate with a rational tangent/Bernstein certificate (`strip_certificate`,
`quadraticCertificate_nonneg_global`). Hence `pairValue t w ≤ 6/5` unconditionally
(`pairValue_le_six_div_five`), `CapAt (6/5)` and `ScalarCap (6/5)` hold, and the exact least
two-action level and power sequences `(1 + 2β)^n ε₀` follow for `β ≥ 1/10`
(`leastInf_two_eq_selfPace_of_high_of_one_div_ten_le`); at `β = 1/10, η = 1/100` the exact
horizon-two value is `36/25 ε₀` for both (`leastInf_two_two_eq_36_div_25_example`).

**New on main (strict `6/5` cap).** `Trial/Rules/RoughStrictCap.lean` proves the strict form of
the logarithmic-mean bound for `0 < w < 1` (`three_mul_one_sub_lt_logMeanUpper_mul_neg_log`, via
the strict partial-sum bound `sum_range_lt_log_div`) and makes the strip-certificate reduction
strict: `pairU t w < 11/10` (`pairU_lt_eleven_div_ten`) and `pairValue t w < 6/5`
(`pairValue_lt_six_div_five`) for every `t > 0`, `0 < w ≤ 1`, so the `6/5` cap is not attained.

**New on main (the exact two-action supremum).** `Trial/Rules/RoughExactCap.lean` proves the
sharp two-variable certificate (`cert`, `cert_nonneg`) by reducing to the convex quadratic
discriminant `pP = pF * pA − 4x²`, whose second derivative is positive (`pP2_nonneg` via the
polynomial `qStar` and explicit Taylor/Bernstein/SOS certificates `qR_nonneg`, `q0_nonneg`); this
gives `pairU t w ≤ (yStar + 2)/4` (`pairU_le_sharp`) and **`pairValue t w ≤ yStar / 2`**
(`pairValue_le_yStar_half`). Hence the exact scalar supremum is `sSup PairValueSet = yStar / 2`
(`sSup_pairValueSet_eq`, `sSup_twoCoeffValueSet_eq`), `ExactCap` holds unconditionally
(`exactCap`), and the exact least two-action sequences `(1 + 2β)^n ε₀` follow for every
`β ≥ (yStar − 2)/4` (`leastInf_two_eq_selfPace_of_high_of_root_threshold_le`).
Moreover the cap is strict (`pairValue_lt_yStar_half_exact`) and `yStar / 2` is not attained
(`yStar_half_notMem_pairValueSet`).
The two-coefficient form `twoCoeffValue_le_yStar_half` and its non-attainment
`yStar_half_notMem_twoCoeffValueSet` are recorded as well.

**New on main (soft-rule missing waypoints: one-step and β = 0 least bounds, coupled recurrence).**
`Trial/Rules/RoughSoftStructural.lean`: on one-action hierarchies the soft bound equals the
fixed-model bound (`unitSoftMissingBoundAt_iff`, `leastUnitSoftMissingBoundAt`); the least
soft-missing bound has the sandwich `leastSoftMissingBoundAt_sandwich`, is monotone in `δ`
(`leastSoftMissingBoundAt_mono_delta`, `leastSoftMissingBoundAt_one_strictMono`), equals
`bitsLost δ / ζ` at horizon one for every `β` (`leastSoftMissingBoundAt_one`,
`leastSoftMissingBoundAt_one_beta_independent`) and equals `n · bitsLost δ / ζ` at every horizon
when `β = 0` (`leastSoftMissingBoundAt_of_beta_eq_zero`,
`recurrences_eq_linear_of_beta_eq_zero`), with uniqueness `leastSoftMissingBoundAt_unique`.
`Trial/Rules/RoughMisplacedCoupled.lean`: a coupled power/long-term recurrence whose policy shift
is computed from the coupled level bound itself (`coupledBounds`, `coupledPower`, `coupledLevel`,
`coupledHalf`), with hierarchy interfaces `steps_policies_coupled`, `steps_rule_coupled`, and
domination `coupledPower ≤ powerRec`, `coupledLevel ≤ longRec`, `coupledHalf ≤ ruleHalf`
(`coupled_le_tight`, `coupledHalf_le_ruleHalf`). The exact two-move least bound remains open.

**New on main (soft-rule missing and misplaced bounds: infimum form, edge cases, normalization,
coupled gap).** `Trial/Rules/RoughSoftMissingInfimum.lean`: the valid fixed-horizon numerical bounds
form a nonempty upward-closed set, so their infimum `softMissingBoundInf` is valid and is the least
bound (`leastSoftMissingBoundAt_inf`, `softMissingBoundInf_zero_delta`,
`leastSoftMissingBoundAt_eq_zero_iff`, `softMissingBoundInf_two_pos`); at `β = 0` the infimum has
the exact value `2 · bitsLost δ / ζ` at horizon two and both `wayPower` and `powerRec` are least
(`softMissingBoundInf_two_of_beta_eq_zero`, `leastSoftMissingBoundAt_two_wayPower_of_beta_eq_zero`,
`leastSoftMissingBoundAt_two_powerRec_of_beta_eq_zero`); `powerRec` is least at horizon two
exactly when `β = 0` or `δ = 0` (`leastSoftMissingBoundAt_two_powerRec_iff`), with the degenerate
cases `leastSoftMissingBoundAt_two_powerRec_zero_delta`,
`leastSoftMissingBoundAt_two_wayPower_zero_delta`. `Trial/Rules/RoughNormalization.lean`: at
`δ = 0` the least bound is zero at every horizon for every `β`
(`m7_leastSoftMissingBoundAt_zero_delta`), the horizon-two bound has the explicit form
`m7_softMissingBoundAt_two_explicit`, and `wayPower`, `wayLevel` vanish with zero input
(`m7_wayPower_zero_input`). `Trial/Rules/RoughScaling.lean`: the one-sided bounds are homogeneous
in their error inputs (`m7_wayBounds_homogeneous`, `m7_wayPower_homogeneous`,
`m7_wayLevel_homogeneous`) and the soft rule is invariant under affine score changes
(`m7_softRule_score_mul`, `m7_softRule_add_const`, `m7_softRule_sub_reference`).
`Trial/Rules/RoughMisplacedFixedHorizon.lean`: fixed-horizon misplaced-chance predicates with the
coupled recurrence as a valid bound; the exact least bound is linear at horizon zero and at every
horizon when `β = 0` (`leastSoftMisplacedBoundAt_zero`,
`leastSoftMisplacedBoundAt_of_beta_eq_zero`, `leastSoftMisplacedBoundAt_sandwich`), and at horizon
two `coupledPower` is strictly below `powerRec` for `β > 0` (`coupledPower_two_eq`,
`coupledPower_two_lt_powerRec_two_of_pos`, `powerRec_two_valid_but_not_least_misplaced`).
`Trial/Rules/RoughCoupledWay.lean`: at zero direct long-term error the coupled recurrence coincides
with the one-sided `way` recurrence (`coupled_eq_way`), so `coupledPower` at horizon two is
`2ε + 2βε` (`coupledPower_two_eq_wayPower_two`, `coupledPower_two_missing_eq`) and gives no new
missing-waypoint bound. `Trial/Rules/RoughMisplacedInfimum.lean`: the misplaced-chance analogue of
the infimum theory — the valid fixed-horizon misplaced bounds are upward closed with infimum
`softMisplacedBoundInf` (`softMisplacedBoundAt_inf`, `leastSoftMisplacedBoundAt_inf`,
`softMisplacedBounds_eq_Ici`, `le_softMisplacedBoundInf_iff`), with the sandwich
`softMisplacedBoundInf_sandwich`, monotonicity in `δ` (`otherChances_mono_delta`,
`leastSoftMisplacedBoundAt_mono_delta`), the exact `δ = 0` and `β = 0` cases
(`leastSoftMisplacedBoundAt_zero_delta`, `leastSoftMisplacedBoundAt_two_powerRec_of_beta_eq_zero`)
and the classifications `leastSoftMisplacedBoundAt_two_powerRec_iff`,
`leastSoftMisplacedBoundAt_two_coupledPower_zero_delta`,
`leastSoftMisplacedBoundAt_two_coupledPower_of_beta_eq_zero`.
`Trial/Rules/RoughMisplacedGrove.lean`: the normalized grove chances differ by at most `2^ε − 1`
times either one (`m8_share_swap_abs_le`), and a pointwise `δ`-bound on the law difference gives
`misplacedLaw μ μ' ≤ δ • μ` (`m8_misplacedLaw_le_smul`). The exact horizon-two value for `β > 0`,
`δ > 0` remains open.


**New on main (rough models with other robot actions).** `Trial/Rules/RoughMenuMismatch.lean`:
`NearOtherActions` keeps every clause of `Near` except menu equality, comparing move and landing
laws at shared actions (`NearOtherActions`, `MenuMismatch`); `near_iff_nearOtherActions_and_menu`
shows `Near` is exactly `NearOtherActions` plus menu equality, and `menuMismatch_iff_not_near`
that for a fixed `NearOtherActions` witness a menu mismatch is equivalent to failure of `Near`.
The non-menu data still determine edge situations and where the robot has a choice
(`NearOtherActions.atEdge`, `NearOtherActions.moves`). Explicit lawful hierarchies with different
start menus are `model` and `world` (`menuHier_ok`, `model_ok`, `world_ok`, `model_sound`,
`world_sound`). `Trial/Rules/RoughMatchedMenus.lean`: action-type transport `relabelActions` with
its policy `relabelActionsPolicy` and invariance of lawfulness, soundness and counts
(`OpenHier.Ok.relabelActions`, `OpenHier.Sound.relabelActions`, `OpenHier.V_relabelActions`,
`softRule_relabelActions`), and consistency as the pointwise soft-rule equation
(`consistent_iff_soft`). `Trial/Rules/RoughRelabel.lean`: transport along an action equivalence
(`WayModel.relabel`, `Hierarchy.relabel`, `OpenHier.relabel`, `OpenHier.relabelPolicy`),
invariance of the counts and rules (`OpenHier.relabel.V`, `OpenHier.relabel.P`,
`OpenHier.relabel.VL`, `OpenHier.relabel.L`, `OpenHier.relabel.Q`), symmetry of the relabelling
(`relabel_symm`, `relabelPolicy_symm`), consistency and laws (`consistent`, `laws_relabel`) and
the metric soft choice (`metricPi_symm`). `Trial/Rules/RoughMenuReachable.lean`: changing only the
robot menus (`menuVariant`), menu agreement below a rank horizon (`MenuAgreeBelow`), invariance of
the counts and values below that horizon (`V_menuVariant`, `P_menuVariant`, `VL_menuVariant`,
`Q_menuVariant`, `V_menuVariant_congr`, ...), and transfer of `near_rule` through a menu variant
when the menus agree below the horizon (`consistent_menuVariant_below`, `near_rule_menuVariant`).

**New on main (rough models with other robot actions: quantitative separation, scaling, least
bounds, finite example).** `Trial/Rules/RoughMenuMismatchQuantitative.lean`: the explicit
`model c`/`world c` pair satisfies `NearOtherActions ... 0 0`, `MenuMismatch`, lawfulness,
soundness and consistency of the deterministic soft-rule policies, and `menuMismatch_unbounded_L`
shows that for every bound `B` some `c` (with `c = 2^(|B|+1)`) has
`|L_model − L_world| > B`; `no_L_bound_from_errors_alone` says no function of `ε, ε₀` alone bounds
the long-term-level error. `Trial/Rules/RoughFiniteMenu.lean`: exact computations on the finite
hierarchy (`softRule_singleton`, `model_laws`, `world_laws`, `model_consistent`,
`world_consistent`, `model_world_nearOtherActions`, `model_world_menuMismatch`, `model_L_start`,
`world_L_start`, `menuHier_V_start`, `menuHier_I_start`, `menuHier_P_start`,
`menuHier_VL_terminal`, `model_consistent_eq_pick`, `world_consistent_eq_pick`).
`Trial/Rules/RoughMenuScaleSeparation.lean`: `Scale N f` multiplies only `edgeVL` by `f`; it
preserves `NearOtherActions` (`NearOtherActions.scale`), lawfulness and soundness (`Scale_ok`,
`Scale_sound`), and at an edge `VL` scales by `f` (`VL_scale_edge`) while `L` shifts by
`−log₂ c / η` (`L_scale_edge`). `Trial/Rules/RoughMenuLeastBounds.lean`: scaling, monotonicity and
positivity of the least recurrences (`shiftOf_scale`, `rule_scale`, `ruleP_scale`, `ruleL_scale`,
`ruleP_one`, `ruleL_one`, `ruleStepFloor_pos`, `rule_mono_errors`), explicit linear-in-rank lower
bounds (`ruleP_lower_linear`, `ruleL_lower_linear`) and unboundedness in the rank
(`exists_rank_ruleP_gt`, `exists_rank_ruleL_gt`); with equal menus the least-bound
characterisation holds over the `NearOtherActions` class
(`matchedOtherActionsBounds_iff_bothBounds`, `matchedOtherActionsBounds_iff`), while dropping menu
equality cannot make the least bounds smaller (`bothBounds_of_otherActionsBounds`,
`otherActionsBounds_lower`, `otherActionsBounds_scaled_lower`).

**New on main (rough models with other robot actions: approximate correspondence, error calculus, one-sided inclusion).**
`Trial/Rules/RoughApproxMenu.lean`: `ApproxMenuCorrespondence N N' e ε ε₀ δ` compares `N` with `N'`
after transport along an action equivalence `e`, requiring menu agreement after transport and
matched aim, move and landing laws within an explicit extra `δ` (`aim_match`, `move_match`,
`land_match`); it yields `Near` with error `ε + δ` (`near`) and transports consistency and laws
(`consistent_transport`, `laws_transport`). `Trial/Rules/RoughApproximateMenuCertificate.lean`:
executable menu certificates (`robotMenus`, `MenuImagesAgree`, `menuMatch`), soundness and
completeness (`menuMatch_eq_true_iff`, `menuMatch_eq_false_iff`, `menuImagesAgree_iff_transport`,
`menuMatch_eq_true_iff_transport`, `menuMatch_eq_true_iff_near`), yields `Near` from a matching
certificate (`near_of_menuMatch`), and packages quantitative certificates
(`ApproximateCertificate`, `.near`, `.ofNear`, `.near_rule`, `.near_both`).
`Trial/Rules/RoughErrorCalculus.lean`: composition of rough-model errors — reflexivity, symmetry and
transitivity of `Near` (`near_refl`, `near_symm`, `near_trans`), finite chains (`NearSeq`,
`nearSeq_near`), monotonicity of `bound`/`ruleError` in the error parameters
(`bound_mono_errors`, `ruleError_mono_errors`), additive mismatch terms `ruleLMismatch`,
`rulePMismatch` (`bothBounds_add_mismatch`), and transitive rule bounds (`ruleError_upto_trans`,
`near_rule_trans`, `near_both_trans`, `ruleError_upto_seq`, `near_rule_seq`).
`Trial/Rules/RoughMenuConditions.lean`: one-sided menu inclusion is not menu matching: adding an
action to the start menu (`wideMenu`, `wide`) keeps `NearOtherActions` with zero error
(`menuHier_nearOtherActions`, `model_wide_nearOtherActions`, `modelMenu_subset_wideMenu`,
`model_wide_menuSubset`, `wide_ok`, `wide_sound`) but `Near` fails for every error pair
(`model_wide_menuMismatch`, `model_wide_start_menu_eq_of_near`, `model_wide_not_near`), and the
long-term-level error is unbounded even under inclusion (`VL_start_pure`, `model_L_start_pure`,
`wide_L_start_pure`, `OneSidedSeparatingWitness`, `oneSided_unbounded_L`).
`Trial/Rules/RoughDeltaLowerBounds.lean`: a one-step mismatch `δ` forces at least linear growth of
the least rank-one bounds with explicit slopes (`deltaSlope`, `deltaSlope_pos`,
`ruleP_one_lower_delta`, `ruleL_one_lower_delta`, `bothBounds_delta_lower`), realised by explicit
witnesses (`DeltaNearWitness`, `exists_deltaNearWitness`, `DeltaPowerWitness`,
`exists_deltaPowerWitness`); no bound independent of `δ` exists (`no_delta_independent_bothBounds`).





**Chance in the wrong place.** Take the last choice of a play and one own action. The count is
`V = 1 + ∑_y w_y^(1−ζ) q_y^ζ`, and the misplaced chance is `d = ∑_y |q_y − q'_y|`. Is the error of
`I_h` at most `g(d)`, for one function `g`, whatever the number of waypoints is?

| volumes | such a bound exists just for | the bound in bits | theorems |
|---|---|---|---|
| any positive volumes | `ζ = 1` | `d / ln 2` | `steady_any`, `bits_above` |
| every volume is at least 1 | `ζ ≥ 1` | `d / ln 2` | `steady_large`, `bits_above` |
| the total volume is at most 1 | `0 < ζ ≤ 1` | `d^ζ / (ζ ln 2)` | `steady_total`, `bits_below` |

For `ζ < 1` a little chance that is spread over very many waypoints adds as much power as one likes
(`many_unbounded`), and for `ζ > 1` so does a little chance of one waypoint with a tiny volume
(`tiny_unbounded`).

Over a whole play there is no such bound for any `ζ` (`misplaced_open`): a chance `d` to get into a
situation with the count `V` adds `d^ζ V` to the count, up to a factor for the volume and the time,
and `V` can be as large as one likes. What counts is therefore the misplaced chance together with
what can be done afterwards. For metrics without goals the same is proved, and small factors
separate the metrics there: `notes/goal-free.md`, Section 13.

**Errors of a single move, whatever they come from** (`StepNear`). A model can also have wrong
volumes, or lack waypoints that people have. One need not study each such case for a whole play.
Take two hierarchies, one of them the model and the other one the truth. The *one-step formulas*
give `V` and `V_L` before a move from the values after it. Put the values of the first hierarchy
into the one-step formulas of the second one. In every situation let the result be right up to `εV`
bits for each `I_h` and up to `εL` bits for `L`, and let the values at the edge be right up to `ε₀`
bits. Then with at most `n ≥ 1` moves left

* if the robot does the same in both, every `I_h` and `P` are right up to `ε₀ + n εV` bits, and `L`
  up to `ε₀ + εV + εL + (n − 1) max(εV, εL)` bits (`steps_fixed`);
* if it follows the soft rule in each of them, all three are right up to `λ^n (ε₀ + n (εV + εL))`
  bits, with the same `λ` as above, and so is each of its probabilities (`steps_rule`).

Either of the two can be the model. If the values of the model are put into the right formulas, the
question in each situation is: if everything went on as the model says after this move, how wrong
would the model be about this move?

**What a move costs.** Let `δ < 1` be a share, and let `b = log₂ (1/(1 − δ))`. This is 0.15 for a
tenth and 1 for a half.

| what is wrong | condition in every situation | bits per move for `I_h` and `P` |
|---|---|---|
| volumes, or the yardstick | right up to the factor `2^d` | `|1 − ζ| d/ζ` |
| waypoints are missing, or do not exist | they make up at most the share `δ` of the count | `b/ζ` |
| chance is misplaced, `ζ ≥ 1` | it alone would give at most the count `δ^ζ V` | `b` |
| chance is misplaced, `ζ ≤ 1` | it alone would give at most the count `δ V` | `b/ζ` |

The first two rows are `otherWays_fixed`, the other ones `otherChances_fixed`. What the misplaced
chance alone would give is `∑_y v_y^(1−ζ) |q_y − q'_y|^ζ V(s_y)`: here the chance and what can be
done afterwards come together. If chance is misplaced in the moves of the robot, this costs `b/η`
bits of `L` per move, if it alone would give at most the share `δ` of `V_L`. For `ζ ≥ 1` the third
row rests on Minkowski's inequality: the `ζ`-th root of the count is a norm of the chances.

**Again the least bounds.** For all positive numbers of the metric and every `δ < 1` the bounds
`n b/ζ` for missing waypoints and `n b/min(ζ, 1)` for misplaced chance are the least ones that
depend only on these numbers and on `n` (`missingBound_iff`, `misplacedBound_iff`). The example is a
corridor of `n` halls with two doors in each of them and very much to do at its end, and a model
that does not know the right doors. In every hall the same share is missing again.

**New on main (soft rule with missing waypoints or misplaced chance).**
`Trial/Rules/RoughTightRecurrence.lean`: refined transfer recurrences `powerRec`, `longRec` and
their inequalities (`steps_rule_rec`, `otherWays_steps_rule_rec`, `otherChances_steps_rule_rec`);
for `β > 0` the generic `ruleBound` is strictly larger already at one move
(`missing_power_one_lt_ruleBound`, `missing_long_one_lt_ruleBound`,
`misplaced_power_one_lt_ruleBound`, `misplaced_long_one_lt_ruleBound`).
`RoughMissingSoft.lean`: a one-sided recurrence for `StepNear` with zero direct `VL` error
(`wayPower`, `wayLevel`, `steps_rule_way`), giving separate soft-rule error bounds for `levelI`,
`P`, `L` and the policy probabilities. `RoughZeroBetaMissing.lean` and
`RoughSoftMissingZeroBeta.lean`: at `β = 0` the soft-rule bound has no exponential factor
(`ruleBound_of_beta_eq_zero`), and the least bounds for missing waypoints and misplaced chance
under separate consistent policies are `n b/ζ` and `n b/min(ζ,1)`
(`softMissingBound_iff_of_beta_eq_zero`, `softMisplacedBound_iff_of_beta_eq_zero`); the generic
`ruleBound` is strictly improvable there too (`misplaced_ruleBound_improvable_of_beta_eq_zero`).

**New on main (soft rule with missing waypoints or misplaced chance: strict recurrence improvements, sharp policy bound, one-action bounds).**
`Trial/Rules/RoughRecurrenceStrict.lean`: the refined recurrences lie strictly below the generic
`ruleBound` at every positive horizon (`powerRec_lt_ruleBound_of_pos`,
`longRec_lt_ruleBound_of_pos`, `missing_power_lt_ruleBound_of_pos`,
`missing_long_lt_ruleBound_of_pos`, `misplaced_power_lt_ruleBound_of_pos`,
`misplaced_long_lt_ruleBound_of_pos`), from the one-move strict inequalities
(`powerRec_lt_ruleBound_succ`, `longRec_lt_ruleBound_succ`).
`Trial/Rules/RoughRecurrenceCompare.lean`: from two moves onward the one-sided `wayPower`/`wayLevel`
recurrence is strictly sharper than the refined recurrence whose policy shift still uses
`ruleBound` (`way_lt_tight_of_two_le`, `way_lt_tight_step_of_lt`,
`way_lt_tight_step_of_half_lt`), with `powerRec_le_longRec`, `wayPower_le_wayLevel` and
`wayHalf_le_ruleHalf`.
`Trial/Rules/RoughRecurrenceGap.lean`: one- and two-move closed forms for the refined and
one-sided recurrences (`powerRec_one_missing`, `wayPower_one_missing`, `wayLevel_one_missing`,
`powerRec_two_missing`, `wayPower_two_missing`, `powerRec_two_sub_wayPower_two`), the strict
two-move gap `wayPower_two_lt_powerRec_two`, and that the refined `powerRec` bound is valid but not
least at two moves (`softMissingBoundAt_powerRec`, `softMissingBoundAt_wayPower`,
`powerRec_two_valid_but_not_least`). `Trial/Rules/RoughUnitSoftBounds.lean`: on a one-action
hierarchy every law is the soft rule for every `β` (`consistent_of_laws_unit`, `laws_unit_eq`), so
the soft-rule missing and misplaced bounds agree with the fixed-model least bounds on this class
(`softMissingBound_unit_iff`, `softMisplacedBound_unit_iff`, `softMissingBoundsAll_lower`,
`softMisplacedBoundsAll_lower`). `Trial/Rules/RoughSoftRuleSharp.lean`: the factor `2β` in the
uniform soft-rule probability estimate is exact over all finite menus
(`universalSoftRuleBound_iff`, `two_mul_beta_mul_le_of_universalSoftRuleBound`,
`universalSoftRuleBound_iff_of_beta_eq_zero`), with an explicit two-action family whose
probability ratio tends to `2^(2βe)` (`probabilityRatio_eq`, `tendsto_probabilityRatio`).
`Trial/Rules/RoughSoftPolicyBounds.lean`: an `E`-bit ratio error implies absolute probability error
at most `1 − 2^(−E)`, which is sharp (`abs_sub_le_one_sub_two_rpow_neg_of_upto`,
`upto_additive_bound_sharp`, `policy_abs_le_of_upto`), with policy bounds from the refined
recurrences (`steps_rule_rec_policy_abs`, `steps_rule_way_policy_abs`,
`otherWays_missing_policy_abs_way`, `otherChances_policy_abs_rec`) and strict one-move improvement
(`missing_policy_additive_one_lt_ruleBound`, `misplaced_policy_additive_one_lt_ruleBound`).


**The direction.** A model that only lacks waypoints shows too little power, for each person and for
all together, now and in the long run (`lacking_fixed`). For example, let the waypoints that it
lacks make up at most a tenth of the count in every situation, and let `ζ = 2`. Then with ten moves
left all levels are too low, by at most 0.76 bits.

### 7.5 When the states fill a continuum

`Trial/Power/WideModel.lean`, `WideGrid.lean`, `WideGridLimit.lean`, `WideGridLow.lean`,
`WideSteer.lean` (batch 126); `WideLoop.lean`, `WideLoopLimit.lean`, `WideOwnRule.lean`,
`WideKeep.lean` (batch 127); `WideError.lean`, `WideOwnError.lean`, `WideSteerError.lean`
(batch 128); `VolumeShares.lean`, `WideFix.lean`, `WideVisit.lean` (batch 129, which also puts all
these files into the general form below). [Lean], except what is marked [by hand].

Where a person drives, the next state is a place, and the places fill a continuum. A sum over the
next states makes no sense there. A computer divides the places into finitely many cells. Does the
result then depend on the cells?

**The metric with integrals.** Nobody can aim at one exact place. Let the place where `h` lands have
a density: in the state `x`, with the own action `a` (or none) and the way to aim `j`, the
discounted chance to land in a small region around `y` is `f_{a,j}(x, y)` times the volume `Ψ` of
the region. Let `f_a = sup_j f_{a,j}`. Then a region of the volume `v` adds
`(Ψ_h(a) v/p₀)^(1−ζ) (f_a v)^ζ = (Ψ_h(a)/p₀)^(1−ζ) f_a^ζ v`, times the count that follows, and the
sum becomes an integral (`wideV_move`):

`V_h(x) = 1 + ∑_a (Ψ_h(a)/p₀)^(1−ζ) ∫ f_a(x, y)^ζ V_h(next(x, y)) dΨ_x(y)`.

*Where a landing leads.* In a model by itself the landing `y` is the next state. In a hierarchy a
move of a fine model changes only the state of this model, and the place in a coarser model stays as
it is. So `y` leads to a state `next(x, y)` that can keep parts of `x`. The volume `Ψ_x` may depend
on the state, too. If a hand-over is random, the landing also names its outcome, and the probability
of the outcome is a factor of the volume, as in the published note (`v_y = Ψ_h(a) Ψ(x′) Pr(s′)/p₀`).

For one round this is the integral of `notes/goal-free.md`, Section 15. The power of all, long-term
power and the robot's rule are as in Section 1; their means over the next state are integrals, too.
Let every move lower a rank, for example the number of moves that are left. Then each system of
equations has exactly one solution (`wideV_unique`, `wideVL_unique`).

**On ever finer grids the metric tends to this one.** A grid divides the landings into finitely many
cells and names one point for each cell. The finite model on the grid (`onGrid`) has these points as
its landings. The weight of a point is the volume of its cell, and the chance of a cell is the best
chance to land in it. Now let the cells shrink, so that every landing tends to the point that stands
for it, uniformly. Then

* `V_h`, `I_h`, `P`, `V_L` and `L` tend to the numbers of the continuum, uniformly in the state
  (`tendsto_gridV`, `tendsto_gridI`, `tendsto_gridP`, `tendsto_gridVL`, `tendsto_gridL`);
* so do the values of the robot's actions and the probabilities of its soft rule, uniformly in the
  states where the model goes on (`tendsto_gridQ`, `tendsto_gridPi`; with the present stay
  `tendsto_gridQMove`, `tendsto_gridPiMove`).

*Conditions* (`WideModel.Ok`). The landings form a compact metric space, the states and the ways to
aim compact spaces. The densities are continuous in the state, the landing and the way to aim, and
the durations in the state and the landing. All volumes `Ψ_x` are shares of one finite volume, and
the shares change continuously with `x` (`Steady`). The next state depends continuously on the start
and the landing, except for landings without volume. There may be a *border*, a set of states that
almost no landing leads to; it contains the edge of the set of states where the model ends
(`Lands`). What the robot is expected to do is continuous except on the border. Besides, on fine
grids a landing and the point of its cell have to lead to states with the same rank; this holds if
the rank of the next state is continuous (`eventually_keeps`). On every compact metric space there
are ever finer grids (`exists_grids`).

*Reason.* The chance to land in a cell falls with its volume. There are more and more cells, but
what each of them adds falls in the same proportion. So neither the shape of the cells nor the
points that stand for them matter in the limit.

**An approximation, and not a lower bound.** The metric of a coarse grid is an approximation of what
one gets on finer ones. For one round, `ζ ≥ 1` and `V̄_h = 1` it is a lower bound at the same time
(`notes/goal-free.md`, Section 15). In several rounds it can also lie above the limit, since one
point speaks for a whole cell [by hand]. If each cell could be hit with the same chance however
small it is, there would be no limit: to halve the error gives one more bit (`power_marker`,
`power_markerAny` there). So what makes the metric independent of the grid is the limit to the
precision with which people can aim, and not a smallest cell.

**So the grids fix the metric.** Say that numbers for each person's power, the power of all and
long-term power are to be the limits of those on some sequence of ever finer grids, at every state.
Exactly the metric with the integrals does this (`WideModel.grids_fix_metric`). So where the finite
metric is given, the one on a continuum is no further choice. The same holds for the robot that
follows its own rule below (`WideOpen.grids_fix_rule`).

*An example* (`WideSteer.lean`). A person drives along a closed track of the length 1. In each move
the person chooses a point of the track and lands near it. The error has a continuous density whose
greatest value is `G`. With `k` moves left (`steer_count`)

`V = ∑_{i=0}^{k} (p₀^(ζ−1) G^ζ)^i`.

So only the peak of the density matters. If `p₀^(ζ−1) G^ζ > 1` and many moves are left, each of them
is worth about `log₂ G − (1 − 1/ζ) log₂ (1/p₀)` bits [by hand].

**A robot that follows its own rule.** Up to here the robot's behaviour was given. But what a person
can reach depends on what the robot is going to do, and the robot's soft rule reads the metric. So
let the densities be given for each action `b` of the robot, `f_{a,j,b}(x, y)`. If the robot acts at
`x` with the probabilities `π(x)`, the density for the person is `∑_b π(x)_b f_{a,j,b}(x, y)`. This
gives a model (`WideOpen.under`), and the model has a metric. For which `π` is the soft rule of this
metric the behaviour `π` itself (`WideOpen.Follows`)? The rule is the one of the published note; its
value counts from the next state on.

* On the continuum exactly one behaviour does so, on the states where the model goes on
  (`exists_follows`, `follows_unique`). The same holds on each grid on which a landing and the point
  of its cell lead to states with the same rank (`exists_followsOn`, `followsOn_unique`).
* On ever finer grids these behaviours tend to the one on the continuum, uniformly in the states
  where the model goes on (`tendsto_follows`), and so do the metrics that belong to them
  (`tendsto_follows_V`, `tendsto_follows_I`, `tendsto_follows_P`, `tendsto_follows_VL`,
  `tendsto_follows_L`); `exists_tendsto_follows` says all of it in one sentence.
* The behaviour on the continuum is continuous at each state outside of the closure of the states
  where the model ends and of the border (`continuousAt_follows`).

*Conditions* (`WideOpen.Ok`): those from above, for each single action of the robot. *Reason:* the
rule at a state reads the numbers `V_L` after the move only, and these belong to states of a lower
rank. So the rule and the metric can be computed together from the end backwards, and each step of
this computation is continuous. If the value of an action also counts the present stay
(`widePiMove`), the rule at a state reads the power of people at the same state, which depends on
this very choice (`notes/proposed-rule.md`, Section 8). That form is not treated here.
`Trial/Power/WideMoveStruct.lean` defines its own-rule predicates (`WideOpen.FollowsMove`,
`PickedMove`, `FollowsOnMove`, `PickedOnMove`), writes them as `Constrained.StepRule`s
(`followsMove_iff_stepRule`), and shows that they reduce to `Follows` and `FollowsOn` when all
durations are zero (`exists_followsMove_of_dur_eq_zero`, `exists_followsOnMove_of_dur_eq_zero`);
no behaviour is found for general durations yet. `Trial/Power/WideMoveCongr.lean` proves that two
behaviours that agree at a state and at every state of lower rank give the same numbers there
(`wideV_congr_now`, `wideP_congr_now`, `wideVL_congr_now`) and the same Move value of each action
(`wideQMove_congr_now`), by induction on the rank; the versions `wideV_congr_later`,
`wideP_congr_later`, `wideVL_congr_later` and `wideQMove_congr_later` ignore what the robot does
where the model ends. `Trial/Power/WideMoveAlgebra.lean` writes the Move rule with the same
families of numbers as `Follows` (`moveMeanAt`, `moveRuleFor`, `followsMove_iff_moveRuleFor`,
`moveRuleFor_numbers`, `wideQMove_eq_levelL_moveMeanAt_numbers`) and unpacks `PickedMove` as the
greatest present power among the one-state changes that solve the rule
(`pickedMove_iff_max_movePower`), with the grid versions (`followsOnMove_iff_moveRuleFor`,
`pickedOnMove_iff_max_gridMovePower`). `Trial/Power/WideMoveExample.lean` is a checked
positive-duration model with no humans (`MoveExample.model_fits`, `movePower_eq_zero`,
`wideLow_eq_one`) in which the explicit behaviour follows the Move rule
(`followsMove_behaviour`, `exists_followsMove_example`, `exists_pickedMove_example`).
`Trial/Power/WideMoveBridge.lean` writes the Move rule in the notation of the general
own-reference rules: the `WideRule` `rule` (`D = Unit`, `E = Empty`, `I = Bool × Ar` for the stay
and its continuation) and the `WideOwn` `own` (present lack from the levels, criterion the power
of all), with `widePiMove_eq_expLaw`, `mean_false_eq_stayPart`, `own_eq_lowFor`, `numbers_inl`.
`Trial/Power/WideMoveDirect.lean` instantiates `Constrained.StepRule` with a total rule whose score
is zero at terminal states (`moveTotalStepRule`, laws exactly global behaviours
`totalLaws_iff_isBehaviour`) and proves existence by rank induction once the action values are
continuous in the present law (`moveTotalStepRule_ok`, `exists_followsMove_of_continuous`);
discharging that continuity from `O.Ok` is still open. `Trial/Power/WideMoveContinuity.lean`
builds a trivial `WideRule` with `model = O` (`continuityRule`, `continuityRule_ok`), identifies
`lawsOn` on the full menu with `probs` (`lawsOn_univ_eq_probs`), shows that a full-menu law updates
a behaviour to a behaviour (`isBehaviour_update_of_lawsOn`), and derives `Sound` of the metric
numbers for a measurable behaviour (`sound_numbers_of_measurable`). `Trial/Power/WideMoveGrid.lean`
proves positivity of the grid stay and of the grid long-term count without a measurability
assumption (`gridStay_pos`, `gridLow_pos`, `gridVL_pos`). `Trial/Power/WideMovePicked.lean`
proves that a picked behaviour of the total Move rule is a `PickedMove`
(`pickedMove_of_totalPicked`) and gives picked existence under continuity of the action values
and of the present power (`exists_pickedMove_of_continuous`). `Trial/Power/WideMoveMeasurable.lean`
relates a change of a behaviour at one state to `WideRule.numbers_change` and `numbers_lower`
(`wideV_update_eq_countAt`, `wideVL_update_eq_of_rank_lt`). `Trial/Power/WideMoveAudit.lean` shows
that the bridge score of `WideMoveBridge.lean` is not globally continuous in its means
(`not_continuous_levelL`, `not_continuous_rule_score`, `not_rule_ok_of_ne_zero`), so
`WideRule.Ok` of that rule fails at zero. `Trial/Power/WideMovePick.lean` works around that: the
score-zero copy `baseRule` of the bridge rule satisfies the general `WideRule` conditions
(`baseRule_ok`), and the own-reference record `own` satisfies its conditions (`own_ok`, with
`continuous_levelP_levels`, `continuous_own_pair`). `Trial/Power/WideMovePickedContinuity.lean`
proves that the present power is continuous in a one-state update when the old numbers are sound
(`movePower_update_eq_levelP_countAt`, `continuous_movePower_update_of_sound`,
`movePower_contOn_of_sound`), and hence for every measurable behaviour under the usual continuity
and positivity hypotheses (`movePower_contOn_of_measurable`). `Trial/Power/WideMoveEmpty.lean`
treats the case of no human players: present power vanishes (`wideP_eq_zero`, `wideLow_eq_one`),
and the behaviour built by rank recursion follows the rule and gives existence
(`behaviour_eq_step`, `followsMove_behaviour`, `exists_followsMove_of_empty`).
`Trial/Power/WideMoveLocal.lean` proves the two missing bridge identities on sound numbers: the
continuation mean is `laterPart` (`mean_true_eq_laterPart`) and the score scalar of `own` equals
the stay-inclusive integral (`scoreMean_eq_integral`). `Trial/Power/WideMoveScoreContinuity.lean`
proves continuity in the present law of the stay/later split of `levelL` on sound numbers
(`continuous_levelL_staySplit_of_sound`). `Trial/Power/WideMoveLocalSound.lean` proves that on
sound numbers the score is measurable and continuous (`measurable_score`, `continuous_score_of_sound`)
and so is the bridge own law (`continuous_ownLaw_of_sound`, `measurable_ownLaw_of_sound`), and that
at each state some probabilities are picked using only this local continuity
(`exists_pickedAt_of_sound`). `Trial/Power/WideMoveMeasurableExists.lean` builds the rank fixed
point of the bridge picked step: a measurable picked own-behaviour with sound numbers exists
(`exists_picksOwn_bridge`, with `sound_pickStep_any`, `continuous_ownLaw_of_sound_any`,
`exists_pickedAt_of_sound_any`, `measurable_own_of_sound_any`), and proves that on sound numbers
the bridge own law after a one-state update is the continuum `widePiMove`
(`ownLaw_update_eq_widePiMove`). **Consequence** (`exists_followsMove_measurable` in the same file):
under `O.Ok`, `0 < m.ζ`, `0 < m.p₀`, `0 < m.ωr`, continuity of `Vbar`/`VLbar`, `1 ≤ Vbar`,
`0 < VLbar`, `Nonempty H`, `Nonempty Ar`, there is a measurable behaviour with
`O.FollowsMove m Vbar VLbar φ` (all `η`). `Trial/Power/WideMoveTransport.lean` shows that a
behaviour following the bridge own-rule (with sound numbers and `η ≠ 0`) follows the
stay-inclusive rule (`followsMove_of_followsOwn`, `ownLaw_eq_widePiMove`,
`bridge_score_eq_wideQMove`, `bridge_crit_eq_movePower`). For the arbitrary-behaviour question
`Trial/Power/WideMoveTopology.lean`, `WideMoveCountContinuity.lean`, `WideMoveNonneg.lean` and
`WideMoveLevelLCriteria.lean` collect tools: topology of the simplex (`pointProb`, `mixProb`,
`accPt_pointProb_probs`, `not_isDiscrete_probs`), continuity of the one-step count
(`continuous_countAt_of_measurable_bounded`), nonnegativity of the stay value and the argument of
`levelL` (`withStay_nonneg_of_fits`, `wideQMove_arg_nonneg_of_fits`, `wideLow_pos`,
`wideVL_nonneg_of_fits`) and when `levelL` is continuous (`continuousOn_levelL_comp_iff`,
`eventually_eq_zero_of_tendsto_logb_comp`). `Trial/Power/WideMovePickedMeasurable.lean`
adds the picked version: a measurable behaviour picked by greatest present power exists
(`exists_pickedMove_measurable`) and two measurable picked behaviours agree at every nonterminal
state (`pickedMove_measurable_unique`). `Trial/Power/WideMoveCongrPower.lean` has the congruence
lemmas specialised to `movePower` (`movePower_congr_now_m10`, `movePower_congr_later_m10`,
`followsMove_congr_terminal_m10`, ...). `Trial/Power/WideMoveSufficiency.lean` checks the bridge numbers
against the sound numbers of a measurable behaviour (`bridge_numbers_eq_continuityRule`,
`sound_bridge_numbers_of_measurable`), gives the local pick step
(`exists_pickedAt_bridge_numbers_of_measurable`, `pickStep_local_of_fits_lowers`,
`bridge_pickStep_local`) and measurability of a one-state update
(`measurable_update_of_measurable`). `Trial/Power/WideMoveSound.lean` turns this into
continuity of the Move value in a one-state update when the old numbers are sound
(`wideLow_update_eq_lowFor`, `wideQMove_update_eq_levelL_staySplit`, `wideQMove_contOn_of_sound`),
and hence for every measurable behaviour under the usual continuity and positivity hypotheses
(`wideQMove_contOn_of_measurable`): that is the hypothesis `hcont` for measurable behaviours.
`Trial/Power/WideMoveDirectChoice.lean` settles two degenerate cases of existence
(`exists_followsMove_of_beta_eq_zero`, `exists_followsMove_of_eta_eq_zero`).
`Trial/Power/WideMoveDurationZero.lean` treats zero robot discount rate: then the present-stay
rule is the ordinary rule (`wideQMove_eq_wideQ_of_omegaR_eq_zero`,
`followsMove_iff_follows_of_omegaR_eq_zero`) and has a following behaviour
(`exists_followsMove_of_omegaR_eq_zero`). The rule that
assists within limits reads more than the metric, and the same results hold for it (batch 130; the
same section).

**The arbitrary-behaviour case of the present-stay rule** (31 December 2026). Two swarms
(`smybpt5zg`, `smybq8lwv`) attacked the remaining hypothesis `hcont` of
`exists_followsMove_of_continuous`,
`hcont : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal, ∀ b, ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b) (lawsOn Finset.univ.toList)`,
and left neither a proof nor a counterexample. [by hand] For an arbitrary (non-measurable)
behaviour `p`, with `W_q = O.under (Function.update p x q)`, no `Sound` is needed for
`(W_q).wideQMove m Vbar VLbar x b = levelL m.η (∫ y, A y * c q + B y ∂O.vol x)`, where
`A y = O.move b x y * stayExp m.ωr (O.dur b x y)` is measurable and bounded,
`c q = O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p))` is
the present lack (`wideLow_update_eq_lowFor`), and
`B y = O.move b x y * expFactor m.ωr (O.dur b x y) * (O.under p).wideVL m Vbar VLbar (O.next x y)`
does not depend on `q` (`wideVL_update_eq_of_rank_lt`, `move_rank`). Since `A` is measurable, the
integrand is `AEStronglyMeasurable` for one `q` exactly when it is for all `q`. If `B` is not
`AEStronglyMeasurable`, the Bochner integral is 0 for every `q`, so the value is constant (0). If
`B` is `AEStronglyMeasurable` but not integrable, the integral is again 0 for every `q`. If `B` is
integrable, the value is `c q * ∫ A + ∫ B` with both summands `≥ 0` (`withStay_nonneg_of_fits`,
`wideVL_nonneg_of_fits`), so it vanishes only where `∫ A = 0` and `∫ B = 0`, which makes it
constant there (`levelL m.η 0 = 0`); otherwise `levelL` is continuous at the value. What remains is
continuity of `q ↦ c q` for arbitrary `p` — a tower over the ranks of the same question for
`countAt`, because `densAt m q` can have different supports on the faces of the simplex. That
continuity is **false in general under `O.Fits` alone**; the counterexample is below. Unfinished
scratch of the swarm: `m9/Explore2.lean` (a compact pseudo-metric space with a non-measurable
singleton), `m10/Counterexample.lean` (states with two tags at distance 0).

**New on main (the present-stay rule: finite state, law-invariant present power, boundary and
degenerate cases, no human players).** `Trial/Power/WideMoveFiniteState.lean`: on a finite state
space with measurable singletons every behaviour is measurable, so the one-state continuity of
the Move value holds without further hypotheses (`wideQMove_contOn_of_finiteState`,
`wideQMove_contOn_of_finiteDiscreteState`), and a following behaviour exists for arbitrary finite
actions and durations (`exists_followsMove_of_finiteState`, `exists_followsMove_of_finiteDiscreteState`).
`Trial/Power/WideMoveLawInvariant.lean`: when the present power does not depend on the present law
(`PresentPowerInvariant`), the rule has a following behaviour
(`exists_followsMove_of_presentPowerInvariant`) and the Move value is continuous in a one-state
update (`wideQMove_update_eq_of_presentPowerInvariant`, `wideQMove_contOn_of_presentPowerInvariant`);
this holds when `ξ = 0` (`wideP_eq_zero_of_xi_eq_zero`, `exists_followsMove_of_xi_eq_zero`) and
when `aimIf` does not depend on the behaviour (`presentPowerInvariant_of_aimIf_independent`,
`exists_followsMove_of_aimIf_independent`). `Trial/Power/WideMoveBoundary.lean`: the Move value is
`levelL` of the scalar argument `moveArg` (`wideQMove_eq_levelL_moveArg`), so once that argument
is continuous the Move value is continuous exactly when each of its zeros is locally zero
(`continuousOn_wideQMove_update_iff`); continuity follows when the argument is strictly positive
(`continuousOn_wideQMove_update_of_pos`) or constant (`continuousOn_wideQMove_update_of_const`),
and a vanishing stay weight removes the dependence on the present law altogether
(`wideQMove_update_eq_of_stayExp_eq_zero`, `continuousOn_wideQMove_update_of_stayExp_eq_zero`),
giving existence when at each state and action either the stay weight vanishes or the scalar
argument is continuous and positive (`exists_followsMove_of_stayExp_eq_zero_or_arg_pos`).
`Trial/Power/WideMoveDegenerateCompare.lean`: at `β = 0` or `η = 0` the rule picks the uniform law
on the actions, so a following behaviour is the uniform law off the terminal set and coincides
with `Follows` (`followsMove_iff_uniform_of_beta_eq_zero`, `followsMove_iff_uniform_of_eta_eq_zero`,
`followsMove_iff_follows_of_beta_eq_zero`, `followsMove_iff_follows_of_eta_eq_zero`), with
uniqueness (`followsMove_unique_of_beta_eq_zero`, `followsMove_unique_of_eta_eq_zero`) that
transfers to zero durations and zero `ωr` (`followsMove_unique_of_dur_eq_zero`,
`followsMove_unique_of_omegaR_eq_zero`), and existence with unique nonterminal part
(`exists_followsMove_and_unique_of_beta_eq_zero`, `exists_followsMove_and_unique_of_eta_eq_zero`).
`Trial/Power/WideMoveEmptyUnique.lean`: with no human players any two following behaviours agree
at every nonterminal state for arbitrary durations and metric parameters
(`followsMove_unique_of_empty`, `followsMove_eq_of_empty_of_no_terminal`,
`eq_rankBehaviour_of_followsMove_of_empty`), and such a behaviour exists
(`exists_followsMove_and_unique_of_empty`).

**New on main (the present-stay rule: counterexample to the arbitrary-behaviour continuity, linearity at ζ = 1, landing-independent transitions, rank-zero reduction).**
`Trial/Power/WideMoveCounter.lean` refutes the remaining continuity of `q ↦ c q` under `O.Fits`
alone. The model has one nonterminal state `none`, two terminal states `some z` (one for each real
landing), robot actions `false` (aims only at the atom `1`) and `true` (aims only on `(0, 1)`), the
landing measure `δ₁ + vol|_{(0,1)}`, robot move density `1/2`, duration `1`, all parameters `ζ = ξ =
η = β = p₀ = ω_H = ω_r = 1`, and the terminal count `1/z` on `(0, 1)` (`model_fits`: all pointwise
conditions hold). The old behaviour is constant (`false ↦ 1`, `true ↦ 0`). For the face law
selecting only `false`, the one-step count is `2` (`countAt_faceLaw`); for every law giving `true`
positive probability it is `1` (`countAt_law`), because the integrand `(1/z)` on `(0, 1)` is not
integrable (`law_integrand_not_integrable`) and the Bochner integral of a nonintegrable function is
zero. Hence the present lack jumps between `1/2` and `1` (`lowFor_params`,
`presentLack_faceLaw`, `presentLack_law`): `presentLack_not_continuous` proves that
`q ↦ O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p))` is not
continuous on the law simplex. The action value jumps too: at `law n` the Move value is `0`, at
`faceLaw` it is `levelL 1 ((1 + e⁻¹)/2) ≠ 0` (`withStay_eval`, `wideQMove_eval`, `wideQMove_law`,
`wideQMove_face_ne_zero`), so `wideQMove_not_continuous`. Thus `hcont` of
`exists_followsMove_of_continuous` cannot be proved from `O.Fits`; the counterexample is a constant
(hence measurable) behaviour and fails only the boundedness/continuity of the terminal data used in
`wideQMove_contOn_of_measurable`. `Trial/Power/WideMoveLinearity.lean`: at `ζ = 1` with one way to
aim, `densAt` is the displayed sum of the aim densities (`densAt_eq_sum_sum`), additive and
homogeneous in the law (`densAt_add`, `densAt_smul`); joint integrability of the density times a
fixed continuation for every real vector makes `q ↦ countAt` a linear map on a finite-dimensional
space and hence continuous (`countIntegralLinear`, `continuous_countAt_of_linear_integrable`), with
no measurability of the continuation. `Trial/Power/WideMoveLandingIndependent.lean`: if `O.next x`
is constant in the landing (`∀ z z', O.next x z = O.next x z'`), the continuation is constant in the
integral and `q ↦ countAt` is continuous for every continuation, measurable or not
(`continuous_countAt_of_next_const`). `Trial/Power/WideMoveLowReduction.lean`: `lowFor` carries
continuity of the scalar counts to the present lack on domains where the counts have a positive
lower bound (`continuousOn_lowFor_of_continuousOn_counts`), so continuity of the finitely many
`countAt` maps gives continuity of the present lack
(`continuousOn_presentLack_of_countAt`, `continuousOn_wideLow_update_of_countAt`); at rank zero the
one-step count is independent of the law, even for an irregular continuation
(`countAt_eq_of_rank_eq_zero`, `presentLack_eq_of_rank_eq_zero`), and the present lack is continuous
(`continuousOn_presentLack_of_rank_eq_zero`, `continuousOn_wideLow_update_of_rank_eq_zero`). Still
open: whether `hcont` holds for non-measurable behaviours under boundedness/soundness hypotheses
that exclude the counterexample (the continuity and `1 ≤ Vbar` assumptions of
`wideQMove_contOn_of_measurable`); the measurable case with those hypotheses is settled, and
under `O.Fits` alone the answer is no.

**New on main (the present-stay rule: landing-independent existence, the one-aim linear present lack, law invariance without `ζ > 0`).**
`Trial/Power/WideMoveLandingIndependentExists.lean` splits the present-stay action mean at a
state whose landing map is constant into the coefficients of the present lack and of the old
later values (`stayCoeff`, `laterCoeff`,
`moveArg_update_eq_stayCoeff_add_laterCoeff`), proves the scalar argument continuous
(`continuousOn_moveArg_update_of_next_const`) and strictly positive when the stay coefficient does
not vanish (`stayCoeff_nonneg`, `laterCoeff_nonneg`), hence continuity of the Move value in a
one-state update (`continuousOn_wideQMove_update_of_next_const`) and **existence of a
`FollowsMove` behaviour for arbitrary behaviours** (`exists_followsMove_of_next_const`: `O.Ok`,
`0 < ζ`, `0 < p₀`, `0 < ωr`, `1 ≤ Vbar`, `0 ≤ VLbar`, and `O.next x` constant in the landing for
every state; no measurability of the behaviour and no continuity of the terminal data).
`Trial/Power/WideMoveLinearPresent.lean`: in the one-aim linear regime (`ζ = 1`, `Unique J`),
joint integrability of the density against the old numbers for every real law vector makes the
present lack continuous in the law (`continuousOn_presentLack_of_linear_integrable`) and the
updated model's present lack continuous (`continuousOn_wideLow_update_of_linear_integrable`), for
an arbitrary behaviour, without measurability. `Trial/Power/WideMoveLawInvariantNoZeta.lean`:
removes `0 < ζ` from the law-invariant present-power case: congruence of `wideVL` and `wideQMove`
from the strictly lower ranks and the present state (`wideVL_congr_now_of_presentPowerInvariant`,
`wideQMove_congr_now_of_presentPowerInvariant`), update continuity and a following behaviour
(`wideQMove_update_eq_of_presentPowerInvariant_no_zeta`,
`wideQMove_contOn_of_presentPowerInvariant_no_zeta`,
`exists_followsMove_of_presentPowerInvariant_no_zeta`); at `ζ = 0` present power is law-invariant
for every behaviour (`presentPowerInvariant_of_zeta_eq_zero`), giving
`wideQMove_contOn_of_zeta_eq_zero` and `exists_followsMove_of_zeta_eq_zero`.

**New on main (the present-stay rule: measurable modifications, off-terminal measurability, linear-integrable existence).**
`Trial/Power/WideMoveMeasurableModification.lean`: equal metric numbers give equal
`continuityRule` numbers (`continuityRule_numbers_eq_of_numbers_eq`) and behaviours that agree at
every nonterminal state have the same metric numbers (`numbers_eq_of_eq_on_nonterminal`); a
modification preserving the numbers and every nonterminal choice transfers `FollowsMove` in both
directions (`followsMove_of_numbers_eq_of_eq_on_nonterminal`,
`followsMove_modification_of_numbers_eq_of_eq_on_nonterminal`). The terminal reset
(`terminalReset_isBehaviour`, `terminalReset_eq_of_not_terminal`) keeps the numbers
(`numbers_terminalReset`, `followsMove_terminalReset_iff`) and is measurable when the behaviour is
measurable off the terminal set (`measurable_offTerminal_of_measurable`,
`measurable_terminalReset`). Hence soundness and one-state continuity need measurability only off
the terminal set (`sound_numbers_of_measurable_offTerminal`,
`wideQMove_contOn_of_measurable_offTerminal`), giving **`FollowsMove` existence for any behaviour
that is measurable off the terminal set** (`exists_followsMove_of_measurable_offTerminal`); the
choices at terminal states may be completely arbitrary. `Trial/Power/WideMoveLinearIntegrableExists.lean`:
a sufficient condition without measurability of the behaviour: the stay part is integrable on a
compact landing space (`integrable_move_stayExp`), and integrability of the old long-term
continuation splits the action integral into a fixed later coefficient and the varying present lack
(`moveArg_update_eq_stayCoeff_add_laterCoeff_of_integrable`). Continuity of the scalar counts, or
joint integrability of the density against the old numbers in the one-aim linear regime, gives
continuity of the scalar argument and of the Move value in a one-state update
(`continuousOn_moveArg_update_of_continuous_counts`,
`continuousOn_wideQMove_update_of_continuous_counts`,
`continuousOn_moveArg_update_of_linear_integrable`,
`continuousOn_wideQMove_update_of_linear_integrable`), and hence `FollowsMove` existence
(`exists_followsMove_of_continuous_counts_of_integrable_later`,
`exists_followsMove_of_linear_integrable`).

**New on main (the present-stay rule: one-step terminal landings).**
`Trial/Power/WideMoveTerminalLanding.lean`: if almost every landing from a state is terminal, the
old derived numbers there are the terminal data (`numbers_eq_terminalNumbers_of_mem_terminal`,
`countAt_eq_terminalNumbers_of_next_terminal`), the later integrand is integrable
(`integrable_later_of_next_terminal`), the present player count is continuous in the updated law
(`continuousOn_countAt_of_next_terminal`) and so is the Move value in every one-state update
(`continuousOn_wideQMove_update_of_next_terminal`) for an arbitrary behaviour. If this holds at
every nonterminal state, a `FollowsMove` behaviour exists without any measurability assumption
(`exists_followsMove_of_next_terminal`).


**A density that is 0 in part of a cell** (31 December 2026). `Trial/Power/WideGridNoZero.lean`
drops the zero-uniformity field `land` from `WideModel.Varies` (`WideModel.VariesNoZero`) and
shows what survives at `ζ = 1` with one way to aim: the mean of a density over a cell is exact
(`volume_mul_cellDens`), hence the grid density integrated against a continuation that is
constant on cells is the continuum integral (`integral_gridDens_mul_eq`), and if
`W.next x z = W.next x (r z)` for all `z` the grid count equals the continuum count
(`gridV_eq_wideV`, `gridV_eq_wideV_of_variesNoZero`), with no condition on zeros. In the other
direction, a finite one-move model with `ζ = 1/2`, one cell of `N + 1` points and a density that
is `1` at one point and `0` elsewhere has `countDens = 1` at that point and `0` elsewhere and
`gridDens = (N + 1)^(−1/2)` everywhere (`Trial/Power/WideGridCounter.lean`: `counterModel_ok`,
`counterGridDens`, `counterCountDens`). There the grid count is `1 + √(N + 1)`
(`counterGridV_false`) against the continuum count `2` (`counterWideV_false`), so for every `T`
there is `N` with `gridV > 2 ^ T * wideV` (`counter_gap`): no relative bound holds without the
zero-uniformity of `land`.

*An example* (`WideKeep.lean`). The person drives along the track of the last example, but the
steering can be in order or worn. The greatest density of the error is `G₁` if it is in order and
`G₀ < G₁` if it is worn. During each move the robot can service the steering; then it is in order at
the next state, otherwise it is worn. With the robot's probabilities `π_b` the count is
(`keep_numbers`, `keepCount`)

`V_k(q) = 1 + p₀^(ζ−1) G_q^ζ ∑_b π_b^ζ V_{k−1}(b)`,

where `k` is the number of moves left and `q` the condition of the steering now. In the last move
nothing depends on what the robot does, and it services the steering with the probability 1/2
(`keep_last`). With at least two moves left it does so with a probability above 1/2 (`keep_more`).

**How near a given grid is** (batches 128, 129). On a grid each landing is replaced by the point of
its cell. So after some moves the grid is at another state than the continuum, but at a near one.
What counts is how much the data differ within a cell and between near states (`Varies`). As in
Section 7.4, two numbers differ by at most `e` bits if neither is more than `2^e` times the other.
Let the density of what people can reach vary by at most `a` bits with the landing and by at most
`s` bits with the start, the volumes by at most `v` bits with the start, the density of the robot's
actions and their outcomes by at most `b` bits with the start, and the durations by at most `t`
bits, as lengths and in the discount. Let at most `n` moves be left, and let the powers where the
model ends differ by at most `e` bits between near states.

*If the robot's behaviour is given* (`WideError.lean`), every `I_h` and `P` are off by at most
`e + n (a + s + v/ζ)` bits (`gridI_error`, `gridP_error`), and `L` by at most
`e + n (a + s + v/ζ + (b + v + 2t)/η)` bits (`gridL_error`). Each probability of the soft rule for
these values is off by a factor of at most `2β` times as many bits (`gridPi_upto`). So the errors of
the moves add up. Nothing depends on the number of cells or of persons, on `p₀` or `ξ`.

*If the robot follows its own rule* (`WideOwnError.lean`), let `λ = 1 + 2β max(1, 1/η)` as in
Section 7.4, and let `S = a + s + v/ζ + (λ (b + v) + 2t)/η`. Then `I_h`, `P` and `L` are off by at
most `S (1 + λ + … + λ^(n−1)) + λ^n e` bits (`follows_I_error`, `follows_P_error`,
`follows_L_error`), and each probability of the robot by a factor of at most `2β` times as many bits
(`follows_error`). For `β = 0` this is the bound for a given behaviour (`gap_of_beta`). For models
with wrong data the factor `λ` for each move cannot be avoided (`bothBounds_iff`); whether the
errors of a grid can be as bad is partly settled below.

**New on main (grid errors under the own rule).** `Trial/Power/WideGridErrorSources.lean`: at
`β = 0` the own rule is the uniform law on the menu (`zeroSoftRule_isBehaviour`,
`follows_zeroSoftRule`), the grid rule equals the continuum rule (`gridRule_eq_continuumRule_of_beta_zero`),
and the actual individual and aggregate grid errors satisfy the fixed-behaviour bounds
`e + rank·(a + s + v/ζ)` (`gridI_zeroSoftRule_error`, `gridP_zeroSoftRule_error`); when moves
remain and `b + v + 2t > 0`, this is strictly below the general `gap` bound
(`fixedI_lt_gap_of_beta_zero`, `gridI_zeroSoftRule_lt_gap`, `gridP_zeroSoftRule_lt_gap`).
`Trial/Power/WideMoveOneActionError.lean`: with a single robot action the own-rule individual
power error obeys the fixed-grid bound `e + rank·(a + s + v/ζ)`, independently of `β`, action
variation and durations (`follows_I_error_of_subsingleton`, `isBehaviour_eq_one`,
`varies_under_one`). `Trial/Power/WideGridZeroBeta.lean`: grid and continuum values do not depend
on choices at terminal states (`gridV_congr_of_nonterminal`, `gridI_congr_of_nonterminal`,
`gridP_congr_of_nonterminal`, `wideI_congr_of_nonterminal`, `wideP_congr_of_nonterminal`), and at
`β = 0` both rules equal the uniform law (`follows_eq_uniformLaw`, `followsOn_eq_uniformLaw`,
`varies_under_const`). `Trial/Power/WideGridSharpCell.lean`: an explicit one-move one-cell model
with two density levels ratio `(N + 1)^2` (`density`, `high`, `low`, `variation`, `model_ok`,
`model_varies`, `model_keeps`, `follows`, `followsOn`). `Trial/Power/WideGridActionIndependent.lean`:
if the continuum and grid own-rule behaviours agree with one constant law wherever the model goes
on, there is no rule-change feedback and the fixed-behaviour estimates hold for every `β`:
long-term counts do not depend on choices at terminal states (`gridVL_congr_of_nonterminal`), the
individual and aggregate power errors satisfy `e + rank·(a + s + v/ζ)` independently of `β`
(`follows_I_error_of_constant_on_nonterminal`, `follows_P_error_of_constant_on_nonterminal`), and
the probability error is zero at near nonterminal states
(`follows_error_of_constant_on_nonterminal`).

**New on main (grid errors: a near-constant law, the long-term channel, a probability floor).**
`Trial/Power/WideGridNearConstant.lean`: a law constant everywhere is not needed — it suffices
that both own-rule behaviours agree off terminal states with one law `ψ` that is constant across
near pairs (`varies_under_nearConstant`, `follows_error_of_nearConstant`), and then the
fixed-grid bounds hold for every `β` with common per-move factor one:
`follows_I_error_of_nearConstant`, `follows_P_error_of_nearConstant`,
`follows_L_error_of_nearConstant`. `Trial/Power/WideGridLError.lean`: the long-term channel `L`
has the fixed-grid bound `e + rank (a + s + v/ζ + (b + v + 2t)/η)` when both behaviours are the
same constant law off terminal states (`follows_L_error_of_constant_on_nonterminal`,
`follows_L_error_of_constant_on_nonterminal_linear`) or when there is only one robot action
(`follows_L_error_of_subsingleton`), since grid and continuum long-term powers do not depend on
choices at terminal states (`gridL_congr_of_nonterminal`, `wideL_congr_of_nonterminal`).
`Trial/Power/WideGridProbabilityBand.lean`: on a two-action menu with probability floor `ρ`, an
odds-ratio bound `R` caps each probability ratio by `ratioCap ρ R` (`ratioCap`,
`upto_log_ratioCap`, `softRule_bool_odds_le`), so a positive floor strictly reduces the `2β` bit
bound. `Trial/Power/WideGridFeedComparison.lean`: if `β > 0` the general per-move factor `pace m`
is strictly larger than one (`one_lt_pace_of_pos`), and `feed 1` is strictly below `feed θ` from
horizon two whenever `θ > 1` and `e + D > 0` (`feed_one_le_feed_of_one_le`,
`feed_one_lt_feed_of_one_lt`, `feed_one_lt_feed_of_one_lt_of_two_le`).

*The size of the cells.* Let the logarithms of the data to base 2 have bounded slopes, let no
landing be further than `δ` from the point of its cell, and let states at a distance of at most `δ`
lead to such states. Then `a`, `s`, `v`, `b` and `t` are proportional to `δ` (`varies_of_dist`), and
so are the bounds if `e = 0`. So half as large cells halve the bound.

*Conditions.* Near states have the same rank, and the model ends at both or at none. A density that
is 0 at one point of a cell is 0 in the whole cell. If the edge of what a person can reach cuts
through a cell, the grid puts chance in a wrong place, and the error also depends on how much power
there is elsewhere (Section 7.4).

*In the example of the track* (`WideSteerError.lean`), let the logarithm of the error's density
change by at most `K` per unit of length. Then `I` on the grid differs from the formula above by at
most `2Kδ` bits for each move that is left (`steer_error`). For `K = 10`, so that the density halves
with each tenth of the track, 100 equal cells give an error of at most 0.1 bits for each move. In a
long play the error is about a quarter of the bound, if `p₀ ≤ 1` [by hand]: where the continuum has
the peak of the density, the grid has the mean over a cell around it.

**Hierarchies with a continuum at any level** (batch 129). Every hierarchy is one model
(`notes/hierarchy-metric.md`, Section 4). If some of its models have a continuum of states, a state
of this one model contains the places at all active levels. A landing is the new state of the finest
of them together with the outcome of the hand-overs, `next` keeps the places at the other levels,
and `Ψ_x` contains the probabilities of the hand-overs. So with compact spaces, continuous densities
and continuous probabilities of the hand-overs this section covers such hierarchies [by hand; no
file defines them in general].

*An example with two levels* (`WideVisit.lean`). A person drives along a closed track of the length
1, chooses a point of it and parks near this point. The error has a density with the greatest value
`G`. Then the finer model starts: the person walks along a second track, chooses a point of it and
ends near it. How exact the walk is depends on the place `z` of the car, and the greatest value of
its density is `G′(z)`. The car stays at `z` during the walk. Afterwards the person is back in the
car and can start the next trip. Let `q = p₀^(ζ−1) G^ζ`, and let `A` be the mean of
`p₀^(ζ−1) G′(z)^ζ` over all places `z`. Then with `n` trips left the count in the car is `C_n`, with
`C₀ = 1` and `C_{n+1} = 1 + q (1 + A C_n)`. On foot, with `n` trips left after the walk, it is
`1 + p₀^(ζ−1) G′(z)^ζ C_n` (`visits_count`).

* In the car the place of the car does not matter. On foot the person has more power at `z` than at
  `z′` exactly if `G′(z) > G′(z′)` (`visits_place`).
* Let the logarithms of both densities change by at most `K` per unit of length with the landing,
  and that of the walk by at most `K′` with the place of the car. If no point is further than `δ`
  from the point of its cell, the person's power on the grid is off by at most `(2K + K′) δ` bits
  for each landing that is left (`visits_error`). The part `K′ δ` stems from the car, which stands
  at the point of a cell on the grid and stays there during the walk.

### 7.6 How strongly the robot chooses if much lies ahead in any case

*Batch 148, 28 December 2026.* The soft rule of the published note is `π(a) ∝ (E_a V_L)^(−β/η)`. It
reads *ratios* of the numbers `E_a V_L`. This makes it independent of the unit in which power is
counted. But it has a price that shows as soon as plays are long.

Let an action matter only for today. Then `E_a V_L = c_a + W`. Here `c_a` is the lack of power that
comes from today, and `W` is the discounted lack that lies ahead in any case. The ratio of two
chances is `((c_b + W)/(c_a + W))^(β/η)`. The larger `W`, the closer it is to 1.

* **All chances are nearly equal.** If the numbers of all `n` actions lie between `W` and `W + s`,
  every chance is within a factor `e^(±β s/(η W))` of `1/n` (`softRule_near`, for decision rules
  `powerLaw_near` **[Lean]**). For `W → ∞` the robot chooses at random (`powerLaw_ahead`).
* *A long life* [by hand]. Let the lack be the same on every day, and let the discount rate be one
  in `T` days. Then today makes up the part `1/T` of the number. An action that doubles today's lack
  raises the number by the factor `1 + 1/T`. With `β/η = 10` and a rate of one in ten years, this
  action is only 0.3 percent less likely than the better one.
* *A play that ends.* Power counts what one can still do, so the lack is largest at the end. At the
  ramp of `notes/example-ramp.md` each further morning multiplies by at least 13 what a person can
  do. This is stronger than the discount, so the last mornings make up nearly the whole number. With
  six or more mornings to come, each of the four joint actions of the two robots has a chance
  between 0.24 and 0.26, also the one that blocks the ramp (`Ramp.Street.corner_careless`
  **[Lean]**). For one morning alone that chance is 0.066. In general, for a street with `S` errands
  and mornings of the length `D`, all four chances tend to 1/4 with the number of mornings if
  `S^(−η/ζ) < e^(−ω_r D)` (`.careless`, `.careless_in_the_end`).

So the metric may say which action is better, and a robot with a fixed `β` still takes the worse one
almost as often. This holds for whatever matters only for a short time, however much it matters
then.

**Which rules do not have this problem?** Not one that reads only the numbers `c_a`. Let a soft rule
have Luce's axiom. If neither a common factor (another unit) nor a common summand (what lies ahead
in any case) changes it, it gives all actions the same chance (`uniformForm_iff`; list of the axioms
in `notes/phase-b-decision-rules.md`). The versions side by side:

| rule | another unit | what lies ahead in any case |
|---|---|---|
| `π(a) ∝ c_a^(−β)`, the published note | no influence | weakens the choice |
| `π(a) ∝ e^(−β c_a)` | changes the choice: careless where people have much power | no influence |
| the least number, surely (`β → ∞`) | no influence | no influence |
| `π(a) ∝ e^(−β c_a/u)`, with the present lack `u` | no influence | no influence |

The last rule reads one more number: a lack `u` that stands for the present, for example the lack of
power right before the choice, if it went on. **It is the only soft rule with both properties**: for
at least three actions, the axioms (D2), (D3), (D4), (D5′), (D6) for each `u`, together with "a
common factor of all costs and of `u` changes nothing", hold exactly for `e^(−β c_a/u)` with some
`β ≥ 0` (`presentForm_iff` **[Lean]**, `Trial/Power/DecisionAhead.lean`). At the ramp, with 10 in
the place of `β/η`, it blocks the ramp with a chance between 0.010 and 0.015, for any number of
mornings [computed]. This much is proved: if the robots take turns, the chance is at most
`e^(−2.5) < 0.083`, for any number of mornings, since blocking the ramp costs at least two hours of
the present lack of power (`Ramp.Street.corner_careful`, `.corner_hours`,
`Trial/Power/RampHours.lean` **[Lean]**, batch 152). It has a price: every rule on which what lies
ahead in any case has no influence can be fooled by small relative errors of the numbers `c_a`, if
enough lies ahead (`Present.steady_uniform`, `Trial/Rules/HierErrors.lean` **[Lean]**, batch 153;
`notes/proposed-rule.md`, Section 9.11).

**On a hierarchy of models** (batch 149, `Trial/Rules/HierPresent.lean` **[Lean]**). Take the
present lack per unit of time, `u = 2^(−η P(s))`. Then `c_a/u` is a time: for so long the present
lack would have to go on to add up to `c_a`. So `β` is a rate. An action that costs as much more as
one hour of the present lack is less likely by the factor `e^(−β · 1 h)`. The number `P(s)` depends
on what the robot does now, so the rule is an equation for the behaviour. If every play ends:

* At least one behaviour fits. Exactly one of those that fit has in every situation the greatest
  `P(s)` among the choices that solve the equation there with the same later choices
  (`OpenHier.present_picked`).
* Of two solutions in a situation the one with more present power is also the more careful one: it
  has the smaller mean of `c_a` (`.present_order`). So the one that is picked is best in both
  respects.
* Let the present lack be at least `m`, whatever the robot does. Let it change by at most `K d` if
  the chances of the robot's present choice change by `d` (half the sum of the differences), and let
  the numbers `c_a` differ by at most `R`. If `β K R < 4 m²` in every situation, exactly one
  behaviour fits (`.present_exactly_one`). If what the robot does now does not change what people
  can do now, then `K = 0`, and this holds for every `β`. It is so at the ramp, where people expect
  what the robots usually do.
* There can be three (`Present.three_fit`). Let the robot stand in the way of a person or not. If it
  does, the person can do one thing instead of ten; `ζ = 1`, `η = 8`. For a suitable `β` the robot
  is in the way with a chance below 0.02, between 0.04 and 0.27, or above 0.37, and each of the
  three fits. A careless robot leaves the person little power now, and beside this large present
  lack a later loss seems small.

**Limits.** A limit on the chance of a harm keeps its strength in a long play, since a chance is not
added up with anything later. A limit on the loss of long-term power in bits weakens like the soft
rule: a loss that lasts only for a short time is a small part of a bit if much lies ahead
(`Present.bits_weak`, `Trial/Rules/HierBits.lean` **[Lean]**; `notes/proposed-rule.md`, Section
9.11, also for the same limit in units of the present lack).

## 8. What is open

* Infinitely many players. For landings that fill a continuum there is the metric, its limit theorem
  and a bound of the error on a grid (Section 7.5), also for a robot that follows its own rule and
  for places at several levels, but no characterisation by axioms in several rounds. What there is
  instead: given the metric of finite models, it is the only one that is a limit of those on ever
  finer grids. The bound does not cover densities that are 0 in a part of a cell. The durations are
  fixed there, and the rule whose value counts the present stay is left out (its predicates are
  defined in `Trial/Power/WideMoveStruct.lean`; the zero-duration case reduces to the treated
  rule). That a hierarchy with a
  continuum at some of its levels is a model of this kind is shown by an example only.
  Durations with any law and plays that may never end are covered (Section 2). Which axioms are
  needed is settled where every play ends (Section 6); whether each of them is still needed if the
  limits of cut plays are asked as well is open, since a rival formula need not have such limits.
* Models that are uncertain among several (Section 7.2): infinitely many models beyond a belief
  supported on a finite set — the countable case is done (Bayes update, time rule for `η ≠ 0` and
  `η = 0`, model-dependent discounts, and the summability obstructions); on a general measurable
  model space the Bayes update (`UncertainMeasure`), the integral level and weighted distance
  (`UncertainMeasureMetric`), the atomic bridge (`UncertainAtomicMeasure`), integrability
  counterexamples (`UncertainMeasureCounterexample`), the aggregate time rule
  (`UncertainAggregateMeasure`), its posterior and model-discount forms (`UncertainPosteriorTime`,
  `UncertainMeasureModelDiscount`, `UncertainAtomicTimeRule`) and the failure without integrability
  (`UncertainMeasureSharpness`) are on main; and the rule on a
  hierarchy: the model-dependent discounts lift (`UncertainHierarchyModelDiscount`), the
  factorized `TimeRule` has a unique fixed point for any finite state space (`UncertainTimeRuleFixedPoint`),
  the mean-discount step from counts fails for a correlated wait and landing
  (`UncertainCorrelatedWait`), and it follows from the counts when the wait and the next situation
  are independent (`UncertainIndependentWait`, `UncertainIndependentHierarchy`,
  `UncertainIndependentWaitCap`); the count step also gives it when the discount is constant on
  the joint support (`UncertainDegenerateWait`), the situation-only rule holds at an off-edge
  observation iff the wait discount and the continuation powerlessness are uncorrelated
  (`UncertainRandomWaitObserved`), independent waits aggregate to the integral rule
  (`UncertainAggregateRandom`), and a non-factorized correlated rule has a unique fixed point
  (`UncertainGeneralizedFixedPoint`).
* Where plays may go on for ever: which of several consistent policies the robot's rule is to mean,
  and what the robot is to do where there is none (Section 7.1).
* Births and deaths, beyond Section 6: at one moment and over time, lists of axioms leave exactly
  one version each, and over time they do so for every metric of one moment in which a common gain
  counts in full, and with a critical level for all exponents. The powers in the counterexamples are
  given, not computed from goals. In the metric of Section 6 every player counts in every situation
  of a hierarchy and for the same number of humans, so a group that grows or shrinks has to be split
  into several players; `countedLow` of batch 122 takes numbers that depend on the situation, but
  the lists of axioms are not proved for it. `Trial/Power/BirthsCountedAgg.lean` proves the
  aggregate-power lists for situation-dependent effective weights `w s h u`: with one profile
  function common to all evaluations and situations the axioms hold exactly for a sum with one
  exponent `ξ` (`Counted.axioms_iff`), the number-list version for a divisor of the total weight
  (`Counted.numbersAxioms_iff`), and with divisor one `countedLow` is `2 ^ (−η P)` of this profile
  power (`Counted.countedLow_eq_lowOf_openHierPower`). `Trial/Power/BirthsCountedMean.lean`
  lifts the mean list `Births.mean_iff` to situation-dependent weights (`meanAxioms_iff`: one
  `ξ > 0`, the weighted sum divided by `∑ h, w s h u`), with the bridge
  `countedLow_eq_lowOf_openHierMean`; `BirthsCountedLevel.lean` lifts the critical-level list
  (`levelAxioms_iff`, bridging to `OpenHier.countingLevel`); `BirthsCountedDemands.lean` treats the
  divisor `N ^ θ` (`countedLow_eq_lowOf_openHierDividedPower`,
  `countedLow_eq_lowOf_openHierPowerDivisor`) and the five-axiom ranking family
  (`powerFamilyAxioms_iff`); and `BirthsCountedTime.lean` shows that over time
  evaluation-independence holds exactly when every normalised weight `w s h u / n s u` is
  independent of the evaluation `s` (`lowFrom_evalIndependent_iff_normalized`). `BirthsCountedTimeDivisor.lean`: with a
  divisor `n s u = d (∑ h, w s h u)` of the total weight and evaluation-independent raw weights
  the axioms CutOwn and SameOrder hold (`cutOwn_and_sameOrder_of_totalWeightDivisor`), while a
  four-state fork with `n = 4` at one situation and `1` elsewhere breaks SameOrder
  (`not_sameOrder_forkDivisor`) and is no function of the total weight
  (`forkDivisor_not_totalWeightDivisor`); `BirthsCountedAggTime.lean` characterises
  evaluation-independence for an arbitrary present aggregate and the divided aggregate
  (`lowFrom_divided_evalIndependent_iff_divNormalized`); `BirthsCountedExtension.lean` adds a
  zero-weight dead coordinate without changing the values (`absentInvariance_of_divisor_eq`) and
  shows the birth/death axiom `dummyInvariance` fails for this extension
  (`dead_zero_weight_divisor_counterexample`, `not_dummyInvariance_unit`).
  `BirthsCountedScaled.lean`: `CutOwn` and `SameOrder` hold also when the normalised coefficients
  are `a s * b h u` with `a s > 0` and `b` independent of the evaluation
  (`cutOwn_and_sameOrder_of_evalScaled`; corollary for a divisor `f s * n₀ u`,
  `cutOwn_and_sameOrder_of_separatedDivisor`), which is strictly weaker than
  evaluation-independence (`not_lowFrom_evalIndependent_evalOnlyDivisor`).
  `BirthsCountedMeanDivisor.lean`: the mean list holds for a total-weight divisor
  (`meanAxioms_power_totalWeightDivisor`) and fails for the four-situation fork divisor
  (`not_meanAxioms_power_fixed_forkDivisor`). `BirthsCountedExtensionDivisor.lean`: on the
  edge-only flow, the zero-weight extension keeps its value at `s` for all profiles exactly when
  the divisor agrees at `s` or every old weight at `s` is zero (`dummyInvarianceStays_iff`; fixed
  profile `lowAt_stays_extend_iff_divisor_eq_of_pos`), and for an arbitrary flow agreement of the
  divisor on every reachable situation suffices (`dummyInvariance_of_divisor_eq_on_reach`).
  `BirthsCountedDivisorScale.lean`: multiplying the divisor by a positive factor `c s` read only
  at the evaluation leaves `CutOwn` and `SameOrder` unchanged in both directions
  (`cutOwn_and_sameOrder_scaleDivisor_iff`, and `cutOwn_and_sameOrder_totalWeight_evalFactor_iff`
  for `c s * d (∑ h, w s h u)`), with the exact scaling laws for counted sums and long-term
  values; the fork divisor is not such a scaling (`forkDivisor_not_evalOnlyScale_unitDivisor`).
  `BirthsCountedComparison.lean`: comparison of counted lacks with different weights and divisors
  is cross-multiplication of numerators (`present_le_iff_cross_mul`, `countedLow_le_iff_cross_mul`,
  `lowAt_le_lowAt_of_cross_mul_on_reach`). `BirthsCountedLifeVerdicts.lean`: adding a human of
  effective weight `a s u` with its own divisor `n'` keeps the absent, dead and unborn verdicts
  when `a` vanishes and the divisor agrees on every reachable situation
  (`absent_dead_unborn_of_reachable_zero_divisor_eq`), with an exact edge criterion
  (`lowAt_edge_extendWeight_iff`). `BirthsCountedSeenDeath.lean`: the population form of
  `countedLow` with a divisor, its bridge to the seen table (`populationPresent_one_eq_seen`,
  `populationLowAt_one_eq_seen`) and the `deathSame` line with an evaluation-only scaled divisor
  (`populationLowAt_deathSame_of_table`). The
  general over-time list with a varying divisor is partly settled below.

**New on main.** `Trial/Power/BirthsCountedDummyClassification.lean`: exact dummy-invariance
classification (`dummyInvariance_iff`: for nonnegative weights and positive divisors, the extension
preserves every long-term value iff at every `s, u` either `n' s u = n s u` or all old weights
`w s h u` vanish), so for positive weights and `Nonempty H` `n' = n` pointwise
(`dummyInvariance_iff_divisor_eq_of_pos`), the reachable-pair condition is necessary as well as
sufficient (`dummyInvariance_iff_on_reach`), and over all evaluation-independent positive weights
the axiom holds exactly when `n' = n` (`forall_evalIndependent_dummyInvariance_iff`).
`Trial/Power/BirthsCountedLifeClassification.lean`: absent invariance is equivalent to
`CompatibleAt`: the added weight is zero and either the divisors agree or all old weights vanish at
every pair where neither situation is newly alive (`absentInvariance_iff_compatibleAt`); with
positive old weights and zero added weight this is literal divisor equality
(`absentInvariance_zeroWeight_pos_iff_divisor_eq`), a situation-only factor `d u` must be `1`
everywhere (`absentInvariance_zeroWeight_situationOnly_iff`), and the same local condition suffices
for dead and unborn invariance (`deadInvariance_of_compatibleAt`, `unbornInvariance_of_compatibleAt`);
`fork_zeroWeight_value_ne` is a zero-weight counterexample. `Trial/Power/BirthsCountedDivisorClassification.lean`:
separated divisors `n s u = c s · d u` satisfy `CutOwn` and `SameOrder` uniformly in all positive
evaluation-independent weights (`cutOwn_and_sameOrder_of_separated_evalIndependent`); `SameOrder`
depends only on off-diagonal entries (`sameOrder_offDiagonal_iff`), so off-diagonal separability
suffices (`sameOrder_of_offDiagonalSeparated_evalIndependent`), and `diagonalDivisor` is not
separated yet satisfies `SameOrder` (`sameOrder_diagonalDivisor_evalIndependent`,
`lowAt_stays_diagonalDivisor_before_ne_unit`) while the fork divisor fails `CutOwn`
(`not_cutOwn_forkDivisor`). `Trial/Power/BirthsCountedAggTimeDivisor.lean`: the over-time
aggregate recursion with a situated divisor (`lowFrom_dividedSituated`,
`lowFrom_dividedSituated_evalIndependent_iff_normalized`, `lowFrom_eq_iff_divisor_eq`), its scaling
laws (`longPowerFrom_scaleDivisor`, `longPowerAt_scaleDivisor`, `longPowerFrom_separatedDivisor`)
and an example where a situation-only scaling changes the recursion while the present value at
`now` is unchanged (`situationOnly_scaling_changes_recursion_not_present_now`). The `CutOwn`
classification for positive divisors and the varying-divisor `deathSame` classification are settled
below; the diagonal example shows separation is not necessary for `SameOrder`.

**New on main.** `Trial/Power/BirthsCountedSeenDeathVarying.lean`: for every pointwise positive
divisor family `n : (S : Type) → S → S → ℝ` (varying arbitrarily in both situations),
`populationDeathSame_iff_table_of_positive` gives `PopulationDeathSame p c n ↔ c (true, false) = 1 ∧
c (false, true) = c (false, false)` under `0 ≤ c` and `c (true, true) = 1`; the table identities
suffice for an arbitrary common divisor (`populationDeathSame_of_table_arbitraryDivisor`), while a
zero divisor makes `present` zero (`populationPresent_zeroDivisor`,
`populationDeathSame_zeroDivisor`, `zeroDivisor_deathSame_despite_bad_table`).
`Trial/Power/BirthsCountedGeneralWeight.lean`: evaluation-proportional weights
`EvalProportional` (`w s h u = a s · w₀ h u`) keep `CutOwn` and `SameOrder` for separated divisors
and power-of-total-weight divisors (`cutOwn_and_sameOrder_of_separated_evalProportional`,
`cutOwn_and_sameOrder_totalWeight_rpow_evalProportional`), both axioms depend only on the normalized
weights (`cutOwn_congr_normalized`, `sameOrder_congr_normalized`) and weight-dependent
counterexamples show the hypothesis cannot be dropped (`forkWeight`,
`totalWeightDivisor_generalWeight_counterexample`). `Trial/Power/BirthsCountedCutOwnClassification.lean`:
for a positive divisor on a situation type with a third state distinct from any two, `CutOwn` for
the unit weight and `onePar` forces every chain minor `n r t · n t u = n r u · n t t`
(`cutOwn_tripleFlow_cross`) and hence a separated divisor (`diagonal_minor_of_tripleCross`,
`separatedDivisor_of_tripleCross`), the converse of `cutOwn_and_sameOrder_of_separated_evalIndependent`.
`Trial/Power/BirthsCountedDiagonalCut.lean`: `nowDiagonalDivisor` satisfies `SameOrder` for
evaluation-independent weights but not `CutOwn` (`sameOrder_but_not_cutOwn_nowDiagonalDivisor`).
* What a person can reach while others act (Section 7.3): whole plays of more than three sides
  (three are settled: a greatest independent guarantee exists, no saddle value holds in general,
  and the vote example lifts to whole plays); infinitely many options beyond finite or compact
  option spaces; plays that need not end beyond the discounted finite-state game and the attractor
  of a reachability arena. Part on main: `OthersManyPlay`, `OthersInfiniteOptionsMany`,
  `OthersManyInfiniteReach`, `OthersManyVotePlay`, safety games (`OthersInfiniteSafety`),
  total reward with absorption (`OthersAbsorbingTotalReward`), discounted limits
  (`OthersDiscountedLimit`), one-player Büchi (`OthersOnePlayerBuchi`) and a discounted mean-payoff
  arena (`OthersMeanPayoff`), four-sided all-agree, ternary and majority tables and dummy-side
  invariance (`OthersFourSides`, `OthersTernarySides`, `OthersMajority`, `OthersDummySides`),
  four-voter whole plays (`OthersFourVotePlay`, `OthersFourVoteAtOnce`), the general-`k`
  correlated value and independent dual (`OthersCorrelatedMany`), the pure-profile vertex
  principle (`OthersIndependentVertex`), general parity tables (`OthersParityTables`), arbitrary
  dummy sides (`OthersGeneralDummy`), `k`-voter majority forcing (`OthersVoteMajorityK`), the
  finite-orbit energy criterion (`OthersEnergyGames`), the general-`k` all-agree guarantee and
  dual (`OthersManySides`) and a two-state mean-payoff arena (`OthersTwoStateMeanPayoff`); further
  on main: potential certificates and one-player mean-payoff and energy criteria
  (`OthersPotentialMeanPayoff`, `OthersOnePlayerMeanPayoff`, `OthersOnePlayerEnergy`,
  `OthersProfileEnergy`, `OthersEnergyPotential`), history-dependent Cesàro limits
  (`OthersHistoryMeanPayoff`) and finite-horizon backward induction
  (`OthersFiniteHorizonMeanPayoff`). Further on main: mean-payoff determinacy when all simple
  cycles have the same mean (`OthersUniformCycleMean`) or in successor-independent arenas
  (`OthersRewardOnlyMeanPayoff`), finite memoryless enumeration and the two-state check
  (`OthersMemorylessMeanPayoff`, `OthersTwoStateFiniteEnumeration`), and energy safety against
  arbitrary history-dependent Min responses for a fixed memoryless Max strategy
  (`OthersHistoryEnergy`). General two-player mean-payoff determinacy without given potentials is
  now on main (`OthersMeanPayoffDeterminacy`: `maxMinValue_eq_minMaxValue`), through frozen
  vanishing-discount greedy strategies (`OthersDiscountedSaddle`, `OthersVanishingDiscount`), with
  the one-exceptional-state and irrelevant-opponent subclasses (`OthersOneExceptionalMeanPayoff`,
  `OthersIrrelevantOpponentMeanPayoff`). Also on main: one-sided path potentials and closed-walk
  certificates (`OthersPathPotential`), the joint optimal profile corollary (`OthersJointProfile`),
  the certificate-domain audit (`OthersPotentialDomainAudit`), restricted arenas
  (`OthersRestrictedArena`) and the compatible negative cycle lemma (`OthersHistoryOptimality`).
  One-sided optimality against arbitrary history-dependent opponents is now on main
  (`OthersMeanPayoffHistoryOptimality`, `OthersClosedWalkOptimality`, `OthersFixedReachable`,
  `OthersCesaroDual`, `OthersReachableDomainAudit`), global potentials on constant-value arenas,
  gauge invariance and per-start reachable-domain certificates (`OthersUniformPotential`,
  `OthersGaugePotential`, `OthersReachablePathPotential`, `OthersLocalReachablePotentials`,
  `OthersGlobalCertificateCharacterization`, `OthersOneSidedCertificateCharacterization`,
  `OthersValueTightGlobal`, `OthersValueTightSemantics`), and
  the two-player energy game is determined
  with memoryless strategies (`OthersEnergyHistoryDeterminacy`, `OthersEnergyHistoryMax`,
  `OthersEnergyPotentialHistory`, `OthersHistoryStrategySemantics`); further on main:
  one-controller arbitrary finite arenas
  (`OthersOneControllerMeanPayoff`, `OthersOneOwnerMeanPayoff`), the two-state cycle-mean formula
  (`OthersTwoStateGeneral`) and the discounted periodic limits (`OthersDiscountedDeterminacy`), and
  finite memoryless determinacy for every two-state arena with arbitrary transitions and rewards
  (`OthersTwoStateDeterminacy`, `OthersBlockSaddle`, `OthersTwoStateExamples`).
* A model that is only roughly right (Section 7.4): for moves of equal length and `β > η (1 + β)`,
  the least bounds over several moves if the robot has only a few actions (for the mean of one move
  the least factor is known, `RoughFewActions.lean`); a model in which the robot has other actions
  than in the world; the least bounds for missing waypoints and misplaced chance if the robot
  follows the soft rule: on main refined transfer recurrences strictly improve `ruleBound` at one
  move for `β > 0` (`RoughTightRecurrence`), a one-sided recurrence covers zero direct `VL` error
  (`RoughMissingSoft`), and the `β = 0` least bounds `n b/ζ` and `n b/min(ζ,1)` are proved
  (`RoughZeroBetaMissing`, `RoughSoftMissingZeroBeta`); the refined recurrences are strictly below
  `ruleBound` at every positive horizon (`RoughRecurrenceStrict`), the one-sided recurrence is
  sharper from two moves (`RoughRecurrenceCompare`), the refined bound is valid but not least at
  two moves (`RoughRecurrenceGap`), on one-action hierarchies the soft bounds equal the fixed-model
  least bounds (`RoughUnitSoftBounds`), and the `2β` uniform soft-rule constant and additive policy
  error `1 − 2^(−E)` are exact (`RoughSoftRuleSharp`, `RoughSoftPolicyBounds`); the general-least
  recurrence remains open.
* The robot's rule is not part of the list (`notes/phase-b-decision-rules.md`,
  `notes/constrained-rules.md`).
