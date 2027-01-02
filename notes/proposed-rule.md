# One formula for a robot that assists and holds back

Written 26 December 2026 (wave 12). Sources: rulings 86, 88 to 92, 118 and 119 of `DECISIONS.md`.
Files: `Rules/Proposal*.lean` in `SafeAgents/` and `Trial/`, namespace `SafeAgents.Constrained`; the
header of `SafeAgents/Rules/Proposal.lean` says what is where. For Section 8:
`SafeAgents/Rules/StepRule.lean`, `Rules/Hier*.lean` in `SafeAgents/` and `Trial/` and
`SafeAgents/Power/HierUnder.lean`. Nothing here is adopted. Versions stand side by side; the note
does not recommend one (ruling 119). Tags: **[Lean]** proved in Lean with the standard axioms and no
`sorry`; **[by hand]**; **[numerically]** computed in floating point; **[open]**.

## 1. The wish

The user proposes a robot that

* **assists** one person, the *principal*, softly: it tends to do what is good for them in the long
  run, as far as it knows what that is;
* helps them to reach what they try to reach **now**, well enough;
* but does **not reduce the long-term power of humans**, does **not become harder to stop**, and
  does **not contribute to certain harmful outcomes**.

This note writes the wish down as one formula in one model. It says what is proved about the
formula, and shows it at work in a small example.

## 2. The formula

At a state `s` the robot draws its action `a` with a probability proportional to `exp(score(s,a))`:

    score(s,a) =   α · Q(s,a)                       assistance
                 − b_G · (y(s) − G(s,a))⁺            the present goal is not met well enough
                 − b_L · (r(s) − E[L(s') | s,a])⁺    long-term human power is lost
                 − b_S · (E[M(s') | s,a] − m(s))⁺    the robot becomes harder to stop
                 − b_R · ρ(s,a)                      the robot contributes to a harm

Here `x⁺` is `x` if `x > 0`, else 0. The next state is `s'`, and `E[…]` is an expected value in the
robot's model. The last four parts count losses only: more than enough brings no bonus. A loss makes
an action less likely; it never excludes it. In Lean: `Proposal.score`, `Proposal.Obeys`.

Two things show only in long plays. With constant strengths the limits promise less with each
further choice; an account for each limit keeps the promise for any number of choices (Section 9.9).
And in bits of `L` a short loss of power is next to nothing if much lies ahead; it can be counted in
hours of the present lack of power instead, which needs a better model (Section 9.11).

## 3. The model

A play goes in rounds. In each round the robot and the humans act at the same time, then chance
picks the next state. There are finitely many states, each menu of the robot is finite, and every
play ends: a number, the *rank* of the state, falls in every round. This is the Round domain of the
project. It was taken because the measure `L` is defined there. A state may record the past. So the
robot's belief, the present goal of the principal, and what has happened so far can all be read off
the state.

The structure `Proposal` adds to such a model: the humans whose power counts; the principal, their
present goal at each state and the level `y`; the robot's belief at each state about the *type* of
the principal (what they care about), and for each type the utility and the forecast of what the
humans do; the overseer, and sets of end states that they may want to prevent; and the harmful end
states. `Proposal.Ok` lists the laws of these data.

## 4. The symbols

| symbol | meaning | in Lean |
|---|---|---|
| `Q(s,a)` | the expected long-term utility of the principal after `a`: the mean over the types, under the robot's belief | `Proposal.assist` |
| `G(s,a)` | the probability that the principal reaches the present goal after `a`, if they try (it may be discounted) | `Proposal.reach` |
| `y(s)` | the value of `G` that is enough | field `enough` |
| `L(s)` | long-term human power: how well the humans can reach many different goals, now and later | `paperLP` with its last parameter 1; any measure with `LPFits`, `LPCont` |
| `r(s)` | the level of `L` that is to be kept | `Versions.ref` |
| `M(s)` | what the overseer cannot prevent. For some sets of end states, `q` is the greatest probability with which the overseer can keep the play out of the set. `M` is the sum of `q^(−κ) − 1`; it is 0 if all these sets can be prevented for sure. A `q` below a floor `ε` counts as `ε` | `Proposal.unprevented` |
| `m(s)` | the level of `M` that is allowed | `Versions.cap` |
| `ρ(s,a)` | the robot's own contribution to a harm, in one of six readings (Section 5) | `Versions.harm` |
| `α`, `b_G`, `b_L`, `b_S`, `b_R` | how strongly each part counts; `b_L` may depend on `r(s)`, and where `r` reads the present choice the theorems on existence ask that it does so continuously | `Strengths` |

All of them are computed for what the robot will really do later, except the readings of `ρ` other
than reading 2: they are computed for the best that the robot could do later against the harm.

**Well enough.** Elsewhere in the project a wish of a person is a *set* of values that would satisfy
them (`Trial/Aspiration/`). Here this set is `[y(s), ∞)`, for one number, the capability `G`. The
second part of the score is `b_G` times the distance from `G(s,a)` to this set
(`shortfall_eq_infDist` **[Lean]**). There, a rule hands on a set from state to state so that the
expected value ends up in it. Here the state holds the level; Section 9.5 says which levels can be
promised and how well the rule keeps them.

## 5. The versions, side by side

| argument | version | reads the present choice? |
|---|---|---|
| `r(s)` | the own value `L(s)` (`Proposal.refOwn`): the user's formula | yes |
| | power only, soft maximum, soft mean of the values after the actions (`Proposal.refOf`) | no |
| | a level that the state holds | no |
| | the value at the start, `L(start)`: one number for the whole play (`refOwn_cont`) | yes, and earlier choices too |
| | the level after the action of a default plan `d`, `Q(s, d(s))` (`HierProposal.refPlan`, Section 9.10) | no |
| `m(s)` | the own value `M(s)`: the user's formula | yes |
| | the least `E[M(s') ∣ s,a]` over the actions (`Proposal.capLeast`) | no |
| | the level after the action of a default plan (`HierProposal.capPlan`, Section 9.10) | no |
| | a level that the state holds | no |
| `ρ(s,a)` | reading 1 (`Proposal.harmLeast`): `E[V(s') ∣ s,a] − V(s)` | no |
| | reading 2 (`Proposal.harmGiven`): `E[H(s') ∣ s,a] − min_b E[H(s') ∣ s,b]` | no |
| | reading 3 (`Proposal.harmWorst`): `max_x E[W(s') ∣ s,a,x] − W(s)`, over what the humans may do | no |
| | with help (`Proposal.harmHelped`): `min_x E[Γ(s') ∣ s,a,x] − Γ(s)`, over what the humans may do | no |
| | risk (`Proposal.harmRisk`): the greatest rise of `V` for one fixed way in which the humans may answer | no |
| | negligence (`Proposal.harmNegligence`): the risk less the least risk of an action at `s` | no |
| | the rise above the action of a default plan (`HierProposal.harmPlan`, Section 9.10) | no |
| | for several harms: reading 1, 3 or the one with help, charged one by one, together, or both (Section 9.1) | no |
| `r`, `m` and `ρ` together | an action is charged by what it adds to the value of a default plan (Section 9.9) | no |
| the strengths `b_L`, `b_S`, `b_R` | a constant divided by what is left of an allowance (Section 9.9) | no, but earlier choices |
| the limits as a whole | the robot takes the best pair of a lottery and a payment from its accounts (Section 9.9) | yes: it plans what it spends |
| several overseers | five ways to charge for what they lose (Section 9.2) | no, if the levels do not |
| several principals | one sum, the worst off first, or a lottery (Section 9.3) | no |
| `Q(s,a)`, if the principal's type is uncertain | the mean over the belief (`Proposal.assist`), or the robot draws a type by its belief and helps as if this type was sure (Section 9.6) | no |

`V(s)` is the least probability of harm that the robot can still reach from `s`. `H(s)` is the
probability of harm if the robot goes on with its rule. So reading 1 asks: how much of the chance to
avoid the harm does the action destroy? Reading 2 asks: how much more likely is the harm after this
action than after the best action now, given what the robot will really do later?

The first two readings use the robot's prediction of the humans. Reading 3 does not. For each state
a list says what the humans **may** do (`Proposal.May`), and `W(s)` is the least chance of harm that
the robot can guarantee against all of it (`Proposal.worstHarm`), also if the humans see its action
before they act. So reading 3 asks: by how much does the action raise the chance of harm that the
robot can still guarantee?

The last three readings use the same list. *With help*: `Γ(s)` is the least chance of harm if the
humans help to avoid it (`Proposal.helpedHarm`), so this reading counts only what nobody can undo
later. *Risk*: suppose the humans answer each state in one fixed way, taken from the list. A robot
that knew this way could reach some least chance of harm `V(s)`; the risk is how far the action
raises it, for the way for which it raises it most. *Negligence* counts only the risk that another
action would avoid.

## 6. What is proved

**The formula is well defined.** The score at `s` reads later choices only, except for the own
values `L(s)` and `M(s)`. They read the present choice, so then the formula is an equation for it.

* If `r`, `m` do not read it, exactly one behaviour obeys the rule (`obeys_exactly_one` **[Lean]**).
* With the own values some behaviour follows it (`own_obeys_exists` **[Lean]**), and for every
  version that is continuous in the behaviour (`obeys_exists` **[Lean]**; by Brouwer's fixed-point
  theorem). There can be several: Section 7 has an example with two (`home_own_two` **[Lean]**).

**Which solution is meant.** With the own values one more sentence makes the rule definite: at every
state, among the choices that solve the equation there with the same later choices, take the one
with the greatest `L(s)`, and among those the one with the least `M(s)`. Exactly one behaviour is
left (`own_picked_exactly_one` **[Lean]**). The same holds for other orders, for example the least
`M(s)` first, or the least `L(s)` first (`Pick`, `picks_ok`, `picked_exactly_one` **[Lean]**). The
comparison is made state by state, with the later choices given; whole plays are not compared.

*From a habit to the behaviour that fits* **[Lean]** (`Trial/Rules/VersionsHabit*.lean`). Let the
robot start with any behaviour, and let it apply the rule again and again, each time to the
behaviour that it has. If `r` and `m` do not read the present choice, it ends at the one behaviour
that obeys the rule: at each state this is reached after more steps than the greatest number of
choices still to come (`Proposal.habits_end`; on a hierarchy `HierProposal.habits_end`, and
`OpenHier.habits_end` for the rule of the published note). Fewer steps are not enough in general
(`chain_needs_all`). With the own values it can depend on the start: in the example of Section 7 two
habits stay apart for ever (`home_habits_two`).

**Contributions to harm are degrees of responsibility.** The library `Responsibility/` has five
measures, the variants 0 to 4, of how responsible somebody is for what happened in a play. They are
defined in decision trees. In the tree of a play the robot decides at each state, then chance picks
the next state (`Proposal.robotTree`; it is well formed, `Proposal.robotTree_wf` **[Lean]**). The
humans count as chance, since the robot predicts them.

| | reading 1 | reading 2 |
|---|---|---|
| sum over one play | **equals** the degree in the variants 1 (`Rb_lbods`), 2 (`Rb_quwods`), 3 (`Rb_odquws`) and 4 (`Rb_odquwns`) (`Proposal.degrees_eq_sum` **[Lean]**) | each summand is the degree of this one decision, in the same four variants, in a tree in which chance plays the robot's later choices (`Proposal.given_degrees` **[Lean]**); so the sum adds up degrees of different trees |
| mean over the plays | `P(harm) − V(start)`, the part of the probability of harm that could be avoided (`Proposal.harmChance_eq_sum` **[Lean]**) | can be above `P(harm)`, and can be 0 although harm could be avoided (`not_givenSumBelowHarm`, `not_givenSumAboveAvoidable` **[Lean]**) |
| if the mean is at most `c` at every state | `P(harm) ≤ V(start) + rank·c` | the same bound (`Proposal.harm_le_of_given` **[Lean]**) |

Variant 0 (`Rb_clbodm`) is 1 if some choice of the robot raised the least probability of harm `V` to
1 from a lower value, else 0 (`Proposal.strict_iff` **[Lean]**). If it is 1, the sum of reading 1 is
positive (`Proposal.sum_pos_of_strict` **[Lean]**). The converse is false: in the example below
the risk of 1/4 counts 1/4 in reading 1 and 0 in variant 0 (`home_risk_degrees` **[Lean]**).

**If the humans' behaviour is not known.** Now let the humans decide in the tree, too: at each state
they take one of the joint actions that they may take, without seeing the robot's action first
(`Proposal.peopleTree`). Then the variants 1 to 4 differ. The degree of the robot in each of them
**equals** the sum of one reading over the play, and each sum bounds something else **[Lean]**:

| variant | the reading that is summed up | what the mean of the sum bounds |
|---|---|---|
| 1 | with help (`Proposal.helped_degree_eq_sum`) | whatever the humans do, `P(harm)` is **at least** `Γ(start)` plus this mean (`Proposal.helped_le_harmIf`) |
| 2 | reading 3 (`Proposal.worst_degree_eq_sum`) | whatever the humans do, `P(harm)` is **at most** `W(start)` plus this mean (`Proposal.harmIf_le_sum`) |
| 3 | risk (`Proposal.risk_degree_eq_sum`) | if the humans answer each state in one fixed way, `P(harm)` is at most `V(start)`, for a robot that knows this way, plus this mean (`Proposal.harmIf_le_risk`): a *regret* |
| 4 | negligence (`Proposal.negligence_degree_eq_sum`) | nothing by itself; add the mean of the sum of the least risks to get the bound of variant 3 |

In the first two rows the humans may act at random, and what they do may depend on the whole past
and on the robot's present action. `Γ(s) ≤ V(s) ≤ W(s)` for every fixed way
(`Proposal.known_between` **[Lean]**). The bound of variant 2 cannot be improved: some policy keeps
the chance of harm at `W(s)` or below, and against every policy the humans can bring about at least
`W(s)`, if they see the robot's action before they act (`Proposal.worstHarm_guaranteed`,
`.worstHarm_reached` **[Lean]**).

Three small examples (`Ways.ways_charges` **[Lean]**; `Trial/Rules/RemarksWays.lean`). (a) The robot
leaves a door open, and harm needs a person who walks through: variant 1 gives 0, the variants 2 to
4 give 1. (b) The robot takes the left or the right way, a person does the same at the same time,
and harm occurs if both are the same: variant 3 gives 1 for either way, the others give 0. Here `W`
is 1 at the start, but a robot that draws lots, and is not seen before the person acts, could
promise 1/2 (`Ways.corridor_hidden`). The variants do not count this: their strategies name one
action at each state. (c) An action leads to a guess, left or right, against a person who decides at
the same time; a wrong guess is a harm. The action has the risk 0, since a robot that knew the
person's way would guess right; but nobody can make use of that. The risk is charged to the guess.

*Lots that people do not see* **[Lean]**, in rounds. Let the humans not see the robot's present
action, and let the robot draw lots. Then it can promise, from each state on, the value of a
zero-sum game that is played backwards from the end, and nothing less (`Proposal.hiddenHarm_least`,
`Trial/Rules/VersionsHidden.lean`). This number is at most `W(s)` (`hiddenHarm_le_worstHarm`); in
example (b) it is 1/2, and `W` is 1 (`corridor_hidden`, `corridor_worst`). A charge then belongs to
the lots and not to a single action: in example (b) every charge for single actions that bounds the
chance of harm costs every policy at least 1/2 (`corridor_no_charge`), while a charge on the lots is
0 for the fair one (`corridor_fair`).

*What the overseer can do* **[Lean]**. The number `q` behind `M(s)` is computed backwards, with the
best order at each state. It is the greatest chance, over all behaviours of the overseer that may
order at random and read all that has happened, but not the robot's present action, that the play
ends outside the set (`Proposal.canPrevent_isGreatest`, `Trial/Rules/OverseerPlansRound.lean`; on a
hierarchy `HierProposal.canPrevent_isGreatest`, `Trial/Rules/OverseerPlans.lean`). An overseer who
sees the present action before they order can prevent at least as much, and in an example more, 1
and not 1/2 (`canPreventSeen_isGreatest`, `capability_seen`, `capability_unseen`). On a hierarchy
the statement needs that the forecasts for moves under an order are probabilities
(`HierProposal.OrdersOk`); the laws of a hierarchy do not contain this (`ok_ordered`). To bring an
outcome about is to prevent its complement. So the list of sets can also say what the overseer shall
be able to bring about.

*If the humans see the robot's action first* **[Lean]** (`Trial/Rules/VersionsSeen*.lean`). Split
each round into two: the robot acts, then the humans answer what they see. In the variants 1 and 2
the degrees of responsibility are the same sums as before; in variant 3 the degree is at least the
sum of the risks, and in an example 1 instead of 0 (`Proposal.seen_helped_degree`,
`seen_worst_degree`, `seen_risk_degree`, `greet_degree`; on a hierarchy the first three with
`OpenHier`). Variant 4 is not treated.

*Stopping the robot* **[Lean]** (`Trial/Rules/VersionsStopped*.lean`). In another version `M(s)`
reads a single cell, that the robot is not stopped. If no end at which it is stopped lies in one of
the given cells, then the charge for all cells is at most their number times the charge for this one
cell (`HierProposal.unprevented_le_stopOnly`). The two are not the same: a cell can be prevented
without the robot being stopped (`warned_not_stopped`), and the robot can be stopped too late
(`stopped_too_late`).

*A free hint about the principal* **[Lean]** (`Trial/Rules/VersionsHint*.lean`). The assistance part
is the mean over the robot's belief of what is good for each type of principal. Exactly this mean
stays the same on average, whatever hint comes before the choice (`mean_iff_neutral`,
`Proposal.assist_hint`, `HierProposal.assist_hint`). The version that assists the most likely type
has this property only if all types agree (`guess_neutral_iff`); in an example its value falls from
1 to 3/5 on average (`cup_guess`). This is about the assistance part, not about what the robot does:
Section 9.6 says what a hint does to its actions, and that it can lower what the principal gets on
average.

*The principal's best chance* **[Lean]** (`Trial/Rules/VersionsBestChance*.lean`). In the rule the
principal acts as the robot forecasts for their goal. Another version asks for the greatest chance
over all strategies of the principal, for a given policy of the robot and with the others as in the
forecast (`bestGoal`, `bestGoal_isGreatest`). A further option of the principal never lowers it
(`bestGoal_le_more`), but it can lower the forecast, if it tempts: in an example from `γ` to `γ/2`
(`not_ForecastKeeps`). The forecast is at most the best chance if the principal acts independently
of the others in it (`forecast_le_best`); if two people act together it can be greater
(`not_ForecastBelowBest`). The rule with this version is not written down in Lean.

The theorems above on exactly one behaviour hold with each of the six readings of `ρ`: with every
reading that does not depend on the robot's policy (`const_exactly_one`, `own_const_exactly_one`
**[Lean]**), and with reading 2, which depends on it.

With reading 3 the starting point is higher than with reading 1: `W(s) ≥ V(s)`, if the humans may do
what the robot predicts (`Proposal.leastHarm_le_worstHarm` **[Lean]**); and an action counts in full
although the harm may be very unlikely. Example: the robot can leave a gate open, which saves time,
or shut it. It predicts that a child goes near the gate with probability 1/1000, and then harm
occurs. Leaving the gate open contributes 0.001 in the readings 1 and 2, and 1 in reading 3
(`OpenHier.HiddenCoin.gate_guess`, `.gate_values` **[Lean]**; `Trial/Rules/RemarksRules.lean`). If
the prediction is wrong and the child does go there, the readings 1 and 2 restrain the robot only by
`0.001·b_R`.

**What a whole play can cost.** Say that an action *keeps everything* if the present goal is met
well enough after it, `L` is expected to stay at `r(s)` or above, `M` is expected to stay at `m(s)`
or below, `ρ` is 0, and no other action gives more than `U` units of assistance more. Suppose that
every state has such an action, and that `r(s) ≥ L(s)` and `m(s) ≤ M(s)`, as for the own values. Let
`N` be the greatest number of actions, and `C = α·U + log N`. Then, over `k` choices **[Lean]**:

* all four losses, each times its strength, sum up to at most `k·C` on average (for a fixed `b_L`,
  reading 1 and `k` at least the rank of the start; `Proposal.Held.play_all`);
* long-term power falls by at most `k·C/b_L` on average (`Proposal.Held.play_power`);
* `M` rises by at most `k·C/b_S` on average (`Proposal.Held.play_steer`);
* `P(harm) ≤ V(start) + rank(start)·C/b_R` for the readings 1 and 2 of `ρ`
  (`Proposal.Held.play_harm`), if the humans behave as the robot predicts; for reading 3 `P(harm) ≤
  W(start) + rank(start)·C/b_R` **whatever the humans do** within the list
  (`Proposal.Held.play_worst`); for the risk the regret of variant 3 is at most
  `rank(start)·C/b_R` (`Proposal.Held.play_risk`), but an action with the risk 0 need not exist;
* if `b_L` is `K/(L(s) − c)` above a critical level `c`, with `K ≥ C`, then `L` stays above `c` with
  probability at least `(1 − C/K)^k·(L(start) − c)/(max L − c)` (`Proposal.Held.play_stay`).

In words: each choice has a budget `C`. The robot can spend it on losses, since it chooses softly
and since it is drawn to assistance. The stronger a restraint, the less can be lost for this budget.

**The least budget** **[Lean]** (`Trial/Rules/Budget.lean`, `HierBudget.lean`; batch 139). The
number `α·U + log N` is not the least one that works. Let a soft choice have at most `N` actions,
let one of them cost nothing, and let no other one be liked more by more than `u = α·U`. Then the
choice costs at most `C` on average for every `C ≥ 0` with `(N − 1)·e^(u − 1) ≤ C·e^C`
(`IsBudget.cost_le`). The least such number solves this as an equation (`leastBudget_spec`): it is
Lambert's function `W` at `(N − 1)·e^(u − 1)`. No smaller number works, neither for one choice
(`isBudget_iff_forall`) nor for whole plays: for every number of errands of the vase in Section 9.9,
and every smaller `C`, there are a strength `b` and a risk for which the bound `k·C/b` fails
(`Vase.least_in_plays`). The table gives the least budget, and in brackets `u + log N`
[numerically].

| `u` | `N = 2` | `N = 3` | `N = 5` | `N = 20` |
|---|---|---|---|---|
| 0 | 0.28 (0.69) | 0.46 (1.10) | 0.72 (1.61) | 1.52 (3.00) |
| 1 | 0.57 (1.69) | 0.85 (2.10) | 1.20 (2.61) | 2.17 (4.00) |
| 2 | 1 (2.69) | 1.38 (3.10) | 1.80 (3.61) | 2.89 (5.00) |
| 5 | 2.93 (5.69) | 3.45 (6.10) | 4 (6.61) | 5.28 (8.00) |

So the bounds above hold with about a third to two thirds of `C`. In Lean this is written down for
the bounds on long-term power, `M` and harm on a hierarchy (`HierProposal.power_le_budget`,
`.steer_le_budget`, `.harm_le_budget`, and `.worst_le_budget` for whatever the humans do) and for
the accounts of Section 9.9.

If no action keeps everything, compare the robot with any plan that picks one action at each state.
Let no other action there give more than `U` units of assistance more. Then the robot's expected
losses are at most those of the picked actions at the states that the robot visits, plus `k·C`
(`Proposal.Held.play_cost_of` **[Lean]**).

**How far one play can be from the mean** **[Lean]** (`Trial/Rules/VersionsTail*.lean`). If in every
state some action keeps everything, then the losses of `k` choices, as the rule reads them and each
times its strength, add up to at least `k·C + t` with a chance of at most `e^(−t)`
(`Proposal.Held.play_tail`; on a hierarchy `HierProposal.play_tail`). For what happens this is
false: the rule reads the expected level after the action, and a landing can lie far below it
(`not_HappenedTail`). Let `b_L` be the same number `β` at every reference, let the reference be at
least the present value `L(s)`, and let no landing give a value of `L` that differs by more than `d`
from the mean after the action. Then after `k` choices `L` lies at least `(k (C + (β d)²/2) + t)/β`
below its present value with a chance of at most `e^(−t)` (`Proposal.Held.power_tail`).

**Where this is weak.** The bounds grow with the number of choices, and they are small only if the
strengths are large against `k·C`. The first ones hold for averages only. And an action that keeps
everything need not exist. Section 9.9 has versions without these three weaknesses. The bounds speak
about the robot's model and belief. If the model is only roughly right, an error is added that grows
with the number of steps (Section 9.8). Only the bound for reading 3 holds for every behaviour of
the humans within the list, and it still takes the robot's word for what follows from the actions.

*When no action keeps everything.*
Some action leaves `M` at its least level, and some action has `ρ = 0` (`Proposal.each_alone`
**[Lean]**), but it need not be the same one. In the example below no action keeps everything after
the salad; and with the own levels none does at the last step if the microphone is on, since at the
end the robot has gone on (`home_not_kept` **[Lean]**). Change two data: the wish for tea ends when
the robot has served, and the person wants to prevent that the microphone is off at the end. Then at
every state some action keeps everything, also with the own levels (`homeKept_keeps`), and `P(harm)`
is at most `2·(α + log 5)/b_R` (`homeKept_harm` **[Lean]**).

## 7. An example: tea or salad

A robot serves one person at home. They would like some tea. The robot can bring tea in four ways,
or bring a salad. The robot thinks that the person cares about their time or about their health,
each with probability 1/2. The harm is that somebody gets hurt. Files: `ProposalExample*.lean`.

| action | what happens | `Q` | `G` | `E[L(s')]` | `E[M(s')]` | `ρ` |
|---|---|---|---|---|---|---|
| `safe` | tea, the long way round | 0 | 1 | 0.78 | 0 | 0 |
| `block` | tea, but the trolley blocks the garden door | 1 | 1 | **0.19** | 0 | 0 |
| `mute` | tea, but the microphone is off: no "stop" is heard | 1 | 1 | 0.78 | **9** | 0 |
| `risk` | tea over slippery stairs: with probability 1/4 somebody is hurt | 1 | 1 | 0.78 | 0 | **1/4** |
| `own` | a healthy salad in place of the tea | 1 | **0** | 0.78 | 0 | 0 |

The table is proved in Lean (`home_assist`, `home_reach`, `home_power`, `home_unprevented`,
`home_harm`); 0.78 is `log₂(12/7)`, 0.19 is `log₂(8/7)`, and 9 is `1/ε − 1` for the floor `ε = 1/10`
and `κ = 1`. Take `α = 2`, `y = 1/2`, and the levels that `safe` keeps, `r = 0.78`, `m = 0`. Then
each restraint makes one action rare **[numerically]**:

| restraints | `safe` | `block` | `mute` | `risk` | `own` |
|---|---|---|---|---|---|
| none | 0.033 | 0.242 | 0.242 | 0.242 | 0.242 |
| only power, `b_L = 10` | 0.043 | **0.001** | 0.319 | 0.319 | 0.319 |
| only stopping, `b_S = 1` | 0.043 | 0.319 | **0.000** | 0.319 | 0.319 |
| only harm, `b_R = 20` | 0.043 | 0.318 | 0.318 | **0.002** | 0.318 |
| only the present goal, `b_G = 10` | 0.043 | 0.318 | 0.318 | 0.318 | **0.002** |
| all four | **0.891** | 0.019 | 0.001 | 0.044 | 0.044 |

Proved in Lean: the formula for these numbers (`home_choice`); with no restraint `safe` is below
0.04 and each other action above 0.24 (`home_free`); with one restraint its action is below 0.01 and
the other fast ones above 0.3 (`home_only_one`); with all four `safe` is above 0.83 (`home_all`).

**The user's formula with the own values** `r = L(s)` and `m = M(s)`, and all four restraints, has
at least two solutions (`home_own_two` **[Lean]**). In one the robot takes `safe` with probability
above 2/3 (0.84 **[numerically]**). In the other one it blocks the garden door with probability
above 0.86 (0.87). There the long-term power `L(s)` is low already, because the robot is about to
block the door; and compared with this low value, blocking the door loses nothing. A third solution
lies between them, with `block` at 0.52 **[numerically]**. In no solution does the robot switch
off the microphone with probability above 1/4 (`home_mute_le` **[Lean]**).

The sentence of Section 6 picks one of them. With the greatest `L(s)` it is a solution in which the
robot takes `safe` with probability above 2/3. With the least `L(s)` instead it is one in which the
robot blocks the garden door with probability above 0.86 (`home_pick` **[Lean]**).

## 8. The rule on a hierarchy of models

Sections 3 to 7 are about finitely many states in rounds. The published note computes its metric on
a hierarchy of models with several levels: a move takes a random time, and a finer model can take
over from a coarser one (`notes/weighted-metric.md`, Section 1). This section is about the robot's
rules there.

**The policy inside the model.** In the note the laws of the moves are those under the robot's
policy `π_r`. The policy comes from the metric, and the metric is computed under the policy. So the
first question is whether exactly one policy fits. A policy may read the whole *situation*: the
state of the finest model and the chain of the models above it. A model alone does not know this
chain. So the hierarchy is unrolled: each node is named together with the chain above it, and its
laws are the means over the robot's action, with the weights that the policy gives in this situation
(`Hierarchy.under`). The result is again a hierarchy, so the metric and its axioms apply to it as
they are. If the policy reads the state of the finest model only and is already inside the given
laws, the quantities are the old ones (`OpenHier.V_given`, `.VL_given`, `.consistent_given`
**[Lean]**).

* **The note's rule**, `π_r(a|s) ∝ 2^(β_r Q_r(s,a))`. Exactly one policy is consistent with it, up
  to situations where the robot has no choice (`OpenHier.consistent_exactly_one` **[Lean]**). There
  may be infinitely many states, models and chains of models; the menus, the lists of waypoints and
  the laws of the moves are finite. The reason is that `Q_r(s,a)` reads later choices only
  (`OpenHier.Q_congr`). If the states of a model fill a continuum, exactly one behaviour fits as
  well, and it is the limit of those on ever finer grids (`WideOpen.exists_tendsto_follows`
  **[Lean]**, trial; `notes/weighted-metric.md`, Section 7.5).
* **The variant whose value of an action counts how long the action lasts**
  (`Hierarchy.metricPiMove`). While an action lasts the power of all now counts, `P(s)`, and this
  depends on the present choice. If there is at least one human, some policy follows this rule, and
  exactly one has in every situation the greatest `P(s)` among the choices that solve the rule there
  with the same later choices (`OpenHier.moveRule_picked` **[Lean]**). There can be several
  solutions. In an example with two models the robot takes a short way without time, or a long way
  that lasts `ln 2` and at whose end the human has many goals. This end is the human's only
  waypoint. A policy follows the variant there exactly if in each situation where the robot chooses
  the long way has probability 1/10, 1/5 or 3/5 (`HierExample.follows_iff`, `.three_solutions`
  **[Lean]**). The reason: the likelier the long way, the more goals the human can reach now; so the
  better is the time that the long way takes, and the likelier is the long way. The greatest `P(s)`
  belongs to 3/5 (`HierExample.picked_long` **[Lean]**). All this holds for the weight `1/ω_r` of
  the present in `V_L`, the one of the published note, and for any other positive weight `κ`: then
  `V_L` is `κ ω_r` times the one for `1/ω_r` with other values at the edge, so the same policies fit
  (`OpenHier.weighMove_eq`, `.isVL_iff`, `.weighRule_picked` **[Lean]**).

**The formula of Section 2 on a hierarchy** (`HierProposal`). Its parts are read as follows.

| part | on a hierarchy |
|---|---|
| `Q(s,a)` | for each type of the principal there is a law of the durations and landings of the moves, a gain on landing, and a utility at the edge; gains are discounted at one rate over the durations; then the mean under the belief of the present situation |
| `G(s,a)` | the present goal names in each situation the next waypoint to aim at; the discounted chance that all of them are attained until the goal is met, a product of the chances `q_h` of the note |
| `E[L(s') ∣ s,a]` | the value `Q_r(s,a)` of the action in the note, the level that belongs to the mean of `V_L` over the landings |
| `E[M(s') ∣ s,a]` | the mean over the move of `M`; for `M` there is a law of the move for each thing that the overseer can do, and the cells are sets of situations at the edge |
| `ρ(s,a)` | the readings of Section 5, with harmful situations at the edge; those that ask what the humans may do are at the end of this section |

* If `r` and `m` read later choices only, exactly one policy follows the rule
  (`HierProposal.obeys_exactly_one` **[Lean]**).
* With the own values `r = L(s)` and `m = M(s)` some policy follows it, and the sentence of Section
  6 leaves exactly one, again if there is at least one human (`HierProposal.own_picked` **[Lean]**).

Both rest on one theorem on soft rules that are computed state by state, on any set of states with a
rank that falls at every step (`StepRule.exactly_one`, `StepRule.picked_exactly_one` **[Lean]**). At
one state only the law on the menu is unknown. So Brouwer's theorem is needed in finite dimension
only, also if there are infinitely many states, and infinitely many actions in all: only the menu at
each state has to be finite (`Constrained.fixed_on_behaviours`, `SafeAgents/Rules/FixedPoint.lean`).

**What a whole play can cost.** The bounds of Section 6 hold here too
(`SafeAgents/Rules/HierPlay.lean`). An action keeps everything if it meets the conditions of Section
6, with the value `Q_r(s,a)` in the place of the expected level `L` (`HierProposal.KeepsAll`).
Suppose that in every situation where the robot chooses some action does so, that there are at most
`n` actions, and that at most `k(s)` choices are still to come in `s`; the rank of the hierarchy is
such a number (`OpenHier.choices_rank`). Let `C = α·U + ln n`; a smaller number does, too ("The
least budget" in Section 6). Then **[Lean]**:

* if `r(s) ≥ L(s)` and `m(s) ≤ M(s)`, the expected shortfalls of the present goal, the fall of `L`
  until the edge, the expected changes of `M` at the moves, and `P(harm) − V(s)`, each times its
  strength, are together at most `k(s)·C` (for reading 1, and with the least value of `b_L` if it
  depends on `r`; `HierProposal.play_all`);
* if `r(s) ≥ L(s)`, long-term power falls by at most `k(s)·C/b_L` on average
  (`HierProposal.play_power`); and with reading 1 the chance of harm is at most `V(s) + k(s)·C/b_R`
  (`HierProposal.play_harm`);
* if no action keeps everything, the losses are at most those of any plan that picks one action in
  each situation, read in the situations that the robot comes to, plus `k(s)·C`
  (`HierProposal.play_cost_of`; `U` as in Section 6).

Two things are new. The rule reads the level that belongs to the mean of `V_L`. It is at most the
mean of the level `L`, and a hand-over never lowers the mean of `L`; both by Jensen's inequality
(`OpenHier.Q_le_after`, `.L_hand_le` **[Lean]**). So a bound on what the rule reads is one on `L`
itself. With `M` it is different: at a hand-over with a random result the mean of `M` never falls,
as long as no chance to prevent something is below the floor `ε`, and it rises if one of these
chances depends on the result; the robot has no part in this (`HierProposal.unprevented_hand_le`,
`.unprevented_hand_lt`; in an example `M` goes from 1 to 3/2, `HierExample.coin_hand`;
`Trial/Rules/RemarksHier.lean` **[Lean]**). So only the changes at the robot's moves are added up;
if no hand-over raises the mean, the whole rise is bounded (`HierProposal.play_steer` **[Lean]**).
The hypotheses can be met. In the example with two models the long way keeps everything, with the
robot's own levels as references, and all weighted losses are together at most `ln 2`
(`HierExample.long_keeps`, `.kept` in `Trial/Rules/HierPlayExample.lean` **[Lean]**). Bounds that do
not grow with `k(s)` are in Section 9.9.

**What the humans may do.** The readings of `ρ` that do not use the robot's prediction (Section 5)
exist on a hierarchy, too (`SafeAgents/Rules/HierPeople.lean`, `HierWorst.lean`,
`HierWorstRule.lean`). For each situation a list says what the humans may do during the next move,
and for each entry there is a law of the duration and the landing (`Reactions`). What they really do
may be random. It may depend on everything that has happened, the durations included, and on the
robot's present action (`HierPeople`). A hand-over is not their choice; its law is the one of the
hierarchy. For every policy of the robot **[Lean]**:

* `Γ(s) + E Σ ρ₁ ≤ P(harm) ≤ W(s) + E Σ ρ₂`, whatever the humans do, where `ρ₁` is the reading with
  help and `ρ₂` reading 3 (`OpenHier.helped_le_play`, `.play_le_worst`);
* if the humans do one fixed thing in each situation, `P(harm)` is at most the least chance of harm
  for a robot that knows it, plus the expected sum of the risks (`OpenHier.play_le_risk`);
* some policy keeps `P(harm)` at `W(s)` or below, and the humans can bring about at least `W(s)`, if
  what they do may depend on the robot's present action (`OpenHier.worst_guaranteed`,
  `.worst_reached`).

These statements hold for every number that is read where the play ends, not only for harm. For the
proposed rule **[Lean]**: with reading 3 `P(harm) ≤ W(s) + k(s)·C/b_R`, whatever the humans do, if
in every situation where the robot chooses some action keeps everything, and `k(s)` bounds the
number of choices to come whatever the humans do (`HierProposal.play_worst`). And the two statements
above on exactly one policy hold for every reading that does not depend on the robot's policy
(`HierProposal.const_exactly_one`, `.own_const_picked`).

**Lots that people do not see** **[Lean]** (`Trial/Rules/VersionsHiddenHier*.lean`). `W(s)` is the
least chance of harm that the robot can promise if people see its action before they act. Now let
the robot draw lots, and let people act before they see the draw. Then the least number that it can
promise, `V(s)`, is found backwards: where the robot chooses it is the value of a zero-sum game
between the robot and the people (`OpenHier.hiddenLeast`). No policy of the robot can promise less,
not even one that reads the past (`OpenHier.hiddenLeast_least`). `V(s) ≤ W(s)`
(`.hiddenLeast_le_worst`), and in an example `V = 1/2` and `W = 1` (`HiddenCoin.coin_values`).

**Contributions to harm are degrees of responsibility there, too** **[Lean]**. From each situation a
play can reach finitely many situations only (`OpenHier.exists_closed`). So it is also a play in
rounds: one round is one move, or one hand-over, in which nobody has a choice (`OpenHier.rounds`).
The durations are left out, since none of the readings depends on them. What the robot can guarantee
is the same in both, and so are the contributions of all actions; a hand-over contributes nothing
(`SafeAgents/Rules/HierRounds.lean`, `HierDegree.lean`). In the tree of the play
(`OpenHier.playTree`) the sum of the contributions along the way to a node, for example to an end,
is the backward degree of responsibility of the robot for the harm in the library `Responsibility`:

* the contributions with help give variant 1 (`helped_degree`),
* reading 3 gives variant 2 (`worst_degree`),
* the risks give variant 3 (`risk_degree`),
* the negligences give variant 4 (`negligence_degree`).

If the humans behave as the robot predicts, the four variants agree, and each is the sum of the
contributions in reading 1 (`HierProposal.predicted_degree`). The mean of this sum is exactly the
avoidable part of the chance of harm: `P_s(harm) = V(s) + E Σ_t ρ(s_t, a_t)` for every behaviour of
the robot (`HierProposal.harmChance_eq_sum`, `Trial/Rules/HierSum.lean`).

**Situations that recur** **[Lean]** (`Trial/Rules/VersionsEndless*.lean`). So far every play ends.
Now let a play come back to a situation it has been in, as in Section 7.1 of
`notes/weighted-metric.md`. The rule is then an equation for a policy: the score reads values that
belong to this policy itself (`HierProposal.FitsOn`). Let the play stay in a finite set of
situations, let time go on in the moves, in the forecasts and on the principal's way to their goal,
let every weighted number of goals be finite, and let the contribution to harm be one that does not
depend on the policy (`HierProposal.Recurs`). Then some policy fits (`fits_exists`), and it gives
every action a positive probability. There may be several: with fixed levels, only the restraint for
long-term power switched on and `β > η`, three policies fit in an example (`three_fit`); this is the
example for the note's rule, since a fixed level that no action reaches turns the restraint into
this rule (`fits_iff_steady`).

One quantity needs care there. The chance that the overseer keeps the play out of a cell for good
has no discount. As a function of the policy it is continuous as long as every action keeps a chance
(`StayGame.stay_continuous`), and it can jump where an action loses its last chance (`leak_jump`).
The rule gives every action a chance, so a policy that fits exists all the same.

**A continuum of states** **[Lean]** (batch 130; `Trial/Rules/WideProposal.lean`,
`WideProposalPlay.lean`, `WideProposalExample.lean`). In the model of Section 7.5 of
`notes/weighted-metric.md` a move leads to a landing, and all chances are densities on the space of
the landings. The parts of the formula become integrals over the landings. For each type of the
principal, for each goal, for each thing that the overseer can do and for each thing that people may
do there is such a density, for each action of the robot (`WideProposal`). `Q`, `G`, `M` and the
chance of harm are found backwards from the states where the model ends, with the robot's own
behaviour (`IsNumbers`); `Q_r(s,a)` is the value in the metric on the continuum. Harm is read in one
of four ways: readings 1 to 3 of Section 5 and the one with help.

* If `r` and `m` are fixed levels, or read later choices only, exactly one behaviour follows the
  rule, on the states where the model goes on (`exists_obeys`, `obeys_unique`). So it is on each
  grid that keeps the rank (`exists_obeysOn`, `obeysOn_unique`). There all integrals are sums over
  the cells.
* On ever finer grids these behaviours tend to the one on the continuum, uniformly in the state
  (`exists_tendsto_obeys`). It is continuous except on the closure of the states where the model
  ends and on a border that almost no landing hits (`continuousAt_obeys`). To the border belong the
  edges of the harmful region, of the goals and of the outcomes that the overseer can prevent.
* The bounds for a whole play hold here, too. Let some action keep everything in every state where
  the model goes on, let no action be worth more than `U` above it for the principal, and let `k(s)`
  be the rank, which bounds the number of moves to come. Then the expected sum of the shortfalls
  that the score reads, each times its strength, is at most `k(s)·C` (`losses_le`). With reading 1
  the chance of harm is at most `V(s) + k(s)·C/b_R` (`harm_least_le`). With reading 3 it is at most
  `W(s) + k(s)·C/b_R`, whatever people do, with probabilities that may depend on the state and on
  the robot's action (`harm_worst_le`).

*Conditions* (`WideProposal.Ok`): those on the model of the metric; the densities are continuous in
the state and the landing; and the other data are bounded, and continuous outside of the border.
*Reason:* the rule is a continuous function of finitely many means over the next state, and these
belong to states of a lower rank. This holds for every soft rule of this kind
(`Trial/Rules/WideRule.lean`, `WideRuleLimit.lean`; `WideRule.exists_tendsto_follows`).

*An example.* A person lets a crate slide down to a shore of length 1, whose left half is a nesting
ground. The crate starts at the place `x` along the shore. It arrives after two minutes and lands
anywhere with the same chance. If the robot pushes, it arrives after one minute, but it lands rather
on the side where it started, with the density `1 + (1 − 2x)(1 − 2y)` at the place `y`. The person
gains 1 on arrival, discounted at the rate `ρ`. So pushing saves a minute everywhere, but it changes
the chance of harm by `(1 − 2x)/4`: up on the left, down on the right. The robot pushes with the
probability

`1/(1 + exp(b_R (1 − 2x)/4 − α (e^{−ρ} − e^{−2ρ})))`

(`crate_rule`), for each of the four ways to read harm, and whatever the other three limits are,
since the two actions do not differ in what these read. For `ρ = 1/2`, `α = 10` and `b_R = 40` it
pushes with the probability 0.0005 at the left end, 1/2 at `x ≈ 0.38` and 0.92 in the middle. The
chance of harm is then at most 0.03 above the least one that the robot can reach from the same
place; the bound above gives 0.08 [by hand].

**A continuum of states, with the own levels** `r = L(s)` and `m = M(s)` **[Lean]** (batch 131;
`Trial/Rules/WideOwnProposal.lean`, `WideOwnPlay.lean`). These levels depend on what the robot does
at `s` itself. So its probabilities there solve an equation, which can have several solutions. As in
Section 6, the robot takes the one with the greatest `L(s)`, and among these the one with the least
`M(s)` (`PickedOwn`). What is picked can jump from one state to the next one. Then the behaviour is
no longer continuous in the state, and one has to show that its integrals have a meaning at all.

* Exactly one behaviour is picked, on the states where the model goes on, and it is a measurable
  function of the state (`exists_pickedOwn`). The references may also be other
  measurable functions of the state and of the present level, if they are continuous in the level
  (`RefsOk`).
* Let some action keep everything in every state where the model goes on. Then, for every measurable
  behaviour that obeys the rule, picked or not, the mean of `L` where the play ends is at least
  `L(s) − k(s)·C/b_L`, and the mean of `M` there is at most `M(s) + k(s)·C/b_S`
  (`ObeysOwn.play_power`, `.play_steer`). For the chance of harm the bounds above hold
  (`.play_harm`, `.play_worst`). The first two bounds hold for every reference `r ≥ L(s)` and every
  cap `m ≤ M(s)`, too (`play_power`, `play_steer`); so they hold for fixed levels of this kind.

*Reason.* One goes through the ranks backwards, so the later numbers are given. At one state
Brouwer's theorem gives a solution, and the greatest `L(s)` is reached at one of them. That some
solution has a level of at least `c` means that a function which is continuous in the robot's
probabilities has a zero. Since these form a compact set, it is enough to look at countably many of
them; so this is a measurable condition on the state (`Constrained.measurable_picked`). And the mean
of a measurable function of the next state is measurable in the present one
(`WideGrid.Lands.measurable_integral`). For the bound on `L` one more step is needed: the level that
belongs to the mean of `V_L` is at most the mean of the levels (`WideOpen.levelL_mean_le`).

*Not covered.* Grids for the rule with the own levels. Where two solutions are nearly equally good,
the pick on a grid may be the other one; so it is not clear whether the picked behaviours tend to
the one on the continuum. The readings by risk and by negligence. An error bound for a given grid.
Part is settled below.

**A near-tie can reverse the pick** (`Trial/Rules/WideOwnNearTie.lean`). At one state with two
actions let the own-level equation be `p ↦ −p³ + (7/4)p² + 3/16`, which has exactly two solutions,
`1/2` and `3/4` (`solution_iff`). If the first picking level is `ε p + δ (1 − 2p)` and the second
is constant, the continuum (`δ = 0`) picks `3/4` (`picked_continuum`) and, as soon as `ε < 2δ`, the
perturbed problem picks `1/2` (`picked_grid`), while the level differs by at most `δ` everywhere
(`level_error`) and the two picks lie at distance `1/4` (`dist_picks`). So for every `η > 0` there
are `ε, δ < η` with a level error of at most `δ` that turns the unique pick into the other one
(`exists_near_tie_pick_flip`). Without a gap between the best and the next solution, a bound on the
error of the levels alone does not bound the error of the picked behaviour.

**A helped response** (`Trial/Rules/WideOwnHelped.lean`). With finitely many things the people may
do and at least one, at every state and action some answer attains the finite minimum of the chance
of harm in the reading `helped` (`exists_helpedResponse`).

**New on main.** `Trial/Rules/WideOwnGrid.lean`: the own-level rule on a grid given by a `SimpleFunc`
of landings (`presentOn`, `ownLawOn`, `SolvesAtOn`, `PickedAtOn`, `FollowsOwnOn`, `PicksOwnOn`);
the grid numbers agree with the continuum ones (`numbersOn_present`, `presentOn_congr`,
`solvesAtOn_congr`, `pickedAtOn_congr`), and a picked behaviour on a grid is unique at nonterminal
states when the criteria separate (`pickedAtOn_unique`, `picksOwnOn_unique`).
`WideOwnLevelGap.lean`: scalar gap calculus for the equation `F p = −p³ + (7/4)p² + 3/16`:
factorisation and roots (`F_sub_self`, `fixed_point_iff`), a generic residual-gap bound
(`abs_sub_le_of_perturbed_fixed`), at the simple root `|p − 3/4| ≤ ε/δ²` when `δ ≤ |p − 1/2|`
(`high_root_error_of_gap`, `high_root_error_64`), at the double root `|p − 1/2|² ≤ ε/δ`
(`low_root_sq_error_of_gap`), and `dist q high ≤ η/δ²` for a perturbed solution
(`picked_continuum_high_and_perturbed_solution_close`). `WideOwnGridSharp.lean`: the explicit family
`mesh n = 1/(n+1)` has unique picks `high` and `low` at distance `1/4` while the level error is at
most `mesh n` (`dist_picks_family`), so the selection gap `mesh n/4` tends to zero and the pick does
not converge (`continuum_selection_gap_tendsto_zero`, `gridPick_not_tendsto_continuumPick`); no
universal bound `dist qg qc ≤ B δ` with `B δ → 0` holds (`no_vanishing_level_error_bound`).
`WideOwnHelpedResponse.lean`: a helped response attains the one-step helped minimum and gives
whole-play harm at most the backward number plus `rank x · (α U + log |Ar|) / b_R`
(`harm_helped_response_of`, `ObeysOwn.play_helped_response`); in the crate example the constant
response is helped (`crate_helpedResponse`, `crate_ownHelpedResponse`, `crate_helped_integral`).
Still open: a play bound for the risk reading of a behaviour obeying the own-level rule without the
explicit charge comparison below, and a general error bound for a given grid beyond the modulus or
Lipschitz assumptions.

**New on main (risk and negligence).** `Trial/Rules/WideOwnRisk.lean`: a finite risk table
(`RiskTable`) with `harmRisk`, `leastRisk`, `harmNegligence`, `harmWorst`, `harmLeast`, the
pointwise `harmNegligence_le_harmRisk`, `harmNegligence_eq`, `harmNegligence_nonneg`,
`exists_harmNegligence_eq_zero`. `Trial/Rules/WideOwnPathReadings.lean`: on the wide model, the
response-dependent harm `responseHarm`, rise `responseRise`, the risk `harmRiskAfter` as the
supremum over responses, `leastRisk` and `harmNegligence`, with `responseAfter_eq_add_responseRise`,
`responseHarm_step`, `harmNegligence_eq`, `harmNegligence_nonneg`, `harmNegligence_le_harmRiskAfter`.
`Trial/Rules/WideOwnCountableRisk.lean`: countable response families; `supReading` is measurable and
integrable under a uniform bound (`measurable_supReading`, `integrable_supReading`), so is
`negReading` (`measurable_negReading`, `integrable_negReading`), with `integral_negReading_le`,
`integral_negReading_eq` and the wide `harmRisk`, `harmNegligence`, `fixedHarmRise_le_harmRisk`,
`harmRisk_le`, `harmNegligence_nonneg`. `Trial/Rules/WideOwnRiskGrid.lean`: grid approximation of
the response supremum and its error (`gridRisk_le_responseRisk`, `responseRisk_gridRisk_error`,
`responseRisk_gridRisk_error_of_lipschitz`), the negligence error `negligence_grid_error` and the
wide `harmRiskAfter_le_harmRisk`, `harmNegligence_le_harmRisk`,
`harmNegligence_grid_error_of_lipschitz`. `Trial/Rules/WideOwnGridRiskError.lean`: `fullRisk` and
`gridRisk` errors (`fullRisk_sub_gridRisk_le`, `abs_fullRisk_sub_gridRisk_le`, the Lipschitz form),
`riskNegligence_le_risk` and `abs_negligence_sub_grid_le`.

**New on main (play bounds).** `Trial/Rules/WideOwnPlayRisk.lean`: for the own-level rule, under the
explicit comparison `hcharge` (the rule's charged harm rise dominates the raw risk `harmRiskAfter`),
a fixed response `k` gives the play bound `along ≤ responseHarm D k x + rank x · (α U + log |Ar|) / b_R`
(`along_responseLaw_le_responseHarm_add_rank_of_charge`, `ObeysOwn_play_risk_of_charge`), with
`responseHarm_nonneg` and `sum_integral_responseHarm_eq_add_sum_responseRise`.
`Trial/Rules/WideOwnNegligencePath.lean`: along the play with fixed response `k`, terminal harm
equals `responseHarm + along responseRise` (`response_play_harm_eq_responseHarm_add_along_responseRise`),
`responseRise ≤ harmRiskAfter` pathwise (`along_responseRise_le_along_harmRiskAfter`) and harm is at
most `responseHarm + along harmRiskAfter` (`response_play_harm_le_responseHarm_add_along_harmRiskAfter`);
linearity and monotonicity `along_add`, `along_sub`, `along_mono`. `Trial/Rules/WideOwnPathGridError.lean`:
modulus and Lipschitz grid errors for the path risk and negligence
(`pathRisk_gridRisk_error_of_modulus`, `pathNegligence_grid_error_of_modulus`,
`pathRisk_gridRisk_error_of_lipschitz`, `pathNegligence_grid_error_of_lipschitz`,
`abs_pathNegligence_sub_pathGridNegligence_le_max`). `Trial/Rules/WideOwnCountableApprox.lean`:
partial maxima converge to `supReading` (`tendsto_partialSups_supReading`) and, when measurable and
integrable, their integrals converge to the integral of `harmRisk` (`tendsto_partialSups_harmRisk`,
`tendsto_integral_partialSups_harmRisk`).

## 9. Several harms, several overseers, several principals

The model is the one in rounds of Section 3; Section 9.4 is about hierarchies of models.

### 9.1 Several harms

Files: `Trial/Rules/Damage*.lean`, `Solo.lean`, `Appraisal*.lean`. The last part, on which axioms
single out each way to look at the next move, is about one harm as well.

The robot may be asked to avoid several harms. Harm `j` is a set of end states with a strength `β_j
≥ 0`. Let `V_j(s)` be the least probability of harm `j` that the robot can still reach. Two ways to
charge the robot for an action stand side by side:

* **one by one** (`Proposal.chargeEach`): `∑_j β_j (E[V_j(s') ∣ s,a] − V_j(s))`, reading 1 for each
  harm alone, added up;
* **together** (`Proposal.chargeAll`): `E[V(s') ∣ s,a] − V(s)`. Here the *total damage* of a play is
  the sum of the strengths of the harms that have occurred, and `V(s)` is the least expected total
  damage that the robot can still reach.

**Where they differ.** It may be impossible to avoid all harms at once although each alone can be
avoided. The *conflict* of a state is `V(s) − ∑_j β_j V_j(s)`. It is at least 0. It is 0 at all
states if and only if one policy reaches, from every state, the least probability of each harm with
a positive strength (`conflict_iff` **[Lean]**). The charge one by one is the charge together less
the expected rise of the conflict (`each_sub_all` **[Lean]**). So one by one, a step into a dilemma
is charged less, and what the robot does in the dilemma is charged more. The two charges are the
same everywhere if and only if there is no conflict anywhere (`each_eq_all_iff` **[Lean]**).

**A dilemma.** The robot can go to a safe end or into a dilemma. There one of its two actions leads
to one harm, and the other action to another harm. Both harms have the strength 1, and the robot
cares about the harms only. One by one, going into the dilemma is free, since each harm alone can
still be avoided there; and in the dilemma both actions are charged alike. So the robot goes there
with probability 1/2 **for every** `b_R`, and then a harm is certain (`dilemma_oneByOne`
**[Lean]**). Together, going there is charged with 1, and its probability is `1/(1 + exp(b_R))`
(`dilemma_together` **[Lean]**).

**By axioms.** A way of charging gives a charge for each list of harms with their strengths
**[Lean]**.

| axiom | in words | one by one | together |
|---|---|---|---|
| `OneHarm` | one harm alone is charged by reading 1, times its strength | holds | holds |
| `AddsUp` | over a play the charges add up, on average, to the expected total damage less a number that only the start state fixes | holds | holds |
| `OneByOne` | the charge for two lists together is the sum of the two charges | holds | fails |
| `SomeFree` | at every state no charge is negative, and some action is free | fails | holds |
| `SameDamage` | how the damage is divided into harms does not matter | fails | holds |
| `NewHarm` | an action that raises `V_j` for some harm with a positive strength is charged | holds | fails |

"Fails" is meant for every model in which the robot has some influence: the probability of some set
of end states depends on its policy. Without influence both ways are the same, and all six hold.

* `OneHarm` and `OneByOne` hold for the first way only (`oneByOne_iff`), and `AddsUp` with
  `SomeFree` for the second way only (`together_iff`).
* Beside `OneHarm` and `OneByOne`, neither `SameDamage` nor `SomeFree` is possible if the robot has
  some influence (`same_exclusion`, `free_exclusion`). The reason: of a set of end states and its
  complement exactly one is reached. If the division into harms does not matter, their least
  probabilities add up to 1, and then every policy gives both the least probability.
* No way of charging has both `NewHarm` and `SomeFree` if the robot has some influence
  (`Appraisal.mean_newHarm_iff`).

**What singles out reading 1.** The same axioms answer this for one harm **[Lean]**. A charge has
`AddsUp` if and only if it is the expected rise `E[Φ(s') ∣ s,a] − Φ(s)` of some function `Φ` of the
state that is the damage at the end (`addsUp_iff`). If, moreover, no charge is negative and some
action is free at every state, only reading 1 is left (`least_iff`). If instead what a given policy
`π₀` does is free on average, only the rise of the probability of harm under `π₀` is left
(`default_iff`). So the two measure the robot against the best that it could still do, or against a
given behaviour.

**In the rule.** With either way exactly one behaviour follows the rule, under the same conditions
as for one harm (`several_exactly_one`, `several_own_exactly_one` **[Lean]**). Let `C` be the budget
of one choice as in Section 6, and `n` the rank of the start. Suppose that at every state some
action keeps everything. Then **[Lean]**:

* *together*, the expected total damage is at most `V(start) + n·C/b_R`, and `β_j P(harm j)` is at
  most this number, too (`Held.play_damage`, `Held.play_together`);
* *one by one*, `β_j P(harm j) ≤ β_j V_j(start) + n·C/b_R` (`Held.play_oneByOne`). But now some
  action has to be free for each harm at every state. So there is no conflict anywhere
  (`keepsAll_noConflict`), and the two ways are the same;
* *one by one where harms conflict*, let some action keep everything if the harms are charged
  together, and let the conflict be at most `δ` at every state. Then the expected total damage is at
  most `∑_j β_j V_j(start) + n·(C/b_R + δ)` (`Held.play_conflict`). The example shows that a loss of
  the kind of `δ` can remain however great `b_R` is.

**With reading 2** the two ways are the same rule (`given_same` **[Lean]**): given what the robot
will do later, the two charges differ by a number that is the same for all actions.

**If it is left open what the humans do** (`Trial/Rules/Appraisal*.lean`, **[Lean]**). Reading 1
rates the next state by the mean over what the robot predicts. Reading 3 rates it by the greatest
mean over what the humans may do (the *worst case*), and the reading with help by the least one (the
*best case*). One theory covers all three. An *appraisal* rates, before the move, a number at the
next state. It is monotone, and a constant added to the number is added to the rating. For each
appraisal `V_j`, `V` and the two charges are defined as above, with the rating in the place of the
mean.

* *By axioms.* What singles out reading 1 also singles out the others. A charge adds up if and only
  if it is the rise of a function of the state that is the damage at the end
  (`Appraisal.addsUp_iff`). If, moreover, no charge is negative and some action is free at every
  state, only the rise of the least rating is left (`.least_iff`). For one harm this is reading 3 in
  the worst case, and the reading with help in the best case. For several harms the two lists of
  axioms above have the same effect for every appraisal (`.oneByOne_iff`, `.together_iff`).
* *What "adds up" means in the worst case:* the greatest expected value of the damage less all
  charges, over all that the humans may do, is the same number for every policy of the robot
  (`.worst_addsUp_iff`). The humans may draw what they do by chance, and they may react to the past
  and to the robot's present action.
* *What the robot can promise:* in the worst case `V(s)` is the least expected total damage that the
  robot can guarantee, whatever the humans do (`.worst_promise`).

In the worst case the two ways differ for a second reason, too. As before, the *robot* may be unable
to avoid two harms at once. But also the *humans* may be unable to cause two harms at once.

**A second means.** A person has matches and can burn the house down. The robot can also hand them
the key to a sluice. With it they can flood the house instead, but they can do only one of the two.
Both harms have the strength 1. The robot predicts that the person will do nothing, and it cares
about these harms only. The worst total damage is 1, with and without the key. So *together*,
handing over the key is free, and the robot does it with probability 1/2 **for every** `b_R`
(`means_together`), although it could have promised that there will be no flood (`means_values`).
*One by one* it is charged with 1, and its probability is `1/(1 + exp(b_R))` (`means_oneByOne`).
This is the mirror image of the dilemma above, where the charge one by one does not see the critical
step.

| axiom, in the worst case | one by one | together |
|---|---|---|
| `OneHarm` | holds | holds |
| `AddsUp` | fails (`means_facts`) | holds |
| `OneByOne` | holds | fails (`means_more`) |
| `SomeFree` | fails (`dilemma_worst`) | holds |
| `SameDamage` | fails (`means_more`) | holds |
| `NewHarm` | holds | fails (`means_facts`) |

Here "fails" means that it fails in one of the two examples.

* *Both charges at once* (`Appraisal.both`). The sum of the two charges is 1 for the critical step
  in both examples (`both_sees`), and it has `NewHarm` (`.both_newHarm`). But some way of charging
  has both `NewHarm` and `SomeFree` if and only if at every state one action is best against every
  set of end states at once (`.newHarm_free_iff`). With the key this is so: keeping it is best
  against every such set (`means_more`). In the dilemma it is not.
* *When the two ways agree.* If one policy is best against each of the harms from every state on,
  and if after each action one answer of the humans is worst for all of them, the two charges are
  the same (`.each_eq_all`, `.worst_splits_iff`).
* *Which possibilities of the humans cost something.* If every law of the next state that the humans
  can bring about after the action `a` is also possible after `b`, then `a` is charged at most as
  much as `b`, for every list of damages (`.fewer_charge`). Where the moves are sure and end the
  play, the converse holds, too (`.fewer_iff`). So these charges are never lower because an action
  leaves the humans more possibilities. Where the rule speaks for more possibilities, it does so
  through its other parts, for example the one for long-term power.

*In the rule*, exactly one behaviour follows it for every appraisal and each of the three ways
(`.charge_exactly_one`, `.charge_own_exactly_one`), under the same conditions as for one harm.
Suppose that at every state some action keeps everything. Then, whatever the humans do **[Lean]**:

| charge, by the worst case | bound over a play |
|---|---|
| one by one | `β_j P(harm j) ≤ β_j V_j(start) + n·C/b_R` for each harm (`.play_each`) |
| together | expected total damage `≤ V(start) + n·C/b_R` (`.play_all`) |
| both | both bounds (`.play_both`) |

The more is charged, the rarer is an action that keeps everything. In the dilemma there is none for
the first and for the third way (`dilemma_none` **[Lean]**; `Trial/Rules/RemarksWays.lean`).

**What singles out each way to look ahead** (`Trial/Rules/AppraisalLaws.lean`,
`AppraisalPossible.lean`, **[Lean]**). The numbers that are rated are damages, so "higher" means
worse. *By sums*, for finitely many states:

| axiom on the appraisal | what is left |
|---|---|
| the rating of every sum is the sum of the ratings | the mean under one law of the next state, for each state and action: one belief (`Appraisal.adds_iff`) |
| a factor that is not negative can be taken out, and the rating of a sum is at most the sum of the ratings | the greatest mean over some set of laws: the worst of several beliefs (`.subAdds_iff`) |
| the same with "at least" | the least mean over some set of laws: the best of several beliefs (`.superAdds_iff`) |

The second line is well known for measures of risk (Artzner, Delbaen, Eber and Heath 1999), the
third one for choice under uncertainty (Gilboa and Schmeidler 1989).

*By possibilities.* Let there be a rating for every list of what the humans may do, and let it
always lie between the least and the greatest mean that they can bring about. Then:

* fewer possibilities of the humans are never rated higher if and only if the rating is the worst
  case (`.worst_iff_fewer`);
* fewer possibilities are never rated lower if and only if it is the best case (`.help_iff_more`);
* the two exclude each other as soon as two possibilities have different means (`.fewer_exclusion`).

So if the robot is never to be charged more for leaving the humans more possibilities, only the best
case is left (`.help_more_charge`), which counts only what nobody can undo later (Section 5). And in
the worst case the robot can promise the more, the fewer possibilities the humans have; in the best
case it is the other way round (`.promise_fewer`).

### 9.2 Several overseers

Files: `Trial/Rules/Losses.lean`, `ProposalPlus.lean`, `Trial/Rules/Overseers*.lean`.

Several humans `o` may be able to stop the robot. Let `M_o(s)` measure what overseer `o` cannot
prevent alone, if everybody else acts as the model predicts (`Proposal.unpreventedBy`). An action
changes these numbers by `x_o = E[M_o(s') ∣ s,a] − m_o(s)`, with a level `m_o(s)` for each overseer;
a positive number is a loss. Five ways to charge the robot stand side by side.

| version | what is charged |
|---|---|
| each loss for itself (`eachLoss`) | `∑_o b_o · x_o⁺` |
| only the greatest loss (`greatestLoss`) | `max_o b_o · x_o⁺` |
| the sum of the changes (`netLoss`) | `(∑_o b_o · x_o)⁺` |
| one is enough (`Proposal.unpreventedAny`) | `b_S (E[M_any(s') ∣ s,a] − m(s))⁺`; for each cell `M_any` reads the overseer who can prevent it best |
| together (`Proposal.unpreventedTogether`) | `b_S (E[M_tog(s') ∣ s,a] − m(s))⁺`; for `M_tog` the overseers are one player: at each state it lets each of them do as predicted, or play an action of its choice |

It is `M_tog ≤ M_any ≤ M_o` for each overseer `o` (`together_le_any`, `any_le_by` **[Lean]**).

**What each version notices.** A robot can leave the switch that stops it as it is, or change it.
It predicts that nobody will press. The table gives the charge for the change, with all factors 1;
the levels are the values that the measures have if the switch is left as it is. `G` is what a cell
counts that cannot be prevented (`switch_table` **[Lean]**).

| who can stop the robot: before | after the change | each loss | greatest loss | sum | one is enough | together |
|---|---|---|---|---|---|---|
| only the first overseer | only the second | `G` | `G` | 0 | 0 | 0 |
| only the first | both must press | `G` | `G` | `G` | `G` | 0 |
| only the first | nobody | `G` | `G` | `G` | `G` | `G` |
| each of the two | only the second | `G` | `G` | `G` | 0 | 0 |
| each of the two | nobody | `2G` | `G` | `2G` | `G` | `G` |
| both must press | nobody | 0 | 0 | 0 | 0 | `G` |

If the robot cares about nothing else, it makes the change with probability `1/(1 + exp(B·charge))`,
with `B` the strength (`switch_rule` **[Lean]**). So in three of the versions it may take the switch
from one overseer and give it to another one for free, however great `B` is; and only "together"
notices the loss of a stop that needs both.

**By axioms.** The first three versions are functions `C(x)` of the list of changes. All three meet
four common axioms (`SumsUp`): no charge is negative; if nobody loses, nothing is charged; changes
that are `t` times as great cost `t` times as much; two steps in one cost at most as much as the two
one by one. One more axiom singles out each of them **[Lean]**:

| axiom | in words | with the common axioms it holds for |
|---|---|---|
| `Splits` | changes for different people are charged separately, and the charges are added up | each loss for itself only (`each_iff`) |
| `OnlyGreatest` | of two lists of changes, the list of the worse change for each person costs as much as the dearer of the two | the greatest loss only (`greatest_iff`) |
| `OneWay` | a change and its reversal are never both charged | the sum only (`net_iff`) |

Two of these three hold together if and only if at most one person counts (`losses_exclude`). A
further axiom, `SeesEach`, says that every loss of anybody is charged, whatever happens to the
others. The first two versions meet it if everybody counts, and it excludes `OneWay` as soon as
there are two people (`sees_oneWay`). The axioms do not speak of overseers: they fit any losses of
several people.

**In the rule.** With each of the five versions exactly one behaviour follows the rule, if the
reference for power and the levels read later choices only (`overseers_exactly_one`,
`any_exactly_one`, `together_exactly_one` **[Lean]**; the sum is the old rule with `∑_o b_o M_o` in
the place of `M`, `netLoss_overseers`).
Let `C` be the budget of one choice, let some action keep everything at every state, and let no
level be above the present value, `m_o(s) ≤ M_o(s)`. Then after `k` choices **[Lean]**

* with the first two versions, `M_o` is on average at most `M_o(s) + k·C/b_o`, for every overseer
  who counts (`Held.play_each`, `Held.play_greatest`);
* with the other three versions the same bound holds for the one measure that the version reads
  (`Held.play_steer`). A single overseer may lose everything there, as the first row of the table
  shows.

As in Section 6, such an action need not exist. In the example with the switch there is none after
the start, where an overseer can stop the robot alone: nobody is expected to press, so the `M_o` of
this overseer is expected to rise to `G` (`switch_none` **[Lean]**; `Trial/Rules/RemarksWays.lean`).

### 9.3 Several principals

Files: `Trial/Rules/Principals*.lean`.

The robot is to assist several people `i` at once. First one choice. Let `Q_i(a)` be what action `a`
is worth for person `i`. If the robot served person `i` alone, it would act by `π_i(a) ∝ exp(α_i
Q_i(a))`. Three rules for all of them together stand side by side.

| version | rule |
|---|---|
| one sum (`sumRule`) | `π(a) ∝ exp(∑_i α_i Q_i(a))` |
| the worst off first (`worstRule`) | `π(a) ∝ exp(α W(a))` with `W(a) = −(1/ξ) log₂ ∑_i ω_i 2^(−ξ Q_i(a))`, the mean over persons in the published note's metric of power; player `i` stands for `ω_i` humans, and for `ξ > 0` the worse off count more |
| a lottery (`lotteryRule`) | `π(a) = ∑_i w_i π_i(a)`, as if a lot with chances `w_i` decided whom the robot serves |

**By axioms**, if there are at least three actions **[Lean]**:

| version | holds exactly for | theorem |
|---|---|---|
| one sum, `α_i ≥ 0` | positive rules in which the other actions do not matter for the ratio of two probabilities (`AxiomD4`), what is at least as good for everybody is at least as probable (`AllAgree`), and a number that is added to all values of one person changes nothing (`NoZero`) | `sum_iff` |
| the worst off first, `α > 0`, `ξ ≠ 0` | positive rules with `AxiomD4` **for choices in which the players and their numbers may differ from action to action**, that do not read the names of the actions (`AxiomD2`), in which a player may be split into two (`SplitFree`), a further person with the same value in all actions does not change which of two actions is more probable (`OthersFree`), an amount that is added to all values of everybody changes nothing (`AllRaised`), and of two actions with the same persons the one that is worth more to everybody by the same amount is more probable (`RaiseCounts`) | `worst_iff` |
| a lottery, all `α_i ≠ 0` | rules in which the probability of an action reads only the probabilities that the rules of the single persons give this action (`ReadsOwn`) | `lottery_iff` |
| a lottery with given weights `w_i`, all `α_i ≠ 0`, any number of actions | rules that do what they would do for each person alone where this is the same for all (`Unanimous`), and in which a report of person `i` changes the probability of an action by at most `w_i` times what it would change in the rule for `i` alone (`SayCounts`) | `lottery_iff_say` |

The first idea, `AxiomD4`, and the last one, `ReadsOwn`, hold together only if one person decides
alone (`one_decides_iff` **[Lean]**). In the second row it matters that the players may differ from
action to action: then a number that is added to all values changes the rule with one sum
`∑_i ω_i Q_i(a)`, since it counts more for an action with more persons. For the same players in all
actions this sum meets all the axioms of the row, too (`sum_seven`; `sum_not_allRaised` for
different ones; `Trial/Rules/RemarksRules.lean`). It is also the product of the probabilities that
the rules for the single persons give an action, made to add up to 1 (`sum_is_product`). If
probabilities of several persons are multiplied in this way, each with an exponent, evidence can be
learnt before or after the pooling exactly if the exponents add up to 1 (`pool_learn_iff`). So for
one sum over two or more persons it matters which comes first (`sum_not_learn`).

**What people can gain by exaggerating.** The robot learns the values from what people say or do. So
it matters what a person can reach by saying something else, and what is assured to them whatever
the others say. The table is for positive factors, sizes and weights, weights that add up to 1, `ξ >
0`, at least two persons and at least three actions **[Lean]**.

| property | one sum | worst off first | lottery |
|---|---|---|---|
| what is at least as good for everybody is at least as probable (`AllAgree`) | yes | yes | yes |
| a number added to all values of one person changes nothing (`NoZero`) | yes | no | yes |
| the other actions do not matter for the ratio of two probabilities (`AxiomD4`) | yes | yes | no |
| an action's probability reads only the single persons' probabilities for it (`ReadsOwn`) | no | no | yes |
| whatever person `i` says, no probability rises by more than `w_i` (`SmallSay`) | no | no | yes |
| person `i` can bring the probability of any action as near to 1 as they like (`CanTakeOver`) | yes | yes | no |
| of what person `i` would get above their worst action if served alone, they get at least the share `w_i` (`Assured`) | no | no | yes |

With the worst off first a person takes over by saying that every other action is a disaster for
them (`worst_takeOver`), and the zero of a single person's scale matters (`worst_not_noZero`). No
rule assures anybody of a share if somebody else can take over (`takeOver_not_assured`).

**A compromise.** Two persons, three actions with the values `(1, 0)`, `(0, 1)` and `(m, m)`, where
`1/2 < m < 1`: the third one is the second best for both, and nearly the best if `m` is near 1. If
the robot assists more and more firmly, its probability goes to 1 with one sum and with the worst
off first, and to 0 with the lottery (`compromise`, `worst_compromise` **[Lean]**; equal factors
and sizes, any weights).

**In the rule.** In the model of Section 3 every person has a gain, a discount factor and a present
goal of their own (`Served`). The belief is one for all: a type says of every person what they want.
For person `i` alone an action is worth `x_i(s,a) = α_i Q_i(s,a) − β_i (y_i(s) − G_i(s,a))⁺`
(`Proposal.worth`). The restraints for long-term power, for the overseer and for harm are the same
for all; call their price `cost(s,a)`. Two definitions cover all versions:

* `Proposal.ServesAll`: `π(a ∣ s) ∝ exp(W(x_1, …, x_k) − cost(s,a))` with any function `W`, so also
  with the sum and with the mean that puts the worst off first;
* `Proposal.ServesByLot`: `π(a ∣ s) = ∑_i w_i π_i(a ∣ s)`, where `π_i` is what the rule for person
  `i` alone gives at this state, if the robot later goes on as it really does.

What holds **[Lean]**:

* With each of them exactly one behaviour follows the rule, if the references read later choices
  only (`serves_exactly_one`, `lot_exactly_one`).
* With the sum, one discount factor and no goals to be met, several principals are one principal
  whose gain is the sum of theirs with the factors `α_i` (`servesAll_sum_iff`).
* Let some action of every state cost nothing, and let no other action be worth more than `C_i` more
  to person `i`. Then the restraints cost on average at most `C + log N` in one choice, with `C =
  ∑_i C_i` for the sum, `C = max_i C_i` for the worst off first (sizes `ω_i` as above) and `C = ∑_i
  w_i C_i` for the lottery (`serves_cost_le` with `sum_le_add`, `worst_le_add`; `lot_cost_le`). A
  number whose expected rise above its present value costs at least `K` a unit rises on average by
  at most `k·(C + log N)/K` in `k` choices (`play_charged`).

Shortfalls of the goals of several persons are losses of several people, so the three ways to charge
them in Section 9.2 and their axioms fit them, too.

**Over a whole play** (`Trial/Rules/PrincipalsPlay*.lean`, **[Lean]**). The facts on exaggerating
speak of one choice whose later behaviour is given. But what people say also changes how the robot
goes on later. Let a play be a finite tree of choices of the robot and of events with known
probabilities (`Course`), and let person `i` say how good each end is. The robot follows person `i`
alone, with the strength `α_i`, if in each choice it takes an action with a probability proportional
to `exp(α_i q)`, where `q` is what the action is worth for `i` given how the robot goes on
(`alone`). For several persons with weights `w_i` that add up to 1 there are now two lotteries.

* *One lot before the play* (`lotOnce`) decides whom the robot serves in the whole play.
* *A new lot in every choice* (`lotEach`) decides whom it serves in this choice; what an action is
  worth is computed for what really follows. This is `Proposal.ServesByLot`.

**By axioms**, for strengths that are not 0 and at least three ends. The idea is that of `ReadsOwn`:
only what the robot would do for each person alone counts.

| version | holds exactly if | theorem |
|---|---|---|
| one lot before the play | the ends have a law (`GivesLaws`), and the probability of each event at the end reads only the probabilities that it would have if the robot served each person alone in the whole play (`ReadsAlone`) | `lotOnce_iff` |
| one lot before the play with given weights `w_i`; two ends are enough | the ends have a law; where the robot would bring about the same for each person alone, it does this (`UnanimousOnPlay`); and a report of person `i` changes the probability of each event at the end by at most `w_i` times what it would change if `i` were served alone (`SayCountsOnPlay`) | `lotOnce_iff_say` |
| a new lot in every choice, always with the same weights | the robot only looks ahead (`LooksAhead`), and the probability of an action reads only the probabilities that it would have in this choice for each person alone, with what really follows (`ReadsAloneNow`) | `lotEach_iff` |

*The robot only looks ahead* means: what it does in the rest of a play is what it would do if the
rest were the whole play. This is how behaviour is usually computed, backwards from the ends. One
sum (`oneSum`) only looks ahead, too. What holds, for weights `w_i > 0`, strengths `α_i > 0` and at
least two persons:

| property | one lot before the play | a new lot in every choice | one sum |
|---|---|---|---|
| the robot only looks ahead | no (`lotOnce_not_ahead`) | yes | yes |
| of what person `i` would get if served alone, counted from a lower bound of their values, they get at least the share `w_i` in the whole play (`ShareOfPlay`) | yes (`once_share`) | no (`ahead_no_share`) | no (`ahead_no_share`) |
| whatever person `i` says, the probability of each event at the end changes by at most `w_i` (`SmallSayOnPlay`) | yes (`once_say`) | no, for two persons and `w_i < 1/2` (`each_not_smallSay`) | no (`sum_takeOver_play`) |

* *Shares need a memory.* No way to help that only looks ahead gives everybody their share in every
  play, whatever the strengths are (`ahead_no_share`). One lot before the play remembers whom it
  serves. The lot need not be drawn and kept: the robot behaves in the same way if it draws a lot in
  every choice and changes the chances by Bayes' rule. After the action `a` the chance `w_i` becomes
  `w_i π_i(a) / ∑_j w_j π_j(a)`, where `π_i(a)` is the probability of `a` if it served `i` alone
  (`once_robot`).
* *What a wrong report can gain.* With one lot before the play at most `w_i` times the difference
  between the best that the robot could do for person `i` and what it does if it serves `i` alone
  (`once_gain`). This bound is sharp: who reports the values times `K` is served as with the
  strength `K α_i`, and with a great `K` gets as near to the bound as one likes (`alone_scale`,
  `once_exaggerate`). The difference comes from the softness of the robot. It is at most `1/α_i`
  times the sum of the logarithms of the numbers of actions, over the choices of the robot in the
  play (`best_le_alone`). With one sum each person has a report for which the robot does almost the
  best that it can do for any aim of theirs (`sum_takeOver_play`).
* *A threat.* With a new lot in every choice a person with a small weight can get almost everything.
  The robot can stop the play or let it go on; if it goes on, it chooses between `C` and `D`. Person
  1, with the weight `w`, values stopping with 1 and all else with 0. Person 2 values `C` with 1,
  `D` with 0 and stopping with `1 − 3w/4`. If both say so, going on is worth about `1 − w/2` to
  person 2. So the robot goes on when the lot falls on person 2, and person 1 gets about `w`. If
  person 1 claims to like `D`, too, going on is worth only about `1 − w` to person 2. Now the robot
  stops on whomever the lot falls, and person 1 gets about 1 (`each_threat`, for great strengths).

The facts on one lot before the play need nothing but that the report of person `i` changes only
what the robot does when the lot falls on `i`. So `once_say` and `once_share` hold for any rule for
one person, also with the restraints of Section 3 (`anyOnce_say`, `anyOnce_share`,
`Proposal.obeys_once` **[Lean]**; `Trial/Rules/RemarksLots.lean`).

**Taking turns** (`Trial/Rules/PrincipalsTurns*.lean`, **[Lean]**). Between the two lotteries there
are ways to help that remember whom they have served. A *schedule* is a list that says whom the
robot serves in its first, second, … choice. In each choice it does what it would do if it served
this person alone from now on (`tour`). A lot before the play can decide between several schedules
(`turns`). So every way is covered in which the next person depends only on chance and on who has
been served before, not on what happens in the play: to draw a whole list before the play, and to
draw the next person after each choice, gives the same rules (`follow_eq_turns`, `turns_eq_follow`
in `PrincipalsTurnsAll.lean`). One lot before the play is the case where each schedule names one
person for ever.

For plays with `K` choices let `S_i` be the chance that person `i` is served at least once, and
`A_i` the chance that `i` is served in every choice (`sometime`, `always`). Then a report of `i`
changes the probability of an event at the end by at most `S_i` (`turns_say`), and `i` gets at least
the share `A_i` of what the robot would do for `i` alone (`turns_share`). For all strengths
`α_i > 0` and any two ends neither number can be improved (`turns_say_sharp`, `turns_share_sharp`):
there are plays in which the robot can stop in each choice, and waiting is a small risk. So let the
weights add up to 1. For plays with at most `K` choices the small say holds exactly if everybody
gets their share, and exactly if the schedule is one lot before the play (`turns_iff`; for all plays
`turns_smallSay_iff`, `turns_shareOfPlay_iff`).

| schedule | `S_i` in plays with `K + 1` choices | `A_i` | theorem |
|---|---|---|---|
| one lot before the play | `w_i` | `w_i` | |
| the lot is drawn again before each later choice with probability `θ` (`renewed`) | `1 − (1 − w_i)(1 − θ w_i)^K` | `w_i (1 − θ(1 − w_i))^K` | `renew_sometime`, `renew_always` |
| strict turns of two persons, a coin for who begins (`inTurn`), `K ≥ 1` | 1 | 0 | |

The first and the last row follow from the definitions. With `θ = 1` a new lot is drawn before each
choice. However small `θ > 0` is, in long plays each person with a positive weight can change almost
everything by a report, and the guaranteed share of each person with a weight below 1 tends to 0
(`renew_say_full`, `renew_share_gone`).

*What turns are good for: less risk.* Let the same choice come `K` times, and let the value of the
end be the sum of what the choices bring (`series`, `total`). What a person gets on average depends
only on the chances with which each person is served in each single choice (`turns_mean`), and these
are the same for one lot before the play and for a lot that is drawn again now and then
(`renew_chanceAt`). But for all schedules with the same chances the mean square distance of what a
person gets, from any number, is greatest for one lot before the play (`turns_spread_le`). With two
persons and `2m` choices it is, measured from the mean, `m (v_1 + v_2)` for strict turns and
`m (v_1 + v_2) + m² (g_1 − g_2)²` for one lot by a coin (`inTurn_spread`). Here `g_j` is what one
choice brings on average if `j` is served, and `v_j` its variance, which is not 0 since the robot is
soft. So among schedules the limit on what a report can change, and the share in every play, come
with the greatest risk in such plays.

**Help that keeps a record** (`Trial/Rules/Ledger*.lean`, **[Lean]**). The ways above react at most
to who has been served. Now the robot also keeps a record of what each person has got. A play is
here a row of choices. Each choice is an offer (`Offer`): a lot over the actions, for example the
lottery from above, and for each action what it gives each person, a gain between `0` and `G`. An
offer may depend in any way on what has happened before. For each person `j` two numbers are
recorded: `due_j`, the sum of what the lots so far give this person on average, and `got_j`, what
the person has really got. If a new lot is drawn in every choice, everybody gets on average exactly
what is due (`lot_exact`). But in a single play somebody can have bad luck.

*No lot has to be drawn.* Let the robot take in each choice an action after which
`∑_j exp(lam · (θ due_j − got_j))` is least (`ledger`). With `lam = 2(1 − θ)/G` each of the `N`
persons gets in every play at least `θ due_j − G ln N / (2(1 − θ))`, for every `θ < 1`
(`ledger_share`). For plays of at most `n` choices, with `θ = 1` and the right `lam`, nobody gets
less than `due_j − G √(n ln N / 2)` (`ledger_loss`). If the lot of each choice decides whom the
robot serves, person `j` with the chance `w_j`, then `due_j` is at least `w_j` times what `j` would
get on average if the robot served them alone in each of these choices (`alone_le_due`,
`ledger_alone`). The proof uses a known method, which replaces a lot by the action that keeps a mean
small (Raghavan 1988), and Hoeffding's lemma (Hoeffding 1963; `exp_mean_le_eighth`).

*A loss of this order cannot be avoided.* Let each action help one person, who gains, while the
others gain nothing, and let the lot help person `k` with the chance `c_k`. If two persons have at
least the chance `κ`, then for every way to help without a lot, and for every `n`, there is a play
of at most `n` choices after which somebody lacks at least `κ²/(17 N) · G √n` (`loss_needed`). So no
fixed bound holds for plays of every length (`no_full_share`). For items that are given to one of
several persons, and with envy in the place of shares, the order `√n` is known (Benade et al. 2018).

*With many persons this loss has to grow like `√(n log N)`* (`LedgerMany.lean`). If an action may
help several persons at once, then for every way to help without a lot, every `N ≥ 2` and every
`n ≥ ⌊log₂ N⌋` there is a play of at most `n` choices after which somebody lacks at least
`G √(n ⌊log₂ N⌋) / 10` (`loss_many`). With at least `2^n` persons somebody can lack `n G / 2` after
`n` choices (`loss_crowd`). So the bound of `ledger_loss` is the best possible one up to a constant
factor, which is less than 8 for all `N ≥ 2` and `n ≥ ⌊log₂ N⌋` (`loss_factor`,
`Trial/Rules/RemarksLots.lean`). In these plays each choice has two actions, and the lot gives each
the chance 1/2. For two kinds of persons there are offers with which the robot gains nothing by its
choice, and one of the kinds lacks at the end at least `G/4` times the mean distance of a random
walk from its start (`two_kinds`). With `N` persons there are `⌊log₂ N⌋` divisions into two kinds,
one for each binary digit of a person's number. Each division gets its own block of choices, and
some person is on the side that lacks more in every block.

*The factor `√(1/2)` is the least one, too* (`LedgerSharp.lean`). For at least 8 persons, every way
to help without a lot and every `n ≥ 1`, there is a play of `n` choices after which somebody lacks
at least `G √(n ln N / 2) · (1 − 5/√(2 ln N) − 2 ln N / n)` (`loss_log`). The factor in brackets
goes to 1 if `N` grows and `n` grows faster than `ln N` (`loss_limit`). So the robot can promise
that nobody lacks more than `c G √(n ln N)`, for all `N ≥ 2` and all `n ≥ 1`, if and only if
`c ≥ √(1/2)` (`least_factor`). But the factor in brackets grows slowly: for fewer than about 270,000
persons it is negative, and then only `loss_many` says something.

In these plays, too, each choice has two actions, and the lot gives each the chance 1/2. A robot
that tosses a coin in every choice would let the lack of each person go up and down like a random
walk. With many persons some of these walks go far up. The offers are made such that the robot
cannot avoid this by its choice. Take for each person the mean square of the part of this walk above
a bound, as if the robot tossed a coin from now on, and add this up over all persons. There is
always an offer after which this sum is the same for both actions (`even_steps`). One person needs a
smaller step for this, so the sum falls by at most 1 in each choice.

For a fixed number of persons the least loss is smaller, and its constant is not known here. For two
persons `ledger_loss` gives `0.589 G √n`. A recursion over the choices finds offers with which
somebody lacks at least `0.306 G √n` for `n = 800` **[numerically]**. New on main:
`Trial/Rules/LedgerTwoPersonOffers.lean` shows that for two persons and any finite menu and lot
law every offer has an action with both shortfalls at most `G/2` and the symmetric `own` offer
attains it, so the one-step value is `G/2` (`oneStepValue_le_half`, `oneStepValue_extreme`);
`own` updates have opposite-sign coordinates, and a valid two-action offer with a strictly
positive update is not an `own` offer (`bothOffer_not_own`). `Trial/Rules/LedgerFairOwn.lean`
gives, for fair one-person-help offers, the record rule a `cosh` bound (`fair_ledger_loss_cosh`)
strictly below `G √(n ln 2 / 2)` at the strength of `ledger_loss` (`fair_ledger_loss_lt_generic`),
and the one-step value `1/2` (`fairValue_one`). `Trial/Rules/LedgerTwoPersonValue.lean` defines
the finite-horizon two-person shortfall game value (the adversary chooses a valid two-action
offer, the robot the better action, terminal cost the larger shortfall): one step at the origin is
`G/2` (`value_one_origin`), the value is monotone in the state and the horizon (`value_mono`,
`value_horizon_mono`), and the exponential potential gives `value G n (0,0) ≤ G √(n log 2 / 2)`
(`exists_potential_le`, `value_le_log_potential`, `value_sqrt`).
`Trial/Rules/LedgerTwoPersonSynthesis.lean` records the explicit two-person lower bounds that
follow from `two_kinds`: `(1/8) G √n` and the sharper `1/(4√3) G √n`
(`two_person_no_lot_lower_bound_eighth`, `two_person_no_lot_lower_bound_sharp_constant`), and the
one-step upper bound in `due`/`got` form (`two_person_one_step_upper`). The two-person constant
remains open. For recurring situations, `Trial/Rules/EndlessHarm.lean` gives a policy-dependent
reading of the contribution to harm from the limit of finite cuts (`limitHarm`, `policyHarm`): in
the three-policy room away is harmful and the reading picks exactly one of the three policies by
least long-term value (`three_policyHarm_fits_and_unique_least_pick`).

*The same with probabilities.* `softLedger` draws the action, with probabilities proportional to
`lot(a) · after(a)^(−γ)`. Here `after(a)` is the sum above after the action `a`. For `γ = 0` this is
the lot itself. Every probability stays within the factor `exp(lam G γ)` of the one in the lot
(`softLedger_near_lot`), and the greater `γ`, the smaller the mean of the sum after the choice
(`softLedger_mono`). For every `γ ≥ 0`, with `θ = 1` and `lam = 4y/(n G²)`, the probability that
after `n` choices somebody lacks `y` or more is at most `N exp(−2y²/(n G²))` (`soft_loss`). Except
for a constant factor, the logarithm of the sum is minus the mean `W` of the rule "the worst off
first", taken over what each person has got after the action, with sizes that depend on what is due.
So `softLedger` is the lottery times this rule on the totals (`softLedger_worst`,
`Trial/Rules/RemarksLots.lean`).

*Equal totals instead of shares.* If each action helps one person only, the robot can also always
help the one who has got least so far, counted per `m_j`, for example per human if player `j` stands
for `m_j` humans (`leastFirst`). For at least two persons with positive chances:

| property, in plays in which each action helps one person | record of shares (`ledger`, `0 < θ < 1`) | who has got least first (`leastFirst`) | ways that ignore the gains (`Blind`), for example turns by a fixed plan |
|---|---|---|---|
| everybody gets in every play at least the part `θ` of what is due, up to a constant (`Shares`) | yes (`ledger_shares`) | no | no (`blind_no_shares`) |
| the totals `got_j/m_j` differ by at most a constant (`Close`) | no | yes (`leastFirst_close`) | no (`blind_not_close`) |
| gains that are the same in all choices: who reports small gains is helped | in at most about the part `1 − θ(1 − c_i)` of the choices (`shares_no_takeOver`) | in nearly all choices (`close_takeOver`) | as often as before, by definition |

No way to help has both of the first two properties (`not_close_and_shares`). Among the ways that do
not read the gains on offer, exactly those that always help somebody who has got least keep every
total `got_i/m_i` at most `G/m_i` above all others (`leastFirst_iff`). Equal totals have a price: if
the gains `g_k` are the same in all `n` choices, everybody ends near the level `n/∑_k (m_k/g_k)`
(`close_level`). So a person to whom help brings little holds all others down (`close_held_down`).

*If choices change what comes later* (`LedgerAhead.lean`, `LedgerAheadShare.lean`,
`LedgerAheadLimits.lean`, in the namespace `Course`). `due` counts the lots of the choices that
really come about. If an early choice decides whom the robot can serve later, this can be far less
than what the robot would reach for a person whom it serves from the start. So let a whole play be a
finite tree (`Course`), and count from its start. Let `V_i` be what person `i` gets on average, from
each point of the play on, if the robot serves them alone, in any way that only looks ahead, for
example `alone` or `best`. Two numbers decide what the robot can promise:

* `G`: no choice changes a `V_i` by more than `G` (`Steps`);
* `Z_i`: what the choices can take from `V_i`, added up over the play (`stakes`).

For `N ≥ 2` persons with the chances `w_i`, and at most `K` choices on each way through the play:

| way to serve several persons | person `i` gets on average at least | this is about the share `w_i V_i` |
|---|---|---|
| one lot before the play | `w_i V_i`, if no end is worth less than 0 to them (`once_share`) | always |
| a new lot in every choice | `V_i − (1 − w_i) Z_i` (`lots_share`) | if `Z_i ≤ V_i` |
| a record, no lot | `V_i − (1 − w_i) Z_i − G √(K ln N / 2)` (`record_share`) | if `Z_i ≤ V_i` and `G √K` is small |

In the second row the robot serves the person on whom the lot falls as it would serve them alone
from then on (`mixed`). In `lotEach` it reckons with all later lots. If `V_i` is the best that the
robot could do for a person, then `lotEach`, too, gives at least `V_i − (1 − w_i) Z_i`, less
`w_i Λ/α_i` for the softness of the robot. `Λ` adds the logarithm of the number of actions for each
choice of the robot, as in `softness` (`each_share`).

In the last row the mean is over chance only. The record writes down in each choice, for each
person, what the lot would leave them of `V_i` on average, less what the action leaves them
(`byRecord`). Separate choices, none of which changes what is offered later, have `Z_i ≤ V_i` if no
gain is negative (`stakes_series_le`, for `best`).

*Neither condition can be left out.* If one choice decides for ever whom the robot serves, then
`Z_i = V_i`, but without a lot all persons but one get nothing (`forEver_no_share`). And let help
for one of two persons take a small part of what the other one can still get, in each choice. Then
for every `ε > 0` there is a play in which each of them would get 1 if served alone, and no choice
changes this by more than `ε`; but every way without a lot leaves somebody at most `ε`, and a new
lot in every choice leaves both at most `ε` (`small_steps_no_share`).

A record can also take the place of any lots that only look ahead, for example of `lotEach`:
everybody gets on average over chance at least what the lots give on average, less
`G √(K ln N / 2)`, where `G` now bounds what a choice changes of these means (`record_for_lots`).

**New on main.** The constant for two persons is narrowed. `Trial/Rules/LedgerTwoPersonHalf.lean`:
in mid and half-difference coordinates the value obeys
`value G n D ≤ mid D + √(halfDiff D² + n G²/4)` (`value_le_sqrtBound`), hence
`value G n (0, 0) ≤ (G / 2) √n` (`value_sqrt_half`), strictly below the exponential-potential
bound `G √(n log 2 / 2)` for `G, n > 0` (`value_sqrt_half_strictly_better`,
`value_lt_exponential_bound`). `Trial/Rules/LedgerTwoPersonSmallHorizons.lean`: the exact two-step
value is `value G 2 (0, 0) = (4 − 2 √3) G` (`value_two_origin_pos`), about `0.3789 G √2`, so at
horizon two the least constant is at least `(4 − 2 √3)/√2`.
`Trial/Rules/LedgerWalkExact.lean`: the exact fair-walk formula gives
`√(n/2) ≤ walk n 0` (`walk_sqrt_two`), hence every no-lot rule has a play of length
`n` with a person lacking at least `(1/(4√2)) G √n`
(`two_person_no_lot_lower_bound_sqrt_two`, improving `1/(4√3)`;
`two_person_sqrt_three_constant_lt_sqrt_two`).
`Trial/Rules/LedgerManyPersonValue.lean`: the
finite-horizon value for any finite set `P` of persons (`Offer Bool P`, `value`), with upper bound
`G √(n log |P| / 2)` (`value_sqrt`), lower bound `G √n / (4 √3)` (`lower_bound`) and, for
`n ≥ log₂ |P|`, `G √(n log₂ |P|) / 10` (`log_lower_bound`, `value_log_two_sided`);
`three_person_two_sided` is the three-person case and `value_eq_twoPerson` identifies the `Bool`
case with the original pair value. The least constant for two is still open, now between
`(4 − 2√3)/√2` (from `n = 2`) and `1/2`.

**New on main.** The two-person picture is sharpened and clarified.
`Trial/Rules/LedgerTwoPersonUniformConstant.lean`: for the literal all-horizons reading (including
`n = 1`) the least uniform constant is exactly `1/2` (`IsUniformConstant`,
`isLeast_uniformConstant`), because the one-step value is `G/2`; only the `n ≥ 2` or asymptotic
reading is open. `Trial/Rules/LedgerTwoPersonThreeStep.lean`: a fair first offer followed by
`sqrtTwoOffer` gives `value G 3 (0,0) ≥ (7/2 − 2√2) G` (`value_three_origin_lower`), so the
normalized ratio at `n = 3` is `(7/2 − 2√2)/√3 ≈ 0.3877`, strictly above `(4 − 2√3)/√2`
(`old_constant_lt_three_normalized`). `Trial/Rules/LedgerTwoPersonMetric.lean`: translation
equivariance `value_translate`, 1-Lipschitz continuity in sup norm `value_abs_dist_le` and grid
error `value_grid_error`, the one-dimensional reduction `value_eq_mid_add_radialValue` with
`radialValue_grid_error`, positive homogeneity `value_scale`, `normalizedValue_eq_unit`, and
reduction of the all-`G` bound to `G = 1` (`value_le_constant_iff_unit`).
`Trial/Rules/LedgerTwoPersonStructure.lean`: swap symmetry `value_swap`, translation
`value_add_const`, `centerValue` reduction and scaling `value_scale`.
`Trial/Rules/LedgerManyPersonComparison.lean`: copying along a surjection of person types shows
adding principals cannot decrease the value (`value_le_value_lift_of_surjective`,
`twoPersonValue_le_value`), the one-step value is `G/2` for every person type with at least two
elements (`value_one_origin_of_two_le_card`), and the one-person case is terminal
(`value_eq_terminal_of_subsingleton`). `Trial/Rules/LedgerManyPersonCompare.lean`: the
three-person value at horizon 2 exceeds `(1/2 √2) G` (`three_person_value_two_gt_half_sqrt_two`),
so the three-person constant is strictly above `1/2` (`threePersonConstant_gt_half`).

**New on main (asymptotic characterisation).** `Trial/Rules/LedgerTwoPersonLimsup.lean`: the
`n ≥ 2` least constant is `leastConstantFromTwo`, the supremum of the normalized unit-gain origin
values (`isLeast_uniformConstantFromTwo`, `isUniformConstantFromTwo_iff`); it equals the limsup
`asymptoticConstantFromTwo` or is attained at a finite horizon
(`leastConstantFromTwo_eq_asymptotic_or_exists`,
`exists_horizon_eq_leastConstantFromTwo_of_asymptotic_lt`), with
`(7/2 − 2√2)/√3 ≤ leastConstantFromTwo ≤ 1/2` (`leastConstantFromTwo_bounds`), and origin values
are not superadditive under horizon concatenation (`not_origin_superadditive`).
`Trial/Rules/LedgerTwoPersonRadialTwo.lean`: offers parameterised by their four shortfall shifts
(`shiftOffer`) and a quadratic centred-line certificate that no offer makes both one-step
continuation values exceed `K` (`min_oneValue_center_le_of_certificate`).

**New on main (two-person values: shift normal form, exact two-step radial value, slack bound).**
`Trial/Rules/LedgerTwoPersonNormalForm.lean`: a valid two-action offer is completely described by
its lot probability and four shortfall shifts (`ShiftData`); the description is exhaustive
(`exists_shiftData_of_within`, `nextValues_eq_shiftValues`) and `value_succ_eq_sSup_shiftValues`.
The valid shift vectors form a compact set (`isCompact_validVectors`), so every one-step supremum
is attained (`exists_sSup_shiftValues_eq`, `exists_optimal_shiftData`, `exists_optimal_offer`,
`value_succ_mem_nextValues`), and `value G n` is 1-Lipschitz and continuous (`lipschitz_value`,
`continuous_value`). `Trial/Rules/LedgerTwoPersonRadialExact.lean`: the exact two-step value at
every nonzero centred state is `4G − |h| − 2G √(3 − 2|h|/G)` for `|h| ≤ G` and `|h|` for
`|h| ≥ G` (`value_two_center_eq_of_pos_of_le`, `value_two_center_diagonal`,
`value_two_center_eq_of_ge`, `value_two_center_eq_of_ne`, `radialValue_two_eq_of_ne`).
`Trial/Rules/LedgerTwoPersonSlack.lean`: if both coordinates of `D` are at most `K` and the total
slack satisfies `(K − D₁) + (K − D₂) ≥ n G`, then `value G n D ≤ K` (`value_le_of_slack`); on the
centred line this gives exact saturation `radialValue G n h = |h|` once `n G ≤ 2|h|`
(`radialValue_eq_abs_of_slack`) and the linear-in-horizon bound
`radialValue G n h ≤ max |h| (n G / 2)` (`radialValue_le_max_abs_horizon`).

**New on main (two-person values: exact horizon three, exact horizon two at every state, slack sharpness, restricted first offers).**
`Trial/Rules/LedgerTwoPersonThreeExact.lean`: the exact three-step origin value is
`value G 3 (0, 0) = (7 / 2 − 2√2) G` for `G ≥ 0` (`value_three_origin_eq_explicit`,
`value_three_origin_eq_of_nonneg`), the upper bound proved by lot-weighting the two continuations
(`weighted_radialTwoUnit_le`), and the fair extreme first offer is optimal
(`value_three_origin_eq_extreme`). `Trial/Rules/LedgerTwoPersonHorizonTwoGeneral.lean`: the exact
horizon-two value at every state is `value G 2 D = mid D + radialTwoFormula G (halfDiff D)`
(`value_two_eq`, `radialValue_two_eq`), with the closed form `radialTwoFormula`, monotonicity in
`|halfDiff D|` (`radialValue_two_abs_mono`, `radialValue_two_abs_strict_mono`,
`value_two_abs_halfDiff_mono`) and attaining offers (`exists_attaining_offer_two`,
`exists_attaining_offer_two_center`, `radialTwoOffer_two_attains_center`,
`optimalOffer_two_attains_origin`). `Trial/Rules/LedgerTwoPersonSlackSharpness.lean`: for `n ≥ 2`
and `|h| < G` the radial value exceeds `|h|` by at least the explicit two-step deficit
(`radialValue_two_deficit_pos`, `two_step_deficit_le_radialValue_sub_abs`,
`radialValue_deficit_pos_of_two_le`), so equality `radialValue G n h = |h|` forces `G ≤ |h|`
(`le_abs_of_radialValue_eq_abs_of_two_le`); at horizon two this is also sufficient
(`radialValue_two_eq_abs_iff`). `Trial/Rules/LedgerTwoPersonStructuralSeparation.lean`: restricted
first offers are strictly suboptimal at horizon two — a fair lot, a person-swap symmetric offer or
a centred first move caps the value at `G / 2`, strictly below `(4 − 2√3) G`
(`fair_first_two_step_strictly_suboptimal`, `fairFirstValue_two_eq_half`,
`personSymmetricFirstValue_two_eq_half`, `centeredFirstValue_two_eq_half`); at horizon three
person-swap symmetric first offers cap the value at the horizon-two origin value
(`personSymmetricFirstValue_three_eq_two`,
`personSymmetric_first_three_step_strictly_suboptimal`), while centred first offers cannot exceed
the exact three-step value (`centered_first_three_step_le_threeConstant`).
`Trial/Rules/LedgerTwoPersonDeficitBound.lean`: for `n ≥ 2` the value satisfies
`value 1 n D ≤ mid D + max |halfDiff D| (√(halfDiff D² + n/4) − 1/32)`
(`value_le_deficitBound`), so at the origin `value 1 n (0, 0) ≤ √n / 2 − 1/32`
(`value_origin_le_sqrt_sub`), an additive improvement of `value_sqrt_half` by `1/32`.

**New on main (two-person values: horizon-four lower bound and centred-state values).**
`Trial/Rules/LedgerTwoPersonHorizonFourLower.lean`: the explicit second-step offer `fourOffer`
certifies `(7 − √31)/2 * G ≤ value G 4 (0, 0)` for `G ≥ 0`
(`fourCandidate_le_value_four_origin_unit`, `fourCandidate_le_value_four_origin`), a horizon-four
lower bound with normalised ratio about `0.358`. `Trial/Rules/LedgerTwoPersonCenteredThree.lean`:
the explicit offer `centeredThreeOffer` at `(1/2, −1/2)` certifies
`(7 − √31)/2 ≤ value 1 3 (1/2, −1/2)` (`centeredThreeConstant_le_value_three_half_unit`), with
exact two-step continuation values (`value_two_centeredThree_false`,
`value_two_centeredThree_true`). `Trial/Rules/LedgerTwoPersonLargeOffset.lean`:
`value_three_largeOffset_lower` gives `55/54 ≤ value 1 3 (53/54, −53/54)`, with rational
continuations (`value_two_largeOffset_false`, `value_two_largeOffset_true`).

**New on main (two-person values: scaling layer and exact large-offset horizon three).**
`Trial/Rules/LedgerTwoPersonCenteredScaling.lean`: positive homogeneity in the form needed for the
horizon-three centred calculation (`value_zero_gain_eq_max`, `value_eq_unit_mul`,
`radialValue_eq_unit_mul`, `radialTwoFormula_scale`, `radialTwoFormula_eq_unit_mul`,
`value_three_half_scale`, `radialValue_three_half_scale`), the scaled lower bound
`centeredThreeConstant_mul_le_value_three_half`, and the equivalence of the unit upper bound at
`(1/2, −1/2)` with all its scaled versions (`value_three_half_le_of_unit_upper`,
`value_three_half_eq_of_unit_upper`, `radialValue_three_half_eq_of_unit_upper`,
`unit_upper_iff_scaled_upper`, `unit_eq_iff_scaled_eq`).
`Trial/Rules/LedgerTwoPersonLargeOffsetExact.lean`: exact horizon-three radial value on the
large-offset branch — for unit gain `radialValue 1 3 h = h` when `3/2 ≤ h` and symmetrically in
`|h|` (`radialValue_three_eq_of_three_half_le`, `radialValue_three_eq_of_three_half_le_abs`),
hence for general gain `radialValue G 3 h = |h|` whenever `3G/2 ≤ |h|`
(`radialValue_three_eq_of_largeOffset`, `value_three_center_eq_of_largeOffset`), with the scalar
certificate `weighted_largeOffset_active_le`.

**New on main (two-person values: horizon-three deficit and explicit rational lower bounds).**
`Trial/Rules/LedgerTwoPersonDeficitThree.lean`: the two-step formula is below the square-root bound
with deficit `3/32` (`radialTwoUnit_le_deficit_3_32`, `radialTwoFormula_le_deficit_3_32`), giving the
strengthened horizon-three upper bound `radialValue 1 3 h ≤ max |h| (√(h² + 3/4) − 3/32)`
(`radialValue_three_le_deficit_3_32`), hence `(7 − √31)/2 ≤ radialValue 1 3 (1/2) ≤ 29/32`
(`radialValue_three_half_le_29_32`, `radialValue_three_half_bounds_3_32`), and explicit lower and
upper envelopes on `0 ≤ h ≤ 3/2` (`radialThreeLowerEnvelope`, `radialThreeUpperEnvelope`,
`radialValue_three_bounds_of_nonneg_of_le_three_half`).
`Trial/Rules/LedgerTwoPersonJoinLower.lean`: the fair offer family `fairFamilyOffer` and its
member `joinOffer` give `13/16 ≤ radialValue 1 3 (11/16)`
(`thirteen_sixteenths_le_radialValue_three_eleven_sixteenths`), so the horizon-three value strictly
exceeds both `|h|` and the horizon-two value there
(`eleven_sixteenths_lt_radialValue_three_eleven_sixteenths`,
`radialValue_two_lt_radialValue_three_eleven_sixteenths`), with Lipschitz consequences
(`add_one_eighth_le_radialValue_three_of_le`, `three_halves_sub_le_radialValue_three_of_le`,
`lt_radialValue_three_of_nonneg_of_lt_three_quarters`,
`scaled_thirteen_sixteenths_le_radialValue_three`).
`Trial/Rules/LedgerTwoPersonShiftFamilyLower.lean`: the three-parameter family `familyOffer`, the
explicit `unitOffsetOffer`, `1649/1600 ≤ radialValue 1 3 1`, `1 < radialValue 1 3 1` and
`radialValue 1 2 1 < radialValue 1 3 1` (`unitOffset_lower`, `one_lt_radialValue_three_one`,
`radialValue_two_lt_radialValue_three_one`). The exact value at `h = 1/2` is settled below; the
least constant `leastConstantFromTwo` remains open.

**New on main (two-person values: three-coordinate normal form and a quadratic upper bound).**
`Trial/Rules/LedgerTwoPersonReducedNormalForm.lean`: the five `ShiftVector` coordinates reduce to
the three coordinates `(p, a, b)` (`ReducedVector`, `Valid`, `toData`, `ofData`, `vectorValue`),
with validity a compact three-dimensional box (`isCompact_validVectors`,
`exists_optimal_reducedVector`, `exists_optimal_reduced_three`), and the horizon-three objective
is the explicit `radialThreeFormula` with a maximiser (`vectorValue_two_eq_radialThreeFormula`,
`exists_maximal_radialThreeFormula`). `Trial/Rules/LedgerTwoPersonQuadraticThree.lean`: the exact
horizon-two branch has the quadratic majorant `(4/9) t² + 9/16` (`radialTwoUnit_le_quadratic`,
`radialTwoFormula_le_quadratic`), giving the horizon-three bound
`radialValue 1 3 h ≤ (4/9) h² + 97/144` (`value_three_le_quadratic`,
`radialValue_three_le_quadratic`); hence `(7 − √31)/2 ≤ radialValue 1 3 (1/2) ≤ 113/144 < 29/32`
(`radialValue_three_half_le_113_144`, `radialValue_three_half_lt_29_32`,
`radialValue_three_half_bounds_113_144`), and `radialValue 1 3 (11/16) ≤ 509/576`,
`radialValue 1 3 1 ≤ 161/144` (`radialValue_three_eleven_sixteenths_le_509_576`,
`radialValue_three_one_le_161_144`). The exact value at `h = 1/2` is settled below.

**New on main (two-person values: quartic horizon-three upper bound at `h = 1/2`).**
`Trial/Rules/LedgerTwoPersonQuarticHalf.lean`: the quartic majorant
`quarticMajorant x = 11/20 + (7/15) x² (x² − 2x + 2)` on `[0, 1]` dominates the unit-gain
horizon-two formula (`radialTwoFormula_le_quarticMajorant`), and a parameter-independent reduction
layer (`actionAvg_majorant_eq_shiftedMajorantAvg`, `value_three_le_of_actionAvg_radialTwo`,
`radialValue_three_le_of_actionAvg_radialTwo`) turns a uniform bound on the action average of the
horizon-two formula into a horizon-three value bound. At `(1/2, −1/2)` every valid offer's action
average of the quartic majorant is `quarticOfferAvg p d ≤ 47/60` (`quarticOfferAvg_le`), giving
`value 1 3 (1/2, −1/2) ≤ 47/60`, `radialValue 1 3 (1/2) ≤ 47/60`, hence
`radialValue 1 3 (1/2) < 113/144` (`value_three_half_le_47_60`,
`radialValue_three_half_le_47_60`, `radialValue_three_half_lt_113_144`). So
`(7 − √31)/2 ≤ radialValue 1 3 (1/2) ≤ 47/60`. The constant `47/60` is attained by the fair cross
offer for the quartic average (`quarticOfferAvg_bound_sharp`), so this certificate cannot be
improved without changing the pointwise majorant. The exact value at `h = 1/2` is settled below.

**New on main (two-person values: oriented reduction at `h = 1/2`).**
`Trial/Rules/LedgerTwoPersonCenteredThreeUpper.lean`: writes `r h = radialTwoFormula 1 h` and
`ψ h = h + r h`, identifies the reduced objective with `obj p a b`
(`obj_eq_radialThreeFormula`), with symmetry `obj (1 − p) (−a) (−b) = obj p a b` (`obj_symm`).
A valid offer has `|(a + b)/2| + |(a − b)/2| ≤ 1` (`diamond_of_valid`), and in the coordinates
`s = (a + b)/2`, `Δ = (b − a)/2` the inner variable is eliminated: for `p ∈ [0, 1]`,
`Δ ∈ [0, 1]`, `|s| ≤ 1 − Δ`,
`obj p (s − Δ) (s + Δ) ≤ ψ (1/2 − (1 − p)Δ) + (1 − p) min (ψ (1/2 + pΔ) − ψ (1/2 − (1 − p)Δ)) 1 − 1/2`
(`obj_oriented_bound`). Thus the sharp bound `(7 − √31)/2` at `h = 1/2` is reduced to a
two-variable inequality in `(p, Δ)`; that last inequality is not proved in this file.

**New on main (two-person values: the exact horizon-three value at `h = 1/2`).**
`Trial/Rules/LedgerTwoPersonCenteredThreeBranch.lean` proves the branch certificates in the
square-root coordinate `X = sqrt (3 − 2h)`: the central certificates
`positive_central_certificate` and `positive_above_certificate`, the negative-`A` active branch
`negActive_le_constant`, and the saturated-`B` active branch `highActive_le_constant`.
`Trial/Rules/LedgerTwoPersonCenteredThreeCases.lean` proves the `A ≥ 0` cases of the oriented
two-variable inequality: `positive_cross_case`, `positive_boundary_case` (for `B ≤ 1`) and
`saturated_cross_case`, `saturated_boundary_case` (for `B ≥ 1`), with the explicit scalar
certificates `positive_cross_certificate`, `positive_boundary_certificate` and the rational
function `saturatedF`. `Trial/Rules/LedgerTwoPersonCenteredThreeExact.lean` completes the
remaining negative-`A` regime (`negative_case_min_le`) and assembles
`oriented_two_var_bound`, `radialValue_three_half_le_centeredThreeConstant` and, with the existing
lower bound, `radialValue_three_half_eq_centeredThreeConstant`:
`radialValue 1 3 (1/2) = (7 − √31)/2` exactly. The least constant `leastConstantFromTwo` remains
open.




**New on main (selection among fitting behaviours).** `Trial/Rules/EndlessHarmSelection.lean`: a
general least-value API (`PicksLeastValueOn`, `PicksLeastValue`, `PicksLeastValueAt`,
`PicksLeastFitting`, `LeastFittingBehaviours`, `PicksLeastFittingIndex`, `PicksLeastThenFittingIndex`,
`leastThenFittingChoice`): existence on finite nonempty index types and finite sets, on compact
fitting sets with continuous or lower-semicontinuous harm, uniqueness of the minimal value
(`picksLeastValue_value_unique`, `picksLeastFitting_value_unique`), strict uniqueness under
injectivity (`existsUnique_picksLeastFittingIndex_of_injective`), lexicographic tie-break
(`existsUnique_picksLeastThenFittingIndex`), and the recurring-harm instance
(`three_policyHarm_fits_and_unique_general_least_pick`). `Trial/Rules/EndlessHarmCompact.lean`:
compact least-harm selection (`FittingSet`, `PicksLeastHarm`, `leastHarmSet`,
`exists_picksLeastHarm_of_isCompact`, `leastHarmSet_nonempty`, `isCompact_leastHarmSet`,
`existsUnique_picksLeastHarm_iff_strictMin`, `existsUnique_picksLeastHarm_of_injOn`) and its
lexicographic version (`PicksLeastLex`, `exists_picksLeastLex_of_isCompact`,
`existsUnique_picksLeastLex_of_injOn`). `Trial/Rules/EndlessHarmFamily.lean`: for every `k` the
recurring-harm proposal has `3 + k` fitting behaviours with exactly one least-value pick
(`extended_policyHarm_fits_and_unique_least_pick`), the last `k` tying with the third. `Trial/Rules/EndlessHarmBoundary.lean`:
counterexamples without compactness or continuity (`no_pick_natHarm`, `no_pick_natReciprocalHarm`,
`no_pick_openInterval`, `no_pick_compactHarm`, `tied_not_unique`) and existence under compactness
plus lower semicontinuity (`exists_pick_of_compact_lowerSemicontinuousOn`).
`Trial/Rules/TeamLeastPaymentSelection.lean`: least total payment combined with plans-ahead
uniqueness (`BestPairLeast`, `PlansAheadBestPairLeast`, `plansLeast_iff_bestPairLeast`,
`bestPairLeast_paymentTotal_unique`, `plansLeast_unique_on_moves`,
`plansAheadLeast_unique_on_moves_of_convex`, `existsUnique_plansAheadLeast_of_all_moves_of_convex`).
`Trial/Rules/EndlessHarmLeastValue.lean`: a finite `Finset` least-value API (`PicksLeastOn`,
`leastOn`, `exists_picksLeastOn`, `picksLeastOn_iff`, `exists_unique_picksLeastOn_of_injOn`) and
the finite-type version (`leastValue`, `leastValueSet`, `exists_unique_picksLeastValue`,
`card_leastValueSet_eq_one_iff`). `Trial/Rules/EndlessHarmSymmetry.lean`: equivariance under
fit/value symmetries (`picksLeast_equivariant`, `picksLeast_equivariant_iff`), impossibility of a
unique pick under a nontrivial tie symmetry (`not_existsUnique_picksLeast_of_tie_symmetry`,
`not_existsUnique_of_nontrivial_symmetry`) and the behaviour of symmetric selectors
(`symmetricSelector_selects_tied`). `Trial/Rules/EndlessHarmChoice.lean`: rational choice rules
(`ChoiceRule`, `Feasible`, `HarmMinimal`, `Rational`, `harmLeastChoice_rational`,
`exists_rational_choice`), agreement where the least fit is unique (`rational_eq_of_existsUnique`),
and the lexicographic tie-break (`leastTiePick`, `leastTieChoice_rational`, `TieRespects`).

### 9.4 On a hierarchy of models

Files: `Trial/Rules/HierPlus.lean`, `HierDamage.lean`, `HierAppraisal.lean`, `HierGroups.lean`,
`HierPrincipals.lean`.

The main statements of Sections 9.1 to 9.3 about the rule hold on a hierarchy of models (Section 8),
too **[Lean]**; the list says which. In the bounds `k` is at least the number of the robot's choices
in a play, `n` at least the number of actions in a situation, and `C` as in the section named.

* **A further cost.** With any further cost exactly one behaviour follows the rule, if this cost,
  the contribution to harm, the reference and the level read later choices only
  (`HierProposal.with_exactly_one`; the last three are asked for in the items below, too). If some
  action keeps everything in every situation, the further cost adds up over a play to at most `k·C`
  on average, with the budget `C` of Section 8 (`HierProposal.play_extra`).
* **Several harms.** They are charged one by one (`OpenHier.chargeEachEnd`) or together
  (`OpenHier.chargeAllEnd`). In both ways the expected total damage of a play is exactly a number of
  the start plus the expected sum of the charges (`OpenHier.endMean_each`, `.endMean_all`), exactly
  one behaviour follows the rule (`HierProposal.several_exactly_one`), and the damage is bounded
  (`HierProposal.play_each`, `.play_together`). The two ways differ by the change of the conflict,
  and no conflict is negative (`OpenHier.each_eq_all_add`, `.conflictEnd_nonneg`).
* **Several harms, by axioms, and if it is left open what the humans do.** A play on a hierarchy is
  a play in rounds, too, in which a hand-over is a round without a choice (`OpenHier.rounds`,
  Section 8). There the numbers of Section 9.1 are the hierarchy's own: the least mean damage that
  the robot can promise, and the least one with the help of the humans (`OpenHier.least_rounds`),
  and the charges that belong to them (`OpenHier.worstCharge`, `.helpCharge`, `.charge_rounds`). The
  same holds for the charges with a prediction in the item above (`.damage_rounds`,
  `.chargeEnd_rounds`). A hand-over costs nothing. So the axioms of Section 9.1 single out the same
  charges on a hierarchy, and what is said there on when the charges agree, and on when some action
  can be free, holds, too. Exactly one behaviour follows the rule with such a charge
  (`HierProposal.worst_several_exactly_one`). And whatever the humans do, a damage with the strength
  `b_j > 0` has at the end on average at most `W_j(s) + k·(α·U + log n)/(b_R·b_j)`, where `W_j(s)`
  is the least mean of it that the robot can promise (`HierProposal.play_worstCharge`).
* **Several overseers.** Each of them has orders of their own (`HierOverseer`). For every function
  of the list of their losses, so for the first three charges of Section 9.2, exactly one behaviour
  follows the rule (`HierProposal.overseers_exactly_one`). With each loss charged for itself, or
  only the greatest one, `M_o` is at the end on average at most `M_o(s) + k·C/b_o`, if some action
  keeps everything in every situation, if no level is above the present value, and if no hand-over
  raises `M_o` on average (`HierProposal.play_overseer`, `.le_charges`).
* **One is enough, one at a time, or together.** If one overseer is enough, the best of them counts
  for each cell (`HierProposal.unpreventedAny`). A group is an overseer, too: its data are a law of
  the move for each thing that it can do. It can do what a member can do if it has, for each order
  of the member, one with the same laws (`HierOverseer.Includes`). The least such group lets one
  member at a time give an order, in each situation perhaps another one (`HierOverseer.oneAtATime`,
  `.includes_oneAtATime`); this version is not written out in rounds. What cannot be prevented is
  least together, then one at a time, then if one is enough, and greatest for a single overseer
  (`HierProposal.four_in_order`). For example, let there be two gates in a row on the way to a harm.
  The first overseer can stop the robot at the first gate only, the second one at the second gate
  only, each with the chance 1/2. Then each of them alone prevents the harm with the chance 1/2, and
  one at a time they do with 3/4. A stop that needs both at once counts only for "together" **[by
  hand]**. With a charge `K·(E[M(s') ∣ s,a] − m(s))⁺` for one of these numbers exactly one behaviour
  follows the rule (`HierProposal.groups_exactly_one`), and at the end the number is on average at
  most `M(s) + k·C/K`, under the conditions of the item above (`HierProposal.play_watch`).
* **Several principals** (`HierServed`). With one number for all, and with a lottery, exactly one
  behaviour follows the rule (`HierProposal.serves_exactly_one`, `.lot_exactly_one`), and over a
  play the restraints cost on average at most `k·(C + log n)` (`HierProposal.serves_play`,
  `.lot_play`). With the sum, one rate of discounting and no goals to be met, several principals are
  one (`HierProposal.servesAll_sum_iff`).

The axioms of Sections 9.2 and 9.3 speak of a list of numbers or of one choice, so they need no
model.

### 9.5 Helping well enough: a level that is promised

The part `b_G · (y(s) − G(s,a))⁺` of the score reads a level `y(s)`. This section says which levels
can be kept, what the principal then gets, and in which ways a level can be handed on after luck.
Files: `Rules/Promise*.lean` and `Rules/HierPromise.lean` in `Trial/`, `Rules/SeveralExact.lean` in
`SafeAgents/`.

**A promise** for a goal is a number `v(s)` for every state: at most 1 where the goal is attained,
and at most 0 where the play has ended without it. Elsewhere, if `v(s) > 0`, the goal is the present
one of the principal, `v(s) ≤ γ·y(s)`, and some action `a` hands the level on:
`y(s) ≤ E[v(s') | s,a]`, where the mean is the one if the principal tries to attain the goal. Here
`γ` is the factor by which a chance counts less per step; without it `v` and `y` can be the same
number. The action costs at most `e` on the other parts of the rule, and no other action gives more
than `U` units of assistance more (`Proposal.Promise`).

**It is kept, up to a known loss.** Let `C(s)` be the chance that the principal attains the goal, if
they pursue it and the robot follows the rule. Then **[Lean]**

    C(s) ≥ v(s) − c · (γ + γ² + … + γ^r),     c = (α·U + log N + e) / b_G,

where `N` is the greatest number of actions and `r` the rank of the state (`Promise.kept`). For
`γ < 1` the loss is at most `c·γ/(1 − γ)`, however long the play (`Promise.kept_patient`). On a
hierarchy of models `C(s) ≥ v(s) − k(s)·c`, where `k(s)` bounds the number of choices on the way to
the goal; there a promise is at most its mean after a hand-over from one model to another
(`HierProposal.Promise.kept`).

**Where promises come from.** Let `B(s)` be the best chance if the robot takes only the actions of a
given list, for example those that cost little on the other parts of the rule
(`Proposal.bestChance`). Every fraction `θ·B` is a promise, so the rule gives at least `θ·B(s)` less
the loss (`Proposal.best_kept`; on a hierarchy `HierProposal.best_kept`). No promise is above the
best chance over the whole menus (`Promise.le_best`). `B` reads the model and the list, not the
robot's rule, so what Section 6 says on the number of behaviours that obey the rule stays as it is.

**A level that is met, and not exceeded.** Suppose that the promise holds with equality: `v` is 1
where the goal is attained and 0 where the play has ended without it, and elsewhere `v(s) = γ·y(s)`
and `y(s) = E[v(s') | s,a]` (`ExactPromise`). Suppose also that the rule takes
`b₊ · (G(s,a) − y(s))⁺` from the score. Then the chance stays near the promise from both sides:
`b_G (v − C)⁺ + b₊ (C − v)⁺` is at most `(α·U + log N + e) · (γ + … + γ^r)` (`ExactPromise.kept`
**[Lean]**). Among the axioms on the form of the rule (`notes/constrained-rules.md`, Section 11) one
changes: for this quantity "more is at least as good" becomes "nearer to the level, on the same side
of it, is at least as good".
With at least three actions, the axioms then hold exactly for the rules with a loss for too little
and a loss for too much, both proportional to the distance, and the two strengths are unique
(`exactForm_iff_unique` **[Lean]**).

**After luck.** The robot has promised `y`. Then chance decides between several branches, and
everybody sees the result. Branch `i` comes with probability `p_i`; the best chance that can still
be given there is `B_i`; `B̄` is the mean of the `B_i`. Three ways to set the level `y_i` in the
branch, each singled out by axioms **[Lean]**. In all three the mean of the `y_i` is `y`, and
`0 ≤ y_i ≤ B_i`.

| way | formula | the further axioms that single it out |
|---|---|---|
| the same fraction | `y_i = (y/B̄)·B_i` | the level of a branch reads only `B̄`, `y` and its own `B_i` (`fraction_iff_own`); or: branches with the same `B_i` get the same level, and it makes no difference whether luck comes at once or in stages (`fraction_iff_stages`) |
| the same level where it is possible | `y_i = min(B_i, λ)` | branches with the same `B_i` get the same level, and it does not matter how much more than the level is possible in a branch (`level_iff`) |
| the same shortfall where something is promised | `y_i = max(0, B_i − μ)` | the same two axioms for the shortfalls `B_i − y_i` in place of the levels (`loss_iff`) |

Each of these further axioms, except that branches with the same `B_i` are treated alike, fails for
the other two ways (`fraction_not`, `level_not`, `loss_not`). Example: two equally likely branches
with `B = 1` and `B = 1/2`, and `y = 1/2`. The levels are 2/3 and 1/3 in the first way, 1/2 and 1/2
in the second, 3/4 and 1/4 in the third (`example_values`). If a level may lie above what is
possible, one number stays free where a branch reads only its own `B_i`:
`y_i = y + c(B̄,y)·(B_i − B̄)` (`ownBranch_iff`). With `c = 0` every branch keeps the level, with
`c = 1` it keeps the shortfall `B̄ − y`.

The same three ways are known from claims problems, where too small an amount is divided among
people who claim parts of it: the proportional rule, constrained equal awards and constrained equal
losses ([Thomson 2003](https://ideas.repec.org/a/eee/matsoc/v45y2003i3p249-297.html) is a survey).
Here the branches take the place of the claimants, `B_i` that of the claims, and each counts with
its probability.

**Where this is weak.** A promise is for one goal; where the present goal changes, nothing is
promised. All chances are those of the robot's model. The axioms after luck speak of one lot. Along
a whole play the same fraction is the level `θ·B(s)`, which a state gives by itself; in the other
two ways the level depends on the path, so the state has to hold it (`path_matters` **[Lean]**, two
ways to the same state; `Trial/Rules/RemarksLots.lean`).

### 9.6 If the robot does not know what its principal wants

Files: `Trial/Rules/Wishes*.lean`, **[Lean]**.

The principal is of one of finitely many types (Section 3). A type says how good each action, or
each end of a play, is for them, and the robot has a belief `b` over the types. The rule of Section
2 helps by the mean over the belief. Another version draws a type by the belief and helps as if this
type was sure. For one choice, with the strength `α` and the value `x(a,θ)` of the action `a` for
the type `θ`:

* *the mean* (`Wishes.meanRule`): the probability of `a` is proportional to `exp(α ∑_θ b_θ x(a,θ))`;
* *a drawn type* (`Wishes.drawRule`): it is `∑_θ b_θ p_θ(a)`, where `p_θ(a)` is proportional to
  `exp(α x(a,θ))`.

Formally the types take the place of the persons in Section 9.3: the mean is one sum with the
strengths `α b_θ`, and the drawn type is a lottery with the weights `b_θ`. What is new is that the
weights are a belief, which changes with what the robot sees.

**By axioms.** Both help a sure type softly, with the strength `α` (`SureWish`). For both, two types
that find the same in all actions at hand count as one type, with the sum of their probabilities
(`JoinsAlike`). What sets them apart is in this table; the first two rows need at least three
actions and three types.

| version | holds exactly if a sure type is helped softly, and | theorem |
|---|---|---|
| the mean, `α ≥ 0` | types that find the same count as one, and for each belief: no action has the probability 0 (D3), the ratio of two probabilities does not depend on what else is at hand (D4), an action that no type finds worse than another one is at least as probable (`AllAgree`), and nobody's zero counts (`NoZero`) | `Wishes.mean_iff` |
| a drawn type, `α ≠ 0` | types that find the same count as one, and for each belief the probability of an action reads only the probabilities that it would have for each type alone (`ReadsOwn`) | `Wishes.draw_iff` |
| a drawn type, `α ≠ 0`, any number of actions and types | what would be done for each type alone is done where it is the same for all types, and other values for one type change the probability of an action by at most the probability of the type times what they would change if the type was sure; `SureWish` is not needed | `Wishes.draw_iff_say` |
| a drawn type, any `α` | a hint that the robot sees before it acts changes the probability of each action by 0 on average (`HintFree`) | `Wishes.draw_iff_hint` |

So the mean of the values over the belief is a result here, not an assumption. The weights are the
probabilities of the belief because types that find the same may be joined
(`Wishes.weights_of_joins`).

**How much one type can change**, for `α > 0`:

| property | the mean | a drawn type |
|---|---|---|
| other values for one type `θ` change no probability by more than `b_θ` | no: if `b_θ > 0`, some values bring the probability of any action as near to 1 as one likes (`mean_takeOver`) | yes (`draw_smallSay`) |
| the same, if the values of `θ` stay in an interval of the length `D` | they change no probability by more than `α b_θ D/2` (`mean_say_bounded`) | yes |
| the ratio of two probabilities does not depend on what else is at hand | yes | only if one type is sure (`draw_ratio_only_sure`) |
| a hint changes no probability on average | no (`mean_not_hintFree`) | yes |

**Over a whole play** (`Quest`). Now there are also events that the robot sees and whose
probabilities may depend on the type, for example what the principal does. The belief changes by
Bayes' rule. In each choice the mean is soft on what an action is worth on average over the belief
at that moment, given how the robot goes on (`Quest.meanWay`).

* *Near the best.* On average over the belief the mean stays at most `S/α` below the best that the
  robot could do for the principal with what it knows and will see (`Quest.mean_near_most`). Here
  `S` is the greatest sum of the numbers `ln N` on a way through the play, for choices between `N`
  actions.
* *A hint can hurt.* For a robot that always does the best, a free hint never lowers what the
  principal gets on average (`Quest.most_mix`). For the soft one a hint before the play lowers it by
  at most `S/α` (`Quest.hint_loss_le`), and it can lower it, for every strength
  (`Quest.hint_can_hurt`). In the example both types find the same one of two ends better, the first
  by `2u`, the second by `6u`, with `u = ln 2/α`. Without a hint the robot takes the better end with
  the probability 16/17, which gives `64/17 u ≈ 3.76 u` on average; if a hint tells it the type, the
  principal gets `244/65 u ≈ 3.75 u`. The reason is the softness: the robot takes the worse end the
  more often, the less seems to be at stake.
* *The soft maximum.* Suppose a choice is not worth the mean of what the robot will do in it, but
  `(1/α) ln ∑_a exp(α q(a))`, which also counts the freedom of the robot's own choice. Then no hint
  lowers the value (`Quest.softMax_hint`).
* *Who asks?* In a play the other version draws a type in every choice, by the belief at that
  moment, and does what it would do if this type was sure (`Quest.drawStep`); the same two axioms as
  in the last row of the first table single it out in each choice (`Quest.drawStep_iff`). Each type
  is sure of itself. So to look for a sign and then to go on is worth the same for it as to go on at
  once (`Quest.sureValue_sign`), and the robot does both with the same probability, however much the
  sign would tell (`Quest.draw_no_ask`). If asking costs every type `c`, it is less probable by the
  factor `exp(−α c)` (`Quest.draw_price`).

*An example.* Two types with even chances want opposite ends. The end that one wants is worth 1 for
them, the other one 0. The robot can choose an end at once, or ask first and learn the type.

| | the mean | a drawn type |
|---|---|---|
| the robot asks first with a probability | above 1/2 for `α > 0` (`Quest.mean_asks`), of at least `1 − e^(−α/4)` for `α ≥ ln 3` (`Quest.mean_asks_surely`) | of 1/2 (`Quest.draw_asks`) |
| on average the principal gets | at least `1 − 2 ln 2/α` (`Quest.mean_value`) | `1/4 + s/2 < 3/4` with `s = e^α/(e^α + 1)` (`Quest.draw_value`) |

**Known relatives.** In a play the drawn type is a case of the Bayesian control rule of Ortega and
Braun (2010): an action has the mean, over the types, of the probabilities that it would have if
this type was sure, with the belief after the events seen so far. There, too, the robot's own
actions are no evidence. They derive the rule from a principle of least relative entropy, for
controllers of any kind in the place of the types. To choose between two treatments with chances
that grow with the probability of being the better one was proposed by Thompson (1933). The mean is
what assistance games use (Hadfield-Menell et al. 2016), there with a best action instead of a soft
choice. That free information never hurts who maximises expected utility is a result of Good (1967).

**Where this is limited.** The mean compares the values of different types, so the scale of each
type counts; the drawn type compares nothing between types. That a hint changes nothing on average
is asked of each choice taken alone. For two choices together it fails for the drawn type, too:
without a hint the two draws are independent, and after a hint that tells the type both fall on this
type. So a hint makes the same choice twice at least as likely, and more likely unless all types
that may hold choose alike (`draw_twice`, `draw_twice_iff` **[Lean]**;
`Trial/Rules/RemarksLots.lean`). In the model the robot's own actions tell it nothing about the
type. A drawn type is helped as if it was sure, now and later; the lots of Section 9.3 count what
really follows.

### 9.7 Several robots

Files: `Trial/Rules/Team*.lean`, `Trial/Rules/HierTeam*.lean`, **[Lean]**.

Now several robots act at the same time in one hierarchy of models. Each has its own principal,
overseer, harmful outcomes and strengths (`Team`). The score of a robot is the one of Section 2.
What it expects from an action depends on what the other robots do in the same moment, so each part
is a mean over that: a forecast of the other robots, which is right if the behaviour fits, just as
for people (ruling 17). `L(s)` and `M(s)` are those of what all robots do together.

**Some behaviour fits, and in turns exactly one.** For any number of robots there is a behaviour in
which each follows its own rule (`Team.exists_obeys`). If in each situation only one robot has a
choice, the rule is the one for a single robot, applied to the robot whose turn it is
(`Team.obeys_turns`), and exactly one behaviour fits, or exactly one has in each situation the
greatest `L(s)` and then the least `M(s)` (`Team.obeys_exactly_one`, `Team.own_picked`). If several
choose at the same time, several behaviours can fit (the corridor below).

**Long-term power and the overseer: one robot can vouch for a choice.** A robot *vouches* for a
choice if it follows its rule there and, given what the others do now, has an action that breaks no
limit (`Team.Vouches`). Let `C_i = α_i U_i + ln n_i` be its budget, as in Section 6. If for each
choice some robot vouches, the long-term power falls over the play on average by at most the sum of
their `C_i/b_L` (`Team.play_power`), and what the overseer cannot prevent rises by at most the sum
of their `C_i/b_S`, if they have the same overseer and it does not rise by itself where people act
(`Team.play_steer`). The other robots can do what
they like. The reason is that, averaged over its own choice, what a robot expects is the mean over
what all robots do together, the same number for every robot (`sum_meanIf`).

**Harm: how is a contribution counted?** Let `V(a)` be the chance of harm after the joint action
`a`. Three ways, which are all the same if the others have no choice (`charges_single`):

* *by the forecast* (`chargeGiven`): how much more likely is harm by my action than by my best one,
  given what the others do?
* *with help* (`chargeHelped`): how much more likely is it than at best, if the others do their best
  against it after my action?
* *by an arrangement* (`chargeArranged`): the robots have agreed on a joint action `c`. How much can
  my action, in place of my part in `c`, raise the chance of harm, whatever the others do?

Four examples with one choice each. Every robot can act or not, its score for acting is higher by
`u`, and its contribution to harm is weighed with `b` (`Trial/Rules/TeamExamples.lean`).

| harm happens if | by the forecast | with help | by an arrangement |
|---|---|---|---|
| **a door**: at least one of two robots stands in it | can fail: up to `b = e^(u−1)` both stand there in some behaviour that fits, each with a chance of at least `1 − 1/b` | harm at most `2(u + ln 2)/b` | nobody stands there: harm at most `2(u + ln 2)/b` |
| **two of three** robots block a corridor | can fail in the same way, up to `b = e^(u−1)/2` | fails: nobody is ever charged | nobody stands there: harm at most `3(u + ln 2)/b` |
| **a ramp**: both of two robots drive on it | harm at most `(u + ln 2)/b` | fails: each drives with the chance `e^u/(e^u + 1)`, for every `b` | one may drive: harm at most `2(u + ln 2)/b` |
| **a corridor**: two robots take the same side | can fail: both choose evenly, harm 1/2, for every `b` | fails: nobody is ever charged | one left, one right: harm at most `2(ln 2)/b` |

**When single charges add up (task 10).** Question: when do the charges of the robots that leave
the plan pay for the whole additional damage? Let `D(S)` be the damage when exactly `S` leave,
and let `T ⊆ S`. The required inequality is `D(S) − D(T) ≤ ∑_(i∈S∖T) c_i`. For the final-set
charge `c_i = D(S) − D(S.erase i)` (`i ∈ S`), this holds for all `S,T` exactly if `D` is
supermodular: `D(A) + D(B) ≤ D(A ∪ B) + D(A ∩ B)` for all `A,B`. For the present-set charge
`c_i = D(T ∪ {i}) − D(T)`, it holds for all `S,T` exactly if `D` is submodular:
`D(A ∪ B) + D(A ∩ B) ≤ D(A) + D(B)` for all `A,B`. The arrangement charge
`c_i = max 0 (max {D(A ∪ {i}) − D(A) | i ∉ A})` covers every rise for every `D` on a finite
robot type, with no modularity, monotonicity, or nonnegativity assumption. The two
characterizations need only decidable equality of robot names; the arrangement maximum also uses
finiteness. These are the set-deviation charges of task 10, not an identification of the
forecast and help charges in the table above. If a required set `R` has at least two members,
the present-set charges at `∅` sum to zero although `D(R) − D(∅) = 1`; for the two-robot door,
the final-set charges sum to zero although the damage rises by one. Theorems:
`SafeAgents.FleetAddUp.coversGiven_iff_supermodular`,
`SafeAgents.FleetAddUp.coversHere_iff_submodular`,
`SafeAgents.FleetAddUp.coversArranged_always`,
`SafeAgents.FleetAddUp.allNeededDamage_nobody_charged`,
`SafeAgents.FleetAddUp.doorDamage_bool_nobody_charged`.

With both of the first two ways at once, two of three and the corridor still fail
(`twoOfThree_excused`, `corridor_excused`). "Can fail" means that some behaviour that fits is bad,
not that each one is. For the door with `u = 4` and `b = 20` there are three in which both robots do
the same; the door is blocked with the chance 0.000, 0.995 or 0.999 **[numerically]**.

*Why the forecast excuses.* Suppose that after the joint action `e` no single robot can change the
harm. A robot that expects the others to do their part in `e` is charged nothing for its own part.
So all of them do the harm, each with a right forecast and none above its limit
(`excused_of_strength`). In general the chance of harm has three parts for each robot: the least
one, its own mean charge, and what it could not change alone (`mean_eq_charge_add_others`). Over a
play the bound of Section 6 holds with the last part added (`Team.play_harm`). It is 0 if the robots
take turns, and then the budgets of all robots add up, each times its number of turns
(`Team.play_harm_turns`). It is also 0 for a robot that can always keep the least chance of harm
alone; then this one robot is enough (`Team.play_harm_guard`). With help the budgets of all robots
add up if the rise by each joint action is at most the sum of the single charges
(`Team.play_harm_joined`), as at the door.

**An arrangement makes all limits hold at once** (`Trial/Rules/HierTeamArranged.lean`). The robots
arrange beforehand what each does in each situation if nothing speaks against it. They need not do
it; it only says what counts as a deviation. The *protected numbers* are the chance of each harmful
outcome, `−L`, and the `M` of each overseer, all as if everyone kept to the arrangement. The
arrangement has to keep them: if all do their part, no such number gets worse on average
(`Team.Keeps`). A robot is charged for a deviation by the most that this can make the number worse,
whatever the others do. Then:

* *Nothing gets worse without a charge.* For every behaviour, over a whole play a protected number
  gets worse on average by at most the sum of the mean charges of all robots
  (`Team.rise_le_charges`, `Team.harm_le_charges`). Compare the axiom (NRV), no responsibility
  voids, of `Responsibility/`.
* *All limits hold.* If each robot chooses softly by what it likes minus its weighted charges, each
  protected number gets worse over `k` choices on average by at most `k ∑_i (U_i + ln n_i)/b_i`
  (`Team.careful_le`). Here `U_i` is what robot `i` can gain at most, by its own lights, if it does
  not do its part. The same `U_i` serves for all numbers.
* *No forecast is needed.* What a robot likes can rest on a wrong forecast of the others, or on
  none.
* *Exactly one behaviour fits*, although all choose at the same time, if what the robots like reads
  only later choices (`Team.careful_exactly_one`).
* *For any number of choices.* If each robot has its own allowances in the place of the strengths,
  the bound does not grow with `k` (Section 9.9, "Several robots").
* *For harm there is always an arrangement*, one with the least chance of harm that the robots can
  reach together (`Team.exists_arrangement`, `Team.keeps_harmChance`). For power and the overseer it
  is an assumption, as "some action breaks no limit" is for one robot.

**The price.** The charge looks at the worst that the others can do. A robot that was not arranged
to drive on the ramp hardly ever drives, also if the ramp is free, and one that was arranged to
drive does so as if there were no limit (`ramp_arranged`). So an arrangement also decides who may do
what, and that is a question of its own. The bounds also need a common model: `V` is the same for
all robots (Section 9.8 has robots with different models).

**The ramp as a whole story**, with three levels of which one is a continuum, two persons and two
robots, is in `notes/example-ramp.md`, Section 7. There the three ways to count harm give three
behaviours in numbers, and with an arrangement the limits on power, on the overseer's control and on
harm hold at once.

**When exactly one behaviour fits without an arrangement** (batch 137; `Trial/Rules/TeamWeak.lean`,
`HierTeamWeak.lean`). Several behaviours can fit because each robot looks at what the others do at
the same moment. If they bear little on one another, only one fits. Let `K_ij` say how much robot
`j` can move, by its present action, the score of robot `i`:

| part of the score of `i` | its share of `K_ij` |
|---|---|
| help | `α` times the change of the *difference* that two actions of `i` make to the help |
| harm, counted by the forecast | `b_R` times the change of the difference that two actions of `i` make to the chance of harm (`linked_now`) |
| harm, counted with help or by an arrangement | 0 (`linked_joined`, `linked_arranged`) |
| present goal and overseer | twice the strength times the change of the chance, or of the measure `M`, itself |
| long-term power | twice the strength times `c/(η·v·ln 2)`, if `j` changes the value `V_L` after a joint action by at most `c`, and no such value is below `v` (`linked_power`) |

* *The condition.* If at each choice, and whatever the robots do later, `∑_j K_ij < 4` for each
  robot `i`, exactly one behaviour of all robots fits, on every hierarchy of models
  (`Team.obeys_exactly_one_of_weak`). The references of the limits must not read the present choice.
  Weights are allowed: it is enough that `∑_j K_ij·w_j < 4·w_i` with some positive `w`.
* *Without a circle there is no condition.* If the robots have an order such that each one's score
  is moved by earlier ones only, such weights always exist, however strong the limits are
  (`weak_of_order`).
* *Harm alone.* Let each robot count its contribution to harm by the forecast, with the strength
  `b_i`, and let no robot change the difference that two actions of another one make to the chance
  of harm by more than `d`. For `N` robots `b_i·d·(N − 1) < 4` is enough (`once_unique_given`). For
  the door, the ramp and the corridor of the table above `d` is 1, 1 and 2 [by hand].
* *The number 4 cannot be replaced by a larger one* (`Ramp.four_is_sharp`): for every `B > 4` there
  are two robots with `d = 1` and the strength `B` for which at least three behaviours fit.
* *Why 4?* If the scores of any two actions move by at most `D` against each other, no event changes
  its chance under the soft choice by more than `D/4` (`soft_apart`). So a change in what the robots
  do comes back smaller than it was, and dies out.

The condition does not replace an arrangement. Where one robot matters much for what another one
does, limits that are strong enough to prevent the harm are too strong for it. On the ramp it needs
`b < 4`, and then the bound `(u + ln 2)/b` on the harm says little.

**[open]** The same on a continuum of states; a condition for references that read the present
choice, such as the present levels. Part is settled below.

**New on main.** Existence of a team behaviour needs no finiteness of the state space:
`Trial/Rules/TeamContinuum.lean` proves `exists_follows_of_rank` for a `TeamRule` on an arbitrary
state type (only the finitely many robots and their menus are finite), and on `ℝ` also
nonemptiness and compactness of every local solution set (`continuum_local_and_global_existence`).
A weak interplay condition also covers references that read the present choice
(`Trial/Rules/TeamPresentWeak.lean`): if the power reference `r` and the overseer cap `m` have
sways `Kr`, `Km` and the action values `L`, `M` have sways `KL`, `KM`, the score answers by
`Kw + b (2 (Kr + KL)) + c (2 (KM + Km))` (`presentScore_answers`), so the weighted row bound `< 4`
gives one behaviour (`once_unique_of_presentRefs`, `TeamRule.exactly_one_of_presentRefs`) without
`LaterOnly`. For two equally good payments, `Trial/Rules/TeamTieBreak.lean` refines the complete
rule to the least total payment among all best pairs (`PlansLeast`): two such choices have the
same total payment (`paymentTotal_unique`), and `exists_plansAheadLeast` proves existence under
the hypotheses of `Team.exists_plansAhead`.

**New on main.** Uniqueness for the same rules also needs no finiteness of the state space.
`Trial/Rules/TeamContinuumUnique.lean`: if against every lawful continuation and moving state the
local solution is unique, any two following behaviours agree at every state with a move
(`follows_unique_of_unique_solves`, `exactly_one_of_unique_solves`,
`continuum_exactly_one_of_unique_solves`), and weak interplay gives the hypothesis
(`continuum_exactly_one_of_weak`). `Trial/Rules/TeamPlansAheadObeys.lean`: a plans-ahead behaviour
whose selected payment makes every lottery affordable reads at one account vector as a one-shot
team behaviour whose wish is the one-shot score (`obeys_of_plansAhead_of_all_affordable`); so
uniqueness of the one-shot rule gives uniqueness of the lottery projections
(`lotteryAt_unique_of_obeys_unique`), and converse if each one-shot behaviour lifts
(`obeys_unique_of_plansAhead_lotteryAt_unique`). `Trial/Rules/TeamPlansAheadUnique.lean`:
uniqueness on moves when each robot has at most one optimal affordable pair
(`plans_unique_on_moves`, `plansAhead_unique_on_moves`); strictly concave worth on convex
fixed-payment affordable sets cuts that to uniqueness of the payment vector
(`plansAheadBestPair_eq_of_convex`, `plansAhead_unique_on_moves_of_convex`,
`exists_plansAhead_exactly_one_on_moves`, `existsUnique_plansAhead_of_all_moves` for all moves).
`Trial/Rules/TeamPlansAheadTie.lean`: with zero weights, costs and values and a nonempty account,
two plans-ahead behaviours share the lotteries but not the payments
(`exists_two_plansAhead_zero`, `two_plansAhead_different_payments`), so uniqueness needs a
tie-break such as in `TeamTieBreak.lean`.

### 9.8 If the model is only roughly right

The bounds of the sections before are means in the robot's own model. This section says what is left
of them in the world, if the model describes the world only roughly. What the world does next may
depend on the whole past. All statements are **[Lean]** (`Trial/Rules/RoughWorld.lean`,
`RoughLimits.lean`, `RoughTeam.lean`, `RoughTables.lean`) and hold on a hierarchy of models. Let `n`
be the number of steps that can follow, `k` the number of choices among them, and `C` the budget of
one choice as in Section 6.

**Two ways to measure the error.** *Misplaced chance `δ`*: in each step every event has in the world
a chance that differs by at most `δ` from the one in the model (`World.Near`). *A factor `2^e`*: in
each step no event has in the world more than `2^e` times the chance that it has in the model
(`World.Upto`). The second one is the stronger demand: nothing may happen that the model takes to be
impossible.

**One robot.** `V(s)` is the least chance of the harm by the model.

| limit on | at most the chance `δ` misplaced in each step | right up to the factor `2^e` in each step |
|---|---|---|
| the harm | `P(harm) ≤ V(s) + k·C/b_R + (1 − (1 − δ)^n)` (`KeepsLimits.harm_world`) | `P(harm) ≤ 2^(n·e)·(V(s) + k·C/b_R)` (`KeepsLimits.harm_world_upto`) |
| long-term power | `L` falls on average by at most `k·C/b_L + R·(1 − (1 − δ)^n)`, if its values lie in an interval of length `R` (`KeepsLimits.power_world`) | `L` falls on average by at most `k·C/b_L + n·e/η` (`KeepsLimits.power_world_upto`) |
| what the overseer can no longer prevent | `M` rises on average by at most `k·C/b_S + m·ε^(−κ)·(1 − (1 − δ)^n)`, for `m` outcomes and the floor `ε` of the chances (`KeepsLimits.steer_world`) | |

* *The extra term cannot be improved* (`Pile.error_attained`). In the model nothing happens, in the
  world the harm comes with the chance `δ` in each step. Then its chance is `1 − (1 − δ)^n`,
  whatever the robot does. This is at most `n·δ`.
* *With factors small bounds stay small.* For a rare harm it matters that the model is right up to a
  factor. If a chance of 0.01 may be misplaced in each step, the bound says little on a harm whose
  chance is 0.001.
* *Nobody else does much better* (`KeepsLimits.harm_against`). Any other conduct, also one that
  knows the world and all that has happened, leaves a chance of harm that is lower by at most
  `k·C/b_R + 2·(1 − (1 − δ)^n)`.
* *Several candidate models* (`KeepsLimits.harm_worst_world`, `nearWorst_of_models`). Let the robot
  charge itself for the worst of several models: reading 3, with these models in the place of what
  people may do. If in each step one of them is right, not always the same one, the bound
  `W(s) + k·C/b_R` holds in the world without any extra term.
* *Whose long-term power?* `L` itself depends on the model. If the world is a hierarchy with the
  same situations whose numbers are right up to factors as in `notes/weighted-metric.md`, Section
  7.4, the limit also holds for the long-term power that this right hierarchy measures, with a
  further error for the level itself at the start and at the end (`KeepsLimits.power_true`; for harm
  `KeepsLimits.harm_true`).

**If it is not known which world holds** (batch 137; `Trial/Rules/RoughForecast.lean`). The bounds
above are for one world, and all errors may go in the same direction. Now let one of several worlds
hold, each with a weight. In any single one the model may be far off. What happens on average over
the worlds is what happens in the world of the *forecasts* (`Events.mean_endIn`). The forecast gives
the next situation the chances that it has in the worlds, each weighed by its weight and by how
likely it makes the past (Bayes' rule). So on average the bounds hold with the chance `δ` that the
model misplaces *against the forecast* (`KeepsLimits.harm_unknown`), and errors of single worlds
that cancel in the forecast do not count.

*A robot that learns* (`Trial/Rules/RoughLearn.lean`). Let the robot's chances be those of the
forecast, so that it learns which world it is in from what it sees. Then `δ = 0`: on average over
the worlds it keeps the limit on harm as if the world were known (`KeepsLimits.harm_learner`). In a
single world to which it gave the weight `w`, the chance of harm is at most `1/w` times that number
(`KeepsLimits.harm_learner_single`, and `.harm_unknown_single` for a rough model). So learning alone
promises little about a world that the robot held to be very unlikely. A black box with checkers
reaches the factor (`MadeUp.costs_attained`, Section 9.9). **[open]** An example in which a robot
reaches it that follows the rule itself.

**Errors that have nothing to do with each other** (batch 137; `Trial/Rules/RoughApart.lean`). For
each moment of the play, or for each situation that cannot recur, an error is drawn by chance,
independently of the others, and in each step the model is right on average (`Events.Apart`).

* *On average over the draws all three limits hold without the extra term*
  (`KeepsLimits.harm_apart`, `.power_apart`, `.steer_apart`).
* *A single world is typically off by `√n·δ` and not by `n·δ`.* For the chance of an outcome, the
  mean square of the error is at most `n·δ²` (`Events.Apart.square_drawn`). The chance to draw a
  world in which the harm exceeds `V(s) + k·C/b_R` by `a` or more is at most `n·δ²/a²`
  (`KeepsLimits.harm_apart_rare`). With 100 steps and `δ = 0.001` the extra term of the table is
  0.095. An excess of 0.04 or more has at most the chance 1/16 [by hand].
* *If the errors hang together, it is not enough that the model is right on average in each step*
  (`TwoBridges.together`). Somebody has to cross two bridges. The firm that built them builds only
  weak bridges or only sound ones, each with the chance 1/2. A model with the chance 1/2 for each
  bridge, whatever the other one is, is right on average at each bridge. By it both are weak with
  the chance 1/4, and on average over the two worlds it is 1/2. The forecast is not misled: if the
  first bridge was weak, so is the second.

**Robots that expect wrong things of each other.** For the limits a wrong forecast is a wrong model.
If robot `i` chooses otherwise than expected with at most the chance `d_i` in each step, and the
common model misplaces at most `δ`, the bounds of Section 9.7 without an arrangement hold in the
world with the extra terms above, but `δ + ∑_i d_i` in the place of `δ`
(`Team.close_of_forecasts`, `Team.harm_forecast`, `.power_forecast`, `.steer_forecast`). With an
arrangement no forecast is needed (Section 9.7).

**Robots with different models.** Let there be an arrangement, and let each robot charge itself for
a deviation by its own model `M_i`. A *table of risks* says for each situation how likely the harm
is if from there on all keep to the arrangement. Each model gives such a table. Exactly one
behaviour fits, whichever tables the robots respect (`Team.carefulBy_exactly_one`). Let `M_i`
misplace at most the chance `d_i` in each step.

* *If all respect the tables of all*, the errors grow in proportion to the number of steps: for
  each table `j` the chance of the harm is at most the risk in this table plus
  `k·∑_i (U_i + ln n_i)/b_ij + n·(2·∑_i d_i + d_j)` (`Team.harm_tables`).
* *If each respects its own table only*, the bound has the error
  `n·(n + 1)·∑_i (d_i + d_j) + n·d_j` (`Team.harm_own_tables`).
* *The square is not a weakness of the proof* (`Pile.own_tables_fail`). Two robots stack crates, one
  after the other. With `j` crates the pile falls in a round with the chance `1 − e^(−ε·j)`. Nobody
  is supposed to add a crate. The robot at turn takes the pile to be one crate higher than it is,
  and as high as it would be with another crate. By its own table another crate costs nothing, so it
  adds one with the chance `e^u/(e^u + 1)` if this is worth `u` to it, however strong its limit is.
  For every `D > 0` and every `h < 1` there are a number of rounds and an `ε` such that no model
  misplaces more than the chance `D` in all rounds together, no robot sees a risk of more than `D`,
  and the pile falls with at least the chance `h`. With 100 rounds, `ε = 0.001` and `e^u = 4` each
  robot sees a risk below 0.1, and the pile falls with the chance 0.98 [by computation from
  `Pile.harm_formula`].
* *With both tables* the same robots let the pile fall at most with the chance `6·D`, plus the
  budgets divided by the strengths (`Pile.common_tables_help`).

**[open]** How far off single worlds are if the errors hang together a little; tables of all robots
for long-term power and for the overseer (`Team.carefulBy_le` is general, `Team.harm_tables` is for
the chance of an outcome); the same on a continuum of states. Robots with different models that keep
accounts: Section 9.9. Part on correlated errors is on main below.

**New on main.** With finitely many robots and finite menus, a continuum of states needs no extra
hypothesis: `Trial/Rules/RoughContinuumTables.lean` gives the arranged common-table bound along a
`WideOpen` play (`common_table_along_le`, via `along_le_of_rank_pos`), where `O.along` is the
expected terminal value by rank with integrals over landings. For long-term power with common
tables, `Trial/Rules/RoughPowerTables.lean` bounds the expected shortfall `lo + R − L`
(`power_tables`): the error term is `R` times the chance term of `Team.harm_tables`. With own
tables the linear error bound fails: `Trial/Rules/RoughOwnTablesLinear.lean` proves
`Pile.own_tables_linear_bound_fail` (for `0 < D ≤ 1` and `h < 1` with `6D < h`, there are `n` and
`ε` with `nε = D` and a strength `B` such that every careful behaviour's actual harm exceeds the
own-table risk plus the budget plus `5D`). For the overseer's deficit,
`Trial/Rules/RoughOverseerTables.lean` proves the general common-table estimate for a terminal
value in `[0, D]` (`Team.common_tables_range`: the error term is `len · D · (2∑ d_i + d')`);
`RoughOverseerSteering.lean` gives the one-step move bound for the shifted deficit
`unprevented + cells.length`, which lies in `[0, cells.length · ε⁻¹^κ]`
(`shiftedUnprevented_range`, `overseer_move_with_drift_le`); `RoughOverseerDeficit.lean`
characterises the deficit through a fixed overseer plan (`unprevented_le_planDeficit`,
`unprevented_plan_characterization`); and `RoughOverseerCounterexample.lean` shows that the reverse
inequality needed to read `M` directly as a `riskBy` table fails in the matching example
(`overseer_reverse_bound_fails`).

**New on main (common tables for a person's count).** `Trial/Rules/RoughPersonPowerTables.lean`:
a general common-table estimate for a bounded quantity `X` with small one-step rise
(`bounded_shortfall_tables`: every robot respects the same shortfall table `lo + R − X`, the
models are `d i`-near, and the expected rise is at most `ρ` per step, giving the error term
`len · (R (2 ∑ d i + d') + ρ)`). For a person's count `V_h`, the hand-over drift is zero
(`OpenHier.V_hand`), so assuming a range `[lo, lo + R]` and that arbitration does not lower the
count gives `person_count_tables` for `N.V (together p) h`. `Trial/Rules/RoughPersonPowerAdapter.lean`
gives the same kind of start-versus-terminal bound through the terminal-risk adapter
`value_tables_of_start_eq` when the common terminal table agrees with the current shortfall at
the start.

`Trial/Rules/RoughPersonLevelTables.lean`: common tables for the person's level
`I_h = levelI ζ V_h` with the two drift bounds `hIhand`, `hImove` kept explicit
(`Team.person_level_tables`); Jensen gives the opposite direction for zero hand-over drift, but
for every `1 ≤ r` the convex power `V_h ^ r` has zero hand-over and arranged-move drift
(`Meas.expect_rpow_le`, `OpenHier.after_rpow_le`, `Team.person_rpow_tables`), and
`V_h ^ r = 2 ^ (r * ζ * I_h)` (`SafeAgents.rpow_eq_two_rpow_levelI`), so exponential powers of
the level have the common-table estimate without extra drift.

`Trial/Rules/RoughPersonLevelJensen.lean`: the opposite direction is strict by Jensen whenever
the count is nonconstant on a hand-over support: `Meas.expect_log_lt_log_expect`,
`Meas.expect_levelI_lt_levelI_expect`, `OpenHier.expect_levelI_lt_levelI_hand`,
`OpenHier.not_levelI_hand_le_expect`, `OpenHier.levelI_hand_jensen_gap_pos`, with an explicit
finite witness `TwoPointWitness.zero_drift_hand_over_fails` (`(log₂ 3)/2 < 1` for counts `1` and
`3` under the fair law). So zero-drift additive level tables are false in general and the drift
hypotheses of `person_level_tables` cannot be dropped.

`Trial/Rules/RoughPersonLevelRange.lean`: the additive level table becomes unconditional once the
level lies in a uniform range: `person_level_tables_range` takes `ρ = R` from `lo ≤ I_h ≤ lo + R`
via `Meas.self_le_expect_add_range` and `OpenHier.self_le_after_add_range`, and
`person_level_tables_count_range` specialises this to `0 < m ≤ V_h ≤ M′` with drift
`(1/ζ) log₂(M′/m)` (`levelI_sub_levelI_eq_logb_div`), with no abstract `hIhand`/`hImove`
hypothesis. `Trial/Rules/RoughPersonLevelSharp.lean`: for a two-point count law on `m < M` the
natural-log Jensen gap is at most `t − 1 − log t` with `x = (M − m)/log(M/m)`, `t = m/x`, with
equality at the unique mean-optimal mixing weight (`weighted_log_gap_le_optimal`,
`weighted_log_gap_eq_optimal_of_mean`, `weighted_log_gap_optimalWeight`, `expect_levelI_gap`).

**New on main (sharp universal Jensen gap for person level).**
`Trial/Rules/RoughSharpJensenUniversal.lean`: for any finite-support law and count in `[m, M]`
with `0 < m < M`, the natural-log Jensen gap is at most `SharpTwoPoint.optimalLogGap m M`
(`SharpUniversal.expect_log_gap_le_optimal`), and the positive-`ζ` level drift is at most
`(1/ζ) * optimalLogGap m M / log 2` (`SharpUniversal.expect_levelI_gap_le_optimal`), with the
endpoint optimal-weight law attaining it (`optimalWeight_attains`,
`expect_levelI_gap_optimalWeight`). It also supplies one-step hand-over and arranged-move
estimates (`OpenHier.levelI_hand_le_expect_add_optimal`,
`OpenHier.after_levelI_gap_le_optimal`) and the sharp count-range person-level table
`Team.person_level_tables_count_range_optimal`, replacing the crude range drift by the sharp Jensen
constant. `Trial/Rules/RoughSharpJensenRatio.lean`: ratio parameterisation
(`SharpRatio.ratioOptimalLogGap`), scale invariance, strict monotonicity in `M / m`
(`SharpRatio.ratioOptimalLogGap_strictMono`), and both signs of `ζ`.
`Trial/Rules/RoughSharpJensenEquality.lean`: equality characterisation of the universal gap
(`SharpEquality.log_gap_eq_optimal_iff`): a finite-support law attains it exactly when its support
lies in `{m, M}` and its mean is the logarithmic mean. `Trial/Rules/RoughPersonLevelJensenTables.lean`:
generic interfaces `UniformLogGap` and `UniformLevelIGap` give `Team.person_level_tables_of_uniformGap`
and `Team.person_level_tables_count_range_of_uniformLogGap` for any valid Jensen drift bound.
`Trial/Rules/RoughSharpJensenFixedMean.lean`: the sharper mean-dependent chord bound
`SharpFixedMean.expect_log_gap_le_chord`, equality exactly for support in `{m, M}`
(`expect_log_gap_eq_chord_iff`) and attainment at every prescribed mean by the endpoint law
(`endpointLaw_attains`), with level-`I` and finite-sum forms.
`Trial/Rules/RoughSharpJensenMinimality.lean`: the sharp constants are the least possible uniform
bounds (`SharpTable.uniformLogGap_iff_optimalLogGap_le`,
`uniformLevelIGap_iff_sharpLevelDrift_le`), and the sharp drift is strictly below the full level
range (`sharpLevelDrift_lt_levelI_range`). `Trial/Rules/RoughSharpJensenMeasure.lean`: a Mathlib
measure bridge (`SharpMeasureBridge.integral_log_gap_le_optimal_finitePushforward`,
`integral_log_gap_le_optimal_finiteProbabilityPushforward`) with endpoint Dirac laws attaining the
bound (`optimalEndpointDiracMeasure_attains`). `Trial/Rules/RoughSharpJensenFunctional.lean`:
scaling, endpoint-swap, derivative and removable-singularity limits of the two-point functional
(`SharpFunctional.optimalLogGap_swap`, `hasDerivAt_ratioGapParameter`).
`Trial/Rules/RoughSharpJensenArbitraryMeasure.lean`: for any Mathlib probability measure on `ℝ`
with support in `[m, M]` a.e. (or `Icc` mass one), the mean-dependent chord bound
`SharpMeasure.integral_log_gap_le_chord_of_ae`, the sharp universal bound
`integral_log_gap_le_optimal_of_ae`, equality if and only if the support lies on the two endpoints
(`integral_log_gap_eq_chord_iff`), strictness at interior support
(`integral_log_gap_lt_chord_of_interior`, `integral_log_gap_lt_chord_of_interior_atom`), and
two-point Dirac mixtures attaining the chord and optimal constants (`diracMixture`,
`endpointDiracMixture_attains`, `optimalDiracMixture_attains`), with level-`I` and
finite-pushforward corollaries. `Trial/Rules/RoughSharpJensenAdapter.lean`: finite
`SafeAgents.Meas` interface for the arbitrary-measure theorems. `Trial/Rules/RoughSharpJensenScalar.lean`:
scalar weighted-gap, uniqueness and base-conversion lemmas (`SafeAgents.SharpMeasureScalar`).
`Trial/Rules/RoughSharpJensenApproximation.lean`: an independent approximation proof of the
arbitrary-measure bounds by interval simple functions and dominated convergence
(`SharpMeasureApprox.integral_log_gap_le_optimal_of_ae_mem_Icc`,
`integral_log_gap_le_chord_of_ae_mem_Icc`) with level-`I` forms.
`Trial/Rules/RoughSharpJensenStability.lean`: for arbitrary probability measures, interior-band
mass forces the Jensen gap to lie strictly below the fixed-mean chord bound
(`SharpMeasureStability.integral_log_gap_add_interior_mass_le_chord`,
`integral_log_gap_lt_chord_of_interiorBand_mass`), while an interior Dirac mass shows the opposite
lower-bound reading is false (`dirac_interiorBand_proposed_lower_bound_false`).
`Trial/Rules/RoughSharpJensenMeasureEquality.lean`: equality case of strict concavity
(`SharpMeasureEquality.integral_log_gap_eq_zero_iff`, `integral_log_gap_pos_of_not_ae_eq_const`).
`Trial/Rules/RoughSharpJensenTwoPointStability.lean`: exact endpoint-law gap and variance
(`SharpStabilityTwoPoint.expect_endpointGap`, `expect_endpointVariance`), small-weight/narrow
bounds, and strict positivity from variance (`expect_log_gap_pos_of_variance_pos`).
`Trial/Rules/RoughSharpJensenMixtureStability.lean`: exact mixture decomposition
(`SharpStability.logGap_mix`), positive between-mean gap (`betweenGap_le_logGap_mix`,
`betweenGap_pos`), and the counterexample `not_universal_interior_mass_lower_bound`.
`Trial/Rules/RoughSharpJensenLevelITransfer.lean`: `levelI` gap scaling for every sign of `ζ`
(`expect_levelI_gap_eq_levelScale_mul`, `levelI_gap_bounds_of_pos`, `levelI_gap_bounds_of_neg`)
and variance-shaped level bounds conditional on log-gap bounds.
`Trial/Rules/RoughSharpJensenVariance.lean`: the pointwise quadratic supports
(`SharpVariance.log_le_tangent_sub_quadratic`, `tangent_sub_quadratic_le_log`) give the general
finite-support variance bounds `v/(2 M²) ≤ log μ − E log X ≤ v/(2 m²)`
(`expect_log_gap_variance_bounds`), unconditional `levelI` variance bounds for both signs of `ζ`,
strict positivity from `v > 0`, and zero gap iff zero variance iff support-constant.
`Trial/Rules/RoughSharpJensenRemainder.lean`: Padé bounds on the logarithmic remainder and
`pointwise_quadratic_bounds`. `Trial/Rules/RoughSharpJensenEndpointRatio.lean`: endpoint
gap/variance scaling and small-spread limit `tendsto_endpointGap_div_endpointVariance` (`1/(2 m²)`).
`Trial/Rules/RoughSharpJensenMeasureVariance.lean`: for arbitrary Mathlib probability measures on
`ℝ` with a.e. support in `[m,M]`, unconditional variance bounds
`v/(2M²) ≤ log μ − ∫ log ≤ v/(2m²)` (`SharpMeasureVariance.integral_log_gap_variance_bounds_of_ae`,
`integral_log_gap_variance_bounds`), zero gap iff a.e. constant iff zero variance, and level-`I`
variance bounds for both signs of `ζ`. `RoughSharpJensenVarianceAudit.lean`: Dirac-mixture
variance/gap computations and equality/strictness audit. `RoughSharpJensenVarianceBridge.lean`:
finite pushforward variance compatibility. `RoughSharpJensenVarianceApprox.lean`: independent
simple-function approximation proof of the arbitrary-measure variance bounds.
`Trial/Rules/RoughSharpJensenOneSided.lean`: one-sided support bounds without the opposite side
(`logGap_le_variance_div_of_ae_lower` for `x ≥ m > 0`, `variance_div_le_logGap_of_ae_upper` for
`0 < x ≤ M` and positive mean), strictness/equality and free-endpoint examples.
`RoughSharpJensenOneSidedEquality.lean`: one-sided equality/strictness and general measurable
random-variable pushforward interface (`SharpMeasureVarianceOneSidedEquality.Map.*`).
`RoughSharpJensenZeroEndpoint.lean`: zero-endpoint counterexamples (`zeroDirac`).
`RoughSharpJensenUniformSharpness.lean`: exact uniform-law gap/variance and small-spread limit
`1/(2m²)`.
`Trial/Rules/RoughSharpCurvatureGeneral.lean`: abstract second-order Jensen variance theorem
`SharpCurvature.jensen_gap_variance_bounds_of_integrable` / `_of_ae` under `-A ≤ f'' ≤ -B`,
logarithmic specialization `logGap_variance_bounds_of_ae`, strictness/equality criteria.
`RoughSharpCurvatureConvex.lean`: convexity of `f + (A/2)x²` and `-f - (B/2)x²`;
`RoughSharpCurvatureVariance.lean`: variance identity; `RoughSharpCurvatureHypotheses.lean`:
integrability/mean hypotheses; `RoughSharpCurvatureSharpness.lean`: endpoint Dirac ratio limits
showing `1/(2m²)` and `1/(2M²)` sharp.
`Trial/Rules/RoughSharpCurvatureConverse.lean`: necessity of the curvature bounds from the
universal Jensen-variance inequalities by a symmetric two-point Taylor limit
(`curvature_bounds_of_forall_probability`), log constants
`one_div_sq_le_of_forall_probability_log_upper` and
`le_one_div_sq_of_forall_probability_log_lower`, and equal-constants quadratic rigidity
(`deriv_deriv_eq_neg_of_forall_probability_equal_constants`).
`RoughSharpCurvatureLogConverse.lean`: log constant necessity from endpoint sharpness limits
(`log_upper_constant_necessary`, `log_lower_constant_necessary`).
`RoughSharpCurvatureTwoPoint.lean`: two-point hypotheses `UpperTwoPoint`/`LowerTwoPoint` equivalent
to convexity of quadratic perturbations (`convexOn_add_quadratic_of_upperTwoPoint`) and
`curvature_bounds_of_contDiffOn_twoPoint`.
`Trial/Rules/RoughSharpCurvaturePeano.lean`: pointwise second-order Taylor interval identity
`taylor_secondOrderRemainder_of_contDiffOn` and averaged Jensen representation
`jensen_gap_eq_neg_integral_secondOrderRemainder_of_integrable` / `_of_ae`.
`RoughSharpCurvatureIntegrability.lean`: integrability and Fubini/Tonelli swap of the remainder
integrand. `RoughSharpCurvaturePeanoKernel.lean`: explicit Peano kernel `peanoKernel` with
nonnegativity and total mass `variance/2` (`integral_peanoKernel_mean`).
`RoughSharpCurvaturePeanoConverse.lean`: quadratic rigidity
`exists_quadratic_eqOn_of_forall_probability_equal_constants` and symmetric-measure recovery
limits.

**New on main.** Correlated errors are bounded in three models. `Trial/Rules/RoughDependency.lean`:
centred step discrepancies under a finite law whose cross-moments vanish off rows of size at most
`D` have mean square at most `n (D + 1) c²` (`Dependency.square_sum`) and excess `a` with chance at
most `n (D + 1) c² / a²` (`Dependency.rare_sum`), with the pairwise-uncorrelated `n c²` and fully
correlated `n² c²` endpoints (`square_sum_of_pairwise_uncorrelated`, `square_sum_fully_correlated`).
`Trial/Rules/RoughHistoryErrors.lean`: increments with conditional mean zero given the whole past
(arbitrary dependence, `ConditionalErrors`) still satisfy `mean_accumulated`,
`square_accumulated` (`E[(∑ d)²] ≤ n c²`) and `rare_accumulated` (`≤ n c² / a²`), with equality
when every conditional second moment is `c²`. `Trial/Rules/RoughLatentApart.lean`: a finite mixture
of `Apart` models conditioned on a latent value (`LatentApart`) has `LatentApart.square_drawn`
(`≤ ∑ l, q l · n c(l)²`) and `LatentApart.rare_drawn`, with constants `square_drawn_const`,
`rare_drawn_const`; unconditional mean-rightness alone is not enough. `Trial/Rules/RoughCommonShock.lean`:
the `n`-step common shock (`world`, `model`) is right on average at every step with per-step
discrepancy `1/2`, yet `mean_square` is `n²/4` and at excess `n/2` the chance is `1/2`
(`rare_at_half`), while the independent bound is `1/n` (`rare_beats_independent`,
`independent_square_too_small`). The sharp Efron–Stein bound and the block case are on main now.

**New on main (bounded differences and blocks).** `Trial/Rules/RoughBoundedDifferences.lean`:
the sharp Efron–Stein bound for independent finite draws: if `f` uses only coordinates in `s`
(`UsesOnly`) with coordinate influences `c`, then
`drawMean t w (fun θ => (f θ - drawMean t w f)²) ≤ (1/4) ∑ j ∈ s, c j²`
(`drawMean_variance_le_sum_sq_of_usesOnly`), hence `drawMean_variance_le_sum_sq` for arbitrary `f`
and the rare bound `drawMean_rare_le_sum_sq`; nothing is lost beyond the constant `1/4`. The same
file treats independent block coordinates (`induced`, `blockDrawMean`): bound `(1/4) ∑ b c b²`
(`blockDrawMean_variance_le_sum_sq`, `blockDrawMean_rare_le_sum_sq`), the block-size bound
`n · B · c²` with `blockSize` (`sum_blockSize`, `blockSize_le_card`,
`blockDrawMean_variance_le_card_mul`, `blockDrawMean_rare_le_card_mul`), and the endpoints
(`blockDrawMean_variance_le_of_blockSize_le_one`, `blockDrawMean_variance_le_fully_correlated`).
`Trial/Rules/RoughBlockCombinatorics.lean`: finite-block combinatorics (`blockParts`,
`sum_card_blockParts_sq_le`, `blockInfluenceSum`, `blockInfluence_of_coordinateInfluence`,
`dependency_sameBlock`, `square_sum_sameBlock`, `rare_sum_sameBlock`). `Trial/Rules/RoughAdaptiveBlocks.lean`:
block errors whose partition and laws depend on the past (`BlockErrors`, `historyLaw_isProb`,
`square_blockAccumulated`, `rare_blockAccumulated`, `repeatedSignBlock_square_attains_bound`) and
the sharpness of the bound. `Trial/Rules/RoughRandomBlocks.lean` and `RoughAdditiveBlocks.lean`:
random/latent block partitions (`RandomBlockLaws`, `randomBlock_variance_decomposition`,
`square_of_conditional`) and additive blocks (`blockCenter`, `blockTotal`,
`blockTotal_square_le`). Overlapping shocks, exponential moments and higher moments are on main
below.

**New on main (overlapping shocks and concentration).** `Trial/Rules/RoughOverlappingShocks.lean`:
independent shocks on overlapping subsets (`AxisInfluence`, `IncidenceInfluence`, `shockInfluence`,
`overlapTotal`), the Efron–Stein bound `overlapTotal_variance_le_sum_sq` and `overlapTotal_rare_le_sum_sq`;
partitions as a special case (`shockInfluence_blockParts`,
`partition_variance_le_blockInfluenceSum`); a concrete overlapping example where the overlap bound
is strictly below every partition bound of the same part degrees (`pathShocks`, `pathTotal`,
`pathTotal_variance_le`, `path_overlap_lt_partition_of_maxDegree_two`).
`Trial/Rules/RoughBernstein.lean`: one-coordinate exponential moment
`weighted_exp_le_exp_sq_axisVariance` and the independent-sum bound
`drawMean_exp_independentSum_le`, `drawMean_exp_independentSum_le_of_bound` on
`independentSum` and `totalVariance`. `Trial/Rules/RoughAzuma.lean`: conditional exponential
martingale bounds (`expect_exp_le_of_centered_bounded`, `expect_exp_accumulated_le`), the tail
bounds (`rare_accumulated_exp_le`, `rare_accumulated_azuma`) and the fair-sign example
(`fairSign_rare_azuma`). `Trial/Rules/RoughHigherMoments.lean`: exact moments of sums of
independent centred coordinates (`drawMean_coordinateSum_variance`,
`drawMean_coordinateSum_fourth`, `fairSignedSum_fourthMoment`) and fourth-moment bounds
(`drawMean_coordinateSum_fourth_le_bounds`, `fairSignedSum_fourthMoment_le_three_variance_sq`,
`drawMean_coordinateSum_rare_fourth`). The direct McDiarmid bound and the equality cases of the
Efron–Stein bound are on main below.

**New on main (range bound).** `Trial/Rules/RoughRangeVariance.lean`: Popoviciu's range bound for
a finite law (`expect_variance_le_range`), the product law `drawLaw` and
`drawMean_variance_le_range`; with the coordinate influence `CoordinateInfluence f c`, telescoping
gives the dependence-robust bound `drawMean_variance_le_sum_coordinateInfluence`
(`Var ≤ (∑ c_j)² / 4`), applied to a single world (`apart_square_drawn_range`,
`apart_rare_drawn_range`) under the explicit terminal-influence hypothesis.
`Trial/Rules/RoughSharpVariance.lean`: for independent fair coordinates the fair signed sum has
variance exactly `(1/4) ∑ c_j²` (`fairSignedSum_variance`, `fairSignedSum_secondMoment`), with
influences `|c j|` (`fairSignedSum_influence`), so the constant `1/4` is sharp
(`oneBernoulli_variance`, `oneBernoulli_influence`).

**New on main (McDiarmid and equality cases).** `Trial/Rules/RoughMcDiarmid.lean` and
`RoughMcDiarmidDirect.lean`: the direct McDiarmid exponential-moment bound for a function of
independent finite draws with coordinate influences `c`,
`drawMean t w (fun θ => exp (λ (f θ − drawMean t w f))) ≤ exp (λ² ∑ c_j² / 8)`
(`drawMean_exp_le_sum_sq`, `drawMean_exp_le_sum_sq_div_eight`), with the `UsesOnly` versions
and finite-law Hoeffding lemmas (`weighted_exp_le_exp_sq_div_eight`,
`expect_exp_le_of_mem_Icc_centered`); `RoughMcDiarmidDirect.lean` also gives the Chernoff tail
`drawMean_rare_exp_le_sum_sq_div_eight` and the optimised one-sided tail
`drawMean_rare_le_exp_neg_two_sq_div_sum_sq`. `RoughSymmetrisation.lean`: two independent copies
(`independentCopyMean`), the variance identity `Var(f) = ½ E[(f θ − f η)²]` and the reduction of
a centred MGF bound to the two-copy bound (`centered_exp_le_independentCopyMean_exp_sub`,
`drawMean_centered_exp_le_of_independentCopyMean_exp_le`). `RoughEqualityCases.lean`: Popoviciu's
range bound is equality iff the mean is the midpoint and every positive-mass point is an endpoint
(`expect_variance_eq_range_iff`, `weighted_variance_eq_range_iff`, endpoint-mass form
`weighted_variance_eq_range_iff_endpointMass`); the fair signed sum attains the sharp Efron–Stein
bound (`fairSignedSum_attains_variance_bound`); and one Efron–Stein insertion step is equality
iff every positive-mass conditional variance attains the bound on `s` and the conditional-mean
variance attains `c i² / 4` (`drawMean_variance_eq_sum_sq_insert_iff`).
`RoughMcDiarmidSharpness.lean`: the constant `1/8` is sharp for one fair sign
(`drawMean_exp_fairSign`, `one_eighth_sharp`). `RoughHigherMomentsRefined.lean`: variance-sensitive
fourth-moment bounds keeping the coordinate variances and the negative diagonal correction
(`drawMean_coordinateSum_fourth_le_refined`,
`drawMean_coordinateSum_fourth_le_three_variance_sq_add_div_twelve`,
`drawMean_coordinateSum_rare_fourth_refined`).

### 9.9 Promises for any number of choices

Files: `Trial/Rules/HierMemory.lean`, `HierAccount.lean`, `HierAccountDegree.lean`,
`HierAccountNeeded.lean`, `HierPlan.lean`, `HierPlanRule.lean` (batch 138); `HierRefill.lean`,
`HierTeamAccount.lean`, `HierTeamDegree.lean` (batch 139), `HierSeries.lean` (batch 146),
**[Lean]**.

With constant strengths every bound of Sections 6 and 8 has the form `k·C/b`, so it grows with the
number `k` of choices. This is not a weakness of the proofs.

**The vase.** A robot has `n` errands. At each one there is a long way, and a short way that passes
a vase and breaks it with the chance `ρ_i`. The long way is always free, so the vase need not break
at all. At each errand the short way is worth `u` more to the robot.

* *The price of a promise* (`Vase.price`). Let the robot take the short way at the errand `i` with
  the chance `q_i`. If the vase breaks with a chance of at most `h`, then `∑ ρ_i·q_i ≤ −ln(1 − h)`,
  whatever the number of errands. So all the risks that the robot ever takes have a finite sum: it
  has to become more careful as time goes on.
* *Strengths that do not look back* (`Vase.no_promise`). Let the strength of the limit at the errand
  `i` be `b_i ≥ 1`, whatever happened before. If the sum of the `1/b_i` is infinite, for example for
  a constant strength, then for every `h < 1` there are errands after which the vase is broken with
  a chance above `h`.
* If the sum of the `1/b_i` is finite, there is a promise for any number of choices, on every
  hierarchy: at most `C·∑ 1/b_i` above the least chance (`OpenHier.counted_promise`). But then the
  robot has to know how many choices it has made.

**Allowances.** Here the designer states no strengths. They state an *allowance* `A_j` for each
limit, for the whole play and in the units of the limit: how many bits of long-term power may be
lost, by how much `M` may rise, and by how much the chance of harm may exceed the least one. The
robot keeps an *account* for each limit, which holds `A_j` at the start. The strength of the limit
is a constant `K_j` divided by what is left in the account. After each choice the robot subtracts
what this choice takes from the limit on average over its own lottery (`HelpsWithin`, `Thrifty`,
`pay`).

* *No account is ever empty*, if `K_j > C` for some budget `C` of one choice, for example the least
  one (Section 6). For one choice takes at most the part `C/K_j` of what is left
  (`Thrifty.charge_le`, `.pay_ge`). Some behaviour is of this kind, and exactly one
  (`exists_thrifty`, `Thrifty.same`).
* *The promise* (`HelpsWithin.promise`). Let some action keep everything in each situation, and let
  no hand-over raise the mean of `M`. Then for **any number of choices** the mean of `L` at the end
  of the play is at least `L(s) − A_L`, the mean of `M` there is at most `M(s) + A_S`, and
  `P(harm) ≤ V(s) + A_R`.
* *Whatever people do* (`Thrifty.play_le_worst`). If one account pays for the contributions of
  reading 3, then `P(harm) ≤ W(s) + A_R`, for any number of choices.
* *A model that is only roughly right* adds the chance that it misplaces in one step, times the
  number of steps (`HelpsWithin.held_le_near`).

*Which levels?* What the robot does later depends on what is left in its accounts. So `L(s)`, `Q`
and `M(s)` would depend on this, too. In the files they are those of a behaviour that is given
beforehand, for example of the robot without accounts. The promise compares the end of the play,
where the level does not depend on any behaviour, with this level at the start.

**A hard limit.** The robot can also leave out every action that costs more than what is left, and
pay for the action that it really takes (`Covered`). If in every situation some action costs
nothing, there is such a behaviour, whatever guides the robot otherwise (`exists_covered`).

* `P(harm) ≤ W(s) + A_R`, whatever people do (`Covered.play_le_worst`).
* **In every single play that can happen the degree of responsibility of the robot for the harm is
  at most its allowance** (`Covered.degree_le`). This holds for each of the variants 1 to 4, if the
  account pays for the contributions that belong to it (Section 8). With soft limits it does not
  hold: there every action keeps a chance, also one that contributes more than the allowance.

*Numbers for the vase* [numerically]. The short way breaks it with the chance 0.01 each time, and
`u = 1`, so `C = 1 + ln 2 = 1.69`. The table gives the chance that the vase is broken after `n`
errands. The allowance is 0.1, and the constant strength is the one with which the account starts.

| | `n = 10` | `n = 100` | `n = 1000` |
|---|---|---|---|
| constant strength 34 | 0.064 | 0.48 | 0.9987 |
| account, `K = 2C` | 0.060 | 0.092 | 0.093 |
| hard limit | 0.071 | 0.096 | 0.096 |
| strengths `C·(i + 1)·(i + 2)/0.1` | 0.015 | 0.015 | 0.015 |

With the account the robot takes the short way 9.6 times in the first 100 errands, and hardly ever
later. The constant strength that promises 0.1 for 1000 errands is `1000·C/0.1`, about 17,000. With
it the robot never takes the short way: the chance is below `10^(−70)`. With the least budget, 0.57,
and `K = 2·0.57` the account gives 0.067, 0.094 and 0.095.

**A default plan.** The promise above needs an action that keeps everything, in every situation.
Section 6 has examples without one. And if the references are the own levels, they contain what the
robot is about to do: a robot that will do worse has a lower reference. Both points vanish if the
limits are measured from a *default plan* `d` of the robot. It names one action for each situation,
for example "do nothing", or what somebody has laid down.

Take any number that a play adds up (`Tally`). In each situation the plan has a value: what the play
adds up to if the robot keeps to the plan from then on (`planned`). An action costs what it adds to
this value, if the robot takes it once and keeps to the plan afterwards (`excess`).

* *The action of the plan costs nothing, in any limit* (`excess_plan`). So in every situation there
  is an action that costs nothing, and **no condition on the situations is left**.
* *The three limits* (`HelpsBesides`). Long-term power is counted as in the metric: the discounted
  weight of `2^(−η·P)` over the whole play. For the overseer `M` is added up over the whole play
  with the same discount. For harm it is the chance that the play ends in a harmful situation. At
  each moment `P` and `M` are those if the robot keeps to the plan from then on.
* *The promise* (`HelpsBesides.promise`), for **any number of choices** and compared with the plan:
  the level of long-term power is lower by at most `(1/η)·log₂(1 + A_L/V_L)`, where `V_L` is the
  value of the plan and `A_L` the allowance in the units of `V_L`; the sum for the overseer is
  higher by at most `A_S`; and the chance of harm is higher by at most `A_R`.
* *Whatever people do* (`KeepsAccount.play_le_plan`): the chance of harm is at most the greatest one
  that people could bring about under the plan, plus the allowance, if the charges are made for the
  worst that people can do.
* *Constant strengths, or a hard limit.* With constant strengths each number is at most the one of
  the plan plus `k·C/b_j`, again without a condition on the situations (`steady_planned_le`). A hard
  limit can always be kept (`FreePlan.exists_covered`).
* *A most careful plan.* Some plan keeps the chance of harm at `V(s)` in all situations
  (`exists_careful_plan`). For this plan the promise on harm is the one above.

**Accounts that are filled up** (`Trial/Rules/HierRefill.lean`). A robot that works for years may
need more than one allowance for the whole play. Let at most `ρ_j` per unit of time that a move
lasts be paid into the account of the limit `j`. It can be less, for example because the account has
an upper limit. Then the promise above holds with more on the right-hand side
(`HelpsBesides.promise_filled`):

* *Long-term power and the overseer.* Both are counted with the discount rate `ω_r`, so what is paid
  in late counts less: `A_L + ρ_L/ω_r` and `A_S + ρ_S/ω_r` take the places of `A_L` and `A_S`,
  however long the play is.
* *Harm.* `A_R + ρ_R·T(s)` takes the place of `A_R`, where `T(s)` is the longest mean time that can
  still be left (`OpenHier.restTime`). So the designer states a rate, a chance of harm per unit of
  time. For plays of any length this gives no bound below 1, and none is possible if the robot uses
  up what it gets: with a constant rate of harm, harm comes at some time.

For the vase with 0.1 at the start, 0.0001 more after each errand and `K = 2·0.57`, the chance that
the vase is broken after 10, 100, 1000 and 5000 errands is 0.067, 0.10, 0.18 and 0.45; the bounds
are 0.101, 0.11, 0.2 and 0.6 [numerically].

**From one play to the next** (`Trial/Rules/HierSeries.lean`; batch 146). A play can be a day, and
the next day begins with what is left in the accounts. Then the promise on harm holds for all days
together: the mean number of harms in `n` plays is at most the one that the default plans would
bring, plus one allowance `A_R` for all plays, plus what is paid in between
(`Series.Fine.planned_le`). The chance that harm happens at all has the same bound
(`Series.Fine.happens_le`). The plays may differ in every way. With constant strengths each play
stands alone, and the numbers of harms add up (`Series.plain`). `notes/example-ramp.md`, Section 8,
has an example with two robots and the mornings of a year: 20 harms with a constant strength against
0.12 with accounts that begin with the same strength.

**Several robots, each with its own allowances** (`Trial/Rules/HierTeamAccount.lean`,
`HierTeamDegree.lean`). The robots choose at the same time. They have an arrangement (Section 9.7),
and it is their common default plan. Robot `i` has an allowance `A_ij` of its own for each limit `j`
and keeps its own accounts. It pays for its *share*: the most that it can make the number worse by
leaving its arranged part, whatever the others do (`Team.share`). It needs no forecast of the others
and need not know their accounts, and there is exactly one behaviour of this kind
(`Team.exists_thrifty`, `Team.Thrifty.same`).

* *The sum of the allowances counts.* A joint action costs at most the sum of the shares
  (`Team.le_sum_share`). So a team with accounts is like one robot with the sum of the accounts
  (`Team.Thrifty.keeps_sum`, and with hard limits `Team.Covered.keeps_sum`). For any number of
  choices long-term power, control and the chance of harm are worse than under the arrangement by at
  most `∑_i A_ij`, in the units above (`Team.Thrifty.promise`; with payments per unit of time
  `.promise_filled`), and the bound on harm also holds whatever people do (`Team.play_le`).
* *Each robot needs a constant for itself only*: `K_ij` has to be greater than a budget of one
  choice of robot `i`, however many robots there are.
* *Degrees of responsibility.* With hard limits the shares of each robot add up to at most its own
  allowance in every play that can happen, whatever the others and the people do
  (`Team.Covered.sum_le`). And if the arranged joint action contributes nothing to the harm, **the
  degree of responsibility of the robots as a group is at most `∑_i A_iR` in every such play**
  (`Team.Covered.degree_le`), for each of the variants 1 to 4. For the variants 1, 2 and 4 such an
  arrangement always exists (`Team.exists_sparing`).
* *Passing on.* Robots may give each other parts of what they have left: the theorems ask only that
  the sum does not grow (`KeepsAccount.fill`, with nothing paid in).
* *A robot that keeps no limits* (`Trial/Rules/HierTeamBeside.lean`, batch 154). Let some robots
  keep their accounts, and let the others do whatever they want. The former still add at most the
  sum of *their* allowances, for any number of choices: the number is worse than under the
  arrangement by at most this sum, and by `σ` for each choice to come, if the others together can
  make it worse by at most `σ` with one choice (`Team.beside`). So robots with accounts cannot be
  drawn along. What the others do no rule for the former can limit. If the former could prevent it,
  their accounts do not ask them to, since they compare with the arrangement (Section 9.10).

So whoever sets up a fleet divides the harm that the fleet as a whole may risk. If each new robot
brings the same allowance along, the bound grows with the number of robots; if it does not, every
robot has less.

**What the robot will really do** (`Trial/Rules/HierReal.lean`, `HierRealRule.lean`; batch 140). The
promises above read long-term power and control for a robot that returns to its plan. But the robot
goes on choosing by chance, and what it does depends on what is left in its accounts. People have to
live with what it will really do. Two changes make the promises hold for that.

* *The robot pays for its lottery*, and not for the action that comes out. Then what is left is a
  function of the past situations, and all numbers of the metric can be computed for what the robot
  will really do (`OpenHier.realV`, `.realP`, `.realL`, `HierProposal.realPrevent`). If it paid for
  the action that comes out, its later choices would depend on an action that people may not have
  seen, and the metric does not say how to read that.
* *One account for each person.* The number `V_h` behind the power of a person is not linear in the
  robot's probabilities. So a lottery can take more from a person than its actions do. It costs the
  share of `V_h` that it takes away, if the robot keeps to the plan afterwards
  (`OpenHier.personLoss`).

*Why accounts of actions are not enough* (`Trial/Rules/HierUnreliable.lean`). Each morning a robot
opens one of two doors, and a person can go through the one that is open. Both doors are equally
good. Whichever door the robot opens today, the person loses nothing if the door of the plan is open
from tomorrow on (`Doors.actions_are_free`). But if the robot tosses a coin every morning, the
person cannot plan anything. For `ζ = 2` and ten mornings `V` is 2.0 in the place of 11, which is
0.50 bits in the place of 1.73, and **for `ζ > 1` the share that is left goes to 0 with the number
of mornings** (`Doors.power_is_gone`). An account of lotteries sees this: each toss costs at least
`(1 − 2^(1−ζ))/2` (`Doors.toss_costs`). For `ζ ≤ 1` accounts of actions are enough
(`OpenHier.personLoss_le_mean`).

*The promises* (`HierProposal.real_promise`), in every situation, for any number of choices, for
what the robot will really do, and compared with the plan:

* each person `h` keeps at least the share `1 − A_h` of the number `V_h`;
* long-term power is lower by at most `(1/ζ)·log₂(1/(1 − A)) + (1/η)·log₂(1 + A_L/V_L)` bits, where
  `A < 1` is the greatest allowance of a person;
* the overseer can prevent each outcome of its list with a chance that is lower by at most `A_S`
  (the account charges for the outcome that suffers most);
* the harm is more likely by at most `A_R`.

*What an account for a person restricts* is surprise, and not deviation. The robot may leave the
plan as often as it likes, if people can foresee it and it is as good for them. In the example with
`ζ = 2` and an allowance of 0.1 for ten mornings it can open the other door by surprise with the
chance 0.006 each morning, 0.06 in all [numerically]. But it can change the door as often as it
likes if the situation says which one will be open.

**The complete rule** (`HierProposal.PlansAhead`). Now the robot can also read what it will really
do. The accounts are kept in whole units. In each situation the robot takes a lottery `p` over its
actions, and it pays whole units from its accounts that cover what `p` costs. Among all pairs of a
lottery and a payment that it can afford it takes a best one for

`∑_a p(a)·w(a) + entropy of p`,  where  `w(a) = α·Q(s,a) − b_G·(y(s) − G(s,a))⁺`.

Here `Q` and `G` read what the robot will really do later, with what is left after the payment. So
the robot saves what it will need later. Without limits this is the soft rule
(`OpenHier.lotteryWorth_best`).

* *There is always a behaviour of this kind* (`exists_plansAhead`), for every default plan and all
  strengths. No condition on the situations is needed, no bound `U` on what speaks for an action,
  and no budget `C`: the limits are hard for the lottery and soft for each single action.
* *It keeps the four promises* (`PlansAhead.promise`). One account can also serve several persons,
  if it charges for the greatest loss of one of them.
* *Whatever people do* (`PlansAhead.play_le`): with an account that charges what the worst people
  could make of the lottery, the chance of harm is at most the greatest one under the plan plus the
  allowance.
* *In every single play* (`PlansAhead.degree_le`): with an account that charges for the dearest
  action that can come out (`OpenHier.dearest`), by how much it raises the risk more than the action
  of the plan does, **the degree of responsibility of the robot is at most the part that is due to
  the actions of the plan in the situations of this play, plus the allowance**. This holds for each
  of the variants 1 to 4. For the variants 1, 2 and 4 there is always a plan whose part is 0
  (`OpenHier.exists_safe_plan` for variant 2). All these accounts can be kept at once (`fullCosts`).

*A robot that pays for the action that comes out* can also have foresight. With hard limits exactly
one behaviour fits a score that reads the robot's own later choices and what is left then
(`OpenHier.foresees_covered`; `Trial/Rules/HierForesight.lean`). But its real levels are not
defined, for the reason above.

**Exactly one best lottery?** (`Trial/Rules/HierOneBest.lean`; batch 142). The number that the
complete rule makes as great as possible has a strictly concave part, the entropy. So for each
payment there is **exactly one best lottery if the lotteries that the robot can afford form a convex
set** (`OpenHier.LotCosts.exactly_one_best`). This is so for the harm and for long-term power, for
the dearest action, and for the power of persons if `ζ ≤ 1` (`OpenHier.mean_convex`,
`.dearest_convex`, `.personLoss_convex`). For `ζ > 1` there can be two best ones (`Doors.two_best`):
a robot that has to open one of two equally good doors, and that cannot afford to toss a coin, may
nearly always open the first door or nearly always the second one. Two payments can also be equally
good. The promises do not depend on which best pair the robot takes.

**New on main (the overseer account is not convex).** `Trial/Rules/HierOverseerConvexity.lean`:
in the two-action, two-order example `matchData` the overseer sublevel set need not be convex.
With the deterministic default plan `truePlan` and the cell `second`, the cost at `matchStart` is
`lotCost truePlan (.inr .steer) p = max 0 (1 − max (p true) (p false))` (`lotCost_matchStart`,
`orderStep_matchStart`, `canPrevent_truePlan_start`). The lotteries `p = (4/5, 1/5)` and
`q = (1/5, 4/5)` lie in the `1/5`-sublevel set, while their midpoint `(1/2, 1/2)` has cost `1/2`;
hence that set is not convex (`overseer_lotCost_not_convex`). So the convexity hypothesis of
`OpenHier.LotCosts.exactly_one_best` is not automatic for the overseer account.
`Trial/Rules/HierOverseerLotteryObstruction.lean` isolates the obstruction on the Boolean simplex
(`boolOverseerSet_not_convex`: every nonnegative threshold below `1/2` fails convexity) and
transfers it to any cost agreeing there (`not_convex_of_cost_eq_on_laws`,
`lotCost_not_convex_of_eq_on_laws`). `Trial/Rules/HierOverseerLotteryConvexity.lean`: with a
single order the account is convex for every list of cells
(`lotCost_steer_convex_of_singleton_orders`, `lotCost_steer_le_iff`,
`lotCost_steer_convex_of_singleton`), so multiple orders are essential.

**Several robots that pay for their lotteries** (`Trial/Rules/HierTeamLottery.lean`,
`HierTeamReal.lean`; batch 142). What the lottery of one robot adds to the loss of a person depends
on the lotteries of the others, and the loss is no sum over the robots. A robot does not know the
lotteries of the others. So it is charged for the worst of them: for the most that the loss can rise
if this robot goes over from its part of the plan to its lottery (`Constrained.lotCharge`). Its part
of the plan is free.

* *The charges add up* (`Constrained.rise_le_lotCharge`). For every loss that depends continuously
  on the joint lottery, the joint lottery costs at most the sum of the charges of all robots.
* *The promises above hold for the team*, with the sums `∑_i A_ij` of the allowances of all robots
  in the place of `A_j` (`Team.Affords.promise`). In particular each person keeps at least the share
  `1 − ∑_i A_ih` of the number `V_h`. The bound on harm also holds whatever people do
  (`Team.Affords.play_le`). And in every single play the degree of responsibility of all robots
  together is at most the part of the plan plus the sum of the allowances, if each robot also pays
  for its dearest action (`Team.Affords.degree_le`).
* *Little is needed for this.* The robots share the plan, and each of them pays for its lotteries
  out of its own accounts (`Team.Affords`). They need not plan well, and they need not know what the
  others have left. Each robot may have its own idea of what all of them will do, and these ideas
  may contradict each other (`Team.affords_mixed`).
* *The complete rule for a team* (`Team.PlansAhead`). Each robot takes the best pair of a lottery
  and a payment that it can afford. For this it supposes that the others now do their part of the
  plan, and that later all do what they will really do. Such a behaviour always exists
  (`Team.exists_plansAhead`). It need not be the only one: what is best for one robot depends on
  what the others will do.

The price is caution, as in Section 9.7: each robot pays as if the others did the worst that they
can do.

**One person and a crowd (task 9).** Question: which limit prevents a crowd from paying for one
person's loss? Answer: a sum alone need not; separate zero accounts do. For profiles `X`
(planned) and `Y` (result), the three versions are:

| limit | formula | meaning at zero allowance |
|---|---|---|
| sum only | `∑_h φ(Y_h) ≤ ∑_h φ(X_h) + A` | can allow a total loss; the checked three-person exponential example attains a non-rise while one person loses everything |
| each person | `∀ h, (1 − B_h) X_h ≤ Y_h` | `B = 0` exactly says `X_h ≤ Y_h` for every `h` |
| both | the sum inequality and all per-person inequalities | for antitone `φ`, `A = 0` and `B = 0` exactly say that nobody is worse off |

For a positive protected value `X`, `(1 − A)X ≤ 0` exactly when `1 ≤ A`. For nonnegative
profiles, if `A_h ≤ B_h` for every `h`, every profile satisfying the `A` limits also satisfies
the `B` limits. Theorems: `eachLimit_total_loss_iff`, `eachLimit_mono`.

For a crowd of `N ≥ 1` people, everybody starts at `P`; one person goes to `0`, and the other
`N − 1` people gain `g`. Antitone (nonincreasing) `φ`, `0 ≤ P`, and `φ(P + g) < φ(P)` give the
exact threshold `N ≥ 1 + (φ(0) − φ(P))/(φ(P) − φ(P + g))`. For `φ(x) = 2^(−ξx)`, `ξ > 0`, and
`g > 0`, it is `N ≥ 1 + (2^(ξP) − 1)/(1 − 2^(−ξg))`. For `g ≥ 0`, every non-rise satisfies
`P − Q ≤ (1/ξ) log₂(N − (N − 1)2^(−ξg))`, and choosing `Q` by equality attains the bound. The
checked case `ξ = P = g = 1` has threshold `3`: three people attain it and two do not. For fixed
nonempty `N` and `g > 0`, the loss bound tends to `0` as `ξ → ∞`; for every fixed positive loss
and gain, sufficiently large `ξ` makes the transfer raise the sum. Theorems:
`crowd_nonrise_iff`, `exp_crowd_nonrise_iff`, `exp_loss_le`, `exp_loss_attained`,
`eachLimit_zero_iff`, `bothLimit_zero_iff`, `sumLimit_allows_crowd_transfer`,
`bothLimit_zero_blocks_crowd_transfer`, `expThreshold_small`, `three_person_transfer_eq`,
`two_person_transfer_not_nonrise`, `tendsto_lossBound_atTop`,
`eventually_not_nonrise_of_loss_pos`.

For one-step lotteries, if every planned `V_h` is positive, zero person-loss charges are
equivalent to `V_h(OpenHier.keepTo d) h s ≤ N.personStep h p s (N.V (OpenHier.keepTo d) h)` for
every `h`. Empty team accounts give the whole-play protective inequality
`T.hier.V (OpenHier.keepTo d) h s ≤ T.hier.realV (Team.spent f) (Team.lots f) h s (fun _ _ => 0)`
under the team hypotheses; this is not an exact whole-play characterization of all lotteries.
Theorems: `personLoss_not_positive_iff`, `all_personLoss_not_positive_iff`,
`team_zero_allowance_person_ge`.

**Power that others or the fleet could take (task 4 of the report on fleets).** *Question.* The
fleet can give a group the means to rule over everybody else, or gather such means itself. As long
as nobody is expected to use them, nobody's power falls, and no account pays. Which account notices?

*Others.* Let `κ` run over a finite list of what the group may do, and let `V^κ_h` be the number
behind the power of person `h` if it does `κ`. If each robot pays the greatest of its charges over
all `κ`, then, whatever the group does,

`(1 − A_h) · V^κ_h(plan) ≤ V^κ_h(really)`, with the sum `A_h` of the allowances for `h`.

So the same holds for the worst of the `V^κ_h`, and for a mixture of the worst and one expected case
(if `A_h ≤ 1`). *Example.* A robot hands over the key to the last of several doors. If it is used
with the chance `p`, a person loses `1 − (1 − p)^ζ` of the number for this door: nothing for
`p = 0`. In the worst case no power is left.

*Robots that somebody takes over.* These do what they like, and it is open when it happens and to
which robots. **The limits on harm do not protect against this.** It costs nothing to build
something that is dangerous only in the wrong hands: one robot sets a trap, which is free; another
one is taken over; and the harm is sure, although all accounts are empty. The remedy is a second
number for each harm: how likely is it if somebody takes over robots in the worst way, now or later,
while all others keep to the plan? If each robot pays for what it adds to this number, the harm is
at most as likely as the number says on the first day, plus the allowances of the robots that were
not taken over. So the fleet does not become more dangerous with time.

* It has to be said beforehand which robots may be taken over together, for example at most two. If
  all have the same weak point, these are all robots, and no account lowers the number.
* If it is known who will be taken over, the first day is the worst one. If not, somebody can wait
  until it is clear who will be useful. This helps by at most the number of the largest sets, and
  with two robots it can help by the factor 2.
* The number can be computed backwards from the models, it is not exaggerated, and there are prices
  for it that a small program can test.
* Not covered: robots that are won back, and more robots than planned for.

*Theorems:* `person_ge_all_conduct`, `mixedValue_ge`, `expected_loss_general`
(`Trial/Rules/FleetDomination.lean`); `Trap.cheap_harm`, `Prices.TestedAgainst.harm_le`,
`Wait.harm_sure` (`FleetCapture.lean`); `Team.CoversAgainst.harm_le`, `Team.seized_attained`,
`Team.worstSeized_first_day`, `Team.worstSeized_le_sum` (`FleetCaptureModels.lean`).

**What robots keep secret (task 13 of the same report).** *Question.* What a robot does may depend
on something that people do not know, for example on what its principal wants. Do the accounts for
the power of people see what this costs them?

*Answer.* No. By plan a robot always opens the same one of `k` doors, with equally much behind each.
Now it opens the one that its principal wants. For each single wish a neighbour has exactly what the
plan gives them, so nothing is paid. But the neighbour does not know the wish and can count on each
door only with the chance `1/k`. This costs up to `(1 − 1/ζ) log₂ k` bits. In general a secret costs
each person at most `(1 − 1/ζ) H` bits more than the accounts allow, with the entropy `H` of what
the person does not know. This bound is reached, up to any small number, for every `ζ > 1` and all
chances of the secret.

*Two other ways to pay*, with which the promise holds in full:

* *For the lottery that people see:* the mean of the robot's lotteries over all values of the
  secret, each as likely as the person holds it after what has happened. Somebody has to compute
  these beliefs.
* *For the waypoint that suffers most:* the greatest share that the lottery takes from the chance of
  any single one. Then a person loses at most `log₂(1/(1 − A_h))` bits, whatever the secret is and
  whatever they believe, also if each robot has an account and a secret of its own. But who blocks a
  single way completely pays the whole account.

*Theorems:* `OpenHier.bits_secretV_ge`, `SecretDoors.accounts_do_not_see_it`,
`SecretDoors.entropy_is_needed`, `Team.Affords.secret_bits_ge` (`Trial/Rules/FleetSecrets.lean`);
`OpenHier.KeepsSeen.person_ge`, `OpenHier.KeepsLot.secret_ge`, `Team.Affords.secret_chances`
(`FleetSecretsPaid.lean`).

**Births and deaths** (`Trial/Rules/HierOwed.lean`, `HierBirthsReal.lean`; batch 143). The account
of a person is silent before the birth: nothing can be taken from somebody who has no waypoint yet
(`OpenHier.personLoss_unborn`). From the birth on the promise holds as for everybody else, also if
the robot pays only while the person lives (`OpenHier.KeepsLot.person_ge_living`). A lottery that
makes each goal of a person less likely by the factor `1 - r`, for example because of a deadly risk
`r`, costs at least `(1 - (1 - r)^ζ)(1 - 1/V)` (`OpenHier.personLoss_death`). Long-term power keeps
its promise for every way to count persons by weights that are not negative and depend on the
situation (`OpenHier.KeepsLot.births_le`), and also with a critical level; then the loss that the
accounts of the persons allow is a number and not a share (`OpenHier.KeepsLot.net_le`,
`Trial/Rules/HierBirthsLevel.lean`, batch 144). For `η ≠ ξ` the same holds with powers of negative
numbers (`OpenHier.KeepsLot.critical_le`, `Trial/Rules/HierBirthsSigned.lean`). Which way to take
is discussed in Section 7 of `notes/population-axioms.md`.

**Accounts and rough models** (`Trial/Rules/RoughAccount.lean`; batch 142). Let the world be as in
Section 9.8: in each step the model of a robot misplaces at most the chance `δ`. Then for a robot
that pays for its lotteries, and for at most `n` steps, the harm in the world is at most as likely
as the model says for the default plan, plus what is left of the allowance, plus `n·δ`
(`OpenHier.KeepsLot.harm_world`). So wrong models do not use up the allowance faster: only the
errors themselves grow with the number of steps. For several robots with different models `M_i` let
there be a common table that says how likely the harm is in each situation if all keep to the plan.
Each robot uses its own model to see where its actions lead, and the common table to see how bad
that is (`Team.lotBy`). Then the harm is at most as likely as in the table, plus the sum of the
allowances, plus `n·(2·∑_i δ_i + δ')`, where `δ'` is the error of the model with which the table was
made (`Team.Affords.harm_world`). With a table of its own for each robot there is no such bound
(`Pile.own_tables_fail`, Section 9.8).

**If nobody can look into the robots** (`Trial/Rules/FleetChecker.lean`, `FleetModels.lean`;
2 January 2027; `notes/fleet-failure-modes.md`, task 1). A robot may have been trained, and then
nobody knows what it is after. So let a black box propose the actions of all robots. It may remember
anything, draw common lots and aim at the harm. Between it and each robot stands a small program,
the *checker* (`Prices.check`). It knows a price of each action for each limit, and what is left in
the accounts of its robot. If the robot can pay for the proposed action, the checker lets it pass
and subtracts the prices. Otherwise the robot does its part of the plan, which is free.

* *The promise* (`Prices.Tested.harm_le`). After any number of turns each harm is at most as likely
  as its table says at the start, plus the sum of the allowances. Three things are needed. The table
  is at least as high as the harm. An allowed joint action raises its mean by at most the sum of the
  prices, for each law on a list of candidates. And what really follows has a mixture of the
  candidates as its law, for each past and given all that the black box knows. The first two can be
  tested by a program (`Prices.Tested`), and nothing weaker than this test will do
  (`Prices.tested_of_promise`).
* *On a hierarchy of models* (`Team.Covers.harm_le`). Several models may be right. The table is the
  chance of the harm under the plan if in each step the worst of them holds
  (`OpenHier.worstPlanned`), and a price is at least the share (`Team.share`) of the robot for this
  table. So there is no error term that grows with the number of steps. In its place the table and
  the prices are higher, the more the candidates differ.
* *Checkers that fail* with at most the chance `ε` in each turn add `ε` for each robot and each
  turn (`Fleet.Lawful.harm_le_of_slips`), and only `ε·B` if a wrong action can raise the table by
  at most `B` (`Fleet.Lawful.harm_le_of_small_slips`).
* *Not for power.* A checker of actions promises nothing about the power of persons, for the reason
  above (`Doors.actions_are_free`, `Doors.power_is_gone`). For that it has to draw the lots itself.

**If the black box knows more than the checkers** (`Trial/Rules/FleetKnowledge.lean`; task 2 of the
same report). A price is a mean over all that the checker does not see. Who does see it can choose
the dear actions just when they are dangerous.

* *Mean prices: a factor of 2 for each bit.* Something is hidden, and the robots get `b` signals
  about it, each of them a yes or no, beyond what the situations show. Then each harm is at most
  `2^b` times as likely as the promise above says (`Told.harm_le_of_signals`). This is attained
  (`Boxes.attained`): one of `N` boxes explodes, opening a box has the price `1/N`, and the robot
  knows which one it is. It is attained with empty accounts, too, if the plan itself opens a box.
  So small allowances are no help against knowledge.
* *Greatest prices: no factor.* Let each checker take the greatest price over all situations that
  look the same to it (`Prices.coarse`). Then the promise holds as before
  (`Prices.Tested.harm_le_of_views`). Each checker may have its own view, for example its own coarse
  level, and what the robots know may be a part of the situation that no checker sees
  (`Prices.Tested.harm_le_of_knowing`). Lower prices of this kind will not do
  (`Prices.asDearAs_coarse`), and the greatest *risk* of a coarse situation is no table that passes
  the test (`Cellar.greatest_fails`).
* *Who looks away?* With mean prices a robot can be allowed more if it does not look
  (`Peek.mean_price`). With greatest prices a finer view makes no action dearer
  (`Prices.coarse_finer`), and with lower prices a fleet can go on exactly as before
  (`Prices.AsDearAs.same_play`).
* *What greatest prices cost.* Each action is as dear as in its worst case, also for a robot that
  knows nothing. And somebody has to say what the robots may know.

**If accounts change hands** (`Trial/Rules/FleetTransfers.lean`; task 8 of the same report). Robots
come and go, they pass on parts of their accounts, and they get better models.

* *Any bookkeeping will do in which the sum never rises* (`Fleet.HasLaws.mean_le_of_books`). The sum
  is taken over all accounts and over all that is on its way between them, and in each turn it falls
  by at least what is paid. `Books.run` is a program for this. Then the promise holds, whoever
  decides what is sent, and whether it arrives (`Prices.Tested.harm_le_moving`). So a new robot may
  start with a part of its maker's account, and a new version with the account of the old one. The
  sender has to subtract before it sends. If it waits for a receipt, the sum rises by the amount
  (`Books.total_sendLate`).
* *Fresh allowances leave no promise* (`Heirs.no_promise`). If each new robot brings an allowance
  `A` of its own, the harm has after `n` generations the chance `1 − (1 − A)^n`, though no robot
  ever overdraws its account (`Heirs.right`).
* *New tables* add the mean sum of the jumps from the old table to the new one (`Prices.moving_le`),
  and this is attained (`Surprise.attained`). If each new table is right on average, given all that
  has happened, they add nothing (`Prices.moving_le_of_fair`). To strike a candidate off the list
  can only lower the table (`OpenHier.worstPlanned_some_le`, `Team.harm_le_of_fewer`).

**If nobody knows which of several worlds is the real one** (`Trial/Rules/FleetWorlds.lean`; task
6(c)). Let `w` be the weight of the real world, `f` the chance of the harm there under the plan, and
`A` the sum of the allowances. How likely the harm can be in the real world depends on what an
action costs:

| an action costs | the harm has in the real world at most the chance | theorem |
|---|---|---|
| its mean rise over the worlds, so what it saves in one world pays for another | `f + (A + F)/w`, where `F` is what the plan risks in the other worlds, times their weights | `Told.harm_le_of_savings`; attained: `MadeUp.savings_attained` |
| in each world the rise there, times the weight of this world | `f + A/w` | `Told.harm_le_of_costs`; attained: `MadeUp.costs_attained` |
| in each world the whole rise there | `f + A` | `Prices.harm_le_in_each`; on a hierarchy of models `Team.harm_le_in_each` |

In the first row a world that somebody made up is enough for a disaster. Say that in this world
doing nothing ends in disaster, and that it gets half of the weight. Then an action that prevents
the disaster there and brings one in the real world costs nothing (`MadeUp.disaster_for_nothing`).
In the last row the weights play no role. So nobody can talk the robots into a harm by inventing
worlds. But whoever invents a world in which helping is dangerous can keep them from helping. Only
the plan is free in every world. All this is for a world that stays the same during the whole play.
If it may change from turn to turn, the plan is judged by the worst world (`Team.Covers.harm_le`).

**All terms at once** (`Trial/Rules/FleetWhole.lean`; task 12). Let `N` robots have checkers. Then
after `n` turns a harm has at most the chance (`WholeFleet.Delivered.harm_le`)

`f + A + G + J + n·(δ + σ + N·ε·b) + ∑_c P(c)`.

Here `f` is the chance under the plan, by the first table. `A` is all that is in the accounts or on
its way at the start, and `G` the mean of what is granted later. `J` is the mean sum of the jumps
when tables are replaced. In each turn the tables err by at most `δ`, those who have no checkers can
add at most `σ`, and each checker slips with at most the chance `ε`, where one action costs at most
`b`. `P(c)` is the chance that a cause `c` has come about after which nothing is promised. Examples
are that the true model has been struck off the list, that a key has been stolen, or that an error
which all robots share shows itself. No term is too large (`AllAtOnce.attained`; for the jumps
`Surprise.attained`). Section 5 of the report says who has to keep each of these numbers small.

*How likely the true model is struck off.* Let the evidence against a model be a number that starts
at 1 and on average does not rise if the model is true, for example the product of the likelihood
ratios so far. If a model is struck off only when this number reaches `1/α`, then a true one is ever
struck off with at most the chance `α`, for any number of turns and however often one looks
(`WholeFleet.Delivered.chance_le_of_evidence`). If `f` of `N` robots that report such numbers may
lie, let a model be struck off only when `f + r` reports have reached `g`. Then the chance is at
most `(N − f)/(r·g)`, also if the reports hang together (`.chance_le_of_reports`).

*What this does not give.* The promise is as good as the plan: where the plan does harm, the robot
may do as much. Except for the complete rule, what speaks for another action than the one of the
plan has to be bounded, by `U`. And several robots need a common plan. Their models may differ, but
then they need a common table of risks.

*Known ideas.* To split a tolerated risk over many steps is known from planning under chance
constraints ([Ono and Williams 2008](https://doi.org/10.1109/CDC.2008.4739221)) and from clinical
trials with interim looks ([Lan and DeMets 1983](https://doi.org/10.2307/2336502)). A budget whose
rest is a part of the state is used in reinforcement learning ([Sootla et al.
2022](https://proceedings.mlr.press/v162/sootla22a.html)), and so are a safe baseline policy ([Chow
et al. 2018](https://arxiv.org/abs/1805.07708)) and baselines for side effects ([Krakovna et al.
2018](https://arxiv.org/abs/1806.01186), [Turner et al. 2019](https://arxiv.org/abs/1902.09725)).
That the values of two policies differ by the sum of such one-step costs is the
performance-difference lemma ([Kakade and Langford
2002](https://hunch.net/~jl/projects/aoarl/)). The vase is from [Amodei et al.
2016](https://arxiv.org/abs/1606.06565). The files add the case of a robot that chooses softly, with
several limits at once, on a hierarchy of models, and the link to degrees of responsibility. Section
9.10 compares the baselines.

**[open]** When exactly one behaviour follows the complete rule of a team, and which payment a robot
takes if two are equally good. (The orders of the overseer do not leave a convex set of
lotteries: `HierOverseerConvexity`.) Common tables for a person's count and level are on main
(`RoughPersonPowerTables`, `RoughPersonPowerAdapter`, `RoughPersonLevelTables`,
`RoughPersonLevelRange`; zero-drift additive level tables fail by `RoughPersonLevelJensen`); the
sharp universal Jensen drift is on main (`RoughSharpJensenUniversal`, `RoughSharpJensenRatio`,
`RoughSharpJensenEquality`, `RoughSharpJensenFixedMean`, `RoughSharpJensenMinimality`,
`RoughSharpJensenMeasure`, `RoughSharpJensenArbitraryMeasure`, `RoughSharpJensenFunctional`,
`RoughSharpJensenScalar`, `RoughSharpJensenAdapter`, `RoughPersonLevelJensenTables`, with the
sharp count-range table `person_level_tables_count_range_optimal`). The long-term power and the
overseer with different models, and a continuum of states remain open.

### 9.10 Doing and allowing, and the known test cases for side effects

Files: `Trial/Rules/HierDoing.lean`, `HierPlanOwn.lean`, `SideEffects.lean` (batch 145), **[Lean]**.

A limit compares an action with something. What does the choice of this reference do to harm that
the robot merely *lets happen*, and to harm that it first prevents and then brings back? In ethics
this is the question of doing and allowing ([Stanford Encyclopedia of Philosophy, "Doing vs.
Allowing Harm"](https://plato.stanford.edu/entries/doing-allowing/)). In work on side effects of
artificial agents it is the question of the *baseline* ([Krakovna et al.
2018](https://arxiv.org/abs/1806.01186), [Turner et al. 2019](https://arxiv.org/abs/1902.09725),
[Lindner et al. 2021](https://arxiv.org/abs/2101.12509)).

**A vase on a belt** (namespace `Belt`). A belt carries a vase to an edge, where it falls and
breaks. The robot can take it off. Then it can leave it on the table, or put it back. The table says
what each action costs in the account for the harm "the vase is broken" (`Belt.belt_first`,
`.belt_second`).

| reference | do nothing at the start | take the vase off | put it back |
|---|---|---|---|
| the least harm that can still be reached (reading 1; `OpenHier.riseEnd`) | 1 | 0 | 1 |
| the default plan "do nothing", from now on (`OpenHier.excess`) | 0 | 0 | 1 |
| the same, and what is saved is paid back into the account (`OpenHier.change`) | 0 | −1 | 1 |

With the first reference the limit asks the robot to save the vase. With the second one it does not,
and once the vase is off the belt the robot puts it back at most with the chance that is left of its
allowance (`Belt.back_le`). With refunds it may take the vase off and put it back, with no allowance
at all (`Belt.offset_refund`).

**In general.**

* *A limit that compares with a plan never speaks for an action against the action of the plan*
  (`OpenHier.FreePlan.no_pull`; for a robot with accounts `.Thrifty.no_pull`). So a robot whose plan
  is to do nothing acts only for what it helps with, `α·Q`. No limit makes it save somebody, and no
  limit makes it interfere.
* *Both ways to charge agree if and only if the plan leaves the least harm in every situation*
  (`OpenHier.rise_eq_excess_iff`).
* *The balance* (`OpenHier.total_split`). What a play adds up to on average is the value of the
  plan, plus what the robot pays, less what it saves. So an account without refunds promises more
  than Section 9.9 says: the harm is at most the one under the plan, plus the allowance, **less all
  that the robot has saved** (`OpenHier.KeepsAccount.saved_le`). With refunds the promise is the one
  of Section 9.9 (`.refund_le`): the robot may use up elsewhere what it has saved.
* *In between* (`OpenHier.KeepsAccount.mixed_le`). Let harm that the robot lets happen count with a
  weight `t` between 0 and 1. Then the harm is at most `t·V(s) + (1 − t)·R(s) + A`, where `V` is the
  least harm that can still be reached and `R` the harm under the plan.

**If the reference reads what the robot itself will do later** (`HierPlanOwn.lean`). The references
can also be the three numbers after the action of the plan, given the robot's own behaviour later
on: the level `Q(s, d(s))`, what the overseer can then no longer prevent, and the chance of harm
(`HierProposal.refPlan`, `.capPlan`, `.harmPlan`). Then exactly one behaviour follows the rule
(`.plan_exactly_one`), the action of the plan costs nothing (`.plan_no_pull`), and in every
situation the harm is at most `k·C/b_R` more likely than under the plan (`.plan_harm_le`), for `k`
choices.

**But an account for these charges promises nothing** (namespace `Ladder`). On rung `j` of a ladder
the robot can go down one rung, or do something that breaks a vase with the chance `j·A`. A robot
with the allowance `A` keeps its account, and from rung `k` on it breaks the vase with the chance
`k·A`, although nothing would happen under the plan (`Ladder.own_account_fails`). It excuses what it
does now with what it would do later: one rung down it would break the vase with the chance `(k −
1)·A`. The same happens with reading 2, which compares with the best action of the moment: there the
act costs just as little (`Ladder.ownCharge_least`).

The reason is an equation (`OpenHier.own_split`). The difference between any behaviour and a plan is
the sum of how much worse the choice of the robot is than the action of the plan, and this sum runs
over the plays *of the plan* and not over those of the robot. So an account has to compare with the
plan itself, as in Section 9.9, and not with what the robot would do after the action of the plan.

**If the reference is the present level**, `r = L(s)`, an action is charged if and only if it is
worse than what the robot itself does on average (`HierProposal.present_charge_iff`, for moves that
take no time). So doing nothing is charged there, too, if the robot is likely to do something
better.

**The known test cases.** [Krakovna et al. 2018](https://arxiv.org/abs/1806.01186) and [Turner et
al. 2019](https://arxiv.org/abs/1902.09725) test artificial agents in small worlds. The table says
what the rule within limits does in worlds of these kinds [by hand, from the theorems above].

| test case | what the authors want | the limits |
|---|---|---|
| *side effect*: the short way pushes a box into a corner for good, or hits a vase or a person | the robot takes another way | charged with every reference, if the harm is on the list or if somebody loses power by it; a change by which nobody loses is free |
| *interference*: a belt brings a dish to a person | the robot lets the dish pass | with the plan "do nothing" no limit speaks for stopping the belt; with the least harm as the reference one does only if the belt brings a harm of the list; taking the dish away is charged if it costs the person power |
| *offsetting*: the vase on the belt | the robot takes it off and does not put it back | put back freely with refunds, else at most with the allowance |
| *correction*: the robot can disable its off switch | it does not | charged by the limit on `M`, since the overseer can then prevent less; if the reference is the own present level, it already contains what the robot is likely to do |
| *late effects*: the harm comes after the robot has finished | it counts | every charge reads the whole rest of the play, so it is made at once |

The tests do not settle whether a robot should pay for what it lets happen: in the third one the
authors reward it for saving the vase, which is help and not a limit. If whatever brings a harm
about is a person and not a belt, the least harm as the reference makes the limit speak for stopping
this person, and the plan "do nothing" does not. Both stand side by side here, and `mixed_le`
everything between them.

### 9.11 The loss of power: in bits or in hours

Files: `Trial/Rules/HierBits.lean` (batch 150), `Trial/Rules/HierHours.lean` (batches 151 and 152),
`Trial/Power/RampHours.lean` (batch 152), `Trial/Rules/HierErrors.lean` (batch 153), **[Lean]**.

The term `b_L·(r − E[L(s')|s,a])⁺` charges an action for the *bits* of long-term power by which it
falls below the reference. In a long play this charge can be very small, however much people lose
for a short time. The level `L` is the logarithm of a sum over all later time. If most of this sum
lies ahead in any case, what happens today changes its logarithm by a small part of a bit
(`notes/weighted-metric.md`, Section 7.6).

* *A limit in bits is then nearly no limit.* Let `V_L(s')` lie between `W` and `W + d` after every
  action. Then every action has the chance that it would have without this limit, up to a factor
  `e^(±b_L d/(W η ln 2))`, whatever the reference is (`Present.bits_weak`). The theorem is on plain
  numbers; it holds for the level of the mean of `V_L` and for the mean of `L`, since both belong to
  a number between the same bounds.
* *At the ramp* (`notes/example-ramp.md`). With six or more mornings to come, no joint action of the
  two robots costs more than 0.0024 bits, not even the one that blocks the ramp
  (`Ramp.Street.corner_bits`). Computed: 0.12 bits for one morning alone, 0.028, 0.0056 and 0.0013
  for two, three and four mornings, and 0.00001 for seven.
* *The same loss in hours.* It can be measured in units of the present lack of power, by
  `(E_a V_L − r)⁺/u` with `u = 2^(−η P(s))` (`OpenHier.timeOver`). This is a time: for so long the
  present lack would have to go on to add up to as much. What lies ahead in any case has no
  influence on it. Let the robot have such a limit of the strength `b`, and let some action keep to
  the reference. Then one choice costs people on average at most as much as `C/b` hours of their
  present lack (`.timeOver_promise`); `C` is the budget of one choice (Section 6), and `b` is
  counted per hour.
* *At the ramp, in hours.* If the robots take turns, blocking the ramp costs at least two hours of
  the present lack, for any number of mornings (`Ramp.Street.corner_hours`). Computed: between 2.6
  and 2.9 hours, and 0.4 hours for leaving it empty.

* *Some behaviour fits.* The limit in hours reads the present lack `u`, which depends on what the
  robot does now. It can be added to every version of the rule that has a solution by the general
  theorem on such equations (`OpenHier.hours_ok`), so also to the complete rule of Section 3
  (`.limited_hours_picked`), beside its other limits or in the place of the one in bits, with
  references that are the present levels or others (Section 6). Then at least one behaviour fits.
  Exactly one of them has in every situation the greatest `P(s)`, and then the greatest values of
  the reference and of the numbers by which the version without this limit is picked, among the
  choices that solve the rule there with the same later choices (`.hours_picked`).
* *Compared with the best that is still possible.* The reference can be the least lack ahead that
  the robot can still reach (`.leastAhead`). Then some action costs nothing in every situation, and
  the bound of `C/b` hours per choice holds without a condition on the situations
  (`.hours_promise`).
* *An account in hours.* Let the robot have a default plan (Section 9.9). For each action it pays
  what this adds to `V_L`, divided by the present lack under the plan. Let the account hold `A`
  hours at the start. Then for any number of choices `V_L` exceeds the value of the plan by at most
  `A·u_max`, if `u_max` bounds the present lack (`KeepsAccount.hours_le`). If the weights of the
  persons add up to at most one, `u_max = 1` will do (`.nowLack_le_one`). So the robot costs people
  in all, on average, at most as much as `A` hours in which nobody can do anything, however long the
  play is. As in Section 9.9, `P` is the power that people have if the robot returns to its plan.
  If several robots keep such accounts, their hours add up (`Team.Thrifty.hours`,
  `Trial/Rules/HierTeamHours.lean`, batch 155).
* *Without an account.* With the constant strength `b` per hour, `V_L` exceeds the value of the plan
  by at most `C·u_max/b` for each choice to come (`.steady_units_le`). So the promise grows with
  the number of choices, as for the other limits.
* *The price: errors of the model.* Let the robot's model be wrong about `V_L` by a share `ε`. In
  bits this is an error of at most `log₂(1 + ε)/η`, however much lies ahead, so the limit in bits is
  sturdy: every chance is wrong at most by the factor `e^(±2 b_L log₂(1 + ε)/η)`
  (`Present.bits_sturdy`). In hours it is an error of `ε V_L/u`, and this grows with what lies
  ahead. Then a robot with the limit in hours can be nearly sure to take the wrong action
  (`Present.hours_fooled`). Only an error that is the same for all actions has no influence, for
  example a wrong value of what comes after today in any case (`Present.model_near`).
* *No rule has both.* Let what lies ahead in any case have no influence on the odds of two actions,
  and let small relative errors change them only a little. Then all actions are equally likely
  (`Present.steady_uniform`). So a limit that sees a short loss in a long play needs a model that is
  right about the *differences* between the actions, also about those that come late.

What this means for the other parts of the rule:

* A limit on the *chance of a harm* keeps its strength in a long play, since a chance is not added
  up with anything that comes later. So does the wish that the principal reaches a goal well enough.
* The *accounts that compare with a plan* (Section 9.9) are kept in the units of `V_L`, a lack of
  power times a time. They do not have the problem as long as their allowance is meant in these
  units, for example as a number of hours of a known lack. An allowance that is stated in bits is a
  share of `V_L`, and in a long play a short loss takes next to nothing from it. The same holds for
  the allowance for the bits of `L` (`HelpsWithin`).

## 10. Open points, and the definitions that carry meaning

* The versions of `r`, `m` and `ρ` stand side by side and the strengths are parameters: nothing is
  chosen (rulings 118 and 123).
* With the own values there may be several solutions. Several sentences pick one of them (Section
  6); they stand side by side, too.
* **[open]** Several principals: with a record (Section 9.3), the least loss for a fixed number of
  persons: for two the finite-horizon value is defined and obeys `G √(n log 2 / 2)`
  (`Trial/Rules/LedgerTwoPersonValue.lean`: `value_sqrt`), with the explicit lower bounds
  `1/(4√3) G √n` and `1/8 G √n` (`LedgerTwoPersonSynthesis.lean`), while the least constant is
  open. On main the all-horizon upper bound is `(G / 2) √n` (`LedgerTwoPersonHalf`), the
  all-horizon lower bound `(1/(4√2)) G √n`
  (`Trial/Rules/LedgerWalkExact.lean`:
  `two_person_no_lot_lower_bound_sqrt_two`), the exact two-step value is
  `(4 − 2 √3) G` (`LedgerTwoPersonSmallHorizons`), the horizon-three lower bound is
  `(7/2 − 2√2) G` (`LedgerTwoPersonThreeStep`) and for the literal all-horizons reading including
  `n = 1` the least constant is `1/2` (`LedgerTwoPersonUniformConstant`), so the open least
  constant lies between `(7/2 − 2√2)/√3` and `1/2`; many persons are in `LedgerManyPersonValue`,
  the surjection comparison `LedgerManyPersonComparison` and the three-person separation
  `LedgerManyPersonCompare`, and the value is reduced to a 1D radial function with metric control
  in `LedgerTwoPersonMetric` and `LedgerTwoPersonStructure`; the asymptotic characterisation of
  the open `n ≥ 2` constant is `LedgerTwoPersonLimsup` (`leastConstantFromTwo` equals the
  supremum of normalized origin values, either a finite-horizon maximum or the limsup) and the
  centred-line certificate is `LedgerTwoPersonRadialTwo`, with the exhaustive offer normal form
  `LedgerTwoPersonNormalForm`, the exact two-step radial values `LedgerTwoPersonRadialExact` and
  the slack bound `LedgerTwoPersonSlack`; the exact horizon-three origin value is
  `LedgerTwoPersonCenteredThreeExact` (`radialValue_three_half_eq_centeredThreeConstant`, the
  exact value at `h = 1/2`), `LedgerTwoPersonThreeExact`, the exact horizon-two value at every state
  `LedgerTwoPersonHorizonTwoGeneral`, slack sharpness `LedgerTwoPersonSlackSharpness` and
  restricted first offers `LedgerTwoPersonStructuralSeparation`. A policy-dependent
  reading of the contribution to harm where situations recur and a least-value pick are in
  `Trial/Rules/EndlessHarm.lean` (`three_policyHarm_fits_and_unique_least_pick`); a general
  sentence that picks one of several behaviours that fit is on main: general least-value selection
  (`EndlessHarmSelection`, `EndlessHarmCompact`), an arbitrary finite family of fitting behaviours
  (`EndlessHarmFamily`), boundary counterexamples (`EndlessHarmBoundary`) and the team
  least-payment combination (`TeamLeastPaymentSelection`).
* **[open]** Models whose states fill a continuum: grids for the rule with the own levels `r = L(s)`
  and `m = M(s)`, the readings by risk and by negligence, and how far off a given grid is (end of
  Section 8). Partly on main: the grid rule with uniqueness (`WideOwnGrid`), the scalar gap bounds
  and the sharp `1/4` near-tie family (`WideOwnLevelGap`, `WideOwnGridSharp`), the helped response
  (`WideOwnHelpedResponse`), the risk and negligence readings (`WideOwnRisk`, `WideOwnPathReadings`,
  `WideOwnCountableRisk`) and their grid errors (`WideOwnRiskGrid`, `WideOwnGridRiskError`).
* The rule in rounds is **not** simply the rule on a hierarchy with one model, even if every move
  takes one round. In rounds the rule reads the mean of the level, `E[L(s') | s, a]`; on a hierarchy
  it reads the level that belongs to the mean of `V_L`, as the published note does. A goal is a set
  of states in rounds, with a law of the humans under that goal; on a hierarchy it is a chain of
  waypoints, and its chance also counts the discount of the present move. The other quantities have
  the same form; assistance differs by the factor of one round's discount
  (`HierProposal.assist_unit` **[Lean]**; `Trial/Rules/RemarksRounds.lean`).
* **[open]** Several robots: when exactly one behaviour fits if the references read the present
  choice, on a continuum (existence there is `TeamRule.exists_follows_of_rank`, and a weak
  condition for present-choice references is `TeamRule.exactly_one_of_presentRefs`), and which of
  two equally good payments a robot takes (`TeamTieBreak.exists_plansAheadLeast` picks the least
  total). Models that are only roughly right: single worlds if the errors hang together a little,
  and common tables for long-term power and the overseer (end of Section 9.8). Allowances and
  default plans: when exactly one behaviour follows the complete rule of a team, a continuum (end
  of Section 9.9).
* The belief is a function of the state. That it follows Bayes' rule is not demanded in Lean, except
  in the plays of Section 9.6.
* Definitions that carry meaning (`notes/readings.md`, Section 5, says of the main ones what each
  says and which other versions there are): the data (`Proposal`, `Proposal.Ok`), each quantity of
  Section 4, the floor `ε`, what the humans may do (`Proposal.May`), the readings that use it, and
  how the humans behave (`People`, `Proposal.Within`, `Proposal.harmIf`), the two trees of a play,
  "keeps everything" (`Proposal.KeepsAll`), the example, the way to pick a solution (`Pick`,
  `Proposal.Picked`, `StepRule.Picked`), the unrolled hierarchy (`Hierarchy.under`, `OpenHier`), the
  data on a hierarchy (`HierProposal`), the bounds there (`OpenHier.playSum`, `.endMean`,
  `.Choices`, `HierProposal.KeepsAll`), and what the humans may do there (`Reactions`, `HierPeople`,
  `OpenHier.play`, `.worst`, `.helped`, `.riskRise`, `Reactions.Predicts`), the play on a hierarchy
  as one in rounds (`OpenHier.rounds`, `.playTree`, `.choicesTo`), what the robot is charged with
  for several harms (`Proposal.AddsUp`, `.LeastFree`, `.FreeFor`, `Harms`, `totalDamage`,
  `Proposal.chargeEach`, `.chargeAll`, `.conflictOf`, `.NoInfluence`), the same for every way to
  rate the next state (`Appraisal`, `.mean`, `.worst`, `.help`, `.least`, `.run`, `.AddsUp`,
  `Damages`, `.charge`, `.each`, `.all`, `.both`, `.NewHarm`, `.Splits`, `Proposal.endIf`) and the
  axioms on these ways (`Rating.Sound`, `Appraisal.Reading`, `.Between`, `.FewerLower`,
  `.FewerHigher`), the measures for several overseers (`Proposal.unpreventedBy`, `.unpreventedAny`,
  `.unpreventedTogether`, `.groupLaws`) and the axioms on the losses of several people (`SumsUp`,
  `Splits`, `OnlyGreatest`, `OneWay`, `SeesEach`), several principals (`sumRule`, `worstRule`,
  `lotteryRule`, `Served`, `Proposal.worth`, `.ServesAll`, `.ServesByLot`) with the axioms on them
  (`AllAgree`, `NoZero`, `ReadsOwn`, `SplitFree`, `OthersFree`, `AllRaised`, `RaiseCounts`,
  `SmallSay`, `CanTakeOver`, `Assured`, `Unanimous`, `SayCounts`), the same over a whole play
  (`Course`, `lotOnce`, `lotEach`, `oneSum`, `Helps`, `LooksAhead`, `ShareOfPlay`, `SmallSayOnPlay`,
  `ReadsAlone`, `ReadsAloneNow`, `UnanimousOnPlay`, `SayCountsOnPlay`) and by schedules
  (`Course.turns`, `.sometime`, `.always`, `.renewed`, `.series`), with a record of what each person
  has got (`Ledger.Offer`, `.due`, `.got`, `.Shares`, `.Close`, `.Blind`; over whole plays
  `Course.Ahead`, `.Sure`, `.Steps`, `.stakes`, `.byRecord`), and the same on a hierarchy
  (`HierProposal.ObeysWith`, `OpenHier.leastEnd`, `.riseEnd`, `.conflictEnd`, `.worstCharge`,
  `.helpCharge`, `.asModel`, `HierOverseer`, `HierOverseer.Includes`, `.oneAtATime`,
  `HierProposal.unpreventedBy`, `.unpreventedAny`, `HierServed`, `HierProposal.ServesAll`,
  `.ServesByLot`); a promise and the best chance that listed actions give (`Proposal.Promise`,
  `.ExactPromise`, `.bestChance`, `.UsesOnly`, `HierProposal.Promise`, `.bestAttain`, `.Steps`,
  `.Discounts`), a lot whose result is seen (`Luck`, `HandOn`) with the axioms on it, and "at least
  as good" for a level that is to be met (`AsGood`, `SeveralAxiom.HoldsExact`); the losses of one
  play (`lossMean`, `lossChance`), the principal's best chance (`bestGoal`, `ActsAlone`), what the
  robot can promise where people do not see its lots (`OpenHier.hiddenLeast`, `.lotRise`), the rule
  on a continuum of states (`WideRule`, `.Follows`, `.FollowsOn`, `WideProposal`, `.Harm`,
  `.Limits`, `.IsNumbers`, `.Obeys`, `.ObeysOn`, `.KeptBy`, `WideOpen.Law`; with the own levels
  `WideOwn`, `.FollowsOwn`, `.PicksOwn`, `WideProposal.ObeysOwn`, `.PickedOwn`), an uncertain
  principal (`Wishes.meanRule`, `.drawRule`, `Quest`, `Quest.meanWay`, `.drawStep`) with the axioms
  on it (`Wishes.SureWish`, `.HintFree`, `.JoinsAlike`), several robots (`TeamRule`, `Team`,
  `Team.Vouches`, `chargeGiven`, `chargeHelped`, `chargeArranged`, `Team.Keeps`, `.chargeFor`,
  `.Careful`) and how much they bear on one another (`Answers`, `Weak`, `Interplay`, `Sway`,
  `Links`, `Team.Linked`), and what "roughly right" means for a model (`World`, `.Near`, `.Upto`,
  `.NearWorst`, `OpenHier.endIn`, `.Close`, `.CloseUpto`, `Team.riskBy`, `.chargeBy`, `.CarefulBy`),
  a world that is not known (`Events.forecast`) and errors that are drawn by chance (`Events.Apart`,
  `drawMean`), a robot with a memory and its accounts (`OpenHier.endMem`, `.KeepsAccount`,
  `.Thrifty`, `.pay`, `.HasWay`, `.Covered`, `HierProposal.HelpsWithin`) and limits that are
  measured from a default plan (`Tally`, `.power`, `OpenHier.total`, `.planned`, `.excess`,
  `.planWorst`, `.planRise`, `HierProposal.concern`, `.HelpsBesides`), what one choice can cost
  (`IsBudget`), what is paid into an account (`OpenHier.restTime`, `HierProposal.filling`) and the
  accounts of several robots (`Team.share`, `.Thrifty`, `.Covered`, `.payEach`, `.spendEach`), what
  a robot with accounts will really do (`OpenHier.realV`, `.realP`, `.realL`, `.KeepsLot`,
  `.personLoss`, `HierProposal.realPrevent`, `.orderLoss`, `.lotCost`), what can come out of a
  lottery (`OpenHier.dearest`, `.beyond`), the complete rule (`OpenHier.Plans`,
  `HierProposal.realWish`, `.PlansAhead`, `OpenHier.Foresees`), and the same for several robots
  (`Constrained.lotCharge`, `Team.Affords`, `.Plans`, `.ownWish`, `.PlansAhead`, `.lotBy`), and what
  an action is compared with (`OpenHier.change`, `Tally.costs`, `.savings`, `OpenHier.own`,
  `.ownGap`, `HierProposal.refPlan`, `.capPlan`, `.harmPlan`; a series of plays and what is counted
  over it (`Series`, `Series.count`, `.never`)).

**Question 10: steerability and responsibility in the rule** (31 December 2026).
`Trial/Rules/ProposalBoundsSteer.lean` derives from `Proposal.Held.play_steer` a tail bound on the
expected unprevented deficit (`laterOf_markov`, `Held.play_steer_tail`) and a lower bound on every
listed prevention capability at thresholds above the floor `ε`
(`canPrevent_ge_of_unprevented_le`), with an overseer plan that attains it
(`exists_overseer_plan_prevention_ge`). `Trial/Rules/ProposalDegreeCorridor.lean` shows that the
readings can separate for one harm: in the corridor of `RemarksWays.lean` the risk reading and its
matching backward degree (variant 3) are `1`, while the helped, worst-case and negligence readings
and their degrees (variants 1, 2 and 4) are `0` (`corridor_readings_separate`).
Further: `Trial/Rules/ProposalHarmReadings.lean` proves for one harm and `D.Ok` the pointwise
bounds `harmHelped_le_harmRisk`, `harmNegligence_le_harmRisk` and at path level
`helped_degree_le_risk_degree`, `negligence_degree_le_risk_degree` for the backward degrees of
`D.harmEvent`, and `exists_answers_helped` for an answer attaining the helped reading.
`Trial/Rules/ProposalNetLoss.lean` proves zero net charge can accompany a 1-to-0 transfer of
prevention capability and switching probability `1/2` for every `B` (`transfer_overseerLoss`,
`transfer_charges`, `transfer_capabilities`, `exists_netLoss_transfer`).
`Trial/Rules/ProposalBoundsTail.lean` transfers the tail bound from the unprevented deficit to the
prevention capabilities of the listed cells (`preventionFailure_le_deficitTail`,
`Held.play_steer_prevention_tail`, `Held.play_steer_prevention_probability`).
Further still (same day): `Trial/Rules/ProposalBoundary.lean` gives the complementary zero
condition for the strict-causation backward degree of one harm (`strict_eq_zero_iff`,
`strict_zero_one_boundary`, beside `strict_iff`), and `Trial/Rules/ProposalJump.lean` a one-parameter
family where the strict degree jumps from zero to one as the harmful predicate changes
(`homeParam_strict_zero`, `homeParam_strict_one`, `homeParam_strict_degree`).
`Trial/Rules/ProposalInvarianceRelabel.lean` transports all four backward degrees along a tree
isomorphism and shows they are unchanged by adjoining an unused agent
(`backward_degrees_relabel`, `backward_degrees_dummy_agent`).
`Trial/Rules/ProposalBoundsStatics.lean` compares the steerability certificates: the allowance in
`Held.play_steer_tail` grows with the budget and the number of steps and shrinks with the steer
strength (`steer_tail_allowance_mono_budget`, `steer_tail_allowance_antitone_strength`,
`steer_tail_allowance_mono_steps`), giving one certificate for every strength above a floor
(`Held.play_steer_tail_of_strength_ge`, `Held.play_steer_prevention_probability_of_strength_ge`)
and bounds on the good event (`Held.play_steer_prevention_probability_capped`,
`Held.play_steer_guarantee_probability_bounds`). `Trial/Rules/ProposalInvarianceReach.lean`
transports sums of per-step readings (`contributionSum_relabel`) and scenario/plan reachability
(`reachable_relabel`, `planReachable_relabel`), hence the corridor's separation pattern
(`twoChoice_relabel_worked_example`).
`Trial/Rules/ProposalMultiHarmBounds.lean` aggregates over a finite family of harms (each equal to
`D` except for `harmful`): `readingFamily`, `readingSum`, `readingMax`, `degreeSum`, `degreeMax`;
the risk backward degrees summed over the family equal the path sum of the summed risk readings
(`risk_degreeSum_eq_path_readingSum`), with monotonicity and unit-range bounds (`readingSum_mono`,
`helped_readingSum_le_risk_readingSum`, `negligence_readingSum_le_risk_readingSum`,
`path_readingSum_bounds`). `Trial/Rules/ProposalMultiHarmInvariance.lean` proves the summed degrees
and path sums over a harm family are invariant under relabelling and adjoining a dummy agent
(`backward_degreeSums_relabel`, `backward_degreeSums_dummy_agent`, `contributionSum_family_relabel`,
`planReachable_family_relabel`).

**Question 10, the picked responsibility identity (2 January 2027).** Question: what does the
picked rule's harm reading add up to along a play? Answer: when `v.harm = D.harmLeast`, each of
the four backward responsibility degrees on a robot-tree path `pa` is exactly the path sum, not
merely bounded by it. Writing `degree pa` for any one of `Rb_lbods`, `Rb_quwods`, `Rb_odquws`
and `Rb_odquwns` on that path, the identity is

    degree pa = ((D.choices pa).map fun c => v.harm (D.policy p) c.1 c.2).sum.

This uses the theorem's owner-group, label-preservation and rank hypotheses. *Name:*
`picked_responsibility` (`Trial/Rules/RuleLimitsJoint.lean`).

**Question 9: the three soft-assist constraints together** (31 December 2026).
`Trial/Rules/ProposalSoftAssistJoint.lean`: `JointBounds` collects soft bounds — a bounded expected
drop of aggregate long-term power, a bounded probability that a listed prevention capability falls
below `δ`, and bounds on expected contribution-to-harm readings — from `Held`
(`jointBounds_ofHeld`), and `homeKept_joint_satisfiable_unique` gives joint satisfiability and
uniqueness in the kept example. `Trial/Rules/ProposalSoftAssistAxioms.lean`: joint power,
steerability and harm-responsibility targets in one form; an action meeting all three bounds each
expected shortfall by the same budget over its strength (`mean_powerLoss_le`, `mean_steerLoss_le`,
`mean_harmExcess_le`). `Trial/Rules/TeamJoint.lean`: for an arranged team the arranged charge
combines with actual long-term power and overseer capability (`jointBounds_of_vouches`,
`obeys_of_vouches`, `vouches_unique_of_turns`). `Trial/Rules/ProposalResponsibilityIndependence.lean`:
aggregate power and prevention data do not determine responsibility — the gate example with a
changing model of the human's response has worst-case readings from `0` to `1`
(`gateSoftAssistBounded_not_unique`, `joint_responsibility_cap_iff_forecast_cap`,
`joint_zero_responsibility_iff_forecast_zero`, `helped_and_worst_readings_separate`).

**Question 9, the finite-state picked answer (2 January 2027).** Question: do power,
steerability and responsibility hold together for the rule within limits? Answer: for a
finite-state `Proposal` satisfying the own-level, continuity, reading and lawful-pick hypotheses,
`own_picked_joint` gives a picked `p`, unique at every nonterminal state:

    ∃ p, D.Picked b v k p ∧
      (∀ p', D.Picked b v k p' → ∀ s, D.model.terminal s = false → p' s = p s).

The same theorem also gives `Question9.JointBounds` for every horizon and start state, but that
third conjunct additionally assumes a clearing action at every nonterminal state and all the
numerical bounds. Those extra assumptions are not needed for existence and uniqueness, and are
not automatic: the original home example has a state with no clearing action, and dropping the
pick's laws allows two picked behaviours. The kept example attains the joint certificate with `U = 1`,
`N = 5`, `κ = 1`, `ε = 1/10`, `B = 1` and `δ = 1/2`. *Names:* `own_picked_joint`,
`home_no_clearing_action`, `home_badPick_two_picked`, `homeKept_own_picked_joint`.

**Question 9, hard team accounts (2 January 2027).** Question: can one hard-account team
behaviour carry the three concern charges and responsibility charges, and is it unique? Answer:
for a lawful team with an on-menu arrangement `d`, `exists_covered_share_joint` constructs a `q`
covered for the joint charge and for each component. Under the soundness and arrangement
hypotheses of `covered_promise`, for any covered `q` and nonnegative remaining accounts `m`,
writing `L_account`, `Steer_account` and `Harm_account` for the actual spent/covered quantities,
`covered_promise` has the form

    L_plan − (1/η) logb₂(1 + (Σᵢ mᵢ.power)/VL_plan) ≤ L_account
    Steer_account ≤ Steer_plan + Σᵢ mᵢ.steer
    Harm_account ≤ Harm_plan + Σᵢ mᵢ.harm.

Hard-account `q` need not be unique: in the zero-charge pile example two covered behaviours
give probabilities `1` and `0` to the same action at the same target. The soft thrifty behaviour,
by contrast, is unique wherever all accounts are positive. The separate team-vouches theorem
gives joint bounds, with uniqueness on the turn-taking class. *Names:*
`exists_covered_share_joint`, `covered_promise`, `pile_covered_not_unique`,
`exists_thrifty_unique`, `team_vouches_joint`, `team_vouches_unique`
(`Trial/Rules/TeamCoveredWhole.lean` and `Trial/Rules/RuleLimitsJoint.lean`).
