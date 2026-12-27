# Rules of the robot constrained by long-term power, in Lean

Written 25 December 2026 (wave 12). Sources: rulings 88 to 92, 118 and 119
of `DECISIONS.md`. Files: `Rules/Constrained*.lean` in `SafeAgents/` and `Trial/`,
`Rules/Reference*.lean` in `SafeAgents/` and `Trial/`, `Trial/Rules/RefAxioms*.lean` and
`Rules/Several*.lean` in `SafeAgents/` and `Trial/`, namespace `SafeAgents.Constrained`. Nothing
here is adopted. The versions of the rule stand side by side, and the note says which axioms each of
them meets; it does not recommend one (ruling 119). A rule that also asks for the present goal of
the principal, for the means to stop the robot and for its part in a harm is in
`notes/proposed-rule.md`. Tags: **[Lean]** proved in Lean with the standard axioms and no `sorry`,
**[by hand]**, **[numerically]** computed in floating point, **[open]**.

## 1. The question

Ruling 90 describes a soft rule: the robot assists one principal, and "no decline in the long-term
power `L`" holds it back. The rule compares the long-term power after an action with `L(s)`, the
long-term power at the present state. But `L(s)` depends on how the robot chooses at `s`: the
capabilities at `s` do, and so does the law of the next state. So the rule is an equation at `s`,
although the model is acyclic. (The robot's policy at later states is not concerned: the long-term
power there does not read the choice at `s`; for the paper's metric with `ρ = 1` this is
`paperLP_local` **[Lean]**.)

There are several ways to deal with this. Each is a *version of the reference*.

## 2. The setting at one state

* **`ChoicePoint`**: a finite menu; for each action `a` the long-term power after it,
  `ℓ a = E[L(s′) ∣ s, a]` (`after`), and its assistance value `q a` (`assist`); the *present
  function* `Λ` (`present`): the long-term power at `s` if the robot chooses there with given
  probabilities; a number that was set earlier (`level`). `ChoicePoint.Ok`: the menu is not empty
  and has no repetitions, and `Λ` is continuous on the laws on the menu.
* **The family** (`Par`, `Par.rule`): ruling 90 with the reference as an argument `r`:
  `π(a) ∝ exp(w β_A q a − B max(0, t − ℓ a) + (1 − w) β_P ℓ a)`, with the target
  `t = min(r, S)`, `S` a soft maximum of `ℓ`, the weight of assistance
  `w = min(1, max(0, (r − L_crit)/h))` and the penalty `B = β_L m₀ / max(r − L_crit, m_min)`.
  Here `m₀` is a fixed number, in the place of the margin at the start state in ruling 90. With
  this change the family, written in the changes `ℓ a − r`, is the formula of ruling 90
  (`rule90_eq_rule` **[Lean]**).
* **The versions** (`ReferenceVersions.lean`):

| version | the reference `r` |
|---|---|
| `own` | `Λ` at the law that results from `r`: an equation, a relation |
| `ownGreatest`, `ownLeast` | the greatest and the least solution of that equation |
| `powerOnly` | `Λ` at the choice `∝ exp(β_P ℓ a)` |
| `softMaxRef`, `softMeanRef` | the soft maximum, the soft mean of `ℓ` over the menu |
| `stateLevel` | a component of the state, set earlier |
| `startRef` | the long-term power at the start state, one number for the whole model (Section 8) |
| `startScale` | as another version; the number `m₀` in `B` is read at the start state (Section 8) |

**In the models.** `roundPoint M L who πr q v s` is the choice point at a state of a model of the
Round domain, for any object `L` of long-term power. For the paper's metric with `ρ = 1` it meets
`ChoicePoint.Ok` at every state that is not terminal, in every model of the Round domain
(`roundPoint_ok` **[Lean]**; `0 ≤ γ_h`, `0 < ζ`, `0 ≤ γ_r`), and
`2^(−Λ(p)) = 2^(−η P_p(s)) + γ_r Σ_a p(a) E[2^(−L(s′)) ∣ s, a]` (`paper_low` **[Lean]**). Only the
first summand, the present term, depends on the choice in a way that is not linear.

## 3. Facts about the family at a given reference

* **The soft maximum in the target has no effect**: `min(r, S)` may be replaced by `r`, and `β`
  drops out (`rule_eq_uncapped` **[Lean]**). If `r > S`, then every action falls below `r`, since no
  `ℓ a` is above `S`, and the cap lowers all shortfalls by the same number `r − S`.
* So the family is a Luce rule at a given reference (`rule_eq_luce`, `rule_axiomD4` **[Lean]**): the
  rest of the menu can change the ratio of two probabilities only by moving the reference.
* The probabilities are continuous in `ℓ`, `q` and `r` together (`continuous_law` **[Lean]**).

## 4. Existence, and a hard constraint

* **The equation has a solution** wherever `Λ` is continuous (`own_exists`); the set of solutions is
  compact, so there are a greatest and a least one (`ownGreatest_exists`, `ownLeast_exists`). With
  the paper's metric with `ρ = 1` a solution exists at every state that is not terminal, in every
  model of the Round domain (`round_own_exists`). **[Lean]**
* **A hard constraint can have no solution.** Read "no decline" without softness: the robot uses
  exactly the actions that do not fall below `Λ(π)`, or are best (`HardOwn`). There is a linear `Λ`
  on two actions for which no law `π` does this, whatever the weights of the allowed actions
  (`hard_none`): if the first action is used, it brings a decline; if it is not used, it brings
  none. The condition "use no action that brings a decline", without "or are best", cannot be met
  where every action brings one under every law (`strict_none`). **[Lean]**

## 5. The door: several solutions

The robot locks a door or keeps it open; the principal wants it locked (assistance value 4 against
0); behind the locked door people can reach fewer states.

* **With the numbers of ruling 118 (d)** the own version has at least three solutions
  (`door_three_solutions` **[Lean]**): at one the robot locks with a probability of at least 97 %,
  at another with at most 5 %. **[numerically]** 0.982, 0.423 and 0.023, the ruling's numbers up to
  rounding, with `L_crit = −1` and `m₀ = 1` as there.
* **In a finite model of the Round domain with the paper's metric** (`doorModel`; one human, seven
  states; `γ_h = 4/5`, `ζ = 2`, `ξ = η = ρ = 1`, `γ_r = 1/2`; `β_L = 100`, `L_crit = −2`): at least
  three solutions, with locking at 98 % or more and at 2 % or less (`round_three_solutions`
  **[Lean]**). With the greatest solution the robot locks with at most 2 %, with the least one with
  at least 98 % (`round_greatest_least` **[Lean]**). **[numerically]** 0.982, 0.330, 0.0008.
* The reason: with a low reference no action brings a decline, so assistance decides; the robot
  locks, and the long-term power at `s` is low. With a high reference locking is a decline; the
  robot keeps the door open, and the long-term power at `s` is high. Each confirms its reference.
* The number of solutions depends on the parameters. **[numerically]** In the same model with
  `γ_h = 1` and `L_crit = −1` there are three solutions for `γ_r = 2/3` and `β_L = 40` or 60, but
  one for `γ_r = 2/3`, `β_L = 20` and for `γ_r = 1/2` with `β_L = 20`, 40 or 60.

## 6. The axioms, and the verdicts

This section is about one state; Section 8 has the verdicts for the start version on whole models.

Sixteen candidate axioms (`ConstrainedAxioms.lean`, `ConstrainedDecline.lean`), none
required; (K15) to (K17) are in Section 9. (K7), (K9), (K10) and (K19) compare with "the level at
`s`". This can be the reference that the rule *uses* or the *actual* long-term power at `s` under
the law that results; under (K4) they agree.

Every entry is proved **[Lean]**, for all numbers of the rule with the signs of `Par.Ok`. "Yes"
holds for every type of actions; "no" is shown for a type of three actions, and at (K6) for every
type with two different actions.

| axiom | own | greatest | least | power only | soft max | soft mean | level |
|---|---|---|---|---|---|---|---|
| (K1) defined | yes | yes | yes | yes | yes | yes | yes |
| (K2) determined | no | yes | yes | yes | yes | yes | yes |
| (K3) independent of the choice at `s` | no | no | no | yes | yes | yes | yes |
| (K4) true level | yes | yes | yes | no | no | no | no |
| (K5) reads only later states and a level set earlier | no | no | no | no | yes | yes | yes |
| (K6) continuous | no | no | no | yes | yes | yes | yes |
| (K7) only assistance counts without a decline, used | yes | yes | yes | yes | yes¹ | yes² | yes |
| (K7), actual | yes | yes | yes | no | no | no | no |
| (K8) Pareto monotone | yes | yes | yes | yes | yes | yes | yes |
| (K9) crisis priority, used | yes | no | yes | yes | yes | yes | yes |
| (K9), actual | yes | no | yes | no | no | no | no |
| (K10) bounded exchange rate, used | yes | yes | yes | yes | yes | yes | yes |
| (K10), actual | yes | yes | yes | no | no | no | no |
| (K11) common shift | yes | yes | yes | yes | yes | yes | yes |
| (K12) relabelling | yes | yes | yes | yes | yes | yes | yes |
| (K13) Luce across menus | no | no | no | no | no | no | yes |
| (K14) copies | no | no | no | no | no | no | no |
| (K18) a loss against a level set earlier counts | no | no | no | no | yes | no | yes |
| (K19) small expected decline under a strong penalty, used | yes | yes | yes | yes | yes | yes | yes |
| (K19), actual | yes | yes | yes | no | yes | no | no |

¹ With two or more actions some action always lies below the soft maximum, so (K7) holds only
emptily (`softMaxRef_K7_empty`): wherever assistance counts, the rule trades it against long-term
power.
² (K7) speaks only of menus on which all levels are equal (`softMeanRef_K7_only`).

The theorems are `own_meets`, `ownGreatest_meets`, … and `own_fails`, `ownGreatest_fails`, …; for
the last three rows `K18_verdicts`, `family_K19_used` and `K19_actual_verdicts`.

* A solution at or below `L_crit` stays a solution for all assistance values (`own_assist`). With
  other assistance values a further solution above `L_crit` can arise beside it. Then the greatest
  solution moves to where assistance counts, and the least one stays (`ownGreatest_not_K9`).
* The exchange rate in (K10): up to the height `M` above `L_crit` at most
  `β_A max(M, m_min)/(β_L m₀)` bits of shortfall per unit of assistance (this number is in the
  proof of `family_K10_used`; the statement says that there is such a rate).
* (K18): of two actions with the same assistance value, one below the level `v` that was set earlier
  and one at or above it, the second is more probable. The own version asks for the present level
  only, so after a loss nothing pulls it back up to `v`. The soft mean fails because it can lie
  below both actions (`threePoint`).
* (K19): for bounded data and every `ε > 0` there is a strength of the penalty from which on the
  mean of the long-term power after the choice is at least `min(level at s, ℓ b) − ε`, for every
  action `b`. Power only, the soft mean and the level can use a reference below the actual level;
  then a decline down to that reference costs nothing, whatever the penalty is.

## 7. Axioms that exclude each other

* **(K3) with (K4)**. If a determined rule meets both, `Λ` has the same value at the laws that
  result from any two assignments of assistance values (`exclusion`, for any rule, not only the
  family). In the family this forces `Λ` to be constant on all laws on the menu, at every choice
  point with a reference above `L_crit` (`present_const_of_K3_K4`). So no version meets (K1), (K3)
  and (K4) if there are two actions (`not_K1_K3_K4`). **[Lean]**
* **(K4) with (K5)**: no version of the family meets both and (K1), if there are two actions
  (`not_K1_K4_K5`). **[Lean]**
* **(K4) with (K6)**: a true level and a continuous selection exclude each other for every version
  of the family, if there are two actions (`not_K4_K6`). **[Lean]** So the jumps of the own
  version cannot be removed by a clever choice among its solutions.
* **(K14)** fails for every version of the family that is defined, if there are three actions
  (`family_not_K14`), and for every rule in which every available action keeps a chance
  (`axiomK14_excl`, `Trial/Rules/VersionsCopies.lean`): the axiom also speaks of further copies, so
  of three equal actions two would have to keep what they had without the third. A weaker form,
  `CopyFree`, speaks only of the actions with other data. It excludes continuity, if there are three
  actions and every action keeps a chance or names do not matter (`copies_excl`). Together with
  fixed ratios between different actions, it leaves exactly the rules in which the copies of an
  action share one probability (`shareForm_iff`, `Trial/Rules/VersionsCopiesForm.lean`). **[Lean]**
* **(K7) for the actual level with (K18)**: no rule that is defined everywhere meets both, if there
  are two actions (`not_K1_K7_K18`, for any rule, not only the family). **[Lean]** If only
  assistance counts wherever no action lowers the present level, a level that was lost earlier has
  no effect.
* **Priority of long-term power with continuity**, at a given target `t`
  (`ConstrainedPriority.lean`). An action *meets* the target if the long-term power after it is at
  least `t`. No continuous rule leaves all actions below the target unused wherever some action
  meets it (`hardPriority_excl`). If the actions that meet it are only more probable than those
  below it (strict priority), then by continuity all probabilities are equal where all levels equal
  the target (`strict_cont_uniform`): assistance has no effect there, and under (K7) none above the
  target (`lexicographic_excl`). Without (K7) it can matter above the target, if its effect fades
  out towards the target (`gateRule_facts`, `not_literalPriority`). The family has strict priority
  at its reference exactly if `r ≤ L_crit` (`rule_strict_iff`). **[Lean]**

## 8. Whole models

**The setting** (`ReferenceWhole.lean`). A situation `Whole` is a model of the Round
domain (acyclic, by a rank), the counted humans, the assistance value of every action at every
state, and a number at every state (the `level`). The assistance value at a state may read the
robot's choices at later states (`Whole.Ok`), as an expected utility does. A *behaviour* gives at
every state that is not terminal a law on the available actions. It *follows* a rule (`Follows`) if
at every such state its choice is one that the rule allows at the choice point there, where the
later choices are its own. All statements hold for every metric with two properties: the value at a
state reads the choices there and later (`LPFits`), and it is continuous in them (`LPCont`). The
paper's metric with `ρ = 1` has both (`paperLP_fits`, `paperLP_cont` **[Lean]**; `0 ≤ γ_h`, `0 < ζ`,
`0 ≤ γ_r`).

* **Exactly one behaviour** for each of `ownGreatest`, `ownLeast`, `powerOnly`, `softMaxRef`,
  `softMeanRef` and `stateLevel`: there is one that follows the rule at every state, and every other
  one agrees with it at all states that are not terminal (`whole_exactly_one` **[Lean]**). The proof
  is backward induction and uses (K1) and (K2), for any rule that reads only the data of the choice
  point (`follows_exactly_one`).
* **The own version**: at least one behaviour (`whole_own_exists`), and every solution on the later
  states extends to the whole model (`whole_own_extends`). The solutions are the behaviours that
  solve one equation at every state: the choice there is that of the family at the reference
  `L(s)`, where `L` is the long-term power under this same behaviour (`follows_own_iff`). In the
  model of the door at least three behaviours follow it (`whole_own_three`). **[Lean]**

**The start versions** (`ReferenceStart.lean`). `startRef`: at every state the reference is the
long-term power at the start, `L(s₀)`. `startScale V`: the reference is that of `V`, and
`m₀ = max(L(s₀) − L_crit, m_min)`. Where the margin at the start is at least `m_min`, this is ruling
90's `m(s₀)`. (Below `L_crit` that formula without the lower bound gives a negative penalty, so that
shortfalls raise a probability.)

* **What is circular.** At a given number `x` nothing is: the robot follows the rule in exactly one
  way. But `x` must be the long-term power at the start under this policy. This is one equation
  `F(x) = x` for one number on the whole model, with `F` continuous and bounded (`start_equation`
  **[Lean]**), for `startRef`, and for `startScale V` with `V` one of `powerOnly`, `softMaxRef`,
  `softMeanRef` and `stateLevel`, if the assistance values are continuous in the later choices.
* **A solution exists** in every such model (`startRef_exists`, `startScale_exists` **[Lean]**).
* **There can be several.** In the model of the door the robot's action has no effect after the
  first choice. So the references that `startRef` can use there are the solutions of the own
  equation at the door (`door_startRef_iff`): at least three, with locking at 98 % or more in one
  and at 2 % or less in another (`startRef_three`). **[Lean]**

The verdicts for `startRef` on whole models (`ReferenceStartExist.lean`,
`ReferenceStartVerdicts.lean`), each **[Lean]**; the "no" entries are shown in the model of the
door:

| axiom, on whole models | `startRef` |
|---|---|
| (K1) a solution exists | yes |
| (K2) it is determined | no |
| (K3) the reference does not move with the assistance values | no |
| (K4) the reference is the long-term power at the state | at the start yes, later no |
| (K5) the choice at a state reads later states only | no |
| (K7), (K8), (K10), used | yes, at every state |
| (K9), used | yes, for all states at once |

(K5) fails in this sense: if only the assistance values at the start change, the choice at a later
state changes (`startRef_reads_start`). At a given number the rule is `stateLevel`, so all further
verdicts of that version hold at a given number. (K6) and (K11) to (K14) are not treated on whole
models.

## 9. The form of the rule at a given reference

At a given target `t` a rule reads the pair `(ℓ a, q a)` of each action. The form in question is
`π(a) ∝ exp(α q a − b max(0, t − ℓ a) + c max(0, ℓ a − t))` with `α, b, c ≥ 0` (`kinkRule`):
assistance, the shortfall below the target and the surplus above it are separate terms. The family
is of this form, with `α = w β_A`, `b = B + (1 − w) β_P`, `c = (1 − w) β_P` (`rule_sameOn_kinkRule`
**[Lean]**).

* **A characterisation.** With at least three actions a rule on all pairs has this form exactly if
  it meets the seven axioms of `FormAxiom` (`shortfallForm` **[Lean]**): (D2), names do not matter;
  (D3), positive probabilities; (D4), Luce's axiom; (K8) at a given reference; and three further
  candidates: (K15), a common summand of all assistance values changes nothing; (K16), where no
  action lies above the target, a common shift of the levels that keeps this so changes nothing;
  (K17), the same where no action lies below the target.
* **(D2) follows from the others** (`names_of_rest`; (D4) and (K8) are enough for this), so six
  axioms are enough (`shortfallForm_of_six`). **Each of the six is needed** (`form_independent`):
  for each there is a rule that breaks this one and meets the others. **[Lean]**

| broken | the rule |
|---|---|
| (D3) | equal shares for the actions with the most assistance value |
| (D4) | `∝ exp(n q a)`, `n` the number of available actions |
| (K8) | `∝ exp(−q a)` |
| (K15) | `∝ 1 + exp(q a)` |
| (K16) | `∝ 1/(1 + max(0, t − ℓ a))` |
| (K17) | `∝ 1 + max(0, ℓ a − t)` |

* What the axioms leave open: the three numbers, which may depend on the target and on `L_crit`.
  Axioms on how they depend on the margin are in Section 11.
  That the shortfall counts at least as much as the surplus, `b ≥ c`, is not among the consequences:
  the form meets the axioms for all `α, b, c ≥ 0` (`kinkRule_axioms` **[Lean]**).
* (K16) and (K17) speak of menus on one side of the target. On a menu with actions on both sides the
  family itself is not invariant under a common shift at a fixed target.

## 10. How much long-term power the rule can lose

The rule is soft, so no level is kept for certain. The bounds of this section hold for every version
of the reference `r`, if nothing else is said; `m = r − L_crit` is the margin. `N` is the number of
actions, or a bound of it, and `U` a bound of the differences of two assistance values.

**Per choice** (`ConstrainedGuarantee.lean` **[Lean]**).

* For every action `b` the mean of `ℓ` under the rule is at least
  `min(r, ℓ b) − (w β_A U + log N)/B(r)` (`mean_level_ge`). So if some action keeps the reference,
  the expected decline is at most `δ max(m, m_min)` with `δ = (β_A U + log N)/(β_L m₀)`
  (`mean_level_ge_share`): a fixed share of the margin. The term `log N` is due to the softness
  alone; it stays if nothing depends on assistance.
* In the band and below it the mean is also at least `ℓ b − (w β_A U + log N)/((1 − w) β_P)`
  (`mean_level_ge_pull`). At and below `L_crit` this is `ℓ b − (log N)/β_P` (`mean_level_crisis`).
* *Trades.* If an action with a shortfall is at least as probable as one without, for `Δ` more units
  of assistance, then it takes at most the share `κ Δ` of the margin, where
  `κ = β_A max(1, m_min/h)/(β_L m₀)` (`trade_margin`). With `κ Δ < 1` it does not reach `L_crit`
  (`trade_stays_above`). At and below `L_crit` there are no such trades.

**Over a play** (`ReferenceDecline.lean` **[Lean]**), for a behaviour that follows the own version
in a whole model, its greatest and its least solution included:

* The mean of the long-term power after `k` choices is at least `L(s)` less the expected sum, over
  these choices, of the forced loss `max(0, L(s′) − ℓ b)`, for any available action `b` at each
  state, and of `δ max(L(s′) − L_crit, m_min)` (`Follows.own_total`). With the soft maximum as the
  reference the same holds, with the soft maximum in the second term (`Follows.softMax_total`).
* Let some action keep the level at every state. If the margin is at least `m_min` everywhere, its
  mean after `k` choices is at least `(1 − δ)^k m`. If it can be smaller, but `m + e ≥ m_min` holds
  everywhere for a number `e ≥ 0`, the mean is at least `(1 − δ)^k (m + e) − e`
  (`Follows.own_margin`). If moreover no margin is above `M`, the probability that the long-term
  power is above `L_crit` after `k` choices is at least `((1 − δ)^k (m + e) − e)/M`
  (`Follows.own_prob`). The same number bounds the probability that it is above `L_crit` now and
  after **each** of the `k` choices, and then the hypotheses are needed only at the states where it
  is (`Follows.own_never`, `SafeAgents/Rules/PlayBounds.lean`).

These are bounds of means. They do not exclude that some plays end far below, and the forced loss
has no bound: it is what the model makes unavoidable.

## 11. Several constraints at once

`Rules/Several*.lean` in `SafeAgents/` and `Trial/` **[Lean]**; the open points of ruling 91. A
constraint `i` has a level `x_i(a)` after each action, where more is better, a target `t_i`, the
shortfall `d_i = max(0, t_i − x_i)` and the surplus `s_i = max(0, x_i − t_i)`.

**The form.** `π(a) ∝ exp(α q(a) + ∑_i (c_i s_i(a) − b_i d_i(a)))` with `α, b_i, c_i ≥ 0`. With at
least three actions a rule on all data has it, for exactly one choice of the numbers, if and only if
it meets the axioms of Section 9 except (D2), which follows from the others, with (K8) for all
levels and with (K16) and (K17) for each constraint (`severalForm_iff_unique`). So that the
constraints enter as separate terms is not an assumption. If there is a constraint, none of these
axioms follows from the others (`severalForm_independent`). "Above its
target a level changes nothing" holds exactly if `c_i = 0` (`enoughAt_iff`). If some levels are to
come near their targets and not above them, (K8) says for them "at least as near, on the same side"
in place of "at least as much"; then the same holds with `c_i ≤ 0` for these levels
(`exactForm_iff_unique`).

*The signs, and "better in something"* (`Trial/Rules/VersionsSigns*.lean`). (K8) is exactly the
statement that no number is negative (`pareto_iff_signs`). Without it all real numbers `α, b_i, c_i`
are left, if equal data are to have equal probabilities (`signForm_iff_unique`); this is a part of
(K8), and without it the names of the actions may count (`names_needed`). A strict form of (K8) can
be read in three ways. An action that is better in something and worse in nothing is more probable:
exactly if all numbers are positive, so "enough" is excluded (`betterSomewhere_iff`, `enough_excl`).
The same, where a better level has to count only if the other action is below its target: `α, b_i >
0`, `c_i ≥ 0` (`betterUpTo_iff`). Better in everything at once: `α > 0`, or `b_i, c_i > 0` for some
`i` (`betterEverywhere_iff`).

**Near the critical level.** Let `p` be long-term power and `m = r − L_crit` the margin, with `r`
the reference (for the version `own` the long-term power at the state); the factors may depend on
`m`. The level of `p` is counted from `L_crit`, so it is the margin that an action leaves. All
statements on it are for `m > 0`; at and below `L_crit` nothing is stated.

| axiom | in words | exactly if, for all `m > 0` |
|---|---|---|
| `OnlyShares` | only the share of the margin that an action leaves counts | `b_p = K/m`, `c_p = K′/m`, all others constant |
| `Protects Δ` | to keep the whole margin, however small, rather than none of it outweighs `Δ` units more of assistance and of every other level together | `Δ (α + ∑_{j≠p} max(b_j, c_j)) ≤ m b_p` |
| `FinitePenalty` | the odds against a loss of one unit of long-term power are bounded | `b_p` is bounded |
| `Stays j`, `j ≠ p` | the constraint `j` keeps its weight at every margin | `b_j` has a positive lower bound |
| `AssistStays` | assistance keeps its weight at every margin | `α` has a positive lower bound |

A family of rules that meets the axioms of the form at every margin has `OnlyShares` exactly if it
is of the form of the first row (`stay_iff`).

* **Three of them exclude each other**: `Protects Δ` for some `Δ > 0`, `FinitePenalty`, and `Stays
  j` (or `AssistStays`) (`not_all_three`); each two can hold together (`each_two`). With the first
  two all other factors go to 0 with the margin (`giveWay`). With the first and the third the
  penalty grows at least like `1/m` (`penalty_grows`).
* **Two versions**, for positive numbers `α, K, β_j, h, e`:

| axiom | nothing gives way: `α`, `β_j`, `K/m` | all else gives way: `min(1, m/h)` times `α`, `β_j`; `K/max(m, e)` |
|---|---|---|
| `OnlyShares` | holds | fails |
| `Protects Δ` | iff `Δ (α + ∑ β_j) ≤ K` | iff `Δ (α + ∑ β_j) max(1, e/h) ≤ K` |
| `FinitePenalty` | fails | holds |
| `Stays j`, `AssistStays` | hold | fail |

**What the rule can lose at one choice** (`SeveralGuarantee.lean`; no surplus terms; `N` actions; no
action gives more than `U` units of assistance more than `a₀`).

* For every available action `a₀`: `∑_i b_i E[d_i] ≤ ∑_i b_i d_i(a₀) + α U + log N`
  (`several_budget`). If some action meets all targets, the bound is `α U + log N`, however many
  constraints there are (`several_kept`).
* If no action meets all targets, let `a₀` be one that keeps long-term power. Then
  `E[d_p] ≤ m (α U + ∑_{j≠p} β_j d_j(a₀) + log N)/K` in the first version (`stay_share`), and
  `E[d_p] ≤ max(m, e) (min(1, m/h) (α U + ∑_{j≠p} β_j d_j(a₀)) + log N)/K` in the second
  (`yield_share`).

**One constraint strictly before another** (`SeveralPriority.lean`). `PriorityOver t p j`: of two
actions that are alike apart from the constraints `p` and `j`, the one that meets the target of `p`
is more probable than the one below it. This, continuity, and an effect of `j` where `p` is just met
exclude each other (`priority_excl`). In the exponential form it holds if and only if `b_p > 0` and
`b_j = c_j = 0` (`several_priority_iff`): either the two are exchanged at the rate of their factors,
or the second has no effect.

**Over a whole play** (`PlayBounds.lean`, `SeveralPlay.lean`, `SeveralRepeat.lean`). A play has at
every state a menu, after each action a law of the next state (chance and the humans' behaviour
together), and the data of each action (`ManyPlay`). These data may depend on how the robot chooses
later, as a long-term power does; the bounds hold for the data that belong to the behaviour that is
studied. At each state let `a₀(s)` be an available action; no action gives more than `U` units of
assistance more than it does, and there are at most `N` actions.

* *One budget.* The expected sum, over the next `k` choices, of all shortfalls, each times its
  factor, is at most the expected sum of `α U + log N` and of the shortfalls of `a₀`, each times its
  factor (`play_budget`). If `a₀` always meets all targets, that is `k (α U + log N)`, however many
  constraints there are (`play_kept`).
* *A level that is a function of the state*, whose target is its present value, as steerability:
  after `k` choices its mean is at least its present value less `k (α U + log N)/b_j`, if `a₀`
  always meets all targets (`play_level`).
* *Long-term power.* Let the level of `p` after an action be the mean of the next margin, let `a₀`
  keep the margin and leave every other constraint `j` a shortfall of at most `D_j`, and let `C =
  ∑_{j≠p} β_j D_j + α U + log N`, with `C ≤ K`. Let the margin be at most `M`. The table bounds the
  probability `P_k` that the margin is positive now and after each of the next `k` choices, from a
  state with the margin `m > 0`.

| version | bound | theorem |
|---|---|---|
| nothing gives way, penalty `K/m` | `P_k ≥ (1 − C/K)^k m/M` | `stay_play` |
| the same, where the shares `C/K(s)` along every path add up to at most `B` | `P_k ≥ (1 − B) m/M` for every `k` | `stay_forever` |
| the same, where at most `n` choices follow, and `n C ≤ ε K` | `P_k ≥ (1 − ε) m/M` for every `k` | `stay_length` |
| all else gives way | `P_k ≥ ((1 − C/K)^k (m + e) − e)/M` | `yield_play` |

* *No protection for ever without a memory* (`sameChoice_lost`). If `C > 0`, the first and the last
  bound go to 0 or below as `k` grows, and that is no weakness of the proof. In the play in which
  the same choice comes again and again, to keep the margin or to risk it for a unit of assistance,
  every rule that reads only the present margin and the data of the present choice, and gives every
  action a positive probability, loses the margin with a probability that tends to 1. A rule that
  protects for ever gives some action the probability 0, or reads more: the past, a clock, or how
  long the play can last. In `stay_forever` the number `K(s)` may read all of these, since the state
  can hold them.

**The second version, characterised** (`SeveralOrder.lean`, `SeveralOrderForm.lean`). With equal
thresholds, `e = h`, it is the first version with all factors multiplied by `min(1, m/h)`
(`yield_eq_share`): long-term power, the other constraints and assistance are exchanged at the same
rates, and the rule is only softer where the margin is small. Three axioms tell it apart from all
other factors that read the margin:

| axiom | in words | exactly if |
|---|---|---|
| `SharesOrder` | which of two actions is more probable reads only the share of the margin that each leaves, beside the other levels and assistance | the factors are those of a first version times some `τ(m) > 0` (if assistance counts at the margin 1) |
| `SamePenalty k` | below the margin `k` each unit of long-term power counts alike | `b_p` and `c_p` are constant on `(0, k]` |
| `SameOthers k` | from the margin `k` on, the margin does not matter where all actions keep it | `α` and all other `b_j`, `c_j` are constant from `k` on |

* A family of rules, one for each margin, with the axioms of the form at each margin, in which
  assistance and long-term power count, meets the three axioms if and only if it is a first version
  times `min(1, m/k)` (`yield_iff`); surplus terms are allowed. The factor of long-term power is
  then `K/max(m, k)`.
* None of the three can be dropped (`three_needed`): the first version breaks only `SamePenalty`,
  the second version with `e = 2 h` only `SharesOrder`, and the first version times `m` at all
  margins only `SameOthers`. With two thresholds the second version meets `SharesOrder` exactly if
  `e = h` (`yield_sharesOrder_iff`).

## 12. Axioms on the reference

`Trial/Rules/RefAxioms*.lean` **[Lean]**, if nothing else is said. Sections 6 and 7 are about axioms
on the rule. This section is about the reference alone: a map that reads a choice point and says
which numbers can be used as `r` there (`Ref`; a relation, since `own` can have several solutions).
The numbers of the rule are fixed. No axiom is required, and none is preferred to another. The
*level* of an action is the long-term power after it, `ℓ a`.

| axiom | in one sentence |
|---|---|
| (R1) `RefOne` | there is exactly one reference |
| (R2) `RefNames` | neither the names nor the order of the actions matter |
| (R3) `RefShift` | if all levels rise by the same number, so does the reference |
| (R4) `RefLevels` | it reads the levels after the available actions, and nothing else |
| (R5) `RefMono`; (R5′) `RefStrict` | a higher level after some action never lowers it; it raises it |
| (R6) `RefTwoSteps` | a group of actions counts as **one** action with the group's reference |
| (R7) `RefGroups` | a group counts as **as many** actions, each with the group's reference |
| (R8) `RefMore`; (R8′) `RefMoreStrict` | a further action never lowers it; it always raises it |
| (R9) `RefCopies` | an action that is there twice changes nothing |
| (R10) `RefMenuFree` | it does not depend on which actions are available |
| (R11) `RefAgree` | where all levels are the same number, it is this number |
| (R12) `RefCalm` | where `Λ` is one number whatever the robot does, it is that number |
| (R13) `RefReached` | the best action reaches it |
| (R14) `RefBest` | no action exceeds it |
| (R15) `RefNoAssist` | it does not read the assistance values |
| (R16) `RefNoPresent` | it does not read `Λ` |
| (R17) `RefNoLevel` | it does not read the level that was set earlier |
| (R18) `RefCont` | it can be chosen continuously in the levels and the assistance values |
| (R19) `RefTrue` | it is the actual level under the law that results |
| (R20) `RefImagined` | it is the present level under an imagined choice that reads levels only |
| (R21) `RefAboveMean` | where two levels differ, it lies above the plain mean of the levels |
| (R22) `RefLocal` | it reads only what the choice point offers, not data of absent actions |
| (R23) `RefKept` | the level that results is at least the reference |
| (R24) `RefHighest` | no higher number is kept in this sense |
| (R24′) `RefLowest` | no lower number leaves a level that is at most that number |
| (R25) `RefPresentUp` | if `Λ` is higher under every law, the reference is not lower |
| (R26) `RefSeparate` | for two separate choices at once, whose data add up, the references add up |

(R6) and (R7) are two readings of a choice in two steps, first the group and then the action. (R23)
to (R24′) are used for the own versions only.

**Which axioms force which version.** Each row is an equivalence, for every type with three
different actions; the number `β` is unique. "(R1) to (R6)" means (R5), not (R5′). "Needed": for
each axiom named there is a reference that meets the others of the row and not this one (in the last
two rows for three actions). The axioms on the imagined choice in (R20) are those of Section 9 with
the level as the datum: (D3) positive probabilities, (D4) Luce's axiom; and (D6): of two actions the
one with the higher level is at least as probable (strict: more probable).

| axioms | hold exactly for | theorem | needed |
|---|---|---|---|
| (R1) to (R6) | the soft maxima with some `β ≠ 0`, the highest level, the lowest level | `refTwoSteps_iff` | all six |
| (R1) to (R6), (R8′) | the soft maxima with `β > 0`: `softMaxRef` | `softMax_iff` | (R8′) |
| (R1) to (R6), (R8) | these and the highest level | `refTwoSteps_more_iff` | |
| (R1) to (R6), and (R9) or (R11) | the highest level, the lowest level | `refTwoSteps_copies_iff`, `refTwoSteps_agree_iff` | |
| (R1) to (R4), (R5′), (R7) | the soft means with any `β`; `β = 0` is the plain mean | `refGroups_iff` | all six |
| the same with (R21) | the soft means with `β > 0`: `softMeanRef` | `softMean_iff` | (R21) |
| (R3), and (R20) with a choice that meets (D3), (D4), (D6) | `Λ` at the choice `∝ exp(β ℓ a)`, `β ≥ 0` | `powerAt_iff` | all four |
| the same with the strict (D6) | the same with `β > 0`: `powerOnly` | `powerOnly_iff` | |
| (R1), (R10), (R11), (R22) | the level that was set earlier: `stateLevel` | `stateLevel_iff` | all four |
| (R1), (R23), (R24) | the greatest solution | `ownGreatest_iff` | all three |
| (R1), (R24′), and that the level that results is at most the reference | the least solution | `ownLeast_iff` | all three |

* A reference with (R19) allows solutions of the own equation only, and `own` is the weakest such
  reference: it allows all of them (`own_iff`). (R1), (R2), (R19) and (R25) together do not single
  out the greatest or the least solution (`true_not_enough`).
* (R1) with (R13) and (R14) leaves only the highest level (`refReached_best_iff`).
* That the names of the actions do not matter, (D2), follows for the imagined choice: with three
  actions it follows from (D4) and an axiom on order for rules on any data (`names_of_order`; with
  the strict (D6) `names_of_strict`, `SafeAgents/Power/DecisionNames.lean`).
* (R1) to (R4), (R5′) and (R26) do not single out the soft means and the soft maxima: the average of
  the plain mean and the soft mean with `β = 1` meets them, and it is not even a soft mean plus a
  multiple of the logarithm of the number of actions (`separate_not_enough`).
* That (R1) to (R6) give a soft maximum rests on a theorem on operations that join two levels:
  commutative, associative, monotone and shifting with both levels, they are `(1/β) log(e^(β x) +
  e^(β y))` with `β ≠ 0`, the maximum or the minimum (`JoinOn.classify`). That (R7) gives a soft
  mean rests on a characterisation of quasi-arithmetic means (`exists_mean_form`).

**Verdicts**, for all numbers of the rule with the signs of `Par.Ok`. For `own` the type has three
actions; for the others it is every type with three different actions. The start value is, at every
single state, a level that was set earlier (`startRef_state`), so the last column holds for it too.

| axiom | own | greatest | least | power only | soft max | soft mean | level |
|---|---|---|---|---|---|---|---|
| (R1) one number | no | yes | yes | yes | yes | yes | yes |
| (R2) names | yes | yes | yes | yes | yes | yes | yes |
| (R3) shift¹ | no | no | no | yes | yes | yes | yes |
| (R4) levels only | no | no | no | no | yes | yes | no |
| (R5) monotone | no | no | no | no | yes | yes | yes |
| (R5′) strictly | no | no | no | no | yes | yes | no |
| (R6) a group as one | no | no | no | no | yes | no | yes |
| (R7) a group as many | no | no | no | no | no | yes | yes |
| (R8) more actions | no | no | no | no | yes | no | yes |
| (R8′) strictly | no | no | no | no | yes | no | no |
| (R9) copies | no | no | no | no | no | no | yes |
| (R10) menu-free | no | no | no | no | no | no | yes |
| (R11) agreement | yes | yes | yes | yes | no | yes | yes |
| (R12) calm | yes | yes | yes | yes | no | no | no |
| (R13) reached | no | no | no | no | no | yes | no |
| (R14) not exceeded | no | no | no | no | yes | no | no |
| (R15) no assistance | no | no | no | yes | yes | yes | yes |
| (R16) no `Λ` | no | no | no | no | yes | yes | yes |
| (R17) no earlier level | yes | yes | yes | yes | yes | yes | no |
| (R18) continuous | no | no | no | yes | yes | yes | yes |
| (R19) true | yes | yes | yes | no | no | no | no |
| (R20) imagined choice | no | no | no | yes | no | no | no |
| (R21) above the mean | no | no | no | no | yes | yes | no |
| (R22) local | yes | yes | yes | yes | yes | yes | yes |
| (R25) rises with `Λ` | no | yes | yes | yes | yes | yes | yes |
| (R26) separate choices | no | no | no | yes | yes | yes | yes |

¹ With `L_crit` fixed. If `L_crit` is shifted too, the own versions shift with it (`own_shift`).
The theorems are `own_verdicts`, `ownGreatest_verdicts`, … and `stateLevel_verdicts`; for (R26)
`separate_yes` and `separate_no`.

**Axioms that exclude each other** (for references that allow some number at every choice point, and
with three different actions).

* *References that are `Λ` at a law that follows the levels* (`RefFollows`): where all actions bring
  the same assistance, equal levels have equal probabilities, and a lower level that falls short of
  the reference has a lower one. Every reference with (R19) is of this kind, and so is power only.
  For all of them (R4) to (R10), (R13), (R14), (R16) and (R21) fail (`follows_excludes`).
* **(R19)** excludes these and also (R3), (R15), (R18), (R20) (`true_excludes`) and (R26)
  (`not_true_separate`): a true reference reads the assistance values, jumps, and does not shift
  with the levels while `L_crit` stays.
* (R26) gives (R3) for every reference that is the sure level where one action is available
  (`separate_shift`).
* (R12) with (R16), so also with (R4) (`not_calm_noPresent`). (R19) and (R20) each give (R12)
  (`refTrue_calm`, `refImagined_calm`).
* (R6) with (R7), under (R1) to (R4) and (R5′) (`not_twoSteps_groups`).
* (R8′) with (R9), and with (R11) (`not_moreStrict_copies`, `not_moreStrict_agree`).
* (R10) with (R4) and (R11) (`not_menuFree_levels`), and with (R1), (R11), (R17) and (R22)
  (`not_menuFree_noLevel`): of such references only the level that was set earlier is menu-free.

**A reference that is carried over time** (`RefAxiomsTime.lean`). At one state the axioms above do
not separate the start value from another level that was set earlier. What separates them is how the
reference moves on: let it begin as the present level, and let `g(r, x)` be the new reference, given
the old one `r` and the new present level `x`. If `g` shifts with `r` and `x`, does not depend on
the unit of the levels and lies between `r` and `x`, then the reference makes up a share `u` of
every rise and a share `d` of every fall, with `u` and `d` in [0, 1] and unique (`step_iff`); each
of the three axioms is needed (`step_independent`).

| axioms on `g` (beside "between") | shares | the reference is |
|---|---|---|
| never falls, never rises | `u = 0`, `d = 0` | the start value (`start_iff`) |
| never below and never above the present level | `u = 1`, `d = 1` | the present level (`present_iff`) |
| never falls, never below the present level | `u = 1`, `d = 0` | the highest level so far (`highest_iff`) |
| never rises, never above the present level | `u = 0`, `d = 1` | the lowest level so far (`lowest_iff`) |

In a model, a reference that is the long-term power at the start, never falls and never rises is the
start value at every state that can be reached (`carried_start_iff`). A reference that is the
present level at every state never falls exactly if the present level never does
(`true_noFall_iff`).

**The total decline with any reference** (`RefAxiomsDecline.lean`), in the terms of Section 10. In a
whole model, whatever the references `r(s)` are, the mean of the long-term power after `k` choices
is at least the present one less the expected sum, over these choices, of three losses
(`Whole.total_by`): the forced loss `max(0, L(s) − ℓ b)`; the **gap of the reference**,
`max(0, min(L(s), ℓ b) − r(s))`; and the loss that the softness allows,
`δ max(r(s) − L_crit, m_min)`, which vanishes with a strong penalty.

* For the own versions and the soft maximum the gap is 0.
* For the soft mean it is at most `(log N)/β` (`softMean_total`).
* For power only it is at most the height of `L(s)` above `Λ` at the choice `∝ exp(β_P ℓ a)`
  (`powerOnly_total`).
* For the start version it is at most the height of `L(s)` above the start value `x`
  (`startRef_total`). If the level never rises above `x` and some action always keeps it, the loss
  after `k` choices is at most `k δ max(x − L_crit, m_min)` (`startRef_total_below`). If chance can
  raise the level above `x`, a later decline down to `x` is no shortfall (`startRef_no_shortfall`).
* *The gap cannot be left out*, with the paper's metric either (`gate_stays`). In a model of the
  Round domain (`gateModel`; `γ_h = 4/5`, `ζ = ξ = 2`, `γ_r = 1/2`) the robot sets a gate that
  leaves 1, 3 or 4 places open, and assistance speaks for the middle position. With power only
  (`β_P = 1/10`), the soft mean (`β = 1`) and a level of 0 that was set earlier, the reference lies
  at or below the level behind this position. So the position brings no penalty, and the robot takes
  it with at least 96 %. The mean level after the choice is then at least 2/25 below the present
  level less the forced loss of the open gate, for every strength of the penalty. So for these
  three versions no bound by the forced loss and a term that vanishes with a strong penalty holds in
  all models.

## Not done yet

* The axioms that `stateLevel` meets do not force the form: the rule with `d + d²` in the place of
  the shortfall `d` meets them and has the form at no reference (`bentRule_levelAxioms`,
  `not_axiomsForceForm` **[Lean]**). At a given reference it breaks (K16), and it meets (K15) and
  (K17) (`bentData_axioms` **[Lean]**).
* Which axioms on the numbers `α`, `b`, `c` as functions of the margin `r − L_crit` give the family:
  the penalty `K/m`, with a surplus factor `K′/m` and constant other factors, is characterised
  (Section 11, `stay_iff`), and so is
  the weight `min(1, m/k)` with the penalty `K/max(m, k)` (`yield_iff`). A least margin `m_min` that
  differs from the band `h`, and the pull `β_P`, are **[open]**.
* **[open]** Which references meet (R1) to (R4), (R5′) and (R26), two separate choices at once. Sums
  of multiples of soft means and of the logarithm of the number of actions meet (R26)
  (`average_separate`, `count_separate`). For bounded random variables the monotone maps that add up
  over independent summands, and give each constant its value, are the averages over `β` of the soft
  means, the highest and the lowest value included (Mu, Pomatto, Strack and Tamuz, *Monotone
  additive statistics*, Econometrica 92, 2024, 995–1031).
* **[open]** `startScale`: whether it can have several solutions; existence for `V` one of
  `ownGreatest` and `ownLeast` (there `F` can jump). For `V = own` there is a solution if there are
  finitely many states (`startScale_own_exists` **[Lean]**, by Brouwer's theorem). (K6) and (K11) to
  (K14) for the start versions.
* **[open]** Whether the own version has exactly three solutions in the two examples; only "at
  least three" is proved.
* The paper's metric is treated for `ρ = 1`. For another `ρ` the recursion of `2^(−L)` is not
  available, so `roundPoint` is defined but `roundPoint_ok` is **[open]**, and with it `LPFits` and
  `LPCont`. All statements of Section 8 would carry over with these two.
