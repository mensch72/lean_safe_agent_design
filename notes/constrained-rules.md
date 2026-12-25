# Rules of the robot constrained by long-term power, in Lean (trial, for review)

Written 25 December 2026 (wave 12, first round). Sources: rulings 88 to 92, 118 and 119 of
`DECISIONS.md`. Files: `Trial/Rules/Constrained*.lean` and `Trial/Rules/Reference*.lean`, namespace
`SafeAgents.Constrained`. Nothing here is adopted. The versions of the rule stand side by side, and
the note says which axioms each of them meets; it does not recommend one (ruling 119). Tags:
**[Lean]** proved in Lean with the standard axioms and no `sorry`, **[by hand]**, **[numerically]**
computed in floating point, **[open]**.

## 1. The question

Ruling 90 describes a soft rule: the robot assists one principal, and "no decline in the long-term
power `L`" holds it back. The rule compares the long-term power after an action with `L(s)`, the
long-term power at the present state. But `L(s)` depends on how the robot chooses at `s`: the
capabilities at `s` do, and so does the law of the next state. So the rule is an equation at `s`,
although the model is acyclic. (The robot's policy at later states is not concerned: the long-term
power there does not read the choice at `s`; for the paper's metric with `ρ = 1` this is
`paperLP_local` **[Lean]**.)

There are several ways to deal with this. Each is a *version of the reference*.

## 2. The setting at one state (definitions, for review)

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

Fourteen candidate axioms (`ConstrainedAxioms.lean`, for review), none required. (K7), (K9) and
(K10) compare with "the level at `s`". This can be the reference that the rule *uses* or the
*actual* long-term power at `s` under the law that results; under (K4) they agree.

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

¹ With two or more actions some action always lies below the soft maximum, so (K7) holds only
emptily (`softMaxRef_K7_empty`): wherever assistance counts, the rule trades it against long-term
power.
² (K7) speaks only of menus on which all levels are equal (`softMeanRef_K7_only`).

The theorems are `own_meets`, `ownGreatest_meets`, … and `own_fails`, `ownGreatest_fails`, …

* A solution at or below `L_crit` stays a solution for all assistance values (`own_assist`). With
  other assistance values a further solution above `L_crit` can arise beside it. Then the greatest
  solution moves to where assistance counts, and the least one stays (`ownGreatest_not_K9`).
* The exchange rate in (K10): up to the height `M` above `L_crit` at most
  `β_A max(M, m_min)/(β_L m₀)` bits of shortfall per unit of assistance (this number is in the
  proof of `family_K10_used`; the statement says that there is such a rate).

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
  (`family_not_K14`). **[Lean]**

## 8. What is not done yet

* **[open]** The two versions that read the start state (the reference, or the number `m₀`). They
  are statements about whole models.
* **[open]** Whole models. For the versions that are determined at each state (all but `own`),
  backward induction is expected to give exactly one policy, for `own` at least one; the locality
  theorem of Section 1 and `round_own_exists` are the step. The assistance values are an input
  here; if they are read off the model, their own recursion joins in.
* **[open]** Characterisations: which axioms force the exponential form with a separate shortfall
  term, and which axioms on a reference force each version.
* **[open]** The remaining parts of ruling 90 (c): strict priority of long-term power against
  continuity, that the trade does not bring long-term power down to `L_crit`, and the bound of
  the total decline.
* **[open]** Whether the own version has exactly three solutions in the two examples; only "at
  least three" is proved.
* The paper's metric is treated for `ρ = 1`. For another `ρ` the recursion of `2^(−L)` is not
  available, so `roundPoint` is defined but `roundPoint_ok` is **[open]**.
