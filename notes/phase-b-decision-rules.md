# Phase B: axioms on the robot's decision rule (task 3.2, ruling 71, question B2)

*25 December 2026, wave 12 (S3BI). Every theorem named here is proved in Lean with the standard
axioms only; what is not in Lean is marked `[a sketch]` or `[open]`.*

## 1. The question

Ruling 71: the form of the robot's power-law policy on the rescaled scale is not fixed; it is to be
derived from axioms. Question B2 names three forms. With `L` the rescaled long-term power, `s′` the
random successor of the action `a`, `κ = ηρ`, and `q(a) = E[2^(−κ L(s′))]` the count-level cost of
`a` (`notes/normalisation.md`, Sections 2.2 and 2.7):

| form | policy | read as |
|---|---|---|
| (a) | `π(a) ∝ (E[2^(−L(s′))])^(−β)` | the paper's formula, applied to the rescaled `L` |
| (b) | `π(a) ∝ q(a)^(−β/κ)` | `2^(β Q(a))` with `Q` rescaled like `L` |
| (c) | `π(a) ∝ q(a)^(−β)` | the paper's policy, unchanged at the count level |

**The answer in short.** For at least three actions, Luce's axiom, invariance under a shift of `L`
and monotonicity force a power of the cost that is read, if besides neither names nor order of the
actions matter and every action has a positive probability. On the count-level cost this gives (b)
and (c), which are one family; which of the two it is depends only on whether the parameter `β`
carries the unit of `L`.
Form (a) meets the same axioms for another cost, and for `κ ≠ 1` it can favour the action with the
lower long-term power. No axiom and no form is chosen here (ruling 46).

## 2. The frame and the axioms

A decision rule maps the list of the available actions and one datum per action to a weighted list
of actions (`DecisionRule` in `SafeAgents/Power/PolicyModel.lean`; `DataRule V A`, with data of any
type `V`, in `SafeAgents/Power/DecisionAxioms.lean`). On costs the datum is a positive real.
`actProb` is the probability of an action; the axioms are asked at menus (`IsMenu`): not empty, no
action twice, admissible data. "The rule has the form F" is `SameOn`: equal probabilities at every
menu.

| axiom | Lean | meaning |
|---|---|---|
| (D1) | `AxiomD1 D s` | an action enters only through its cost (its score `s`) |
| (D2) | `AxiomD2 D` | neither the names nor the order of the actions matter |
| (D3) | `AxiomD3 D` | every available action has a positive probability |
| (D4) | `AxiomD4 D` | Luce: the rest of the menu does not change the ratio of two probabilities |
| (D5) | `AxiomD5` | a common factor of the costs changes nothing (a shift of `L`) |
| (D5′) | `AxiomD5Shift` | a common summand changes nothing (the count of the present state) |
| (D6) | `AxiomD6 D s`, `AxiomD6Strict D s` | a lower cost never gets less; strict: gets more |
| (D7) | `AxiomD7` | a family in `β`: costs to the power `t`, with `β/t`, change nothing |

On rules that read costs only, (D1) is built into the type: `axiomD1_iff_factor` says that (D1)
with the cost holds exactly for the rules that come from a rule on costs. (D4) is stated multiplied
out, `p(a) p′(b) = p(b) p′(a)`, so it also speaks of rules that give some actions probability 0.

## 3. Which axioms force which form, on costs

For at least three actions (`SafeAgents/Power/DecisionForms.lean`,
`SafeAgents/Power/DecisionFormsCost.lean`; steps in
`SafeAgents/Power/Axioms/DecisionRuleChain.lean`):

| axioms | form | theorem |
|---|---|---|
| (D2) (D3) (D4) | `v(x_a) / Σ_b v(x_b)`, `v > 0` | (T1) `luceForm_iff` |
| and (D5), (D6) | power law `c^(−β)`, `β ≥ 0` | (T2) `powerForm_iff` |
| and (D5), strict (D6) | power law, `β > 0` | `powerForm_strict_iff` |
| and (D5′), (D6) | exponential rule `e^(−βc)`, `β ≥ 0` | (T3) `expForm_iff` |
| and (D5′), strict (D6) | exponential rule, `β > 0` | `expForm_strict_iff` |
| and (D5), (D5′) | uniform rule | (T4) `uniformForm_iff` |
| (D2) to (D6) at `β = 1`, and (D7) | power laws, exponents `k β`, `k ≥ 0` | `powerForm_family` |

Each is an equivalence but the last (its converse is `powerLaw_axiomD7` with the verdicts). (T1)
holds for data of any type. No continuity is asked, and (T4) needs no monotonicity. The weight
function is unique up to a positive factor (`luceRule_unique`), `β` is unique (`powerLaw_unique`,
`expRule_unique`).

**Names.** *Added on 27 December 2026.* For at least three actions (D2) follows from (D4) and (D6),
and more generally from (D4) if equal data get equal probabilities (`names_of_order`,
`names_of_same`, `SafeAgents/Power/DecisionNames.lean`). (D3) and (D4) alone leave `∝ w_a(x_a)`,
where the weight may depend on the action (`luceForm_named`). So the rows with (D6) hold without
(D2): `powerForm_iff_four`, `expForm_iff_four`, and with the strict (D6)
`powerForm_strict_iff_four`, `expForm_strict_iff_four` (`Trial/Power/DecisionNamesForms.lean`). With
the strict (D6) alone, which does not speak of equal costs, the axioms (D3) and (D5) or (D5′) are
used as well (`names_of_strict`).

**Two actions.** If only two actions exist, (D4) says nothing, and all four theorems fail:
`not_LuceFormAnyActions`, `not_PowerFormAnyActions` (also under the strict (D6)),
`not_ExpFormAnyActions`, `not_UniformFormAnyActions` (`Trial/Power/DecisionVerdictsTwo.lean`). The
witness for (T1) and (T2) has the log-odds `(log c(b) − log c(a))³`. The condition is on the type of
the actions, not on the single menu.

## 4. The forms (a), (b), (c), on laws of `L`

Form (a) reads another expectation than `q`, so the three forms are rules that read, for each
action, the law of `L` at its successors (`policyFormA`, `policyFormB`, `policyFormC` in
`SafeAgents/Power/DecisionFormsLaw.lean`; `countCost κ` is the cost `E 2^(−κL)` of a law).

- `lawForm_iff`: for `κ > 0` and at least three actions, (D2), (D3), (D4), a shift of `L`
  (`AxiomD5Law`) and (D6) for the cost `E 2^(−κL)` hold exactly for `π(a) ∝ (E 2^(−κL))^(−n)`,
  `n ≥ 0`. (D1) for that cost follows, and so does (D2) from the other axioms (`lawForm_iff_four`).
  With `κ = ηρ` these are the forms (b) and (c), with `κ = 1` the forms (a).
- `policyForm_family`: if also `L` can be rescaled together with `β` where every action has one
  successor (`AxiomD7Det`), then `n = k β` for one constant `k ≥ 0` (for each `κ`).
- `policyFormB_family`, `policyFormC_family`: for a family of rules in `κ` and `β` that meets the
  axioms of `policyForm_family` at `κ = 1`. If a change of the unit of `L` changes nothing, then
  every rule of the family has the form (b) if `β` is measured in that unit (`AxiomD7Unit`), and the
  form (c) if `β` is a number (`AxiomD7Unitless`), up to one constant factor `≥ 0` of `β`.

Verdicts for `κ > 0`, `β > 0` (`SafeAgents/Power/DecisionVerdictsLaw.lean`):

| axiom | (a) | (b) | (c) |
|---|---|---|---|
| an action enters only through the law of `L` | yes | yes | yes |
| (D1), (D6) for the cost `E 2^(−κL)` | only for `κ = 1` | yes | yes |
| (D2), (D3), (D4), (D5) on laws | yes | yes | yes |
| (D7) for actions with one successor | yes | yes | yes |
| change of the unit of `L`, `β` measured in it | no | yes | no |
| change of the unit of `L`, `β` a number | no | no | yes |

- `policyFormA_reversal`: for `κ ≠ 1` form (a) gives, at some menu, the higher probability to the
  action with the higher count-level cost, so with the lower long-term power: a sure value of `L`
  against a fair coin. It is no rule on `q`, whatever its form (`policyFormA_not_ruleOnLaws`).
- `policyFormA_eq_policyFormB_pure`: where every action has one successor, (a) and (b) are both
  `π(a) ∝ 2^(β L)`. For `κ = 1` the three forms are one rule (`policyForms_one`).

## 5. Verdicts on four rules on costs

`SafeAgents/Power/DecisionVerdicts.lean`; `β > 0`; the least cost with uniform ties is `β_r = ∞`.

| rule | D1 | D2 | D3 | D4 | D5 | D5′ | D6 | strict | D7 |
|---|---|---|---|---|---|---|---|---|---|
| power law | yes | yes | yes | yes | yes | no | yes | yes | yes |
| exponential | yes | yes | yes | yes | no | yes | yes | yes | no |
| least cost | yes | yes | no | yes | yes | yes | yes | no | yes |
| uniform | yes | yes | yes | yes | yes | yes | yes | no | yes |

- The least cost shows that (D3) cannot be left out of (T4), nor of (T2) with a finite `β`.
- No family of exponential rules but the uniform one meets (D7) (`expRule_axiomD7_zero`).
- The least cost reads the order of the costs only (`leastRule_ordinal`).

## 6. Open

*Added on 25 December 2026, second round: all three points are theorems now, see
`notes/phase-b-certainty-equivalents.md`: `certRule_iff` for the first (with `policyFormB_iff` for
what singles out `λ = κ`), `powerForm_closed_iff` for the second, `tendsto_powerLaw_leastRule` for
the third. The points are kept as they were written.*

*Added on 26 December 2026:* (D2) and (D4) alone, without (D3), hold for at least three actions
exactly for the rules of the following kind: the possible data are ordered in classes; only the
actions of the best class that is present are taken, in proportion to fixed weights `v > 0`
(`bestClass_iff`, `Trial/Rules/VersionsLuceForm.lean` **[Lean]**). A single class gives Luce's rule.
"Take only actions whose value reaches a level, all equally likely, as long as there is one" is
another case (`threshold_same`, `threshold_axioms`), and so is the least cost, where every cost is a
class of its own (`leastRule_same`, `Trial/Power/CertEquivClosed.lean`).

Three points that were open here are settled:

- Which cost of a law is read need not be put in by hand (in (D6)): an independence axiom for
  mixtures, with the shift of `L` and monotonicity, leaves `π(a) ∝ (E 2^(−λL))^(−β/λ)` with one more
  parameter `λ`; (a) is `λ = 1`, (b) is `λ = κ` (`certRule_iff_four`,
  `notes/phase-b-certainty-equivalents.md`).
- Without (D3), the axioms (D4), (D5) and (D6) leave the power laws with `β` in `[0, ∞]`, where
  `β = ∞` is the least cost with uniform ties (`powerForm_closed_iff_three`).
- This is the limit of the power laws for `β → ∞` at every menu (`tendsto_powerLaw_leastRule`).

## 7. A rule that also reads the present lack

*Added on 28 December 2026 (batch 148, `Trial/Power/DecisionAhead.lean`).* By (T4), no soft rule on
costs has both (D5) and (D5′), except the uniform one. For the power law this means: a common later
cost `W` weakens the choice. If all costs lie between `W` and `W + s`, every probability is within a
factor `e^(±β s/W)` of `1/n` (`powerLaw_near` **[Lean]**), and for `W → ∞` it tends to `1/n`
(`powerLaw_ahead` **[Lean]**).

Let a rule read one more number `u > 0`, a cost that stands for the present. For each `u` it is a
rule on costs. Let (D5) be read as "a common factor of all costs *and of* `u` changes nothing"
(`AxiomD5Present`). For at least three actions, this together with (D2), (D3), (D4), (D5′) and (D6)
for each `u` holds exactly for `π(a) ∝ e^(−β c(a)/u)`, `β ≥ 0` (`presentRule`, `presentForm_iff`
**[Lean]**). What this means for the metric is in `notes/weighted-metric.md`, Section 7.6.
