# Phase B: how a decision rule reads an uncertain successor (task 3.2, ruling 71, question B2)

*25 December 2026, wave 12 (S3BI, second round). Continues `notes/phase-b-decision-rules.md`. Every
theorem named here is proved in Lean with the standard axioms only; what is not in Lean is marked
`[a sketch]` or `[open]`.*

## 1. The question

The first note takes the cost `E 2^(−κL)` of an action as given, `κ = ηρ`. But the forms (a) and
(b) of question B2 differ in this cost: (a) reads `E 2^(−L)`, (b) and (c) read `E 2^(−κL)`. Which
ways of summing up the law of `L` at the successors are there, and what tells them apart?

**The answer in short.** Four axioms on certainty equivalents leave one family with a parameter `λ`,
`m_λ = −(1/λ) log₂ E 2^(−λL)`, with the mean `E L` for `λ = 0`. The decision rules that read laws of
`L` through a certainty equivalent have two parameters, `π(a) ∝ 2^(β m_λ(a))`. Form (a) is `λ = 1`,
forms (b) and (c) are `λ = κ`. The value `λ = κ` is forced by consistency with the long-term power
metric, a separate axiom; form (a) meets it only for `κ = 1`. Nothing is chosen here (ruling 46).

## 2. Certainty equivalents

A certainty equivalent `m` gives a law of `L` the sure value that is as good
(`SafeAgents/Power/CertEquiv.lean`; laws are finitely supported probabilities on the reals):

| axiom | Lean | meaning |
|---|---|---|
| (M1) | `AxiomM1` | a sure value is its own equivalent |
| (M2) | `AxiomM2` | a higher value on a part of the law gives a higher equivalent |
| (M3) | `AxiomM3` | independence: a part can be replaced by a law that is as good |
| (M4) | `AxiomM4` | a shift of `L` by `t` shifts the equivalent by `t` |

- `certEquiv_iff`: (M1) to (M4) hold exactly for the family `certEquiv lam`. No continuity is
  assumed; it follows (`certEquiv_mix_continuousOn`). The proof cites the two classical theorems of
  the library: expected utility for lotteries (Q1) gives `m = f⁻¹(E f(L))`, and invariance under
  shifts (Q2) makes `f` affine or exponential
  (`SafeAgents/Power/Axioms/CertEquivChain.lean`, `certEquiv_forms`, `certEquiv_forms_uncond`).
- `certEquiv_unique`: `λ` is determined. At every law with two different values the equivalent falls
  strictly with `λ` (`certEquiv_strictAnti`, `Trial/Power/CertEquivOrder.lean`): it is above the mean
  for `λ < 0` and below it for `λ > 0`. The axioms allow both.
- **A weaker (M2)** (`AxiomM2Weak`: a higher value on a part of the law never gives a lower
  equivalent). Then exactly two numbers join the family: the least value with a positive
  probability, and the greatest one (`certEquiv_closed_iff`, `Trial/Power/CertEquivLimits.lean`).
  They are the limits for `λ → ∞` and `λ → −∞` (`tendsto_certEquiv_least`,
  `tendsto_certEquiv_greatest`) and no members of the family (`ends_not_strict`).
- `certEquiv_tower`: every member can be computed in stages. So recursion alone selects no `λ`.

## 3. The decision rule as a whole

`Trial/Power/CertEquivRule.lean`. The axioms: an action enters only through some certainty
equivalent of the law of `L` at its successors (`AxiomD1Cert`), and (D2) to (D6) at sure values of
`L` (`SureAxioms`, `onSure`), with (D5) as a shift of `L`.

- `certRule_iff`: for at least three actions these axioms hold exactly for the rules
  `certRule lam β`, `π(a) ∝ 2^(β m_λ(a))`, with `β ≥ 0`. For `λ ≠ 0` this is
  `(E 2^(−λL))^(−β/λ)`, for `λ = 0` it is `2^(β E L)`.
- *Added on 27 December 2026:* (D2) follows from (D4) and (D6) here too, so four axioms at sure
  values are enough (`certRule_iff_four`, `Trial/Power/DecisionNamesForms.lean`). None of the four
  follows from the others and (D2), for rules that read each law through a certainty equivalent
  (`certRule_independent`).
- `sureForm_iff`: at sure values, `π(a) ∝ 2^(β L_a)`.
- `certRule_unique`: `β` is determined by the rule, and `λ` too unless `β = 0`.

| form of B2 | `λ` | `β` | theorem |
|---|---|---|---|
| (a) `(E 2^(−L))^(−β)` | 1 | `β` | `policyFormA_sameOn_certRule` |
| (b) `(E 2^(−κL))^(−β/κ)` | `κ` | `β` | `policyFormB_sameOn_certRule` |
| (c) `(E 2^(−κL))^(−β)` | `κ` | `κβ` | `policyFormC_sameOn_certRule` |

So for `β ≠ 0`, (a) and (b) are one rule only for `κ = 1`
(`policyFormA_sameOn_policyFormB_iff`).

## 4. What singles out `λ = κ`

`Trial/Power/CertEquivConsistent.lean`. The metric sums up successors too. For `ρ = 1` its
recursion is `2^(−κ L(s)) = u + γ E 2^(−κ L(s′))` with the present term `u = c(s)`
(`notes/normalisation.md`, Section 2.2; `stateL`), for `κ ≠ 0`, `γ > 0` and `u ≥ 0`. Candidate
axioms of consistency, each separate from the others:

| axiom | Lean | meaning | forces `λ = κ` |
|---|---|---|---|
| (M5) | `AxiomM5` | equally good laws give the present state the same `L` | `axiomM5_iff` |
| (M6) | `AxiomM6` | uncertainty resolved before or after the step is the same | `axiomM6_iff` |
| (D8) | `AxiomD8` | an action with a higher resulting `L` gets no less | `certRule_axiomD8_iff` |

- (M5) needs (M1) only, and holds for `m_κ` with every present term `u ≥ 0`.
- **The present term decides in (M6)**: for `u > 0` it holds only for `λ = κ`; for `u = 0` it holds
  for every `λ` (`axiomM6_of_zero`), since a step is then a shift of `L`.
- **Disproved** as a literal reading: "the equivalent of the successors' `L` is the `L` of the
  present state" holds at every law only for `u = 0` and `γ = 1` (`stateL_eq_cert_iff`).
- For every `ρ`: `L` is itself the certainty equivalent with `λ = ηρ` of the trajectory power, and
  the equivalent of the successors' `L` is the `L` of the randomly drawn successor, the rescaled
  `Q_r(s, a)`, exactly for `λ = ηρ` (`certEquiv_metric_iff`). So form (b) is `π_r ∝ 2^(β_r Q_r)`.
- **All axioms together** (`policyFormB_iff`): for at least three actions, `AxiomD1Cert`,
  `SureAxioms` and (D8) hold exactly for form (b) with `β ≥ 0`; with `β/κ` as the parameter this is
  form (c). Which of the two names is used depends on the unit of `β` (first note, Section 4).
- (D8) needs `β > 0`; form (a) then meets it only for `κ = 1` (`policyFormA_axiomD8_iff`).

## 5. Rules that may give probability 0

`Trial/Power/DecisionFormsClosed.lean`, rules on costs, at least three actions, without (D3):

| axioms | rules | theorem |
|---|---|---|
| (D2) (D4) (D5) (D6) | power laws, `β ≥ 0`, and the least cost | `powerForm_closed_iff` |
| (D2) (D4) (D5′) (D6) | exponential rules, `β ≥ 0`, and the least cost | `expForm_closed_iff` |
| (D2) (D4) (D5) (D5′) (D6) | the uniform rule and the least cost | `uniformForm_closed_iff` |

*Added on 27 December 2026:* (D2) can be left out in the first two rows
(`powerForm_closed_iff_three`, `expForm_closed_iff_three`). The same holds on laws of `L`: a rule
that reads each law through a certainty equivalent and meets (D4), a common shift and (D6) at sure
values is `∝ 2^(β m_λ)` with some `β ≥ 0`, or it takes an action with the greatest `m_λ`, with equal
chances among the best ones (`certRule_closed_iff`, `Trial/Power/CertEquivClosed.lean`). With the
weaker (M2) of Section 2 and positive probabilities the rules are `π(a) ∝ 2^(β m(a))`, where `m(a)`
is `m_λ(a)`, or the least or the greatest long-term power that can come after `a`
(`weakCertRule_iff`, `Trial/Power/CertEquivLimits.lean`).

"The least cost" is the least cost with uniform ties, `β = ∞`. It is the limit of the power laws for
`β → ∞` at every menu (`tendsto_powerLaw_leastRule`).

## 6. The exponent `ρ ≠ 1`

(M5), (M6) and (D8) are stated for `ρ = 1`. For `ρ ≠ 1` the present term stands inside the power,
`W(s) = E (c(s) + γ Z)^ρ` with the trajectory count `Z` from the successor on. Then `L(s)` is no
function of the law of `L` at the successors: `E (c + γ Z)^ρ` is a function of `E Z^ρ`, over all
laws of `Z`, exactly for `ρ = 1` (`present_of_next_iff`, `Trial/Power/CertEquivOrder.lean`).
`certEquiv_metric_iff` does not need such a step.
