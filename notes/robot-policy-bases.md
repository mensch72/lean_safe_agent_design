# Robot-policy bases of C and of L: specification

Draft of 13 December 2026, written before `Trial/Power/Bases.lean` (plan rule 35). The frame is
rulings 63 and 69 (the bases), 65 (optima on information states), 56 and 62 (the Tick domain and
its instant reading) and 74 (c) (the hedge against corruption) in `DECISIONS.md`; the abstract
objects of `SafeAgents/Power/Axioms/Objects.lean`; the readings of part (e) in
`SafeAgents/Power/Axioms/`.

*25 December 2026: since Phase A the definitions and the proved theorems are in the library
(`SafeAgents/Power/Axioms/Bases.lean`); `Trial/Power/Bases.lean` keeps one counter-model
(Section 5). The later results on the switching basis (plan task 3.6) are in the trial and described
in `notes/phase-b-policy-model.md`, Section 5.*

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

**Method (ruling 46).** No basis is wanted or chosen. Each basis gives a separate candidate of C,
or of L as a function of P, and each is stated as a definition or a named property of its own.
Where a point has a working default, this note takes it and says so; the points without one are
in Section 8.

## 1. What a basis is

A *robot-policy basis* fixes the behaviour of the AI players under which a value is computed.
The objects of part (e) read the planned policy `πr` (on the Round domain, `St → FinDist K Ar`;
on the general layer, the profile `π` of the modeller's own movers). A basis is therefore one of
two things (ruling 63 (a)):

* a **map**: from the planned policy (and the model) to the behaviour that is evaluated, possibly
  on a model with more state (the planned, passive and switching bases);
* a **worst case**: the least value over the AI players' policies (the adversarial basis, and the
  switching basis whose alternative is adversarial).

A map is an operation on objects: from a candidate `C` and a basis `β` it gives a new candidate
`β C` of the same type, so every reading of part (e) can be asked of it (Section 7 says what it then
means). A worst case is a named property relating two objects: `A` is the adversarial basis of `C`
if, wherever the least value exists, `A` takes it (Section 4); on the general layer `A` must also
have the discount rule of `C` (ruling 57).

## 2. The bases of C

For a human `h`, a goal `g` and a state `s`:

* **Planned**: `C(s, g)` under `πr` itself. This is the EMPO paper's basis, and the readings of
  level C in `SafeAgents/Power/Axioms/C.lean` are the readings for it (ruling 63 (c)).
* **Passive** (ruling 69 (a)): `C(s, g)` under a reference policy `ρ` of the AI players.
  `ρ` is arbitrary and a parameter of the basis: one candidate for each reference policy. It gives
  laws of the robot's actions for every model (on the Round domain, `ρ M : St → FinDist K Ar`); that
  they are policies is a property of its own (`RoundReference.IsPolicy`). "Doing nothing" is one
  choice of it, not a datum of the framework. The passive value does not read `πr`.
* **Adversarial** (ruling 69 (b)): `min_σ C(s, g)` under `σ`, separately for each human and goal;
  different goals may have different minimisers.
* **Switching** (ruling 69 (d)): the planned policy, left for a fixed alternative at most once and
  for good. While the switch has not happened, it happens with a given probability per unit of
  time; whether it has happened is a component of the state of the computation. The alternative
  is the reference policy ("defunct") or adversarial ("evil").

## 3. The bases of the aggregation in L

L, as a function of P, aggregates the values of T over the law of the trajectories from `s`
(ruling 63 (b)). The basis fixes the behaviour that generates that law; the values of T along a
trajectory keep the basis of C that T reads (on the Round domain, the planned policy). So L with
a basis is stated on the pair of a law of trajectories and the values of T:

* **Planned**: the law of the trajectories under `πr` and the believed behaviour of the humans
  without a goal; the readings of level L in `SafeAgents/Power/Axioms/L.lean` (most of them through
  `LPAt`) are the readings for it.
* **Passive**: the law under the reference policy `ρ`.
* **Adversarial** (ruling 69 (c)): one minimiser for the whole aggregation from `s`: the least
  value, over the AI players' policies `σ`, of L computed with the law under `σ`. It is not a
  minimum taken afresh at each later state.
* **Switching**: the law of the trajectories under the switching behaviour, read on the original
  states (the switch flag is dropped from each state of the trajectory).

An L that reads its law only through the law of the values of T (reading (L1a)) is a statistic
`Φ` of laws; `RoundLPObject.ofLaw T Φ β` is the candidate of `Φ` with the basis `β`.

## 4. Least values over randomised policies

The set of a model's policies is a set of functions into finite distributions. Over a generic
ordered field a least value of `C` or `L` over it need not exist: the set of values is the image
of a product of simplices, and an ordered field need not be complete. For the library's capability
on the Round domain it does exist, also with a switch to the adversary, and a policy of the states
attains it (`RoundModel.switchingValue_adversary_isLeast_cap`, trial, 25 December 2026). Three forms
are possible:

* (i) a **predicate** "`v` is the least value" (`IsLeast` of the set of values), and a candidate
  `A` is adversarial for `C` if it takes that value wherever it exists;
* (ii) the least value over a **finite list** of policies given with the model;
* (iii) the **infimum over the real numbers** (`sInf`), which exists wherever the set of values
  is bounded below and is the least value where one exists.

Working default: (i), the named property, for all statements; (ii) and (iii) are defined beside it,
and (iii) is proved to satisfy (i) (`adversarialInf_isAdversarial`). No form is forced: over the
real numbers, for a value that is continuous in the policy on a finite model, the set of policies
is compact, so a least value exists and (i) and (iii) agree; (ii) agrees with them when its list
holds a minimiser. Which form a theorem takes is left to the theorem (Section 8, question 1).

## 5. Whose information the minimiser reads

By ruling 65 the minimum ranges over the AI players' policies on their information states. On
the general layer a `Profile` is already a law for each event type and information state, so the
least value over legal profiles is that minimum. Where the model has an ambiguity agent, which
settles what the model leaves open, a profile holds its choices too, and the minimum is also over
them. No other choice is needed (working default, as ruling 69 leaves it to the specification and
ruling 65 settles it unless a reason against is found; none was found). On the Round domain the
robot's policy reads the state, which is the special case in which the information map determines
the state.

The state-wise minimum of the library (`EventGameForm.gacMinOver`, the minimum over the menus of the
given movers at each state) is then a lower bound of the adversarial capability, not its value. It
is at most the value under a profile `σ`, if `σ` is a policy, chance and the ambiguity agent follow
the same `σ` on both sides, the believed players' policy is a policy, no move has a negative weight,
and the world model meets its laws (`gacMinOver_le_profile_same`, proved,
`SafeAgents/Power/Axioms/BasesMin.lean`). The form first stated here, with any other profile on the
left, is false (`not_gacMinOver_le_profile`, `Trial/Power/Bases.lean`): there chance may follow a
law that is no probability.

## 6. The switch flag, and events of duration 0

**Round domain.** `RoundModel.withSwitch M p` has the states `St × Bool`; the flag `true` means
that the switch has happened. Each step of `M` takes one unit of time; a step from an unswitched
state lands at a switched copy with probability `p` and at an unswitched one with `1 − p`; a step
from a switched state stays switched. Goals, menus, believed behaviour and rank read the first
component; the weight sits on the unswitched states. The switching behaviour
`RoundModel.switchPolicy πr α` plays `πr` at unswitched states and `α` at switched ones, and the
switching value at `s` is the value of the model with the switch at `(s, false)`. The planned
choice at `s` itself is never replaced: the switch happens during a step, after the action.

**General layer and Tick domain.** The probability of a switch is per unit of time (ruling 69
(d)), so it is given by a rate `λ` together with the factor of each duration, as a `Discount`.
The probability that no switch happens during the wait of a move is then the discount weight of
the move's wait law at the switch rate: `e^(−λd)` for a fixed duration `d`, `Λ / (Λ + λ)` for a
clock of rate `Λ`. An event with no wait, or with the fixed duration 0 where the factor of 0 is 1
(over the real numbers it is), carries no switch (`switchStay_none`, `switchStay_fixed_zero`,
proved), as ruling 69 (d) asks.

Since 25 December 2026 the trial has the switching basis on the general layer in two forms
(`notes/phase-b-policy-model.md`, Section 5): with the flag in the state, drawn when a move lands
(`EventGameForm.withSwitchFlag`), and with the flag as an index of the recursion, for waits of any
law (`switchStaged`). Both give the same capability if the robot's behaviour, before and after the
switch, reads capabilities only, and if the switch is independent of the discounting given the move,
which is exact for waits of fixed length (`switchValue_eq_flagForm`). A form with the flag in the
state for random waits is open.

## 7. The readings for the planned basis; axioms for a basis as a parameter

* **C.** The readings of `SafeAgents/Power/Axioms/C.lean` take an object. With the planned basis
  the object is `C` itself (`RoundGACObject.planned C = C`, by definition). A reading `A` stated for
  a basis `β` is `A (β C) 𝒟` (`ForBasisC`); for the planned basis it is `A C 𝒟`
  (`forBasisC_planned`, proved). All readings but (C3) and (C3w) compare the values with laws under
  the planned policy: in (C1) of the trajectory or of the time of the goal, in (C2) of reaching the
  goal, in (C4) to (C6) and (CM) of the capability one step later. The passive values are values
  under `ρ`. So they can fail such a reading although `C` meets it [by hand]: in two models that
  differ only in what the human does, two planned policies may both reach the goal for sure, while
  `ρ` reaches it in one of the two only; this is against (C1b). Only one thing is trivial: a change
  of the planned policy alone leaves the passive value as it is.
* **L.** Most readings of `SafeAgents/Power/Axioms/L.lean` read the law of T through `LPAt`, whose
  law of trajectories is the planned one; (L1b) and (L4b) read that law directly, and others, such
  as (L5a), compare values of L without a law. `LPAtB` takes the basis's law instead; `LPAtB` at the
  planned basis is `LPAt` (`lpAtB_planned`, proved). (L1a) and (L1b) are restated with a basis as a
  parameter (`AxiomL1aB`, `AxiomL1bB`) and equal the readings at the planned basis (proved); the
  candidate of a statistic satisfies (L1a) for its own basis (`RoundLPObject.ofLaw_axiomL1aB`,
  proved). The adversarial basis of L is not a law of trajectories but a least value over laws, so
  the readings through `LPAt` do not take it as a parameter; it enters as the named property
  `RoundLPObject.IsAdversarialOf`.

## 8. Questions without a working default, and choices to revisit

Questions:

1. Which form of the least value (Section 4) the theorems of Stage 3 take: the predicate (the
   working default for statements), a finite list of policies, or the infimum over the reals.
2. The alternative of the switching basis when it is adversarial: in C, the per-goal minimiser of
   the switching value (working default: `IsSwitchEvilOf` takes, per human, goal and state, the
   least switching value over the alternatives); in L, one minimiser of L for the whole aggregation
   (working default) or the per-goal minimisers of C (which are not one behaviour, so they generate
   no law).
3. The switching basis on the general layer: the augmented form with the flag, and whether the
   switch during a random wait is drawn jointly with the discount (exact: the stay weight at the
   rate `ω + λ`) or independently (exact only for fixed waits).

*Answered (14 December 2026; ruling 75).* 1: the predicate (form (i)), with the infimum over ℝ as
its instance. 3: the switch is drawn jointly with the wait (the weight at the rate ω + λ). Question
2 keeps its working defaults.

Choices to revisit:

* the basis acts on the AI players together (on the general layer: on the whole profile of the
  modeller's own movers), not on each AI player separately (ruling 63 (d));
* the switch happens during a step of the Round domain, after the planned action at the state;
* the minimum ranges over all policies of the model (all legal profiles), not over a domain of
  admissible ones.

## 9. The hedge against corruption

By ruling 74 (c) the switching basis is the framework's only model of the hedge against a robot
that turns adversarial ("evil") or stops acting ("defunct"). No other form of that hedge is
defined, and `Bases.lean` states none.

## 10. Lean names (`SafeAgents/Power/Axioms/Bases.lean`)

| Name | What |
|---|---|
| `RoundReference`, `RoundReference.IsPolicy` | a reference policy of every model; its legality |
| `RoundModel.withSwitch`, `.switchPolicy`, `.switchLaw` | the switch flag; switching behaviour |
| `RoundGACObject.planned`, `.passive`, `.switching` | the bases of C that are maps |
| `RoundGACObject.IsAdversarialOf`, `.IsSwitchEvilOf` | the adversarial bases, as named properties |
| `RoundGACObject.adversarialOver`, `.adversarialInf` | forms (ii) and (iii) of Section 4 |
| `ForBasisC`, `forBasisC_planned` | a reading of C for a basis |
| `RoundLBasis` with `.planned`, `.passive`, `.switching` | the bases of the aggregation in L |
| `RoundLPObject.ofLaw`, `.IsAdversarialOf`, `.IsSwitchEvilOf` | L of a statistic; adversarial L |
| `LPAtB`, `AxiomL1aB`, `AxiomL1bB` | the L readings with a basis as a parameter |
| `GACObject.passive`, `GACObject.IsAdversarialOf` | general layer: passive; adversarial |
| `switchStay`, `switchStay_none`, `switchStay_fixed_zero` | no switch during an instant event |
| `gacMinOver_le_profile_same` (`BasesMin.lean`) | the state-wise minimum is a lower bound |
| `not_gacMinOver_le_profile` (trial) | not with another profile on the left |
