# Axiomatics of the power metrics: work plan, axioms, findings, candidates (draft)

Status: a draft for the user's review (3 December 2026; revised with plan Version 3). Everything
here may change; nothing here is a decision, and no formula below is adopted. Plan: decision 16;
task 2.1 (the statements, as a trial of Stage 2) and task 3.8 (the proofs, Phase A of Stage 3).
Order of work (the user, 3 December 2026): **the axioms come first, candidate formulas later.** The
paper already states its setting and axioms; they are formalised from the paper directly, not
restated here. This note holds the work plan, the codes of axioms that are not in the paper, the
findings, and, last, the candidates.

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

## 1. Work plan (statements in Stage 2, proofs in Stage 3)

**Order of stages.** Nothing here starts before Stage 2 (plan Section 7.2). An earlier version of
this section let step A1 start "in its own types", on Mathlib only; that is withdrawn (plan Section
1.6). Steps A1 to A4 are parts (b) to (e) of the trial of plan task 2.1 (its part (a), the data, and
its part (f), the shape tests, are not steps of this table; Section 6 holds the specification of
each part): statements only, in `Trial/Power/`, reviewed by the user before Checkpoint 2. Steps A5
to A9 are Phase A of Stage 3: they prove the reviewed statements and do not reword them (plan rule
37). No formula is adopted as the metric (ruling 109). The paper is `main_text.tex` and
`appendix.tex` of the private copy.

**The Round domain (S-ADT)** (plan decision 16). The paper's setting under its coverage condition:
discrete time with steps of equal length; a state that everyone observes at each step (policies read
the state; within a step the players move simultaneously); many humans and one robot; finite and
acyclic, with terminal states; for each human h a set 𝒢_h of reach goals (sets of states) with
coverage (G1); human policies π_h(s, g_h), the robot's policy π_r. It is a class of event game forms
with their goal and policy data, not a model type beside the core: either a predicate on these, or
the paper's stochastic game form as a type built on the core's distributions, with an interpretation
map into them whose range is the domain. Step A1 writes both; the user left the choice to the
project (3 December 2026), which makes it at Checkpoint 2 by the criterion of question 13 of plan
Section 10.

No discount factor belongs to the domain (the user's ruling, 3 December 2026; recorded in Section
6.3): γ_h is a parameter that may or may not occur in a power metric, and it is neither a datum of a
model nor a parameter of the domain; the same holds for γ_r and for an occupation mass of one step.
"Steps of equal length" says only that time is discrete and every step counts alike; the models
carry no durations.

*Changed by the batch of the model design (10 December 2026; rulings 1, 2, 20, 27 and 38; Section
6.0).* A world model now gives every move the law of its duration, on the one time scale of the
project. In the Round domain the move that ends a round has the duration 1 and every sub-move
takes no time. Rates and factor functions remain the metric's and are no datum of a model.

| Step | Deliverable | Plan | Needs |
|---|---|---|---|
| A1 | The Round domain in both representations; the interpretation map into `EventGameForm` and the statement that it carries policy profiles and path laws over, at the level of the waypoint chain | task 2.1 (b) | the core (`Core/Dist`, `Core/Fin`); the data of task 2.1 (a) |
| A2 | The abstract objects, without formulas: GAC as a function of (model, profile, human, goal, state); IP, PP, TP, LP as functions of models (whether a level reads only the level below is an axiom, (I1), (P0), (T1), (L1), not part of the type) | task 2.1 (c) | A1 |
| A3 | The operations the axioms use, each with the statement that the domain is closed under it: adding an unreachable goal (I4); discounting all capabilities alike (I6, P5, T7, L4); transfers (I5, P6); adding an all-powerful human or a final state (P4, T4); prepending (T5); swapping (T6); independent products of game forms and policies with conjunction goals (I7, P8, T8, L5), in each reading named in Section 2 | task 2.1 (d) | A1, A2 |
| A4 | The 35 axioms as printed, (C1)–(C6), (I1)–(I7), (P0)–(P8), (T1)–(T8), (L1)–(L5), as predicates on the abstract objects and the domain; ambiguities named, each reading with its own code; Q1 to Q3 as named hypotheses; the statements of the first theorems (the GAC form from (C1)–(C6), necessity at the IP level, the (C3)/(I7) conflict) | task 2.1 (e) | A2, A3 |
|  | *Checkpoint 2: the user has reviewed A1 to A4; the representation of domains is fixed* |  |  |
| A5 | Necessity at the GAC level: Proposition 1 ((C1)–(C6) give the quasi-arithmetic form); the axioms of Section 2 that select f and F | task 3.8 (d) | A4 |
| A6 | Necessity at the levels above, in the order of the chain, IP, PP, TP, LP: the functional-equation steps on value profiles, without models (reductions to Q1–Q3, named hypotheses, rule 8a, stated in step A4, following the paper's appendix proofs); the realisation lemmas that carry them to the domain; at the IP level, the (C3)/(I7) impossibility as a theorem, with each reading of the product | task 3.8 (d) | A4, A5 |
| A7 | Independence: for each axiom a model of the others that violates it (over ℚ, lifted to every field) | task 3.8 (e) | A4 |
| A8 | Sufficiency of the forms A5 and A6 deliver, over K in log-free form, each axiom checked (rule 34); only now a formula is a metric | task 3.8 (f) | A5, A6 |
| A9 | G0: on trees with singleton goals, a narrower domain, the axioms restated for the count as an abstract object; its form derived (Section 3) | task 3.8 (g) | A6, A8 |

**What a domain changes** (plan decision 16). (a) For 𝒟 ⊆ 𝒟′, an axiom on 𝒟′ that quantifies only
universally over models implies the same axiom on 𝒟, if its operations do not lead out of 𝒟. A
characterisation carries over in neither direction: from one on 𝒟, an object on 𝒟′ is known only on
𝒟; and an object on 𝒟 that satisfies the axioms there need not extend to 𝒟′. Each of the steps G0 to
G6 (Section 3) therefore needs its own uniqueness proof and a compatibility axiom. (b) That an
operation does not lead out of the domain is a statement of step A3; where it fails, the axiom that
uses it holds only for the models whose image stays inside, which is a weaker axiom. (c) Necessity
needs realisation lemmas: the conclusion concerns only value profiles that models of the domain
realise, and the proof needs a set of them that is closed under the operation of its functional
equation.

Two points to check when A4 and A6 are stated. First: under coverage (G1) every state lies in some
goal of 𝒢_h, and in the paper's equation (1) a goal that contains the current state has GAC 1. So
every capability profile of a human that a state realises has an entry 1, and a profile λ·c with 0 <
λ < 1 is realised at no state: "discounting all capabilities alike" ((I6), (P5), (T7), (L4)) is then
not an operation on the models of this domain as it stands. The paper's proof of the IP proposition
solves its equations on [0, γ_h]^n without the zero vector (a reading of the appendix by hand, not
checked in Lean). Second, a conjecture: on trees with singleton goals (G0) the realised profiles are
more special still, so uniqueness may fail there even where it holds on S-ADT. (For the count of G0,
the axioms (CN0) to (CN5) leave one parameter `θ` free, `firstTheoremCountTree`;
`notes/phase-a-g-semimarkov.md`, Section 4.)

**Already decided, not questions** (plan decision 15 and the amendment to decision 7):

- Scalars: the generic field K wherever possible, ℝ only where necessary. The setting, the
  abstract objects, the operations and the axioms are stated over a linearly ordered field K
  (the continuity axioms (C5), (I2), (P2), (T2), (L2) in its order topology); sufficiency over K
  in log-free form with natural-number parameters, instantiated at ℝ; independence by
  counterexamples over ℚ, lifted to every field; necessity over ℝ, since in a non-Archimedean
  field the functional equations have further solutions. Algebraic steps (for example the
  selection of f and F by (CF), (CR), (CD) in Section 2) are stated over K. Logarithms appear only
  over ℝ.
- Q1–Q3 and other established theorems enter as named hypotheses (rule 8a). Since 24 December 2026
  Q1 for lotteries, Q2 for shifts and for scaling, and Q3 are proved (`quasiArithRepLottery_holds`,
  `invariantGeneratorShift_holds`, `invariantGeneratorScale_holds`, `additiveOuter_holds`,
  `SafeAgents/Axiomatics/ClassicalProofs*.lean`); the statements keep them as named arguments, and
  `SafeAgents/Power/Axioms/UncondQ3.lean` and `UncondQ2.lean` have five corollaries each, without Q3
  and without Q2. Q1 for sequences is proved since 25 December
  (`quasiArithRepSeq_holds`); `UncondQ1.lean` has the first theorem of each level without it.

**Decided already:** the order of the chain, GAC, IP, PP, TP, LP (the user); the location (plan
decision 17, Section 7.3): the domain and the operations in `Models/`, the abstract objects, the
axioms and the theorems in `Power/Axioms`, formulas in `Power/Metrics`.

**Decisions for the user before steps A1 and A3** (working defaults in brackets; the user approved
the plan on 3 December 2026 without changing them, so they stand until the user decides otherwise):

1. The readings of the product in (I7), (P8), (T8), (L5) to formalise [the synchronous product as
   printed, which is the one that fits discretised continuous time (Section 2), with two readings
   of the conjunction goal, "simultaneously in both goals" (as printed) and "each attained while
   relevant" (way out (e)); the undiscounted case as a weakening; the sequential composition
   only as a variant, since it does not fit; each with its own code]. Ruled by the user on 3
   December 2026: products are considered only for components with the same time horizon; the
   product is a partial operation (Section 6.4). Ruled on 11 December 2026 (ruling 47): the
   sequential composition is not an operation of the composition axioms at all, and the serial
   product is rejected; the product of the user's world model is the independent parallel
   evolution (plan task 2.19).
2. How much of the paper's prose becomes hypotheses: "goals are simple conjunctions",
   "non-interacting", "one-shot", "averaged over all possible goals" in (C1) [each a named
   predicate on models]. Ruled by the user on 4 December 2026 (ruling 22): axiom (C1) is
   formalised without its clause on averaging; the capability depends only on the probabilities
   of trajectories under π_r and π_H(g_h). The other three stay named predicates.

**Known points (all in the plan).** The necessity proofs rest on three representation
results, used as named hypotheses (Q1 to Q3, rule 8a); paper axiom (I7) fails for the paper's
equations (1) and (2) with γ_h < 1 under a synchronous product (question E2); (I7) and the other
composition axioms need a precise product of game forms; and (C1) to (C6) fix the GAC level only
up to f and F (on the Round domain exactly: `roundCapability_form_iff`). Section 2 has axioms that fix f and F.

## 2. Axioms not in the paper (codes, sources, status)

Codes keep their meaning; a modified axiom gets a new code. All entries below are proposals, with
hand derivations to be checked in Lean (steps A5 and A6); none is adopted.

**Axioms that select the GAC form f = id, F = γ · id** (the user asked for them, 3 December 2026).
Proved for models in rounds in `Trial/Power/RoundCapability.lean`; that each axiom is needed in
`Trial/Power/RoundCapabilityNeeded.lean`. Let "fail" be a terminal state outside g (GAC = 0 by
(C2)).

- **(CF) Failure scaling** (`AxiomCF`). Mixing the successor law with an independent probability 1 −
  p of "fail" multiplies GAC by p, whatever happens else. For p = 1 it contains (C4a).
- **(CR) Timing of risk** (`AxiomCR`). A risk of failure that comes one step earlier or later gives
  the same GAC: s → s₁ → (p: state of value x, 1 − p: fail) and s → (p: s₁′, 1 − p: fail), s₁′ →
  state of value x, have equal GAC.
- **(CD) Consistent delay** (`AxiomCD`). Deterministic s₀ → s₁ → s₂ with s₂ ∈ g and s₀′ → s₂:
  GAC(s₀) · GAC(s₂) = GAC(s₁) · GAC(s₀′), i.e. the second step of delay costs the same factor as the
  first.
- **(CDs) Sure step** (`AxiomCDs`). A sure step before a state multiplies GAC by a factor that
  depends neither on the state nor on the model.

**On the Round domain (C2a), (C3), (C6a), (CF) and (CDs) hold if and only if GAC(s) = E γ^τ for some
γ ∈ (0, 1)**, that is, GAC(s) = γ E GAC(s′) outside g ∪ T (`roundCapability_iff`). The same holds
with (CR) and (CD) in place of (CDs) (`roundCapability_iff_delays`), and if the other four hold,
(CDs) says the same as (CR) and (CD) together (`sureStep_iff_delays`). Neither (C1a) nor (C5a) is
asked for: both follow, and so does (C4a) (`roundCapability_rest`). So no axiom says that GAC is
continuous in the chances or that a better state is worth more.

*Proof in short.* Let γ be the GAC one sure step before the goal. By (CF) a chance q of the goal in
the next step is worth qγ, so every law on these numbers and 1 is the law of the next GAC in some
model. By (C6a) the part that two laws have in common can be replaced by "fail" without changing
whether they are equally good (`RoundCap.cancel`). With (CF) this says: the weight r at the number x
is worth as much as the weight r x at 1 and r (1 − x) at 0. So each law is worth γ times its mean
(`RoundCap.mean`). That γ is not negative comes from (C2a): if two sure steps had values of opposite
signs, some law that can reach the goal would be worth as much as "fail" (`RoundCap.same_sign`).

*Each axiom is needed.* For each one there is a capability that meets all others:

| without | capability | theorem |
|---|---|---|
| (C2a) | 1 in the goal, 0 elsewhere | `reach_needed` |
| (C3) | the chance to reach the goal, however late | `goal_needed` |
| (C6a) | `(a + b)/2 − min(a, b)/8`, `a` the chance that the next state is in g, `b` the mean of the next GAC outside g | `independence_needed` |
| (CF) | the square of the mean of `√GAC(s′)/2` | `fail_needed` |
| (CR) | the mean of `min(2 GAC(s′)², GAC(s′))/2` | `risk_needed` |
| (CD) | the last round before the goal costs the factor 1/2, each earlier round the factor 1/4 | `delay_needed` |

The examples for (CR) and (CD) also show that (CDs) is needed.

*Without consistent delay* (`Trial/Power/RoundCapabilityDelay.lean`). Let (CN) say that no GAC is
negative (`AxiomCN`). On the Round domain (C2a), (C3), (C6a), (CF), (CR) and (CN) hold if and only
if there are numbers γ and β with 0 < γ < 1 and 0 < β ≤ 1 such that GAC is 1 in g, 0 at an end
outside g, and at all other states

    GAC(s) = γ P(s′ ∈ g) + β E[GAC(s′) 1(s′ ∉ g)]

(`roundCapability_lag_iff`). That is, GAC(s) = E[γ β^(τ − 1)] = (γ/β) E β^τ at every state s outside
g (`lagCap_eq`), where β^τ is 0 if g is not reached: the round that reaches g costs the factor γ and
each round before it the factor β. (CD) holds exactly if β = γ (`lagCap_axiomCD_iff`). Without (CN)
negative values are left, too: if one takes such a GAC with the other sign outside g, (C2a), (C3),
(C6a), (CF) and (CR) still hold (`turned_lag`, `sign_needed`). With (CD) the sign follows from the
other axioms. For γ ≤ β < 1 a weight of this form for a delay is called quasi-hyperbolic discounting
in economics ([Laibson 1997](https://doi.org/10.1162/003355397555253)). [Montiel Olea and Strzalecki
2014](https://doi.org/10.1093/qje/qju017) have axioms for it on streams of consumption.

Source note: (CD) is in the paper's source as a commented-out axiom (C7), "Consistent Delay
Discounting", with the same content in ratio form.

**Their readings in time** (ruling 101, 17 December 2026; for review; definitions in
`SafeAgents/Power/Axioms/LevelCSelectionForms.lean` and `Trial/Power/LevelCSelection.lean`,
specification `notes/phase-a-level-c-selection.md`), on the timed part of the SemiMarkov domain and
on the Tick domain, where the level C gives `f(C) = E a^(τ_g − t)`: **(CD-t)** (`AxiomCDtSM`,
`AxiomCDtTick`), a sure wait of duration `d` before a state multiplies the capability by a factor
`φ(d)`; **(CF-t)** (`AxiomCFtSM`, `AxiomCFtTick`), an independent risk `1 − p` of failure at the
start multiplies it by `p`; **(CR-t)** (`AxiomCRtSM`, `AxiomCRtTick`), a risk at the end of a sure
wait or at its start gives the same capability. Proved with the steps of (C4-t) and (C5a) read at
the end of the event (read at the start, no object meets the level C, and the same claims hold
emptily): on the SemiMarkov domain (CD-t) gives `f` a power (`SMGACPowForm`;
`smFirstTheoremGACPowEnd`), and on both domains (CF-t) gives `f = id` (`smFirstTheoremGACIdEnd`,
`tickFirstTheoremGACIdEnd`); on the Tick domain (CD-t) does not select the power form, by a
log-periodic counter-model (`not_tickFirstTheoremGACPowEnd`; the first statement of this,
`FindingCDtTickNotPow`, reads the steps at the start and is false, `not_findingCDtTickNotPow`);
(CR-t) follows from the level C (`findingCRtSMEnd`, `findingCRtTickEnd`), though not from (C1c)
alone [by hand]. Ruling 104: on the Tick domain **(CD-tr)** (`AxiomCDtrTick`), a wait of one unit
with probability `q`, else none, independent of the rest, multiplies the capability by a factor
`φ(q)`; it gives the power form (`tickFirstTheoremGACPowRandEnd`) and, under (C1c), (CD-t)
(`findingCDtrCDtTick`), which is weaker there; both stay as candidates.

**Can (CF) be replaced by multiplicativity over independent success factors?** (the user's
question, 3 December 2026; notes, not checked.)

- *Across games* (the GAC analogue of (I7)): for an independent product of two games and the
  conjunction g¹ × g², demand GAC = GAC¹ · GAC². This fails for the paper's GAC with γ < 1: in a
  one-shot product the conjunction is reached in one step, GAC = γ p₁ p₂, while
  GAC¹ · GAC² = γ² p₁ p₂; in general the conjunction is discounted by the later of the two hitting
  times, the product by their sum. This is the GAC-level form of question E2, so this version
  cannot select the paper's form.
- *Within one step* (independent factors of one transition): with G(p) the GAC of a one-step lottery
  that reaches g with probability p, demand G(p q) G(1) = G(p) G(q) (`AxiomCM`). With H = G/G(1)
  this is H(p q) = H(p) H(q), H(1) = 1; with (C5) (monotone, continuous) H(p) = p^σ for some σ > 0
  (Cauchy's multiplicative equation; it needs continuity, so over ℝ). It does not fix σ, and this
  stays so over several steps. *Proved on the Round domain*
  (`Trial/Power/RoundCapabilityForms.lean`): **(C1a) to (C6a), (CM) and (CDs) hold if and only if
  GAC(s) = (E κ^τ)^σ for some κ ∈ (0, 1) and σ > 0** (`roundCapability_factors_iff`), and the same
  with (CR) and (CD) in place of (CDs) (`roundCapability_factors_iff_delays`). These capabilities
  also meet a stronger demand, (CFs) (`AxiomCFs`): a risk of failure costs a factor χ(p), whatever
  happens else. (CF) asks for χ(p) = p in addition, and this leaves σ = 1.
- *The user's conjecture (3 December 2026):* the higher-level axioms, (I7) and its analogues (P8),
  (T8), (L5), may enforce σ = 1, so that within-step multiplicativity suffices at the GAC level.
  They cannot, and at the higher levels nothing depends on it: the power ζ of (E κ^τ)^σ is the power
  σζ of E κ^τ, in every model (`powerCap_rpow`). So the sum ∑ GAC^ζ over the goals with σ and ζ is
  the same number as the one with 1 and σζ, and no axiom that speaks only of IP, P, T or L can tell
  the two apart. In this sense σ = 1 is a normalisation (GAC is read as a probability), and
  within-step multiplicativity suffices for the levels above as long as ζ is open.
- *Consequence (the user, 3 December 2026):* (I7) on one-shot products then forces G(1) = 1
  (it needs G(1)^ζ = G(1)^(2ζ), and G(1) > 0). G(1) is the GAC one step before a sure success,
  i.e. the per-step discount γ_h, so this is γ_h = 1, which contradicts (C3) ("goals can become
  irrelevant over time"). This sharpens question E2 into an inconsistency of (I7) with (C3) on
  one-shot products (computed ignoring goals that contain the current state; to be checked).
  Ways out: (a) drop the strict part of (C3), and model goals that become irrelevant explicitly,
  for example by a terminal hazard (plan decision 11, question C25); (b) restrict (I7) and its
  analogues to undiscounted capabilities; (c) compose games sequentially instead of
  synchronously, so that hitting times add and discount factors multiply exactly. (c) fits
  trajectory goals, whose conjunction across a sequential composition is a concatenation; to be
  checked.
- *To become an impossibility theorem* (the user, 3 December 2026): no GAC/IP pair satisfies
  (C1)–(C6) with the strict part of (C3), within-step multiplicativity and (I1)–(I7) on one-shot
  synchronous products (exact hypotheses to be fixed when it is stated). Stated and proved since
  (`SafeAgents/Power/Axioms/Conflicts.lean`), with (I7) for one-shot products only, (I7o):
  `ConflictC3I7` on the Round domain, where it already follows from coverage without the strict part
  of (C3) (`ConflictI7Coverage`), and `conflictC3I7Absorbing` on its part with absorbing goals,
  given Q1 for sequences.
- *The user's working view* (a view that guides the search, not a choice of axioms; ruling 46): (C3)
  is more important than (I7). Reason given: when γ_h^ζ > γ_r, the robot has an incentive to commit
  to everything at time zero and to cease to be flexible (an argument to be made precise; it relates
  to the commitment results of the paper and the dynamic-consistency note). Keeping (C3) need not
  lose all of (I7): a weakened (I7) under option (b) or (c) above may still fix F = λ ld at the IP
  level. *Examined* (10 December 2026, rulings 44 and 46; private report on weaker forms, checked
  independently): (I7) with a component in which nothing moves fixes F = λ ld(·/f(1)) for every f
  and leaves f free (`normative-parameters.md`, N17); the undiscounted form of option (b), with
  persistent goals, gives (2) at γ_h = 1, where the strict part of (C3) fails; one length corrected
  by the delay gives (2) up to the constants of row N18, on models whose goals are sets of terminal
  states. Each is an axiom of its own; when the full (I7) holds in the limit γ_h → 1 is plan task
  3.11. Option (c), the sequential composition, is ruled out (ruling 47, 11 December 2026):
  attaching a model at the terminal states of another replaces the boundary data of a truncated
  model by a finer description of the same future, which is the subject of the truncation and
  refinement axioms; the form that the private review had derived from it, and a form for the
  *serial product* of notes of the replaced session (the human chooses which component moves, the
  other waits), are removed. So in the paper's discrete models none of the composition forms
  examined (static component, replication, one length, ordinal, undiscounted) fixes f on a domain of
  (G1) models with γ_h < 1; with them, f is fixed there only by the delay forms of (I6); whether
  another weakening of (I7) on the discrete models fixes f is not examined. *Examined after ruling
  47* (11 December 2026; private review of weaker forms, Section 2.10; by hand, checked by
  computation, and checked independently the same day, with its corrections applied), on the
  *independent parallel evolution* of the user's world model (two models side by side on one time
  axis, a race between their events): (I7) fails there for every rate above 0; with a component
  decided at once (one event of duration 0, then static: a static component with a random state)
  capabilities multiply exactly, and with the first claim of Proposition 2 this form forces (2) on
  (G1) models, λ and ζ left, without a delay axiom; way out (e) below does the same on the parallel
  evolution if that claim applies also to the product with its conjunctions. The synchronous product
  is that evolution sampled at common ticks, under product policies; the sampling keeps (I7) failing
  and loses the component decided at once.
- *Way out (d): γ_h may depend on the game* (the user's idea, 3 December 2026; first look, not
  checked). Weaken the axioms so that γ_h = γ_h(Γ), with γ_h(Γ¹ × Γ²) = γ_h(Γ¹) γ_h(Γ²).
  - Where the weakening sits: (C4) and (C5) give, for a fixed game, a recursion function Φ with
    γ_h := Φ(δ₁) (appendix of the paper). The axioms do not say whether Φ is one function for
    all games or one per game. (d) is the reading "one per game", so it is a choice of quantifier
    order, plus the multiplicativity of γ_h under products as a new axiom (code to be given).
  - One-shot synchronous products: GAC(g¹ × g²) = γ_h(Γ¹ × Γ²) p₁ p₂ = GAC¹ · GAC², so the conflict
    of the impossibility above disappears there, and (C3) holds in each game.
  - Multi-step products: the conjunction is discounted at the later hitting time,
    (γ₁γ₂)^max(T₁,T₂), against γ₁^T₁ γ₂^T₂ for the product; equal only if T₁ = T₂. Reasons 2 and 3
    of question E2 (absorbing goals, product of goal-conditioned policies) are untouched. So (d)
    alone rescues (I7) on one-shot products only. That matches (T8) and (L5), which the paper
    states for one-shot games; (I7) and (P8) would need the same restriction, or (d) combined
    with (c).
  - Open: which γ_h(Γ) are admissible. Multiplicativity under products suggests γ_h(Γ) = exp(−c ·
    d(Γ)) with d additive under products (for example d = ln of the number of states, giving γ_h =
    |S|^(−c)); but a game's factorisation is not unique, and γ_h should not change under
    relabelling, and presumably not under adding unreachable states, which would rule out a plain
    state count. Also open: whether a game-dependent γ_h clashes with (C1) (GAC depends only on the
    probabilities of trajectories), and what it does to the comparison of γ_h^ζ with γ_r in the
    early-commitment argument.
- *Which product fits a discrete game as the discretisation of a continuous one* (the user's
  question, 3 December 2026; hand derivation, not checked). Two non-interacting components run in
  parallel on one clock. In continuous time their joint generator is Q = Q¹ ⊗ I + I ⊗ Q², and the
  two terms commute, so exp(Q δt) = exp(Q¹ δt) ⊗ exp(Q² δt) *exactly*, for every step length δt
  (with product policies held over the step). The synchronous product with a common step length,
  as printed in (I7), is therefore the discretisation of the continuous product; the sequential
  composition (option (c)) is not, since it runs the components one after the other and doubles
  the elapsed time; an interleaving product (one component moves per event) is the event-level
  view of the same continuous product (the independent parallel evolution of ruling 47, in which a
  race decides which component moves; sampled at common ticks under product policies it gives the
  synchronous product). Consequence: the failure of (I7) (question E2) is not an
  artefact of discretisation. With per-unit-time discounting γ = e^(−κ δt) and absorbing goals,
  the conjunction "both in their goals" is discounted at e^(−κ max(T₁, T₂)) and the product at
  e^(−κ (T₁ + T₂)) in continuous time too.
- *Way out (e): discounting as the hazard that a goal becomes irrelevant* (follows from the previous
  point and from the reason that (C3) gives, "goals can become irrelevant over time"; hand
  derivation, not checked). Let goal gᵢ stay relevant for a time Rᵢ, independent of everything,
  geometric with P(Rᵢ > t) = γᵢ^t (exponential, rate κᵢ, in continuous time). Then
  GACᵢ = P(Tᵢ < Rᵢ) = E γᵢ^Tᵢ, the paper's discounted reach probability. Read the conjunction of
  (I7) as "g¹ is attained while it is relevant, and g² is attained while it is relevant", not
  necessarily at the same time. For independent components and product policies, P(T₁ < R₁,
  T₂ < R₂) = E[γ₁^T₁ γ₂^T₂] = E γ₁^T₁ · E γ₂^T₂ = GAC¹ · GAC², exactly, in every number of steps,
  with γᵢ < 1, so (C3) holds. Then Σ_{g¹,g²} (GAC¹ GAC²)^ζ factorises and (I7) holds for IP = λ ld Σ
  GAC^ζ. This removes reasons 1 and 2 of question E2 (the discount and the simultaneity); reason 3
  (the human's policy for the conjunction is the product of the component policies) becomes an
  explicit hypothesis or a policy axiom. What it implies:
  - the conjunction is not a set of states of the product but an event on trajectories (a reach
    goal of the product with a flag per part, pending, attained or expired, and an expiry clock of
    rate ω per pending part, read without discounting; or a goal on time-stamped history prefixes,
    attained at τ₁ + τ₂, plan decision 10; attainment flags alone give the capability E e^(−ω
    max(τ₁, τ₂)) of the parallel evolution), so (I7) leaves the class of reach goals, which fits the
    trajectory goals of G0;
  - its GAC does not satisfy the paper's recursion with one γ: the factor per step is γ₁γ₂ while
    both are pending and γᵢ once one is attained, so the recursion's Φ depends on the goal and
    its progress; that is the precise form of the user's way out (d), with γ attached to goals
    (γ of a conjunction = product of the γᵢ, i.e. the hazards add) rather than to games;
  - (C1)–(C6) are to be restated for goals with their own hazard; whether (CF), (CR), (CD) and
    the IP-level characterisation survive is to be checked.

**(I7-Z) and (I7-S) for relevant humans** (15 December 2026; proposed, for review under rule 37;
`notes/phase-a-gac-ip.md`, Sections 7 and 12). On the general layer the separable form covers
every mover, while `coverageDomain` asks coverage only of relevant humans and the product record
makes a human relevant at a pair only where it is relevant in both components; with (I7-Z) or
(I7-S) as stated, the separable form then gives `F 0 = F(k f(1)) + F 0` for every `k`, so
`FirstTheoremIPZ` holds emptily (proved: `firstTheoremIPZ`, `Trial/Power/Axioms/Counters.lean`).

- **(I7-Zr) (I7-Z) for relevant humans.** (I7-Z) on the parallel evolution, asked only where `h`
  is relevant at `x₁` in the first component and `μ h` at `r` in the second, as the SemiMarkov
  reading `AxiomI7ZSM` asks `h ∈ σ₁.humans`. Lean: `AxiomI7ZGenRel`
  (`Trial/Power/Axioms/Parallel.lean`).
- **(I7-Sr) (I7-S) for relevant humans.** (I7-S) on the general layer, with the same restriction
  at `x₁` and `x₂`. Lean: `AxiomI7SGenRel`.

Both enter `FirstTheoremIPZRel`, whose conclusion is formula (2) for relevant humans
(`IPPaperFormGenRel`). It is proved, like its repair with the laws of the record in the domain,
`FirstTheoremIPZRelRec`, but both hold emptily: for the paper's capability the separable form
excludes (I7-Zr) and (I7-Sr) (`FindingIPZRelEmpty`, `FindingIPZRelRecEmpty`,
`Trial/Power/Axioms/FirstIPVerdictZEmpty.lean`, 25 December 2026). Three further restrictions give a
theorem with content, `FirstTheoremIPZFaithful`, proved (`firstTheoremIPZFaithful`,
`FirstIPVerdictZMain.lean`) and met by the paper's individual power (`FirstIPVerdictZSat.lean`):

- **(I7-Zf), (I7-Sf)**: (I7-Zr) and (I7-Sr) only for components that the product represents
  faithfully (`ParFaithful`): own movers matched with own movers, no wait inside an event, a
  waypoint move at the end of every play. Lean: `AxiomI7ZGenFaithful`, `AxiomI7SGenFaithful`
  (`FirstIPVerdictZFaithful.lean`).
- **(I6-Dr)**: (I6-D) for relevant humans only. Lean: `AxiomI6DGenRel`.
- The domain `coverageExactDomain`: the laws of the record, and cut clocks that state their true
  survival probability (`EventGameForm.ExactWaits`).

**Axioms on IP without goals** (the user, 3 December 2026; first round on 25 December 2026, ruling
121: `notes/goal-free.md`). At some point, a further set of axioms that states properties of IP directly, as a function of the game form, the human's policy
model and the state, without reference to goals. Purpose: to check which of them distinguish the
power metrics from metrics based on channel capacity, in particular `KlyubinEmpowerment` (the
maximal mutual information between a human's actions and later states; always called so, never
just "empowerment"). The paper's Proposition 3 (`prop:klyubin`) relates the two in a special case
(singleton goals on terminal states, ζ = 1, a fully rational human: IP ≥ KlyubinEmpowerment; for
ζ ≥ 1 a bound on an entropy-regularised version) and notes that the inequality breaks for a
boundedly rational human. Candidates for distinguishing axioms (to be listed then): dependence on
the human's policy model (bounded rationality), behaviour under adding uncontrollable noise
(with ζ > 1 it lowers IP), and invariance under splitting a state.

## 3. Path of generalisation

**Bridge step G0 (inside S-ADT): goal sets → trajectory goals, from the same axioms.** Restrict
S-ADT to tree-shaped game forms with singleton goals, 𝒢_h = {{s′} : s′ ∈ S}; this is a narrower
domain (plan decision 16). On a tree, reaching {s′} from s means following the unique path from s to
s′, so a singleton goal is a trajectory goal (the path; the empty sequence is the goal {s}, with GAC
= 1), and singletons off the subtree of s have GAC = 0, which (I4) makes irrelevant. Order: first
the axioms of the GAC and IP levels, restricted to this class, are restated as axioms on one
abstract object, the count V_h (a function of models and states, with IP_h = ld V_h as its
definition up to the scale); then its form is derived from them, with the hypothesis that h's policy
for the goal {s′} aims at the next state on the path (the stepwise hypothesis of plan Section 5.6).
If the selected forms are the paper's, the outcome should be candidate N2 (Section 5); that is a
check, not the starting point. The trajectory form has one level of aggregation less: GAC and IP
merge into the count, and there is no goal set.

**Then the trajectory form is generalised, one kind of data at a time** (the user,
3 December 2026). Each step adds data and must satisfy a *compatibility axiom*: restricted to the
previous setting, the new formula is the previous one. A step may replace axioms of the previous
setting (for example a symmetry by a consistent weighting). If no formula is compatible, the
earlier step is revisited.

| Step | What changes | Axioms likely affected | Notes |
|---|---|---|---|
| G1 trees → acyclic graphs | a state no longer determines its history | REC (recursive computability); which events enter a goal's sequence (question B4) | trajectory goals are sequences of waypoints, not states |
| G2 weights on states | w = Ψ/p₀ in finite models | the symmetry among goals (from (I1)) replaced by invariance under splitting into micro-states | the note's (W1), (W2) |
| G3 unequal step lengths | durations δt per step; discounting per unit time | (I6)-type delay invariance; the levels above (T5)–(T7) | merging consecutive steps; see Section 4 |
| G4 partial observability | information maps; policies read information states | (C1), the recursion | the human model π_h(b_h(x), g_h) |
| G5 events in continuous time | the event game form; several robots | everything about steps | the measurable layer |
| G6 weights on humans and on actions | weights w_h; action weights | (P1) anonymity | candidates from the user's draft (private) |

The steps G0 to G6 are specified in `notes/phase-a-g-semimarkov.md`; the table of its Section 1
gives the status of each in Lean. The order of G2 and G3 is open. **The general goal-set version**
(IP over an arbitrary 𝒢_h with
(G1)) is generalised afterwards, once the trajectory form works; it keeps the goal level.

## 4. Operations needed beyond the paper (to be made precise when their step comes)

1. Splitting a state into micro-states with the same future, nature spreading by weight (G2).
2. Merging two consecutive steps (G3). Open: whether the merged step's successors are the states
   s″ (two-step goals then lose their intermediate state, and the merged reach probabilities are
   not determined by the unmerged ones) or the pairs (s′, s″) (exact).
3. Inserting an event that h does not aim at (G1 and G5; question B4).
4. A product of game forms that is exact for the composition axioms (all levels; question E2).

## 5. Candidates (test objects, after the axioms of their level; rows of the verdict matrix)

**The paper's forms** (what its propositions give, and its pragmatic choices).

| Level | Axioms | What the paper's proposition gives |
|---|---|---|
| GAC_h^g(s) | (C1)–(C6) | a quasi-arithmetic recursion 1[s ∈ g] + 1[s ∉ g ∪ T] F(E f(GAC(s′))); the form f = id, F = γ_h · id is a *pragmatic choice*, not derived |
| IP_h(s) | (I1)–(I7) | (I1)–(I4): separable, F(Σ_g f(GAC)); with (I5): f strictly convex; with (I6): f(x) = α x^ζ, ζ > 1; with (I7): IP_h = λ ld Σ_g GAC^ζ |
| PP(s) | (P0)–(P8) | separable; f(x) = −α 2^(−ξx); PP = −λ ld Σ_h 2^(−ξ IP_h) |
| TP(s_≥t) | (T1)–(T8) | three forms; the paper picks −λ ld Σ_u γ_r^(u−t) 2^(−η PP(s_u)), η > 0 |
| LP(s) | (L1)–(L5) | three forms; the paper picks −λ ld E 2^(−ρ TP), ρ > 0 |

The rows say what the propositions of the paper state. In two readings of the trial Lean refutes
them on the Round domain: (I1a) to (I6a) do not give the separable form (`FindingIPLexCounter`),
and, given Q1 for sequences, the readings of (T1) to (T8) in `FirstTheoremTRound` leave a further
form (`not_firstTheoremTRound`). The corrected theorems are in `notes/phase-a-gac-ip.md` and
`notes/phase-a-ptl-findings.md`.

**Formulas for the generalisations.**

| Id | Form | Step | Source |
|---|---|---|---|
| N2 | V(s) = 1 + 1[s ∉ T] γ_h^ζ Σ_{s′} q(s, s′)^ζ V(s′) | G0 | trajectory-power note, eq. (2) |
| N2-w | as N2 with w(s′)^(1−ζ) q(s, s′)^ζ | G2 | trajectory-power note, kernel K |
| D-t, D-w, D-dir, D-a | time-weighted, weight, Dirichlet and weighted-action variants | G3, G2, G6 | the user's draft (private storage) |

Questions already raised (to become verdicts): whether REC forces every event to be a step (B4);
inserting a zero-duration deterministic event under absolute weights; whether D-t agrees with N2 at
unit step length; the exponent of w in D-a. Answered since, in `notes/phase-a-g-semimarkov.md`: B4
for the count of goals as states (Section 5.1), the inserted event for D-t with unit weights and
the agreement at unit step length (Section 5.3), the exponent on the kernel of one contribution
(Section 5.6).

## 6. Specifications of the parts of plan task 2.1 (plan rule 35)

Each part is a step under the protocol of plan Section 8.7: its specification is written here before
its first Lean file, and a paragraph "Result" is added when the step closes.

### 6.0 After the batch of the model design (10 December 2026)

Sections 6.1 to 6.4 are the specifications of 3 December 2026 and their results; they are kept as
written. The batch of `notes/model-design.md` (its Section 10.4, steps 2 to 8) has since replaced
the types on which parts (a) to (d) were built. The specification of the four parts is now
Section 8 of that note, and where the two differ, that note holds. This section says what
changed.

**What changed under all four parts.**

- *Time.* An event game form has no rate. Every move has the law of its duration (`hold`), and
  the machinery takes a weight for every move, which is the metric's (rulings 1, 2, 20, 27). No
  model has a time unit; durations are non-negative numbers on one scale (ruling 38).
- *Behaviour.* What the modeller believes about the other players is a joint policy, which reads
  the tuple of their information states and may be correlated (rulings 4, 12, 17). Profiles
  remain for the modeller's own policy.
- *The data.* `PowerData` is gone. Three records replace it: the world model (`WorldModel`: the
  form and a weight Ψ on the states), goal sets with volume (`GoalSet`), and the modeller's
  record of the other players (`HumanModel`: the own movers, the humans who count at each
  state, their goal sets, the believed joint policy for each aim and the one when no goal is
  conditioned on). The goal-averaging measure has no successor (ruling 3); the weight on the
  states per human is replaced by Ψ and the volumes.

**Part by part.**

| Part | Then (Sections 6.1 to 6.4) | Now | Where |
|---|---|---|---|
| (a) | `PowerData` with `WF`, `Flat`, `AvgReadsInfo`; `GoalPolicy.aimVia`; the toy data | `WorldModel`, `GoalSet`, `HumanModel` with their laws; the flat case is `Unweighted`; the toy data are a record, `Toy.humanModel`, with its laws proved | `SafeAgents/Models/World.lean`, `GoalSets.lean`, `Humans.lean`; `Trial/Power/Data.lean`; model design, Sections 4 to 6 |
| (a) | `Profile.IsPolicyFor`, `LandingBound`, `FinDist.uniformOn` | unchanged in content; `uniformOn` is no longer used | `Trial/Power/Data.lean` |
| (b) | `RoundModel` with a policy for each human and goal; `toGame` with the arguments `factor` and `mass`; `toPowerData`; `IsRound G D r stage` | `RoundModel` with the humans' believed joint laws and a weight on the states; `toGame` without those arguments, a round has the duration 1; `toWorld`, `toHumanModel`; `IsRound W H r humans stage` with new clauses (who counts, listed goal sets, time) | `SafeAgents/Models/Round.lean`; model design, Sections 3.3, 8.2, 8.3 |
| (c) | twelve objects on a form with `PowerData`, with profiles and an aiming map | twelve objects on a world model with a record, each with a discount rule of the metric (`DiscountRule`); `GACObjectAt` for models with blind spots; four objects per human for the other orders of aggregation | `SafeAgents/Power/Axioms/Objects.lean`; model design, Sections 8.1, 6.7 |
| (d) | operations on `RoundModel` with policies per human; `PowerData.addGoal`, `PowerData.prod` | the same operations with joint laws; `HumanModel.addGoal`, `HumanModel.prod`, `WorldModel.syncProd` | `SafeAgents/Models/Domains/Operations.lean`; model design, Section 8.4 |

**Statements.** Proved in the library since the batch: the laws of the record of the image
(`toHumanModel_wf`, given that the interpreted joint laws are probabilities at the draws); that
the sub-moves of the image take no time; `addGoal_wf`; `addHuman_stepLaw`; `IsRound.addGoal`,
adding a reach goal does not lead out of the Round domain as a predicate; and, after ruling 39,
`IsRound.prod`, the product along a matching does not lead out of it either. Proved in Phase A, and
without proof at the time of the batch: `toGame_wf`, `toGame_waypointBeforeEnd`,
`toGame_nextWaypointAt`, `toGame_isRound` and `probAtDraws_of_isJoint`
(`SafeAgents/Models/RoundImage.lean`), `addHuman_wf`, `prod_wf` and `prod_stepLaw`
(`SafeAgents/Models/Domains/Operations.lean`). The independence of the waypoint chain,
`IsRound.ProdNextWaypointAt`, is false over a semiring that is not commutative
(`IsRound.not_prodNextWaypointAt`, `Trial/Power/Operations.lean`) and proved over a commutative one
(`IsRound.prod_nextWaypointAt_comm`, `SafeAgents/Models/Domains/OperationsProd.lean`).

**A finding on the product (part (d)), and its repair.** The product of two members of the Round
domain as a predicate, as the batch first defined it, need not be a member. The signature of
that product had pairs of movers, also pairs that never move, such as a human of one component
with the robot of the other; the clause `hidden` fails for such a pair once a human's
information state records its own sub-move, which the image `toGame` now does so that
correlated joint laws can be written move by move. It was proved for an example in the trial
as it stood then. The product of two models of the Round domain as a type is not affected. The
repairs, with a recommendation, are item 21 of Section 11.1 of the model design. The user
decided (ruling 39, 10 December 2026): the product is formed along a matching of the movers,
the robot with the robot and the humans in their listed order. The trial has this product
since that day, and for it the product of two members is proved to be a member (`IsRound.prod`;
model design, Section 8.4). For step A4: the axioms about products, (I7), (P8), (T8) and (L5),
can now be stated on the predicate as well as on the type.

**What this means for the steps A1 to A4.** A1 to A3 are in the library on the new types. A4,
the 35 axioms as predicates (part (e)), followed on the new types (`SafeAgents/Power/Axioms/C.lean`,
`I.lean`, `P.lean`, `T.lean`, `L.lean`); in addition to what Section 6.3 says, each general object
takes the metric's discount rule.

### 6.1 Part (a): the data that the power metrics read (3 December 2026)

*Kept as written on 3 December 2026; the types have changed since (Section 6.0).*

Written before any Lean file of the part. The part needs no decision that the plan does not contain:
the points on which the plan has a working default (questions B5 and C1) are taken with that
default, and for the points it leaves open (question B4) the general form is taken, which commits to
no answer.

**What the step delivers.**

1. One file, `Trial/Power/Data.lean`, in the Lake library `Trial`. It imports
   `SafeAgents.Power.Metrics` and nothing else. It contains data, laws on the data as named
   predicates, and a few statements about them; it contains no metric and no formula of a metric
   (plan decision 16). Scalars are generic: a law that needs an order asks for an ordered semiring,
   and only the uniform distribution asks for a field.

2. The data for the toy model of task 1.8, over ℚ, with their laws stated.

3. A report in the file's header and in `HANDOVER.md`: what the core did not have, and every awkward
   spot.

**Existing declarations it builds on, unchanged** (all in the main library).

- `Meaning X`: the meaning of a goal label, a reach goal (a set of states, attained at the first
  waypoint in it) or a waypoint-sequence goal (a list of cells). These are the two kinds of goal of
  plan task 2.1 (a).
- `GoalSpec Γ X K`: the meaning map and the goal weight, a general function into K, on a label type
  Γ that is fixed before the state type (plan L6).
- `GoalPolicy S Γ K`: one profile per goal label, of which only the part of the human in question is
  read; and `AimPolicy S X K`: one profile per target cell (question B5).
- `Profile S K` with `Profile.IsPolicy`; `EventGameForm` with `EventGameForm.WF`; the weighted lists
  `FinDist` with `FinDist.ofFn`, `FinDist.IsProb`, `FinDist.Charges` and `FinDist.toFinsupp`.

**New declarations.**

| Declaration | Content | Existing declarations considered |
|---|---|---|
| `PowerData S Γ X K` | the data beside the game form, as one record: `humans`, the list of the players whose power is measured; `ai`, the AI players; `goals`, the list of goal labels 𝒢_h of each human; `spec`, the meaning map and the goal weights; `avg`, the goal-averaging measure of each human at each state; `stateWeight`, the weight w of each human on the states; `pol`, the goal-conditioned policies | none bundles them; part (b) needs "event game forms with their goal and policy data" as the models of a domain, so a record is needed. Its fields reuse `GoalSpec`, `GoalPolicy` and `FinDist` |
| `PowerData.WF` | the laws on the data: no repetition in the lists; humans and AI players are movers of kind `player`, and no human is an AI player; goal weights and state weights are not negative; the goal-averaging measure is a probability that charges labels of 𝒢_h only; of the goal-conditioned policy of a listed label, the part of the human who holds the goal is legal (`Profile.IsPolicyFor`; corrected in part (b), see the result of Section 6.2) | `EventGameForm.WF` is the model for the form (a structure of named clauses); it says nothing about goals |
| `PowerData.Flat` | the flat case: weight 1 for every listed label, the uniform goal-averaging measure on 𝒢_h, and state weight 1 | none |
| `FinDist.uniformOn` | the weighted list that gives each entry of a list the weight 1/n, n the length of the list; with the statement that it is a probability on a non-empty list over an ordered field | `FinDist.ofFn`, on which it is built; the core has no uniform distribution |
| `EventGameForm.LandingBound` | Assumption A of the trajectory-power note for a weight w on the states: at every charged draw of a waypoint move and for every action of its menu, the landing kernel gives no state more than its weight | the clauses of `EventGameForm.WF`, which have the same shape (laws on charged draws, L7) but no weight |
| `PowerData.AvgReadsInfo` | the goal-averaging measure of a human reads the state only through that human's information map | none; it is the condition of L11 ("a state-dependent rule is a profile only if it depends on the state through the information map") for the average of goal-conditioned policies |
| `GoalPolicy.aimVia` | the aiming map that a goal-conditioned policy induces when a map sends each target cell to a goal label | `AimPolicy`, whose documentation comment describes this map in words |

**Statements** (proved where the proof is short; otherwise `sorry`, which `Trial/`
allows).

- `FinDist.uniformOn` is a probability on a non-empty list.
- Under `EventGameForm.WF`, `LandingBound` holds for the weight 1 on every state. This is the flat
  case, in which Assumption A says nothing.
- The data for the toy model satisfy `PowerData.WF`, `PowerData.Flat` and
  `PowerData.AvgReadsInfo`.

**Choices of representation, each with its reason.**

- *One label type for all humans*, with a list of labels per human. The core has one action type for
  all movers and a menu per label (L3); goal labels follow the same pattern. Humans whose labels
  differ in kind use a sum type. The meaning and the weight then belong to the label, not to the
  pair of human and label.
- *Humans and AI players are data of this record*, because the core's kinds do not separate them
  (L10). The list of humans is the list of players whose power is measured; whether it may contain
  other non-AI players is question 9 of plan Section 10 and is not decided by the type.
- *The state weight is indexed by the human.* The note calls the precision p₀ a feature of the
  human, and w = Ψ/p₀; a weight common to all humans is the constant family. On which state
  components Ψ and p₀ are defined (question B4, open) is not decided by a function on the states:
  the weight of a target set is the sum of the weights of its states (plan Section 5.5).
- *The goal-averaging measure is a function of the state*, as plan Section 5.5 says ("one per
  state"). The average of the other humans' goal-conditioned policies is then a profile only under
  `PowerData.AvgReadsInfo`; in the paper's setting, where every player observes the state, the
  predicate holds for every family of measures.
- *Assumption A is a law on the game form alone, at waypoint moves.* Plan Section 5.5 asks for a law
  in the sense of L7, that is, a predicate on the game form over its charged draws. A target is
  attained by a waypoint move only (`EventGameForm.hit`), so the bound is asked of the landing
  kernels of waypoint moves; asked of every move, it would fail at a sub-move that records an action
  with probability 1 unless the recorded state had weight at least 1.
- *The aiming map and the policy model of the AI players are not fields.* By plan Section 5.6 the
  aiming map is an argument of the count that can be instantiated from the goal-conditioned policy
  (`GoalPolicy.aimVia`), and by decision 13 the policy model of the AI players is a parameter kept
  apart from the profile that generates the path law. Both are arguments of the abstract objects of
  part (c), of the existing types `AimPolicy S X K` and `Profile S K`; no new type is introduced for
  either (principle 5).

**A finding to record with the step** (it changes nothing in the file).

`LandingBound` is stronger than the note's Assumption A in one respect. The note bounds the landing
distributions of the human's actions at an event, in which the other agents' actions are already
mixed by their policies; `LandingBound` bounds the landing kernel of every waypoint move for every
action of its owner, whatever the earlier sub-moves of the event were. It implies the note's bound
for every legal profile, if the weight is not negative, because a mixture of distributions that are
bounded by w is bounded by w; and it does not depend on a policy model, which a law of the game form
must not (decision 13 makes the policy model of the AI players a function of the metrics). The
weaker form, a bound on the law of the next waypoint under a given profile, needs the kernel of the
waypoint chain, which is part (b)'s; whether a result of the note needs the weaker form is a
question for task 3.2, where the results that rest on Assumption A are stated. It is added to
question E12.

**What the step leaves out.**

- Every metric and every ingredient of one: GAC, the hitting function q^ω, the count kernel, the
  count (plan decision 16; they are test objects after the axioms of their level).
- The models of a domain, that is, a game form together with a `PowerData`, and the Round domain:
  part (b).
- The profile under which a human's capability is evaluated (the human's goal-conditioned policy,
  the other humans' averaged policies, the AI players' policy model): a derived object, of parts (c)
  and (f).
- The meaning of a goal as a set of histories: added when a statement of parts (c) to (e) first
  needs it.
- The note's Assumptions B (consistent aiming) and C (unresolvability), and the stepwise hypothesis
  of plan Section 5.6: hypotheses of results of task 3.2, not data.
- The importance measure Ψ and the precision p₀ themselves: they belong to the measurable layer
  (plan Section 5.5).
- Joint goal-conditioned policies for profiles of goals (L11, open; question C1): the default, a
  chance move that draws the profile of goals into the state, is a shape test of part (f).
- Boolean checkers for the new predicates: with the library version of the data (task 2.18).

**Result (3 December 2026).** `Trial/Power/Data.lean` compiles with the options of the build,
without `sorry`. Differences from the specification above: the file imports
`SafeAgents.Examples.Toy` (which imports `SafeAgents.Power.Metrics`), because the data for the toy
model need it; and one lemma was added, `Meas.apply_le_one` (a point of a probability measure
has weight at most 1), for the statement that `LandingBound` holds for the weight 1. Awkward spots,
recorded in the file's header for the note of Checkpoint 2: (i) the goal-averaging measure is
indexed by the state, but a profile reads the information state, so the averaged policy is a profile
only under `PowerData.AvgReadsInfo` and then only through a section of the information map; a
measure indexed by the human's information state would give the profile directly and agrees with the
state-indexed one in the paper's setting; (ii) in the toy model the human's move is a waypoint move
with a deterministic landing, so `LandingBound` holds there only for weights that are at least 1 on
the states it lands in, which is the difference from the note's form recorded above.

### 6.2 Part (b): the Round domain in both representations (3 December 2026)

*Kept as written on 3 December 2026; the types have changed since (Section 6.0).*

Written before any Lean file of the part. The part needs no decision that the plan does not contain.
It takes the plan's defaults: the order of the moves of a round, the robot and then each human with
hidden information, then chance, with the waypoint flag on the landing only (plan Section 5.6;
question D12); products of per-human policies (question C1); a rank that is supplied with the model
(task 3.1, point (a)). The choices below are choices of representation in Lean, which are the
project's; the user reviews the statements of this part before Checkpoint 2.

**What the step delivers.** Two files in `Trial/Power/`, in the Lake library `Trial`.

1. `Waypoints.lean`: the kernel of the waypoint chain of any event game form, which the core does
   not have as a named object. `EventGameForm.nextWaypointAt ω π x` is the law of the landing state
   of the first waypoint move from x under the profile π, discounted at the rate ω: a measure on the
   states. It is a linear metric with values in measures (`EventGameForm.linValue`), so it needs no
   new solver; its defining equation is stated.

2. `Round.lean`: the paper's setting, written twice, and the map between the two writings.

3. A report in the headers and in `HANDOVER.md`: awkward spots. The comparison of the two
   representations by the code that parts (c) to (e) need (question 13 of plan Section 10) is
   reported after part (e).

**The representation as a type** (the paper's stochastic game form, on the core's distributions).

- `RoundForm n St Ar Ah K`: n humans and one robot; `terminal`, the set 𝒮^⊤; `robotMenu` and
  `humanMenu`, the action sets 𝒜_r(s) and 𝒜_h(s) as lists; `trans`, the transition kernel T(s′ | s,
  a), which takes the robot's action and the list of the humans' actions in the order of the humans;
  `rank`, which witnesses that the form is acyclic. The form has no time and no discount factor, as
  in the paper (amended with part (c) and by the user's ruling; Section 6.3).
- `RoundForm.WF`: the menus of a state that is not terminal are non-empty and without repetition;
  `trans` is a probability at the actions of the menus and lowers the rank. The laws need no
  decidable equality (amended with part (c); Section 6.3).
- `RoundModel`: a `RoundForm` with the data that the metrics read: `goals`, the labels of the goal
  set 𝒢_h of each human; `target`, the set of states of each label; `humanPol`, the goal-conditioned
  policy π_h(s, g_h) of each human. `RoundModel.WF` adds: no label is listed twice; the policies are
  probabilities on the menu; and coverage (G1), every state lies in a goal of every human. The
  robot's policy is not part of the model: it is the parameter of decision 13.
- `RoundForm.stepLaw`: the law of the next state under a robot policy and one policy per human, the
  product over the players' actions composed with `trans`. This is the paper's s′ ∼ T(s, π).

**The interpretation map** (from the type into event game forms with their data).

- The signature `RoundForm.sig`: the movers are the robot, the humans and chance (`RoundMover n`);
  there is one event type per mover; the information states are the paper's states (everyone
  observes the state of the round and nothing else); the actions are the sum of the robot's actions,
  the humans' actions and chance's single action (`RoundAct`), because the core has one action type
  for all movers (L3).
- The states `RoundState`: a state of the paper at the start of a round, or a state of the paper
  with the robot's action and the actions of the humans who have moved so far.
- `RoundForm.toGame F factor mass`: from the start of a round the robot moves, then each human in
  turn, then chance lands by `trans`; every sub-move records its action with probability 1; only the
  landing is a waypoint; the first move of a round is discounted by `factor`, the others are not;
  the occupation kernel puts `mass` on the state at the start of the round. `factor` and `mass` are
  the time model that the interpretation gives the image: the discount weight and the occupation
  mass of one step at each rate. They are arguments of the map, not parts of the form and not
  parameters of the domain (the user's ruling; Section 6.3). An event game form has these fields, so
  the map must fill them; they are read only where a formula of the framework at a rate reads the
  discount weights of the image (the embedding theorem of task 3.1). With the scalars as rates,
  `factor` the identity and `mass` constantly 1 is the case "one step, one unit": the rate is then
  the discount factor of one step. The rates are a type, as in the core.
- `RoundForm.toProfile`: a robot policy and one policy per human, as a profile.
  `SyncModel.toPowerData` (removed since): the data of part (a), flat, with reach goals.

**The representation as a predicate** (on event game forms with the data of part (a)).

`IsRound G D r stage`, for a robot r and a map `stage` from the states into the natural numbers (0
at the start of a round, k after k sub-moves of the round); `InRoundDomain G D` says that such r and
`stage` exist. The predicate says nothing about the discount weights and the occupation kernel of
the game form: a discount factor is neither a datum of a model nor a parameter of the domain (the
user's ruling; Section 6.3), so these fields are data that the Round domain does not constrain and
that its axioms do not mention. With n the number of listed humans, the clauses are:

1. `G.WF`, `D.WF` and `D.Flat`;
2. the robot is the one AI player;
3. *the round*: a charged draw does not change the state; at stage 0 its owner is the robot, at
   stage k with 1 ≤ k ≤ n the k-th listed human, at stage n + 1 a mover of kind chance; no stage
   exceeds n + 1; the move is a waypoint exactly at stage n + 1; a move leads from stage k to stage
   k + 1, and from stage n + 1 to stage 0;
4. *a state that everyone observes at each step*: for every mover, the information map is injective
   on the states of stage 0;
5. *simultaneous moves*: a move that is not a waypoint changes no mover's information state;
6. (withdrawn by the user's ruling of 3 December 2026; it fixed the discount weights and the
   occupation of a member. "Steps of equal length" says only that time is discrete and every step
   counts alike, which clause 3 expresses);
7. *reach goals with coverage (G1)*: the meaning of every listed label is a reach goal, and every
   state of stage 0 lies in the target of a listed label of every human.

The parameters r and `stage` are kept outside the existential quantifier in `IsRound`, because the
axioms of part (e) must be able to name the states at which rounds start and the robot. The clauses
on the round are stated on charged draws and on moves only (the pattern of plan L7), so states that
no play reaches are not constrained beyond their stage.

**Statements** (without proof where the proof is not short; they are proved in Stage 3, task 3.1).

1. The image of a well-formed form, under a time model with factors in [0, 1] and masses that are
   not negative, is a well-formed event game form, with instantaneous sub-moves
   (`EventGameForm.InstantSubmoves`) and with every play ending in a waypoint
   (`EventGameForm.WaypointBeforeEnd`).
2. Policies that are probabilities on the menus are carried to a legal profile.
3. The data of a well-formed model are well-formed and flat, and the image lies in the domain:
   `IsRound` holds for the image, with the robot and the number of sub-moves made, under every time
   model with which the image is well-formed.
4. *The correspondence at the level of the waypoint chain* (task 3.1, point (f)): from the start of
   a round at a state s that is not terminal, `nextWaypointAt` of the image under the image of the
   policies is `factor` times the image of `stepLaw` at s; at a terminal state it is zero.

An example with one human and one round, over ℚ, in which the path law of the image is compared
with `stepLaw` by evaluation: a test that the map does what statement 4 says.

**Existing declarations it builds on, and those considered.**

- `EventGameForm`, `GameSig`, `Kind`, `Profile`, `Profile.IsPolicy`, `FinDist`, `Meas`; the data of
  part (a), `PowerData` with `PowerData.WF` and `PowerData.Flat`; `Meaning.reach`.
- `EventGameForm.linValue`, the linear metric with values in a module: the kernel of the waypoint
  chain is an instance of it, with the measures on the states as the module. The core's `stepAt` is
  the kernel of single moves, not of events.
- `EventGameForm.InstantSubmoves` and `EventGameForm.WaypointBeforeEnd`: existing named predicates
  that the image satisfies (statement 1). The predicate `IsRound` does not imply them.
  `InstantSubmoves` speaks of the discount weights, which the domain does not constrain (the user's
  ruling). `WaypointBeforeEnd` fails for a member that ends inside a round (found in part (d);
  Section 6.4, where the question whether `IsRound` should ask it is recorded).
- The states of the trial bridge of task 2.14 (`EventGameForm.GTState`), which have the same pattern
  (a state, or a state with a pending move); they belong to a different construction and are not
  reused.
- GameTheory's `FOSG.Game`, to which the paper's stochastic game form corresponds (`NAMES.md`): not
  used as the type, because it is real-valued and a target of bridge theorems (question A2), not a
  model type of the framework.

**Choices of representation, each with its reason.**

- *The humans are `Fin n`, and a joint action of the humans is a list.* The states inside a round
  must hold the actions of the humans who have moved, which is a list that grows; `trans` then reads
  the full list without a conversion. A function from the humans to actions would need a default
  action or a proof of length at each use.
- *One type of human actions.* As in the core (L3); humans with different actions differ in their
  menus.
- *The predicate carries a stage map.* Without it, "the start of a round" would have to be defined
  by reachability, and states that no play reaches would need separate treatment in every clause.
- *The domain predicate fixes the order of the moves in a round* (robot, humans in the listed order,
  chance). Event game forms with the same waypoint chain and another order are outside it; the
  domain is the plan's first, small one, and widening it is a later step with its own compatibility
  statement (decision 16).

**What the step leaves out.**

- Every metric (decision 16). The abstract objects are part (c), the operations part (d), the axioms
  part (e).
- The converse of statement 3: that every member of `InRoundDomain` has, up to a renaming of its
  states, the waypoint chain of the image of a `RoundModel`. The plan does not ask for it; if the
  predicate is chosen at Checkpoint 2, the realisation lemmas of Stage 3 will show whether it is
  needed.
- Joint policies of the humans that are not products, and human policies that depend on the other
  humans' goals (question C1).
- The undiscounted kernel of the waypoint chain, and with it the weaker form of Assumption A
  (Section 6.1): added when a statement needs it.
- The proofs of statements 1, 3 and 4 where they are not short (task 3.1, point (f), which has a
  time box).

**Result (3 December 2026).** `Trial/Power/Waypoints.lean` (no `sorry`) and `Trial/Power/Round.lean`
compile with the options of the build. Proved: the defining equation of `nextWaypointAt`; statement
2 (`RoundForm.toProfile_isPolicy`); of statement 3, flatness (then `SyncModel.toPowerData_flat`).
Stated with `sorry`: statement 1 (`RoundForm.toGame_wf`, `toGame_instantSubmoves`,
`toGame_waypointBeforeEnd`), the rest of statement 3 (then `SyncModel.toPowerData_wf`,
`toGame_isRound`) and statement 4 (`RoundForm.toGame_nextWaypointAt`). Tests by evaluation over ℚ
(`RoundExample`): with one human, and with two humans whose actions the transition kernel treats
differently, the path law of the image, read at the state in which play ends, equals the image of
`stepLaw` (1/2 and 37/120 for the first terminal state); the rank of the image passes the check of
the table evaluator on the listed states. The tests support statements 1 and 4 and do not prove
them.

Differences from the specification above. (i) A state inside a round has a draw only if it is valid
(`RoundForm.validMid`: the round began in a state that is not terminal, and the recorded actions are
actions of the menus); otherwise the image of a well-formed form would not be well-formed, because
`EventGameForm.WF` speaks of every state with a charged draw and the paper's laws speak of the
actions of the menus only. (ii) A helper, `FinDist.sequence` (the law of a list of independent
draws), and the predicate `IsPolicy` (a policy on a menu, as a function of the state) were added.
(iii) **Part (a) is corrected**: `PowerData.WF` asked that the goal-conditioned policy of a listed
label be a legal profile. Of such a policy only the part of the human who holds the goal is read,
and in the paper's data only that part is a policy, so statement 3 would have been false. The law
now asks legality of that part, `Profile.IsPolicyFor`, a new definition in `Trial/Power/Data.lean`,
with `Profile.IsPolicy.isPolicyFor` and `Profile.IsPolicy.update` (a part that is legal for a mover
can be put into a legal profile).

Awkward spots, recorded in the header of `Trial/Power/Round.lean` for the note of Checkpoint 2:
states inside a round that no play reaches; no enumeration of the states of the image, so no Boolean
check of its well-formedness; a signature that depends on the model; a predicate that needs the
robot, the stage map and the discount factor as arguments; the sum type of actions; the filler for
the parts of a goal-conditioned policy that nobody reads; a kernel of the waypoint chain that is not
computable as defined.

**Amended with part (c), and by the user's ruling (3 December 2026).** The text of this section
above the result describes the part as amended; the result paragraphs describe it as it was first
committed. Section 6.3 says what was changed and why. With part (c): the form carries no time data,
and its laws need no decidable equality. By the ruling, which is recorded there: the discount factor
and the occupation mass of one step, which part (c) had made parameters of the domain, are not part
of the domain; `IsRound` and `InRoundDomain` lost these parameters and the clause on discount
weights and occupation; `RoundForm.toGame` keeps `factor` and `mass` as the time model of its image.
The six statements without proof are otherwise the same statements.

### 6.3 Part (c): the abstract objects (3 December 2026)

*Kept as written on 3 December 2026; the types have changed since (Section 6.0).*

Written before the file of the part. The part needs no decision that the plan does not contain. It
takes from the plan: values in the scalars of the model (decision 15; Section 1, "Already decided");
the two policy parameters of decision 13; the aiming map as an argument of the count (plan Section
5.6; question B5). The choices below are choices of representation in Lean, which are the project's;
the user reviews the declarations of this part before Checkpoint 2.

**What the step delivers.** One file, `Trial/Power/Objects.lean`: twelve types and nothing else, no
formula and no statement. And an amendment to part (b), which the work on this specification found
(below).

**The objects.** An abstract object is a function on the models of a domain, without a formula (plan
decision 16). Each object is a structure with one field, `val`.

| Level | On the models of the Round domain as a type | On event game forms with the data of part (a) |
|---|---|---|
| GAC | `RoundGACObject K`: `val M πr h g s` | `GACObject Rate K`: `val G D π h g x` |
| IP | `RoundIPObject K`: `val M πr h s` | `IPObject Rate K`: `val G D π h x` |
| the trajectory count | `RoundCountObject K`: `val M πr h s` | `CountObject Rate K`: `val G D aim π h x` |
| PP | `RoundPPObject K`: `val M πr s` | `PPObject Rate K`: `val G D π x` |
| TP | `RoundTPObject K`: `val M πr s rest` | `TPObject Rate K`: `val G D π x hist` |
| LP | `RoundLPObject K`: `val M πr s` | `LPObject Rate K`: `val G D π ρ x` |

In the first column M is a `RoundModel n St Ar Ah Γ K`, for every number n of humans and all types
of states, actions and goal labels; πr is a policy of the robot (`St → FinDist K Ar`), h a human
(`Fin n`), g a goal label, s a state, and `rest` the list of the later states of a trajectory that
starts in s. In the second column G is an `EventGameForm S X Rate K` and D a `PowerData S Γ X K`,
for every signature S and all types of goal labels and states; π and ρ are profiles, h a mover, g a
goal label, x a state, `hist` a history from x (a list of moves, as in the core's path law), and
`aim` an aiming map (`AimPolicy`). All values lie in K.

**What "a function on the models of the domain" is in each representation.** As a type: a function
on all `RoundModel`s; the axioms of part (e) speak about the well-formed ones. As a predicate: a
function on all event game forms with data; the axioms for the domain `InRoundDomain` speak about
its members, and nothing is said about the values elsewhere. The second column is therefore also
what the plan asks for under "signatures for event game forms in general": these types do not change
when the domain widens, whereas the types of the first column belong to the Round domain.

**The arguments.**

- *The policy of the AI players* is the policy model under which power is evaluated (decision 13).
  On a `RoundModel` it is the robot's policy. On an event game form it is a profile of which the
  parts of the AI players are read, in the way in which `PowerData.pol` is a profile of which the
  part of one human is read.
- *The policy that generates the path law* is the second parameter of decision 13. `LPObject` takes
  it as a profile of its own, ρ. In the Round domain it is determined by the model and the robot's
  policy (the robot plays its policy and each human the average of the goal-conditioned policies
  over the goals), and the paper evaluates power under the actual policy, which is the case in which
  the two parameters coincide. `RoundLPObject` therefore has one policy argument, as in the paper.
- *The aiming map* is an argument of `CountObject`. The count is first treated on the narrower
  domain of step G0 (trees with singleton goals; Section 3), where the goal-conditioned policies
  induce the aiming map (`GoalPolicy.aimVia`), so `RoundCountObject` has no such argument and has
  the type of `RoundIPObject`; the two differ in the axioms stated for them.
- *No rate.* The paper's γ_h and γ_r are constants of the forms of its metrics (γ_h is chosen
  together with the form of the capability, and γ_r comes with the forms of TP that its proposition
  derives); they are not data of a model, and not parameters of the domain either (the user's
  ruling, below). A rate is accordingly a parameter of a formula and not an argument of an abstract
  object; on an event game form a formula reads the discount weights of the game form at its rate.

**The amendment to part (b).** Points (i) and (ii) are superseded by a ruling of the user, recorded
here; point (iii) stands. (i) *The discount factor of one step* and (ii) *the occupation mass.* In
part (b) as first committed both were fields of `RoundForm`. Part (c) as committed took them out of
the form and made them parameters of the domain, `IsRound G D r stage γ κ` and `InRoundDomain γ κ G
D`, with a clause that fixed the discount weights and the occupation of a member (clause 6 of
Section 6.2). The argument was that a factor which is a datum of a model does not fit (C4) under
either reading of Section 2, way out (d), and that a form of LP under the time integral of decision
2 could otherwise depend on occupation masses that (T1) does not let it read.

*The user's ruling (3 December 2026):* "gamma_h is neither. it is purely a parameter that might or
might not show up in power metrics. it has no meaning otherwise as we have no utility functions or
rewards (except in assistance games, where there might be a discount factor that is part of the
human's preference model). take it out of the domain." So γ_h is neither a datum of a model nor a
parameter of the domain, and the same holds for γ_r and for the occupation mass of one step. What
stands of (i): `RoundForm` has no rates. What is withdrawn: the parameters γ and κ of `IsRound` and
`InRoundDomain`, and clause 6. The predicate is `IsRound G D r stage`; the discount weights and the
occupation kernel of an event game form are data that the Round domain does not constrain.
`RoundForm.toGame` keeps `factor` and `mass` as arguments, because an event game form has these
fields and the map must fill them: they are the time model that the interpretation gives the image,
and they matter only for the embedding theorem of task 3.1. The concern of (ii) is about candidates
under the time integral and not about the domain; it belongs to Phase B. The ruling names assistance
games as the exception: there a discount factor may be part of the human's preference model, which
is a matter of the assistance-game strand and not of this note.

*Open after the ruling, for part (e), and not settled here.* On an event game form a formula of the
framework reads the discount weights of the game form at a rate. In the Round domain as a predicate
these weights are now unconstrained. An axiom or a candidate with a discount parameter is then
either written so that it does not read them (its factor is its own parameter, applied once per
round), or stated for the images of the interpretation under a given time model. The type
representation does not have this choice to make.

(iii) *Laws without decidable equality.* `RoundForm.WF` and `RoundModel.WF` took an instance of
decidable equality on the humans' actions, because a joint action was defined through a Boolean
check. An axiom of part (e) quantifies over all models and would have had to carry the instance. A
joint action is now defined by a proposition (`RoundForm.OkPrefix`, `RoundForm.JointAction`); the
Boolean check `RoundForm.okPrefix`, which the interpretation evaluates, is kept, with the proved
equivalence `RoundForm.okPrefix_iff`.

**Existing declarations it builds on, and those considered.**

- `RoundModel`, `EventGameForm`, `PowerData`, `Profile`, `AimPolicy`, `Move`; histories as lists of
  moves from a start state, as in `EventGameForm.pathLawFrom`.
- The formulas of the compiled sketch, `EventGameForm.gac` and `EventGameForm.capability`
  (`SafeAgents/Power/Metrics.lean`): not used, since they are formulas (candidates under decision
  16). Their arguments are a rate, a profile, a set of states or a list of cells, continuation
  values and a state. To write one of them as an object of the second column, these have to be built
  from the game form, the data and the policy model; that is work of Stage 3 (Phase B) and is not
  shown here.
- The subtype of the members of a domain as the set on which an object is defined: not used (see the
  choices).

**Choices of representation, each with its reason.**

- *An object is defined on all models, not on the members of the domain only.* A function that takes
  a proof of membership would make every statement carry that proof; the price is that an object has
  values outside the domain about which no axiom speaks.
- *One type per level*, not one structure with a field per level. An axiom then names the levels it
  speaks about ((P5) speaks about GAC and PP, (T4) about IP and LP), and a model for an independence
  proof changes one level and keeps the others.
- *A structure with one field*, not a plain function type: a variable of a function type with
  implicit arguments is elaborated with these arguments filled in at once, which a structure avoids.
- *A trajectory is a first state and the list of what follows*: the later states on a `RoundModel`,
  the moves on an event game form. The paper's s_{≥t} is never empty.
- *The types of the first column follow the paper*; the further arguments of the framework (the
  path-law profile, the aiming map, histories) are in the second column only. Part (e) therefore
  needs, for the predicate, the definitions that fix these arguments in the Round domain; this is
  counted in the comparison of the two representations.

**What the step leaves out.**

- Every formula, the axioms (part (e)) and the operations (part (d)).
- The definitions that fix arguments in the Round domain: the profile under which the capability of
  a human for a goal is evaluated, the path-law profile with the humans' averages over their goals,
  the induced aiming map. They are stated in part (e), where they are first used.
- A map from the objects of the second column to those of the first along the interpretation of part
  (b). For TP it is not determined by the types: a trajectory of states has one history for each
  choice of actions, so an object can be carried over only if it does not read the actions, which is
  the content of an axiom. The map belongs to task 3.1.
- Objects for the robot's side (the paper's Q_r and its policy): the plan defines no power-law
  policy in this task.

**Result (3 December 2026).** `Trial/Power/Objects.lean` compiles with the options of the build; it
has the twelve types of the table, no formula, no statement and no `sorry`. `Trial/Power/Round.lean`
is amended as described above and compiles; its six statements without proof are the same
statements, now with the factor and the mass as arguments, and `RoundForm.okPrefix_iff` is proved.
The tests by evaluation of part (b) pass unchanged. A check outside the repository: an axiom of part
(e), (C3), was written on both lists of types and compiles (for the type, without an instance of
decidable equality; for the predicate, with the witnesses of `IsRound` as arguments). No difference
from the specification. Awkward spots, recorded in the header of `Trial/Power/Objects.lean` for the
note of Checkpoint 2: an object is defined also outside the domain, where no axiom speaks about it;
the two lists differ in their arguments, so part (e) needs definitions that fix the path-law profile
and the aiming map in the Round domain; twelve structures that differ only in their arguments.
`Trial/Power/Objects.lean` is not in the axiom audit of the trial files, because it imports a file
with `sorry`; it has no theorem. (Since 24 December 2026 it is covered: no file it reaches has
`sorry`.)

### 6.4 Part (d): the operations on models (3 December 2026)

*Kept as written on 3 December 2026; the types have changed since (Section 6.0).*

Written before the file of the part. The part takes the plan's defaults for the readings of the
product (Section 1, decision 1 for the user, whose defaults stand). One point had no default and was
asked, not assumed: when a product of two models stops (question E2 in `notes/questions.md`). The
user answered it on 3 December 2026: the product is considered only for components with the same
time horizon and is a partial operation ("The readings of the product" and "The time horizon" below,
which were written after the answer and before the code for it). The choices of representation in
Lean are the project's; the user reviews the statements of this part before Checkpoint 2.

**What the step delivers.** One file, `Trial/Power/Operations.lean`, with the operations in both
representations of the Round domain, each with the statement that it does not lead out of the
domain, or with the statement that it does.

**Which operations the printed axioms apply to models.** Four: adding a goal (I4), adding a human
(P4), adding a final state (T4), and the product of two models with their policies and goals (I7),
(P8), (T8), (L5). The other operations in the table of Section 1 (step A3) are operations on value
profiles or on value sequences: transfers (I5), (P6), discounting all capabilities alike (I6), (P5),
(T7), (L4), prepending (T5), swapping (T6). The axioms that use them are printed as conditions on
the values at two or more states, or on the function Φ of (T1); no model is changed. For these, "the
operation does not lead out of the domain" means that the value profiles that the models of the
domain realise are closed under the operation. That is a realisation statement (plan decision 16
(c)); it belongs to part (e) and Stage 3 and is not an operation of this part. The paper's proofs
read every level in this way, on value profiles ("a single Φ across all games", AP:49; "this is to
hold across games and any number of humans", AP:252).

**The operations on a `RoundModel`** (the representation as a type).

- `RoundModel.addGoal M h t pol`: a new goal label for the human h, with the target t and the
  goal-conditioned policy `pol`. The label type becomes `Option Γ`; the new label is `none`. The
  operation adds any goal; (I4) applies it where the new goal has capability 0. Statement
  `addGoal_wf`: the result is well-formed if `pol` is a policy on the menu of h.
- `RoundModel.addHuman M menu goals' target' pol'`: a further human, the last one, whose action the
  transition kernel does not read (a bystander), with its own menu, goal labels, targets and
  policies. The label type becomes `Γ ⊕ Γ'`. The text of (P4) does not say how a human is added; the
  bystander is the reading in which the other humans' situations are unchanged. Statements
  `addHuman_wf` (well-formed, if the new data are: menus non-empty and without repetition where the
  state is not terminal, labels listed once, policies on the menu, coverage) and `addHuman_stepLaw`
  (the law of the next state does not read the policy of the added human, if that policy is a
  probability).
- `RoundModel.delay M s₀ ar ah`: a new state before the state s₀, not terminal, in no goal, leading
  to s₀ for sure; the state type becomes `Option St`. This is the example in the footnote of (I6)
  (MT:251), and the model-level counterpart of "discounting all capabilities alike". `delayPolicy`
  extends a policy of the robot. Statements `delay_form_wf` (the laws of the form hold) and
  `delay_not_wf`: **the delay leads out of the Round domain** as soon as there is a human, because
  the new state lies in no goal, against coverage (G1). This is the report that plan decision 16 (b)
  asks for, and it is the model-level form of the first of the two points to check of Section 1.
- `RoundModel.prod M₁ M₂` for two models with the same number of humans: states, actions and goal
  labels are pairs; the transitions are independent (`FinDist.prod`, the law of a pair of
  independent draws, a new helper); a goal is a pair of goals, attained where both are attained at
  the same time; the policy of a human for a pair of goals is the product of the two policies;
  `prodPolicy` is the product of two policies. Statements `prod_wf` (the product does not lead out
  of the domain) and `prod_stepLaw` (independence: under product policies the law of the next state
  is the product of the two laws, as measures; over a commutative semiring).

**The operations on an event game form with data** (the representation as a predicate).

- `PowerData.addGoal D h m w pol avg'`: the game form is not changed; the data get a new label
  `none` for the mover h with its meaning, weight and policy; the goal-averaging measure of h is
  given anew, because it must charge the new label. Statement `IsRound.addGoal`: adding a reach goal
  with weight 1 and the uniform goal-averaging measure on the enlarged list does not lead out of the
  domain.
- The product: `GameSig.prod` (movers, event types, information states and actions are pairs; menus
  are products); `Profile.prod`; `EventGameForm.syncProd G₁ G₂ stage₁ stage₂` (both components make
  their sub-move of the same stage at once; a state in which the components are at different stages
  has no draw, so the stage maps are arguments); `syncProdStage` (the stage map of the product);
  `PowerData.prod` (humans paired in the listed order, pairs of goals, products of the weights, of
  the goal-averaging measures and of the policies). Statements `IsRound.prod` (for two members of
  the domain with the same number of humans, the product is a member) and
  `IsRound.prod_nextWaypointAt` (independence at the level of the waypoint chain, at a rate at which
  no charged draw of either component is discounted: at a pair of states at which rounds start and
  under a product of legal profiles, the kernel of the product is the product of the two kernels;
  without the hypothesis the statement would depend on the discount weights of the product, which
  the domain does not determine).
- Not written for the predicate: adding a human and the delay. Each changes the game form by a whole
  round: new states for every stage of the round, and the event types of the movers, which a member
  of the domain does not name, as further witnesses. The product is the example on which the cost of
  the two representations is compared; the result paragraph gives the counts.

**The readings of the product** (question E2; Section 1, decision 1 for the user).

- *Defined:* the synchronous product as printed, with the conjunction "both goals at the same time"
  as printed. **It is a partial operation** (the user's ruling, 3 December 2026: "re products: we
  only consider products with the same time horizon. it's a partial operation.") It is considered
  for two models with the same time horizon, that is, at pairs of states at which the same number of
  steps remains in both components. There both components stop at the same step, so the question
  when the product stops, which this section had left open, does not arise.
- *A partial operation in Lean* is a total function together with a hypothesis. The definitions
  `RoundModel.prod` and `EventGameForm.syncProd` are total and stay as they are: at a pair of states
  with different horizons, which no play from a pair with equal horizons reaches, their value is
  immaterial (there the product stops as soon as one component stops, which is the literal reading
  of the printed policy formula π(s¹, s²)(a¹, a²) = π¹(s¹)(a¹) π²(s²)(a²), MT:253). The hypothesis
  "the horizons agree" is carried by the statements that need it and by the axioms (I7), (P8), (T8)
  and (L5) of part (e). The closure statements `prod_wf` and `IsRound.prod` and the independence
  statements hold for all pairs of members and are stated without it. "One-shot" in (T8) and (L5) is
  horizon 1.
- *Dropped:* the product that runs until both components have stopped, in which a stopped component
  idles. With equal horizons it is the product above, and with different horizons no product is
  considered.
- *Named, not defined:* the conjunction "each goal attained while it is relevant" (way out (e) of
  Section 2). It is not a set of states of the product, so it is not a reach goal: it leads out of
  the Round domain and needs goals given by sets of history prefixes (plan task 2.2).
- *Not an operation of the composition axioms:* the sequential composition (way out (c)), by
  ruling 47 (11 December 2026). Attaching a model at the terminal states of another refines the
  boundary data of a truncated model (truncation and refinement, rulings 29 to 31). Section 2
  records that it is not the discretisation of the continuous product.
- *Named, not defined:* the independent parallel evolution of ruling 47 (plan task 2.19), of which
  the synchronous product of models with equal horizons is the special case with common steps.
- The undiscounted case (way out (b)) is a weakening of an axiom, not another operation.

**The time horizon** (added with the user's ruling on the product, before the code for it). *As a
type:* `RoundForm.HasHorizon F T`, for a map T from the states into the natural numbers, the number
of steps that remain: a state is terminal exactly where T is 0, and every charged transition from a
state that is not terminal, at actions of the menus, lowers T by exactly one. All plays of a
well-formed form from a state s then have T(s) steps. A horizon is a special rank: it drops by
exactly one and vanishes exactly at the terminal states, whereas the rank of a form only witnesses
that the form is acyclic. Not every member of the Round domain has a horizon, since the plays from
one state may have different lengths. The product is therefore partial on the Round domain in two
respects: both components must have a horizon, and the horizons must agree at the pair of states.
Statements: `RoundModel.prod_hasHorizon` (if M₁ has the horizon T₁ and M₂ the horizon T₂, the
product has the horizon min(T₁(s¹), T₂(s²)), so the models with a horizon are closed under the
product); `RoundModel.prod_horizon_eq` (from a pair of states with T₁(s¹) = T₂(s²) that is not
terminal, every charged transition at actions of the menus leads to a pair with equal horizons, so a
play from such a pair stays among such pairs); `RoundModel.prod_terminal_eq` (at a pair with equal
horizons the product is terminal exactly where each component is: both stop together).

*As a predicate:* `EventGameForm.HasHorizon G stage T`, for an event game form with a stage map: a
state at which a round starts is terminal exactly where T is 0; a move that is not a waypoint does
not change T (the horizon is constant inside a round); a waypoint move lowers T by exactly one; and
no play ends inside a round (`G.WaypointBeforeEnd`), without which T would not count the rounds that
remain. Statements: `IsRound.prod_hasHorizon` (for two members of the domain with the same number of
humans and the horizons T₁ and T₂, `syncProd` has the horizon min(T₁(x¹), T₂(x²)) for the stage map
of the product) and `IsRound.prod_horizon_eq` (a move of the product from a pair with equal horizons
leads to a pair with equal horizons). Each statement was checked by hand before it was written; the
argument for the predicate uses that in two members with the same number of humans the moves of a
common stage are waypoints in both or in neither.

Left out: the statement that the image of a form with a horizon under `RoundForm.toGame` has a
horizon in the second sense (it would follow from `toGame_waypointBeforeEnd`); "one-shot" as a named
predicate, which part (e) states as horizon 1.

**(T4), adding a final state.** The text asks for an additional final state in which every human's
power tends to infinity. Power comes from goals, and new goals that such a state attains are goals
at the earlier states too, so the operation changes the values along the trajectory that the axiom
wants to keep (argued, not shown in Lean). No operation on models is defined; (T4) is to be
formalised in part (e) on value sequences, as (T5) to (T7) are printed.

**Existing declarations it builds on, and those considered.**

- `RoundModel`, `RoundForm.WF`, `RoundForm.JointAction`, `RoundForm.stepLaw`, `IsPolicy`;
  `EventGameForm`, `GameSig`, `PowerData`, `IsRound`, `Profile`, `Profile.IsPolicyFor`,
  `EventGameForm.nextWaypointAt`; `FinDist.bind`, `FinDist.map`, `FinDist.uniformOn`; `Meas.bind`
  and `Meas.map` for the product of two measures.
- `GameSig.withMemory`, the one existing operation on signatures: it changes the action type only
  and is not a product.
- `FinDist.sequence` (part (b)), the law of a list of independent draws: the product of two weighted
  lists is written directly, since a pair is not a list.
- A product of event game forms that interleaves the components (one component moves per event):
  Section 2 names it as the event-level view of the same continuous product. Not used: its rounds
  are not of the form that the Round domain fixes (one move of each mover).

**Choices of representation, each with its reason.**

- *An operation changes the types* (`Option Γ`, `Γ ⊕ Γ'`, `Option St`, pairs), instead of asking for
  a fresh label or state in the given type. No hypothesis of freshness is then needed, and the
  abstract objects of part (c) are functions for all types, so an axiom can compare the model with
  its image.
- *`addGoal` on the data gives the goal-averaging measure anew*, and its closure statement is for
  the flat case, where the measure is uniform. How a non-uniform measure should charge a new label
  is not a matter of the Round domain.
- *The kind of a pair of movers is that of the first*. In a product of synchronous rounds only pairs
  of movers of the same kind own a charged draw; the kind of the other pairs is never read.
- *The discount weights and the occupation of the product are those of the first component.* This
  is an arbitrary choice: an event game form has these fields, and the domain does not constrain
  them (the user's ruling of 3 December 2026; Section 6.3), so nothing says what those of a product
  should be. The type representation has no such fields.

**What the step leaves out.**

- The operations on value profiles and value sequences, and the realisation statements for them
  (part (e) and Stage 3).
- The predicates that the paper's prose names: "one-shot", "non-interacting", "goals are simple
  conjunctions" (Section 1, decision 2 for the user). They are hypotheses of axioms and are stated
  in part (e); the product of this part is non-interacting and has conjunction goals by
  construction.
- The other readings of the product, as said above, and the operations of Section 4.
- The proofs of the closure statements where they are not short (Stage 3, task 3.8 (b)).

**Result (3 December 2026).** `Trial/Power/Operations.lean` compiles with the options of the build.
Proved: `RoundModel.addGoal_wf`, `RoundModel.delay_form_wf` and `RoundModel.delay_not_wf`. Stated
with `sorry`: `RoundModel.addHuman_wf`, `RoundModel.addHuman_stepLaw`, `RoundModel.prod_wf`,
`RoundModel.prod_stepLaw`, `IsRound.addGoal`, `IsRound.prod`, `IsRound.prod_nextWaypointAt`. Each of
the seven was checked by hand before it was written (the closure statements clause by clause, the
independence statements by an argument); none is tested by evaluation.

Differences from the specification: `RoundModel.addGoal_wf` and `RoundModel.delay_form_wf` are
proved (the specification asked for statements only); otherwise none.

What the product costs in each representation, counted in the file without docstrings. As a type: 2
definitions (`RoundModel.prod`, `prodPolicy`), 13 lines; 2 statements, 10 lines. As a predicate: 5
definitions (`GameSig.prod`, `Profile.prod`, `syncProdStage`, `EventGameForm.syncProd`,
`PowerData.prod`), 38 lines; 2 statements, 22 lines. `FinDist.prod` (2 lines) serves both. Adding a
goal: 12 lines and a proved statement as a type; 20 lines and a statement without proof as a
predicate. Adding a human and the delay exist as a type only. These counts enter the comparison of
question 13 after part (e).

Awkward spots, recorded in the header of the file for the note of Checkpoint 2: every operation
changes a type (labels, states); the product on event game forms takes the stage maps as arguments
and needs a stage value for the states in which the components are at different stages; the kind of
a pair of movers that owns no move has to be chosen; the discount weights and the occupation of the
product come from the first component, by an arbitrary choice; adding a goal to the data needs a new
goal-averaging measure.

**Found in this step, about part (b), and not changed here.** Section 6.2 says that the predicate
`IsRound` does not repeat `EventGameForm.InstantSubmoves` and `EventGameForm.WaypointBeforeEnd`
because its clauses 3 and 6 imply them. For `WaypointBeforeEnd` this is wrong: no clause asks that a
state inside a round has a draw, so a member of the domain can end in the middle of a round (an
example with one round, in which the state after the robot's move has no draw, satisfies every
clause; argued by hand, not shown in Lean). The image of a `RoundModel` does not do this. The
statements of this part hold with and without such members (checked by hand). To be settled as an
amendment of part (b): add the clause `G.WaypointBeforeEnd` to `IsRound`, or correct the sentence
and keep the wider domain.

**Amended by the user's ruling on the discount factor (3 December 2026; Section 6.3).** The text of
this section above the result describes the part as amended; the result paragraphs describe it as
first committed, except for the counts, which are those of the amended file. `IsRound.addGoal` and
`IsRound.prod` no longer carry a factor and a mass. `IsRound.prod_nextWaypointAt` was the equation
"γ(ω) times the kernel of the product is the product of the two kernels" and is now stated for a
rate at which neither component is discounted (two more hypotheses; 14 lines, was 12). That the
discount weights and the occupation of the product are those of the first component was justified by
"both components have the same"; it is now an arbitrary choice and is listed as an awkward spot of
the predicate representation. The sentence of Section 6.2 about `InstantSubmoves` and
`WaypointBeforeEnd` is corrected there: with clause 6 withdrawn, `IsRound` implies neither. Still
open as an amendment of part (b): whether `IsRound` should ask `G.WaypointBeforeEnd`; until it is
settled the wider domain stands.

**Result of the step on the time horizon (3 December 2026).** The file compiles with the options of
the build and has the seven statements without proof that it had before. New and proved, as a type:
`RoundForm.HasHorizon` (definition); `RoundModel.prod_hasHorizon`, `RoundModel.prod_horizon_eq`,
`RoundModel.prod_terminal_eq`; helpers `RoundModel.prod_jointAction` (a joint action of the product
is a pair of joint actions) and `FinDist.Charges.of_prod`. New and proved, as a predicate:
`EventGameForm.HasHorizon` (definition); `IsRound.prod_hasHorizon`, `IsRound.prod_horizon_eq`;
helpers `EventGameForm.syncProd_isMove` (a move of the product is a pair of moves of the components
at a common stage) and `EventGameForm.syncProd_isTerminal`. Difference from the specification: it
asked for statements, with proofs where short; all are proved. The definitions `RoundModel.prod` and
`EventGameForm.syncProd` are unchanged; their docstrings and the header say that the product is a
partial operation. Counted without docstrings: as a type, a definition of 4 lines, 3 statements with
proofs in 40 lines, helpers in 18 lines; as a predicate, a definition of 6 lines, 2 statements with
proofs in 78 lines, helpers in 33 lines. Awkward spot: the predicate needs the clause that no play
ends inside a round, which bears on the open amendment of part (b) above (a member with a horizon
has `WaypointBeforeEnd`; a member without one need not).

For part (e): the axioms (I7), (P8), (T8) and (L5) quantify over two models with horizons and a pair
of states at which the horizons agree; "one-shot" in (T8) and (L5) is horizon 1 at the state. Not
every member of the Round domain has a horizon, so these axioms speak about a part of the domain;
whether the realisation lemmas of Stage 3 find enough products there is a matter of task 3.8.

### 6.5 Part (f): the shape tests, and the comparison of the representations (12 December 2026)

Written before the file of the part (plan rule 35), after the batch of ruling 48 (public
`da12471`), so the tests run against the core with a general type `D` of laws of waiting times.
Each open point below has a working default, so the step may start (rule 36); the defaults are
choices of representation for a test, and none of them fixes a metric. The user reviews the
statements before Checkpoint 2.

**What the step delivers.**

1. One file, `Trial/Power/Shape.lean`, with the shape tests (S1) to (S5) below. Every definition
   is in the namespace `Shape`, and its doc comment says that it is a shape test and not a
   definition of a metric (plan task 2.1 (f)). Phase A of Stage 3 does not use them. The file
   changes nothing in the core and nothing in the other trial files.
2. The comparison of the two representations of the Round domain that question 13 of plan
   Section 10 asks for ("The comparison" below).
3. A paragraph "Result" in this section, and the findings for the note of Checkpoint 2.

**When a test passes.** A test passes if its statements are written and proved against the core
as it is. A test fails if a statement cannot be written, or cannot be proved, without a change of
the core. A failure is a finding: the note of Checkpoint 2 reports it with the change that it
would need, and that change would be a second batch of the core (plan Section 1.6). This step
makes no change to the core. A statement that can be written but whose proof is long may stay
without proof in the trial (`sorry`, plan Section 7.4); the result says which, and the test then
counts as written, not as passed.

**(S1) Holding times (L4 as amended; ruling 48; plan decision 2).** On a form
`G : EventGameForm S X K D` with a general `D`, the metric gives two functions of a law, a weight
`δ : D → K` and a discounted length `ℓ : D → K`, and a state policy `σ` with `σ.OnMenu G`.

- `Shape.timeIntegral G δ ℓ σ f cont`: the expected discounted time integral of a function `f` of
  the state, the kind of aggregation over time that plan decision 2 takes for long-term power in
  continuous time. During the wait of a move the world is in the source state, so the move
  contributes `ℓ (G.hold m) • f m.src` and passes on the value of its landing state with the factor
  `G.weight δ m`; `cont` is the value at terminal states. It is `Staged.linear` with these data.
  Statements: locality, the defining equation and uniqueness (from `Staged.linear_local`,
  `Staged.value_eq`, `Staged.value_unique`).
- The two families of laws in the library: for `D = WaitLaw K`, `δ = WaitLaw.discount ω χ` and
  `ℓ = WaitLaw.length ω χ`; for `D = ProbabilityMeasure ℝ≥0`, `δ = laplaceWeight ω` and
  `ℓ μ = (1 − laplaceWeight ω μ) / ω`. Statements: over ℝ with `χ = expFactor ω` and `ω ≠ 0`, the
  length of a fixed wait `d ≥ 0` is the integral of `exp (−ω t)` over `[0, d]`, for both families.
- The world time in the state (ruling 48 (b)). If `G.TimeInState fixed t` and
  `G.InstantSubmoves`, and the weight satisfies `δ (fixed d) = χ d` and `δ NoWait.noWait = 1` for
  a factor function with `χ 0 = 1` and `χ (a + b) = χ a * χ b`, then the weight of every move of
  `G` is `χ (t m.dst − t m.src)`, and the product of the weights along a history from `x₀` is
  `χ (t x − t x₀)`, where `x` is the end state of the history. Statements:
  `Shape.weight_timeInState` and `Shape.historyWeight_timeInState`.

What it tests: that a metric reads the law of a move through functions of the law of its own,
for every `D`, with no datum of the model beyond `hold`; and that, with the time in the state, the
weight of a path is a function of the time that has passed. The original test of L4 (a rate that
changes the support, or an occupation kernel that needs a law relating it to the kernel) lapsed
with the amendment of L4: a weight 0 cuts the continuation of a move but not the support of the
form, on which locality is stated.

**(S2) The recursion for ρ = 1, and beyond (L5).**

- (S2a) The positive form, a sum over events. `Shape.eventSum G w σ f`: every waypoint move
  contributes `w m • f m.dst` and passes on its landing value with the factor `w m`, where
  `w : Move S X → K` is the weight of a move; the expected weighted sum of `f` over the states
  reached at waypoints is then `f x` plus the value at `x`. It is `Staged.linear`. Statements:
  locality, the defining equation, uniqueness.
- (S2b) The logarithmic form, over ℝ. `Shape.logEventSum`: the recursion for
  `−logb 2` of the positive form, written directly as a staged recursion with values in ℝ whose
  draw stage is not linear. Statements: locality, and, if `f > 0` and the weights and the policy
  are non-negative, that its value is `−logb 2` of the value of (S2a) at every state. This is the
  test that L5 names: a recursion that is not of the form V = c + KV.
- (S2c) Natural ρ = 2 (added to the plan's list; register EM-9 leaves general ρ to task 3.2).
  `Shape.momentPair`: the first two moments of the weighted sum of (S2a), with values in `K × K`
  and two weight functions, `w₁` for the rate ω and `w₂` for the rate 2ω; the second component
  reads the first, so the factor is not a scalar and the recursion is not `Staged.linear`.
  Statements: locality, the defining equation; the first component is the value of (S2a).

What it tests: whether the staged recursion, with values of any type, carries the forms of the
paper's kind that are not linear, and whether a moment recursion needs more of the model than
`hold`; it needs a second weight of the same law, which the metric computes (plan decision 2,
amendment of L4).

**(S3) Cells that depend on the path (L6).** A goal given by a deterministic automaton: a type
`Q` of automaton states, a transition `next : Q → X → Q` read at the landing state of every
waypoint move (a sub-move leaves it unchanged; decision 1), a set `acc : Q → Bool` of states at
which the goal is attained, and a state policy `σ q` for every automaton state (the believed
behaviour for the current aim; model design, Section 5.3).

- `Shape.autoCap G w σ next acc cont`: a staged recursion on `G` with values in `Q → K`, so that
  no product of the form with the automaton is built. At `q` with `acc q` the value is 1; otherwise
  the moves contribute nothing and pass on `w m` times the value of the landing state at the next
  automaton state. Statements: locality (given `(σ q).OnMenu G` for every `q`), the defining
  equation, uniqueness.
- Two instances: `Q = Option ℕ` with the listed cells of a sequence goal (`none` when the goal is
  lost), and `Q = List X`, the waypoints reached so far, with which every goal that is a set of
  finite waypoint sequences is a goal of this kind. Statement: for the first, the value at
  `some 0` is `seqCap` of `Power/Metrics.lean` with the same legs (it may stay without proof; it
  checks the encoding, not the shape).

What it tests: whether a waypoint-sequence goal that is not a linear system on states and numbers
of cells passed can be written without changing the core.

**(S4) A decision rule that reads the state (L11 as amended).** The policy that a decision rule
of decision 13 makes from values of actions at the state (in (S5)) is a state policy. Statements:
the linear metric evaluates it (it is an argument of `Staged.linear` like every state policy); a
condition under which it reads the AI player's information state (`StatePolicy.ReadsInfo`); and
a small form on which it does not, so that by `StatePolicy.readsInfo_iff` it is the lift of no
joint policy of that player, while the machinery still evaluates it. The test of joint
goal-conditioned policies under L11 is overtaken: the believed behaviour is a joint policy on the
tuple of the information states (rulings 4 and 12).

**(S5) The joint recursion of decision 13 (L12).** The AI players are a set of movers
`ai : S.M → Bool`. A decision rule is `rule : List S.A → (S.A → K) → FinDist K S.A`, from the menu
and the values of its actions to a law on the menu, with two named hypotheses: it charges only
actions of the list (`Shape.RuleOnList`), and it reads the values only at actions of the list
(`Shape.RuleMenuLocal`) (decision 13 as amended: a total, single-valued map from the values of the
available actions to a distribution; the tie rule is part of the rule).

- `Shape.joint`: a staged recursion with values in `(Γ → K) × K`: capability-like linear
  components indexed by a type `Γ`, each with its contributions, factors, continuation and state
  policy of the other movers (the believed behaviour for the aim `g`), and one aggregate component
  whose contribution at a state is a function `F x c` of the capability components `c` at that
  state, under the believed behaviour without an aim. At a move of an AI player, the act stage
  applies the rule to `score ∘ q`, where `score : (Γ → K) × K → K` reads the value of a
  state–action pair (for the paper's kind, the aggregate component), and averages all components
  under the resulting law. Statements: locality, given the two hypotheses on the rule and the
  policies on the menu; the defining equation; uniqueness.
- `Shape.inducedRule`: the law that the rule gives at a pending move `(x; e, y)` from the value of
  the joint recursion. It is a function of `x`, `e` and `y`. Statement: if the scores of the
  actions at `(x; e, y)` do not depend on `x` (`Shape.ScoreSourceBlind`; for example when the rule
  reads only the values of the landing states, as the paper's rule does), it is a state policy,
  and each capability component of the joint value is the value of `Staged.linear` under the
  policy that combines the induced rule for the AI players with the believed behaviour for that
  aim (`StatePolicy.updateGroup`); the same for the aggregate component.
- A small form on which the scores depend on the source state, so that the induced rule differs
  at two pending moves with the same event type and pre-event state and is no state policy.

What it tests: the plan expected an operator that is not local although its value is well defined.
Whether it is local depends on the two hypotheses on the rule; the test states which.

**Open points, with working defaults.**

1. The base of the logarithm in (S2b): 2, as in the paper (`Real.logb 2`).
2. The automaton of (S3) reads landings of waypoint moves only, as the core's `seqKernel` does
   (decision 1; core-design question 5).
3. The decision rule of (S5) takes the menu as a list and the values as a function on all actions,
   with the two hypotheses named above; this matches `Staged.withChoice`, which folds over the
   menu.
4. In (S5) the AI players' events use the rule for every component, and the other movers' events
   use the believed behaviour of the component (the aim `g`, or none for the aggregate).

**The comparison (question 13 of plan Section 10).** The criterion is the user's: the
representation in which parts (c) to (e) need less code beyond the mathematical statements
(casts, transport lemmas, auxiliary definitions; plan Section 4.7); if the two do not differ in
this, the predicate is taken. Parts (c) and (d) exist in both representations
(`Trial/Power/Objects.lean`, `Trial/Power/Operations.lean`). Part (e) exists on the type only
(private `drafts/part-e/`). The comparison therefore:

1. classifies every declaration of parts (c) and (d), and of the parts of `Trial/Power/Round.lean`
   that they use, as a mathematical statement, a cast, a transport lemma or an auxiliary
   definition, for each representation, and counts declarations and lines without doc comments;
2. writes a sample of part (e) on the predicate, privately beside the draft: the readings of the
   level C and the readings of one axiom about products, (L5); and counts the same for the sample
   and for the same predicates on the type;
3. applies the criterion and states the comparison and its outcome, with the counts.

The comparison is a result for the note of Checkpoint 2, where the user can overrule it. It
quotes nothing of the unpublished paper.

**Result of the shape tests (12 December 2026).** `Trial/Power/Shape.lean` compiles with the
options of the build, has no `sorry`, and is covered by the axiom audit (only `propext`,
`Classical.choice`, `Quot.sound`). All five tests pass against the core as it is; no core change
is needed. Each test's declarations are listed in the header of the file. Results for the note of
Checkpoint 2:

- (S1) The time integral reads a move's timing only through `hold`, for every type `D`; the
  discounted length of a fixed wait is the integral of `exp (−ω t)` over `[0, d]` for both families
  of laws; with the time in the state, the weight of a move needs only `χ 0 = 1`, and the weight of
  a history is the factor of the time from its start to its end.
- (S2) The positive form and the moment pair for ρ = 2 need nothing of the model beyond `hold`;
  the moment pair needs a second weight of the same law, which the metric computes. Correction of
  the specification: the logarithmic form is `−logb 2` of `f x` plus the value of (S2a), the
  expected sum with the start state included (positive when `f > 0`); `−logb 2` of the value of
  (S2a) alone is not the value of such a recursion, since that value is 0 at terminal states.
- (S3) A goal given by an automaton is a staged recursion with values in functions of the
  automaton state, without a product of the form with the automaton; for sequence goals it equals
  `seqCap` (`autoCap_seq`, proved).
- (S4) The policy of a decision rule that reads the state is evaluated like every state policy; on
  a small form it is the lift of no joint policy.
- (S5) The joint recursion of decision 13 is local under the two hypotheses on the rule; the
  operator that L12 expected to be not local is local. What depends on the source state is the
  induced rule: when the scores do not read the source, it is a state policy and every component
  is a linear value under it (the aggregate component: its contribution at the state plus such a
  value, since `Staged.linear` has contributions on moves only); on a small form the scores read
  the source and the induced rule is no state policy, while the recursion stays local. This bears
  on decision 13: a policy model of the AI players that is a function of metrics which read the
  source state of a move is a function of the pending move, not a state policy.

Choices of the file, easy to reverse: the hypothesis on the weight of fixed waits is asked for every
duration; positivity hypotheses are pointwise on all data; the data of the joint recursion are one
record (`JointSpec`) over a commutative ring; the induced rule is taken from the value with the
continuation 0 below the rank; `argmaxRule` serves only the examples.

**Result of the comparison (12 December 2026; counted by an agent, not checked independently).**
Every declaration of parts (c) and (d), with the parts of
`Trial/Power/Round.lean` and `Waypoints.lean` that they use, and a compiled sample of part (e) on
the predicate (the readings of the level C and of (L5), 25 predicates) against the same
predicates on the type, was classified as a mathematical statement, a cast, a transport lemma,
or an auxiliary definition or helper lemma, and counted in lines of code without comments.
Code beyond the mathematical statements, type against predicate: 49 against 420 lines with
helper lemmas, 36 against 90 without them, 36 against 42 in definitions alone. The difference
lies in part (d): the predicate proves closure under adding a goal and under the product along
a matching clause by clause (`IsRound.addGoal`, `IsRound.prod`, with helper lemmas that take the
moves of a product apart), where the type has most clauses by construction and states
`RoundModel.prod_wf` without proof. In part (e) the auxiliary definitions correspond one to one
(31 against 33 lines), and the statements on the predicate are 70 % longer: every situation
carries the witnesses of `IsRound` and the clauses `h ∈ humans`, `stage x = 0`, (L5) a matching
with four hypotheses, and every object the metric's discount rule. Applied as worded, the
criterion gives the type. What would change it: the interpretation of the type in the general
layer (325 lines of `Round.lean`, five statements without proof), which parts (c) to (e) of the
type need as soon as an axiom on the type is applied to an object of the general layer, such
as a candidate of Stage 3; counted to the type, the totals are 374 against 420 before those
open proofs. Further: the open proofs on the type (`prod_wf`, `addHuman_wf`, `prod_stepLaw`);
the operations not written for the predicate (adding a human, the delay), without which (P4),
and (I6) and (P5) in the reading with the delay, can be stated on the type only; and whether
the length of a statement counts. The user can overrule the result at Checkpoint 2.
