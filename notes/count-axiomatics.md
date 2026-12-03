# The trajectory count: abstract object, operations, candidate axioms (draft)

Status: a draft for the user's review (3 December 2026). Everything here may change. Nothing here is
a decision, and no formula below is adopted: candidate formulas are test objects, like the variants
of the responsibility work. The workflow is plan task 3.8 ("Workflow for characterisations").

## 1. Why a separate object

An axiom speaks about how the count changes when the model changes. So the count must be a function
of models, and the changes must be named operations on models. This file fixes a first, small class
of models, the operations, and the special cases in which the first characterisations are sought.
The class is chosen so that each later generalisation adds data, and each special case is the
general case with some data held fixed.

Choosing the object already contains assumptions. Those are listed in Section 5 as axioms of their
own, so that they can be examined like the others.

## 2. The base object (special case S0)

A **count model** for one human h is
𝔐 = (S, T, N, q, γ), with

- a finite set of states S and a set T ⊆ S of terminal states;
- for every s ∉ T a finite, non-empty set N(s) ⊆ S of successors, such that the graph has no cycle
  (a rank, as in the core);
- for every s ∉ T and s′ ∈ N(s) an *aimed reach probability* q(s, s′) ∈ (0, 1]: the probability
  that the next event lands at s′ when h aims at s′ (in the core: the aiming map, the closed kernel
  and the other agents' profile give it; Section 4);
- a discount factor γ ∈ (0, 1] per step.

In S0 every step has length 1, every state has weight 1, every event is h's to aim at, and there is
one human. The values lie in a generic ordered field K (Section 8.1 of the plan), with ζ a
parameter where it appears.

A **count functional** is a map C that gives, for every count model 𝔐 and state s, a value
C_𝔐(s) ∈ K.

**Derived data: trajectory goals.** A trajectory goal from s is a finite sequence
g = (s¹, …, sᵏ) with s¹ ∈ N(s) and s^(i+1) ∈ N(s^i), the empty sequence (k = 0) included. In S0,
when h aims at each next target in turn, its capability is
p(g | s) = Π_{i=1..k} γ q(s^(i−1), s^i), with s⁰ = s.
That this product is the capability is itself an assumption about the human model (the aiming map
of the trajectory-power note), not a definition of the framework (question B5).

## 3. Generalisations, each adding data

| Case | Added data | Restriction back to S0 |
|---|---|---|
| S1 unequal step lengths | a duration δt(s) > 0 per non-terminal state (or per transition); γ becomes a rate, per unit time | δt ≡ 1 |
| S2 weighted states | weights w(s) > 0 (finite form of Ψ/p₀) | w ≡ 1 |
| S3 events of others | events that h does not aim at, with their own landing laws; information of h | no such events |
| S4 several humans; weighted actions | a set of humans with weights; weights on actions | one human; weights 1 |
| S5 continuous time | the measurable layer | the finite layer |

Each generalisation must satisfy a **compatibility axiom**: restricted to the special case, the
general functional is the special one. A characterisation in a special case is kept only if the
general case is compatible with it; otherwise the special case is revised, not silently extended.

## 4. Link to the core

A finite event game form, a human h, an aiming map for h and a profile of the others give a count
model: q is computed from the closed kernel and the aiming map. This map from game forms to count
models is a definition to be stated once the object is approved (S3 makes it non-trivial: which
events are steps is question B4).

## 5. Operations on count models (to be made precise)

1. **Relabelling** states by a bijection.
2. **Merging successors with equal futures**: two successors s′₁, s′₂ of s whose sub-models from
   them are isomorphic are replaced by one.
3. **Splitting a state into micro-states** (S2): s′ with weight w is replaced by s′₁, …, s′ₘ with
   weights w₁ + … + wₘ = w, the same future, and q(s, s′ᵢ) = (wᵢ/w) q(s, s′), i.e. h cannot steer
   within s′ and nature spreads by weight. The inverse is a merge.
4. **Merging two consecutive steps** (S1): s → s′ → s″ becomes one step of length δt(s) + δt(s′).
   *Open:* what the merged model's successors are. If they are the states s″, two-step goals lose
   their intermediate state and the merged q is not determined by the unmerged one (aiming at s″ in
   two steps is a new plan). If they are the pairs (s′, s″), the intermediate state is kept and the
   merge is exact. The choice decides what the axiom says.
5. **Splitting a step in time**: only defined where a model of the step in finer time exists; in
   the finite layer merging is the primitive, splitting its partial inverse.
6. **Inserting an event** (S3): a step that h does not aim at, for example deterministic or a chance
   event, inserted between two steps. This operation carries question B4.
7. **Product of independent models** (several humans or independent sub-systems), for composition
   additivity (paper axiom I7; question E2).

## 6. Candidate axioms (codes provisional)

| Code | Informal statement | Case | Source |
|---|---|---|---|
| REL | invariance under relabelling of states | S0 | new |
| GOAL | C depends on the model only through the family of capabilities of trajectory goals | S0 | the note's definition, as an axiom |
| REC | recursive computability: C(s) is a function of the data at s and the values C(s′), s′ ∈ N(s) | S0 | the user, 3 December 2026 |
| TERM | C(s) = 1 at terminal states (the empty goal) | S0 | the note; plan decision 1 amendment |
| MONO | C is non-decreasing in each q(s, s′) | S0 | new |
| MERGE-EQ | invariance under merging successors with equal futures (operation 2) | S0 | new |
| SCALE | the scale-invariance axioms of the EMPO paper that force a power ζ (Q2 of task 3.8) | S0 | EMPO paper |
| MERGE-T | invariance under merging consecutive steps (operation 4, in the form chosen) | S1 | the user's draft (private) |
| SPLIT-S | invariance under splitting into micro-states by weight (operation 3); with equal weights it acts as a symmetry among states (to be made precise) | S2 | the user's draft (private); the note's (W1), (W2) |
| INS | invariance (or a stated change) under inserting an event h does not aim at (operation 6) | S3 | question B4 |
| ADD | composition additivity under products (operation 7) | S4 | EMPO paper (I7) |
| COMP-i | compatibility of case Si with its restriction | all | Section 3 |

## 7. Candidate formulas (test objects, not proposals)

| Id | Form | Case | Source |
|---|---|---|---|
| N2 | C(s) = 1 + 1[s ∉ T] γ^ζ Σ_{s′} q(s, s′)^ζ C(s′) | S0 | trajectory-power note, eq. (2) |
| N2-w | as N2 with w(s′)^(1−ζ) q(s, s′)^ζ | S2 | trajectory-power note, kernel K |
| D-t, D-w, D-dir, D-a | time-weighted, weight, Dirichlet and weighted-action variants | S1, S2, S4 | the user's draft (private storage) |

Questions already raised about the candidates (to become verdicts): whether REC forces every event
to be a step (B4); the effect of inserting a zero-duration deterministic event under absolute
weights; whether D-t agrees with N2 at unit step length; the exponent of w in D-a.

## 8. Order of work

S0 first: state REL, GOAL, REC, TERM, MONO, MERGE-EQ, SCALE in Lean on the S0 object; test N2
against them (prototype, then Lean); attempt the characterisation of N2 in S0. Then S2 (weights:
SPLIT-S replaces the equal-weight symmetry), S1 (time), S3 (events of others, B4), S4. At each
step: compatibility with the previous case, the verdict matrix, impossibilities, and the user's
decisions on weakenings.
