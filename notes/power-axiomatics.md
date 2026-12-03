# Axiomatics of the power metrics: starting point and path of generalisation (draft)

Status: a draft for the user's review (3 December 2026). Everything here may change; nothing here is
a decision, and no formula below is adopted. The workflow is plan task 3.8 ("Workflow for
characterisations").

## 1. Starting point: the setting and characterisations of the EMPO paper (ADT 2026 version)

**Setting (S-ADT).** Discrete time with steps of equal length; full observability (policies read the
state); many humans and one robot; a finite, acyclic stochastic game form with terminal states; for
each human h a set 𝒢_h of reach goals (sets of states) with coverage (G1); human policies
π_h(s, g_h), the robot's policy π_r.

**The chain and what the paper proves about each level.**

| Level | Axioms | What the paper's proposition gives |
|---|---|---|
| GAC_h^g(s) | (C1)–(C6) | a quasi-arithmetic recursion 1[s ∈ g] + 1[s ∉ g ∪ T] F(E f(GAC(s′))); the form f = id, F = γ_h · id is a *pragmatic choice*, not derived |
| IP_h(s) | (I1)–(I7) | (I1)–(I4): separable, F(Σ_g f(GAC)); with (I5): f strictly convex; with (I6): f(x) = α x^ζ, ζ > 1; with (I7): IP_h = λ ld Σ_g GAC^ζ |
| PP(s) | (P0)–(P8) | separable; f(x) = −α 2^(−ξx); PP = −λ ld Σ_h 2^(−ξ IP_h) |
| TP(s_≥t) | (T1)–(T8) | three forms; the paper picks −λ ld Σ_u γ_r^(u−t) 2^(−η PP(s_u)), η > 0 |
| LP(s) | (L1)–(L5) | three forms; the paper picks −λ ld E 2^(−ρ TP), ρ > 0 |

Known points to settle first (all in the plan): the necessity proofs rest on three representation
results, used as named hypotheses (Q1 to Q3, rule 8a); paper axiom (I7) fails for the paper's
equations (1) and (2) with γ_h < 1 under a synchronous product (question E2); (I7) and the other
composition axioms need a precise product of game forms; and the GAC level is characterised only
up to f and F.

**Candidate axioms that select the paper's GAC choice** (the user asked for them, 3 December
2026; a hand derivation, to be checked in Lean; independence not yet examined). Write the paper's
form as GAC(s) = F(E f(GAC(s′))) for s ∉ g ∪ T, normalised so that f(0) = 0, and let "fail" be a
terminal state outside g (GAC = 0 by (C2)).

- **(CF) Failure scaling.** Mixing the successor law with an independent probability 1 − p of
  "fail" multiplies GAC by p. Applied to a sure goal successor: F(p f(1)) = p F(f(1)) for
  p ∈ [0, 1], so F = c · id on [0, f(1)], which is the whole range of E f.
- **(CR) Timing of risk.** A risk of failure that comes one step earlier or later gives the same
  GAC: s → s₁ → (p: state of value x, 1 − p: fail) and s → (p: s₁′, 1 − p: fail), s₁′ → state of
  value x, have equal GAC. With F = c · id: f(p z) = p f(z) for z = c f(x), so f is linear on
  [0, γ], γ := c f(1), which holds every value of a state outside g; so
  GAC(s) = β E[x; x < 1] + γ P(x = 1), β := c f(γ)/γ.
- **(CD) Consistent delay.** Deterministic s₀ → s₁ → s₂ with s₂ ∈ g and s₀′ → s₂:
  GAC(s₀) · GAC(s₂) = GAC(s₁) · GAC(s₀′), i.e. the second step of delay costs the same factor as
  the first. This gives β γ = γ², so β = γ, and GAC(s) = γ E GAC(s′) with γ = F(f(1)) ∈ (0, 1)
  by (C3).

The derivation is algebraic: it needs no continuity beyond what (C1)–(C6) already give, so it may
hold over every ordered field. An alternative to (CF) and (CR), not checked: GAC depends only on
the law of the time at which g is first reached, plus (CD).

**Can (CF) be replaced by multiplicativity over independent success factors?** (the user's
question, 3 December 2026; notes, not checked.)

- *Across games* (the GAC analogue of (I7)): for an independent product of two games and the
  conjunction g¹ × g², demand GAC = GAC¹ · GAC². This fails for the paper's GAC with γ < 1: in a
  one-shot product the conjunction is reached in one step, GAC = γ p₁ p₂, while
  GAC¹ · GAC² = γ² p₁ p₂; in general the conjunction is discounted by the later of the two hitting
  times, the product by their sum. This is the GAC-level form of question E2, so this version
  cannot select the paper's form.
- *Within one step* (independent factors of one transition): with G(p) the GAC of a one-step
  lottery that reaches g with probability p, demand G(p q) G(1) = G(p) G(q). With H = G/G(1) this
  is H(p q) = H(p) H(q), H(1) = 1; with (C5) (monotone, continuous) H(p) = p^a for some a > 0
  (Cauchy's multiplicative equation; needs continuity, so over ℝ, unlike (CF), which is
  algebraic). It does not fix a: a = 1 needs a further axiom. On one-step lotteries a merges with
  ζ at the IP level (Σ (p^a)^ζ = Σ p^(aζ)), so a = 1 may be a normalisation (GAC calibrated as a
  probability) rather than a substantive axiom; whether that survives multi-step recursions,
  together with (CR) and (CD), is open.
- *The user's conjecture (3 December 2026):* the higher-level axioms, (I7) and its analogues (P8),
  (T8), (L5), may enforce a = 1, so that within-step multiplicativity suffices at the GAC level.
  A first look (not checked): on one-shot products, G(p) = G(1) p^a makes (I7) fail by the
  constant ζ ld G(1) whatever a is, i.e. by the discount issue of question E2, so one-shot
  products alone do not seem to fix a; multi-step products, or (I7) once E2 is settled, might.
  To be examined in the verdict matrix.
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
  synchronous products (exact hypotheses to be fixed when it is stated).
- *Which to keep.* The user's working view: (C3) is more important than (I7). Reason given: when
  γ_h^ζ > γ_r, the robot has an incentive to commit to everything at time zero and to cease to be
  flexible (an argument to be made precise; it relates to the commitment results of the paper
  and the dynamic-consistency note). Keeping (C3) need not lose all of (I7): a weakened (I7) under
  option (b) or (c) above may still fix F = λ ld at the IP level; to be examined.

**Abstract objects at this level.** Each level is a function of what the level below delivers,
over a class of models: GAC of (game form, profile, human, goal, state); IP of the family of
capabilities (GAC_h^g(s))_{g ∈ 𝒢_h}; PP of (IP_h(s))_h; TP of a sequence of PP values; LP of a
distribution of TP values. The operations the axioms use are named in the axioms themselves:
adding an unreachable goal (I4), discounting all capabilities alike (I6, P5, T7, L4), transfers
(I5, P6), adding an all-powerful human or final state (P4, T4), prepending (T5), swapping (T6), and
independent products (I7, P8, T8, L5).

**First work item.** State S-ADT, the axioms and the propositions in Lean as the paper has them
(the I- and P-levels first, whose characterisations are complete);
prove sufficiency for the paper's formulas (with each axiom checked, rule 34); prove the
reductions to Q1–Q3 (necessity); settle E2; then independence (counterexamples over ℚ).

## 2. Path of generalisation

**Bridge step G0 (inside S-ADT): goal sets → trajectory goals, from the same axioms.** Restrict
S-ADT to tree-shaped game forms with singleton goals, 𝒢_h = {{s′} : s′ ∈ S}. On a tree, reaching
{s′} from s means following the unique path from s to s′, so a singleton goal is a trajectory goal
(the path; the empty sequence is the goal {s}, with GAC = 1), and singletons off the subtree of s
have GAC = 0, which (I4) makes irrelevant. With the paper's GAC and IP this gives
IP_h(s) = ld V_h(s), where V_h is the trajectory count (N2 below), provided h's policy for the goal
{s′} aims at the next state on the path (the stepwise hypothesis of plan Section 5.6). To be proved:
this equivalence, and the restatement of the axioms that produce it as axioms on the count V_h
directly. The trajectory form has one level of aggregation less: GAC and IP merge into the count,
and there is no goal set.

**Then the trajectory form is generalised, one kind of data at a time** (the user,
3 December 2026). Each step adds data and must satisfy a *compatibility axiom*: restricted to the
previous setting, the new formula is the previous one. A step may replace axioms of the previous
setting (for example a symmetry by a consistent weighting). If no formula is compatible, the
earlier step is revisited.

| Step | What changes | Axioms likely affected | Notes |
|---|---|---|---|
| G1 trees → acyclic graphs | a state no longer determines its history | REC (recursive computability); which events enter a goal's sequence (question B4) | trajectory goals are sequences of waypoints, not states |
| G2 weights on states | w = Ψ/p₀ in finite models | the symmetry among goals (from (I1)) replaced by invariance under splitting into micro-states | the note's (W1), (W2) |
| G3 unequal step lengths | durations δt per step; discounting per unit time | (I6)-type delay invariance; the levels above (T5)–(T7) | merging consecutive steps; see Section 3 |
| G4 partial observability | information maps; policies read information states | (C1), the recursion | the human model π_h(b_h(x), g_h) |
| G5 events in continuous time | the event game form; several robots | everything about steps | the measurable layer |
| G6 weights on humans and on actions | weights w_h; action weights | (P1) anonymity | candidates from the user's draft (private) |

The order of G2 and G3 is open. **The general goal-set version** (IP over an arbitrary 𝒢_h with
(G1)) is generalised afterwards, once the trajectory form works; it keeps the goal level.

## 3. Operations needed beyond the paper (to be made precise when their step comes)

1. Splitting a state into micro-states with the same future, nature spreading by weight (G2).
2. Merging two consecutive steps (G3). Open: whether the merged step's successors are the states
   s″ (two-step goals then lose their intermediate state, and the merged reach probabilities are
   not determined by the unmerged ones) or the pairs (s′, s″) (exact).
3. Inserting an event that h does not aim at (G1 and G5; question B4).
4. A product of game forms that is exact for the composition axioms (all levels; question E2).

## 4. Candidate formulas for the generalisations (test objects only)

| Id | Form | Step | Source |
|---|---|---|---|
| N2 | V(s) = 1 + 1[s ∉ T] γ_h^ζ Σ_{s′} q(s, s′)^ζ V(s′) | G0 | trajectory-power note, eq. (2) |
| N2-w | as N2 with w(s′)^(1−ζ) q(s, s′)^ζ | G2 | trajectory-power note, kernel K |
| D-t, D-w, D-dir, D-a | time-weighted, weight, Dirichlet and weighted-action variants | G3, G2, G6 | the user's draft (private storage) |

Questions already raised (to become verdicts): whether REC forces every event to be a step (B4);
inserting a zero-duration deterministic event under absolute weights; whether D-t agrees with N2 at
unit step length; the exponent of w in D-a.
