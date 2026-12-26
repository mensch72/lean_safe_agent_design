# The goal-revelation paper and its Lean development: digest, and how it is taken over

Status (25 December 2026): the copy is made (option (ii), the user's decision of 3 December; plan
task 3.10 (a)); of the bridge theorems of Section 3 (plan task 3.10 (b)) the one for the capacity is
proved in the trial, the others are planned. Source: Ruiz-Serra, Gavenčiak and Heitzig,
"Goal Revelation as a Bridge Between Information-Theoretic Empowerment and Capability-Based Human
Power" (arXiv:2611.07247; the draft of version 2, dated 23 November 2026, is in private storage),
and the repository
`RuizSerra/revealing-goals` (MIT licence; Lean 4.35.0, Mathlib v4.35.0, branch `lean-v2`, directory
`lean/`, 18 files, about 6,500 lines, no `sorry`, standard axioms only according to its `audit.py`).
The copy in this repository, `RevealingGoals/`, builds unchanged under Lean and Mathlib v4.36.0, and
its axiom audit here (`lake build AuditRevealingGoals`) reports 890 declarations and the standard
axioms only.

## 1. What the paper proves

Setting: one human, one robot folded into the induced channel (a Markov robot policy), full
observability, discrete time, a finite window of T steps, a finite goal family 𝒢_h of N goals,
all over ℝ.

- **Trajectory goals with certificate times** (Definition 1): a goal is a set Ξ_g of trajectories;
  τ_g(ξ) is the first t at which the prefix ξ_{0:t} alone guarantees ξ ∈ Ξ_g;
  C_h(s, g) = E[γ_h^τ_g 1(ξ ∈ Ξ_g)]. For "reach S_g before S^⊤" this is the paper's recursion
  (Lean: `capability_eq_capRec`, for Markov policies). First-outcome goals make the sets disjoint.
- **The chain** (Theorem 4.1, `Game.bridge_chain`): for any goal-conditioned, history-dependent
  human policy, uniform prior, disjoint goals, 0 ≤ γ_h ≤ 1, ζ ≥ 1:
  B(I_h) ≤ I(G; ξ | s) ≤ I(A_h → ξ | s) ≤ 𝔈_h(s), where B is a Fano floor, strictly increasing
  in I_h on I_h ≥ 0 and reaching log₂ N, and 𝔈_h is the closed-loop T-step channel capacity
  (directed information; in this project: `KlyubinEmpowerment`).
- **Both converses fail.** Proposition 2: an environment family where the capacity-maximising
  robot policy leaves revelation and every capability at zero, with a margin unbounded in the
  number of goal-irrelevant toggles. Proposition 3: revelation is invariant under relabelling
  which goal goes with which behaviour, while a fixed-point-free relabelling sends every
  capability to zero.
- **Decompositions and floors**: equivocation = goal–policy aliasing + policy–trajectory ambiguity
  (Proposition 1); a satisfaction floor for overlapping goals from two loggable statistics
  (Theorem 6.1); a Bayesian reading of I_h as a log-evidence, I_h = log₂ N + log₂ p(O = 1 | s)
  with p(O = 1 | s, g) := C_h^ζ.

## 2. Points of contact with this project

1. **`KlyubinEmpowerment` and task 3.8 (h).** The paper is the comparison that task 3.8 (h) asks
   for, done for one formula of IP. Propositions 2 and 3 are ready-made separating constructions:
   candidate test cases for the goal-free axioms of task 3.8 (h). First look, not checked: with
   γ_h = 1, deterministic dynamics and all trajectories of the window as goals, IP = log₂ of a
   count of trajectories and 𝔈_h = log₂ of the number of distinguishable trajectories, so the two
   seem to differ there only by which trajectories are counted; the distinguishing axioms will
   then have to involve stochasticity (ζ > 1 penalises noise, capacity ignores it) or the policy
   model (bounded rationality), as the EMPO paper's Proposition 3 (`prop:klyubin`) suggests.
   *State (25 December 2026):* `notes/goal-free.md` has goal-free axioms with verdicts for the
   individual power of the published note and for `KlyubinEmpowerment`, without bounded rationality:
   the two differ by how they read chance, as expected here. Its Section 11 states the chain of the
   paper for situations: goals as disjoint sets of outcomes, any way to pursue them, the same floor,
   and a lower bound of the
   entropy-regularised version of `KlyubinEmpowerment` by the individual power
   (`Trial/GoalFree/Revelation.lean`, `SafeAgents/GoalFree/Floor.lean`). The capacity `empow` of the
   copied library is `KlyubinEmpowerment` of the whole play, taken as one situation
   (`empow_eq_klyubin`, `SafeAgents/GoalFree/RevealingGame.lean`), so the chain holds with it for
   every game of the paper. The paper's individual power, with the best way to pursue each goal, is
   `ζ` times the metric that the goal-free axioms force on prospects with random times
   (`exists_indPower_eq`, `indPower_of_axioms`, `Trial/GoalFree/RevealingPower.lean`), and the chain
   can start from it (`power_chain`).
2. **Trajectory goals (G1, question B4, decision 10).** Definition 1 is a general GAC for goals
   that are sets of trajectories in a finite window, with the certificate time as the discount
   clock. It is a *candidate* (a row of the verdict matrix at step G1), not an axiom; but any
   restatement of (C1)–(C6) for trajectory goals should be checked against it. Its footnote 4
   notes that on non-tree graphs, at γ_h < 1, the certificate can come strictly earlier than the
   first entry into the prefix-tree goal: a concrete case for question B4 and step G1.
3. **Departures from the EMPO paper's axioms, made there for convenience**: γ_h = 1 admitted (and
   used in all instances), coverage (G1) dropped, goals certified at time 0 excluded (so I_h can be
   −∞), ζ ≥ 1 instead of ζ > 1. γ_h = 1 is exactly the case in which the (C3)/(I7) conflict
   disappears (`notes/power-axiomatics.md`, Section 2).
4. **The Bayesian reading of I_h** might give another route to the IP-level form (an axiom on
   log-evidence instead of (I6)/(I7)). Speculative; noted for Phase A step A6.
5. **Method.** Its audit freezes every definition and statement in `baseline/` before any proof
   and re-checks them unchanged up to whitespace (`audit.py`, `make_check.py`). The same discipline
   fits Phase A well: the axiom statements should not drift while proofs are found (plan rule 37).

## 3. How it is taken over

- **Not into the core, not into `Power/Axioms`.** Its quantities are formulas (candidates), and
  information quantities need logarithms, so they live over ℝ only. Phase A is unaffected except for
  points 2 to 5 above, which go into the notes of the axiomatics.
- **The copy: done** (option (ii), the user, 3 December 2026). Their `lean/RevealingGoals` (branch
  `lean-v2`, commit 56efe0f) is in this repository as the Lake library `RevealingGoals`, outside the
  default build, with their licence and attribution. No change was needed for v4.36.0. Reason given
  for a copy: it can later be adapted, for example by renaming (`empow` to `KlyubinEmpowerment`) or
  by rebasing parts on the core. Every change is recorded in the copy's README, so that the relation
  to their audited version stays traceable.
- **A comparison library `Bridges/RevealingGoals`: planned** (plan task 3.10 (b), Phase B), outside
  the default build, like `Bridges/GameTheory`: bridge theorems from this project's models into the
  `Game` structure of the copy. For one human, a Markov robot policy and first-outcome reach goals,
  the project's GAC (in `Power/Metrics`) equals `Game.capability` and IP equals their `indPower`;
  their chain then applies to the project's IP. Their `empow` is referred to as `KlyubinEmpowerment`
  there. The copy, this bridge and, since ruling 121, the trial folder `Trial/GoalFree/` are the
  only places where a channel-capacity quantity is defined or used (plan Section 2.4).
- **When.** The bridge theorems: after the IP form is selected (Phase B of the IP level) and task
  3.8 (h) has begun; their statements go to the user first. They are not a criterion of Checkpoint
  3.
