# Candidate axioms on updating rules: a catalogue for plan task 2.5 (draft, 14 December 2026)

A catalogue of candidate axioms on the rules by which an AI player updates its belief, for plan
task 2.5 after ruling 54. It continues the section "Updating rules" of the result of
`notes/mind.md`, whose candidates and axioms it takes as given, and it adds axioms from the
literature on why to condition, on revision and update, on events of probability zero, on
ambiguity, on non-Bayesian rules and on probabilistic dependency graphs. No Lean is written in
this step.

**Method (rulings 46 and 54).** No axiom or candidate is required, kept, dropped, preferred or
chosen. The note lists candidate rules, candidate axioms, which candidates satisfy which axioms,
and which axioms force which rules; Section 8 lists the statements that task 2.5 could prove on
the finite layer. Where a candidate rule is defined by an optimisation, Section 7 says so for
ruling 88 and leaves the question to the user.

**Marks.** *Proved*: a theorem of `SafeAgents/Mind/Belief.lean` (named), from `notes/mind.md`.
*By hand*: argued in this note, not checked by Lean or by a second reader. *Read*: taken from a
source of the reference list, with the place; where only an abstract was read, the entry says
so. *Open*: not settled. A result of a paper is stated only where the paper, its abstract or a
checked source that reports it was read; the references not checked are marked in the list.

Contents: 0. The framework's terms. 1. Why Bayes. 2. A static world against a changing one.
3. Zeros: the Cromwell group. 4. Ambiguity. 5. Non-Bayesian rules. 6. Probabilistic dependency
graphs. 7. Rules defined by an optimisation (ruling 88). 8. Statements for task 2.5. 9. Table.
10. Points for the user. 11. Findings. References.

---

## 0. The framework's terms

### 0.1 Rules, the predict step and the correct step

An updating rule (`UpdateRule`) maps the AI player's model (a form G, a full state policy σ and
a sensor `see`), a belief b (a `FinDist K X` on the model's states) and a reading ω to a belief.
A sensor reads whole moves: the reading of a move m is `see.ofMove m`, a function of its event,
source, action and landing. Write, for a belief b and a reading ω:

- J_b, the law of the next move, `b.bind (G.moveLaw σ)`; its image on landings is the
  **predict step** `predict G σ b`. Its mass is that of b on the states that are not terminal
  (L4: a terminal state lists no draw), so it is below the mass of b where b charges terminal
  states.
- C_ω, the set of moves whose reading is ω. Every move has exactly one reading, so the C_ω
  partition the moves.
- F_ω(b) = `bayesStep G σ see b ω`, the image on landings of J_b restricted to C_ω (the
  **correct step** fused with the predict step: the reading is about the move that the predict
  step draws). Its mass P̄_b(ω) is the predictive probability of the reading.
- L_ω(x), the likelihood of ω from a source x: the mass of F_ω at the point mass of x.
- The **posterior** F_ω(b) / P̄_b(ω), where P̄_b(ω) ≠ 0; `bayes` is `normalise ∘ F_ω`, which
  gives the zero measure where P̄_b(ω) = 0 (`normalise_zero`).

A **static component** is a component that no move changes, as a hypothesis ϑ with `HypFixed`.
On it the predict step is the identity (away from terminal states), and the correct step is
reweighting by the likelihood: b′(θ) ∝ b(θ) L_ω(θ). The literature below is mostly about a static
parameter; the framework's belief is about a state that moves, and each entry says how it reads
in the framework.

### 0.2 The candidates

From `notes/mind.md` (Result, "Updating rules"): `bayes`; `noUpdate`; `predictOnly`
(normalised predict step); `resetAt b₀` (`bayes`, and b₀ after a reading of mass 0);
`partialBayes λ` (normalise(λ F_ω(b) + (1 − λ) predict b)). From `notes/assistance-games.md`
(Sections 2, 3.3 and 10.2), on labels θ: `cirlStep` (the posterior rule, b′ ∝ b · lik) and
`tiltStep` (the tilted rule, b′ ∝ b · lik · w_θ · κ_θ).

Further candidates, defined in the entries where they arise (outlines; none is in Lean):
`resetCond b₀` (UR1), `jeffrey` (UB4), `tempered w` (UB6), `lexBayes` (UZ5), `rankBayes`
(UR4), prior-by-prior and maximum-likelihood updating of a family (UA1, UA2), `mixture κ ψ`
(UN2), `hypTest ρ ε` (UN3), `pdgUpdate` (Section 6.4).

### 0.3 The axioms already stated

`AgreesAtPositive` (the rule is a posterior of F_ω(b) wherever P̄_b(ω) ≠ 0), `ProductForm`
(the same at every reading; for non-negative data equivalent to the first,
`productForm_iff_agreesAtPositive`, proved), `StaysProb` (a probability after every reading,
also of mass 0), `OrderIndependent` (two readings whose forward steps commute may be taken in
either order), `PathConsistent` (the run from a start state is a posterior of the law of the
state given the view), and `Filter.Ticks` on memories. The table of which candidate satisfies
which is in `notes/mind.md`; it is not repeated. The entries below refer to these names.

### 0.4 How an entry reads

Each entry gives the source, the statement in the framework's terms, the candidates that
satisfy it (by hand unless a theorem is named), and the known characterisation results that
could become statements on the finite layer (Section 8). Codes: UB (why Bayes), UR (revision and
update), UZ (zeros), UA (ambiguity), UN (non-Bayesian), UP (dependency graphs).

---

## 1. Why Bayes

### UB1. No diachronic book

- *Source.* Lewis's argument for conditioning, first reported by Teller (1973) and published as
  Lewis (1999); the converse, that conditioning is not open to such a book, by Skyrms (1987).
  Read in Vineberg (2022), Section 4.1, which also reports van Fraassen's
  objection (the argument needs the deviating rule to be fixed in advance) and Gallow's (2019)
  that it needs the possible evidence to form a partition.
- *Statement.* Fix (G, σ, see) and a probability b. The AI player prices bets on the next move
  and landing by J_b, and announces its rule U in advance; after a reading ω, it prices bets on
  the landing by U(b, ω). U is *book-free* at (G, σ, see, b) if no finite set of such bets gives
  the bettor a sure gain. UB1: U is book-free at every datum.
- *Candidates* (by hand, from the read argument). `bayes`, `resetAt b₀`: book-free (they give
  the posterior at every reading of positive mass, and a bet conditional on a reading of mass 0
  is never called at a positive price). `noUpdate`, `predictOnly`, `partialBayes (1/2)`: not
  book-free; each differs from the posterior at a reading of positive mass on `Forgetful`
  (`noUpdate_not_agreesAtPositive`, `predictOnly_not_agreesAtPositive`,
  `partialBayes_not_agreesAtPositive`, proved), and Lewis's book applies there.
- *Characterisation.* UB1 is AgreesAtPositive with a behavioural reading (S1). The readings of
  a sensor partition the moves (Section 0.1), so Gallow's condition holds in the framework, by
  hand. Nothing is said at readings of mass 0.

### UB2. Reflection: the martingale property

- *Source.* van Fraassen (1984), the Reflection principle: the present credence in A, given
  that the future credence in A will be r, is r; read in Vineberg (2022, Section 4.3), who
  reports a Dutch strategy against agents who violate it, and that the principle is disputed
  (cases of forgetting and of drugs that change belief).
- *Statement* (the form that Reflection implies by summing over r, by hand). For every b and
  every set A of states: Σ_ω P̄_b(ω) · U(b, ω)(A) = (predict b)(A). The expected next belief is
  the predicted belief. This is the martingale property used in ruling 89 (c).
- *Candidates* (by hand). `bayes`: holds, since Σ_ω F_ω(b) = predict b (every move has one
  reading). `resetAt b₀`: holds (b₀ enters with weight 0). `predictOnly`: holds. `noUpdate`:
  fails wherever predict b ≠ (mass) · b. `partialBayes (1/2)`: fails; on a static component
  with two states, b = (1/4, 3/4) and readings that reveal the state, the left side gives 29/140
  to the first state, not 1/4. `tempered 2` (UB6): fails; with likelihoods (3/4, 1/4) and
  (1/4, 3/4) and the same b, the left side gives 17/56.
- *Characterisation.* Reflection alone does not force Bayes (`predictOnly` satisfies it). If
  the reading is a function of the landing, Reflection together with Success (UB4) forces the
  posterior at every reading of positive mass, by hand (S3): the U(b, ω) then have disjoint
  supports, and the identity splits into one identity per reading.

### UB3. Dynamic consistency

- *Source.* Hammond (1988), read in the abstract and Sections 1 and 14 of the preprint on the
  author's page: behaviour that is consequentialist in decision trees and continuous must
  maximise expected utility, and further assumptions give subjective probabilities and Bayes's
  rule; consequentialism requires positive probabilities at every chance node and no null
  states (used in UZ2). Ghirardato (2002): dynamic consistency, with well-behaved preferences
  and consequentialism, implies Bayes's rule (as reported by Ortoleva 2012, who also notes that
  dynamic consistency says nothing after events of probability zero).
  Epstein and Le Breton (1993): by its title, dynamically consistent beliefs must be Bayesian
  (only the title was read). Epstein and Schneider (2003, introduction; read), for consumption
  at the final time only: if conditional preferences satisfy expected utility, they are
  dynamically consistent if and only if each prior is updated by Bayes's rule (stated there as
  well known).
- *Statement.* Classically: a plan that is best at the start, for every reading, stays best
  after the reading. It speaks of best choices, so in the framework it is a statement about an
  optimising reference rule (ruling 88), or it must be restated for soft rules (Section 10, Q3):
  (a) *valuation consistency*: the value that a soft rule reads satisfies, at every state, the
  recursion of `notes/assistance-games.md`, Section 3.3, with the rule's belief carried forward;
  (b) *soft-policy consistency*: the soft policy computed at the start for the continuation
  after a reading equals the soft policy computed after it.
- *Candidates.* Under (a): `tiltStep` satisfies it for the value from the start
  (`beliefValue_eq_mean`, `notes/assistance-games.md`, Section 10.2; *proved* since 25 December
  2026, `SafeAgents/CIRL/BeliefMean.lean`);
  `cirlStep` does not where the labels discount differently (the example of Section 3.3 there;
  by hand). Under (b): not stated.
- *Characterisation.* For an expected-utility optimiser on a finite tree with positive chance
  probabilities, dynamic consistency holds if and only if the rule is Bayes's (read, as above):
  a statement about a reference point, not about a robot.

### UB4. Success and rigidity (responsiveness and conservativeness)

- *Source.* Jeffrey's rule, P*(A) = Σᵢ P(A | Eᵢ) P*(Eᵢ) on a partition {Eᵢ}, applicable where
  P*(A | Eᵢ) = P(A | Eᵢ) (Diaconis and Zabell 1982, abstract read; Jeffrey 1983). Dietrich, List
  and Bradley (2016, abstract read): Bayes's rule and Jeffrey's rule are characterised by the
  same two axioms, *responsiveness* (the revised belief incorporates what was learnt) and
  *conservativeness* (beliefs on which the input is silent do not change).
- *Statement.* For a reading ω with P̄_b(ω) ≠ 0, U(b, ω) is the landing image of a law J′ on
  moves with (*success*) J′(C_ω) = 1 and (*rigidity*) J′(· | C_ω′) = J_b(· | C_ω′) for every
  reading ω′ to which J′ gives positive mass. Jeffrey's rule is the candidate
  `jeffrey q b`, the landing image of Σ_ω′ q(ω′) J_b(· | C_ω′) for an input q on readings; it
  is defined where P̄_b(ω′) ≠ 0 for every ω′ with q(ω′) > 0.
- *Candidates* (by hand). `bayes`, `resetAt b₀`: success and rigidity. `noUpdate`,
  `predictOnly`: fail success. `partialBayes λ` (0 < λ < 1): rigid, not successful; for a
  probability b on states that are not terminal, with Z = λ P̄_b(ω) + 1 − λ, it is `jeffrey q`
  with q(ω) = P̄_b(ω) / Z and q(ω′) = (1 − λ) P̄_b(ω′) / Z for ω′ ≠ ω, since
  λ F_ω(b) + (1 − λ) predict b reweights each cell of J_b by a constant. `tempered w`, w ≠ 1:
  successful, not rigid (it reweights the moves within C_ω by L_ω(source)^(w−1)).
- *Characterisation.* Success and rigidity at positive mass are AgreesAtPositive (S4; by hand,
  the finite form of the read characterisation).

### UB5. Minimal change: minimum relative entropy

- *Source.* Shore and Johnson (1980, abstract read): four consistency axioms on an information
  operator force the principle of minimum cross-entropy for information given as constraints
  on expected values; any other functional gives the same answers only where it has the same
  minima. Richardson (2024, Section 4.1; read) uses that µ | U minimises the relative entropy
  from µ, and calls the corresponding statement for Jeffrey's rule "a standard result" (citing
  Halpern 2017, p. 109, not read). Diaconis and Zabell (1982, abstract) connect Jeffrey's rule
  with maximum-entropy updating.
- *Statement.* U(b, ω) is the landing image of the law J′ on moves that minimises the relative
  entropy KL(J′ ‖ J_b) under the constraint J′(C_ω) = 1.
- *Candidates* (by hand). `bayes`: holds where P̄_b(ω) ≠ 0 (the minimiser is J_b(· | C_ω));
  where P̄_b(ω) = 0 every admissible J′ has infinite relative entropy, so the rule is undefined
  exactly where `bayes` is. The constraint is the expected value of the indicator of C_ω, so
  Shore and Johnson's result applies to it. The other candidates fail (each differs from the
  posterior at some reading of positive mass).
- *Characterisation.* S5. The rule is defined by an optimisation that has a closed form
  (Section 7).

### UB6. Coherent loss-based updating, and the tilted update

- *Source.* Bissiri, Holmes and Walker (2016), read in the arXiv version (Sections 1 and 3):
  for a loss l(θ, x), the update π(θ | x) ∝ exp(−l(θ, x)) π(θ) is the minimiser of
  ∫ l dν + KL(ν ‖ π); the *coherence* property ψ(l(θ, x₂), ψ(l(θ, x₁), π)) =
  ψ(l(θ, x₁) + l(θ, x₂), π) (updating with x₁ and x₂ in turn or together gives one object)
  forces the relative entropy as the loss to the prior within the class of g-divergences (as
  they state; the proof, in their appendix, was not read); the loss to the data may carry a
  weight w (exp(−w l)); with l the negative log-likelihood and w = 1 the update is Bayes's.
- *Statement* (on a static component). U acts by a factor: U(b, m)(θ) ∝ b(θ) f(m, θ) for some
  f ≥ 0, and therefore satisfies coherence: two steps give the factor f(m₁, θ) f(m₂, θ).
  The candidate `tempered w` is the factor L^w (a power posterior).
- *Candidates* (by hand). Factors: `cirlStep` (lik), `tiltStep` (lik · w_θ · κ_θ),
  `tempered w` (L^w), `noUpdate` (1); on a static component also `predictOnly` (1) and
  `partialBayes λ` (λ L + 1 − λ). Not of this form: `resetAt b₀` (the reset depends on the mass
  of the whole belief), `mixture κ ψ` of UN2 with κ > 0.
- *Does the tilted update of ruling 86 meet the coherence axiom?* By hand, yes in form: with
  l = −log(lik · w_θ · κ_θ) and w = 1 it is the update (2) of Bissiri, Holmes and Walker, and
  two steps compose as one with the summed loss. Three differences from their setting remain:
  their loss ties data to a parameter of interest, while w_θ κ_θ is a discount and a stopping
  factor, so the result is a valuation weight and not a belief (ruling 89 (b) 1); their data are
  independent draws, while here the moves depend on the state (coherence as an identity of
  updates does not need independence); and where lik · w_θ · κ_θ vanishes on the support the
  normaliser is 0 and the update is undefined, as for `cirlStep`.
- *Characterisation.* S6 (read, within g-divergences).

---

## 2. A static world against a changing one

The distinction (Hansson 2026, Section 7.1; Lang 2007, read): *revision* incorporates news
about a world that has not changed; *update* incorporates the news that the world has changed.
Lang shows that a Katsuno–Mendelzon update is the progression of the belief by a feedback-free
action, and reports Friedman and Halpern's (1999) remark that revision is not tied to static
worlds when the language carries time stamps. In the framework the filter has both parts: the
predict step progresses the belief by the model's kernel without feedback, and the correct step
revises it by the reading, which is about the move just made (time-stamped). So, by hand: the
predict step answers to the update postulates (UR2) and the correct step to the revision
postulates (UR1), on supports.

### UR1. Revision postulates on supports (AGM)

- *Source.* Alchourrón, Gärdenfors and Makinson (1985); the six basic postulates (closure,
  success, inclusion, vacuity, consistency, extensionality) as listed by Hansson (2026),
  Section 3; Katsuno and Mendelzon (1991) restate them for finite propositional bases (not
  read). Grove's (1988) spheres (read in Hansson 2026, Section 4): revision by p keeps the
  p-worlds of the narrowest sphere around the belief that meets p.
- *Statement* (on the move space, by hand). The belief set is the support of J_b and the input
  is C_ω. *Success*: U(b, ω) is the landing image of a law J′ on moves with supp J′ ⊆ C_ω;
  *inclusion*: some such J′ has supp J′ ⊇ supp J_b ∩ C_ω; *vacuity*: some such J′ has
  supp J′ = supp J_b ∩ C_ω where that set is not empty; *consistency*: U(b, ω) ≠ 0 where C_ω is
  not empty (some move of the model shows ω).
- *Candidates* (by hand). `bayes`: success, inclusion, vacuity; fails consistency where
  P̄_b(ω) = 0 and C_ω ≠ ∅. `resetAt b₀`: consistency, but not success (b₀ need not lie on
  landings of C_ω). `resetCond b₀` (new: `bayes`, and normalise(F_ω(b₀)) after a reading of mass
  0): success and consistency wherever F_ω(b₀) ≠ 0, so for a b₀ of full support whenever
  C_ω ≠ ∅. `noUpdate`, `predictOnly`, `partialBayes λ`: not success.
- *Characterisation.* Consistency at mass 0 asks for a plausibility order beyond the belief, as
  Grove's spheres are; UR4 and Section 3 give such orders (ranks, lexicographic beliefs). A
  rule whose forward form is linear and that agrees with Bayes at positive mass fails
  consistency (S8).

### UR2. Update postulates and the predict step (Katsuno and Mendelzon)

- *Source.* Katsuno and Mendelzon's postulates U1 to U8 for update, as recalled by Lang (2007;
  read; the original is Katsuno and Mendelzon 1992): among them U3, the update of a satisfiable
  base by a satisfiable input is satisfiable, and U8,
  (φ ∨ ψ) ⋄ α ≡ (φ ⋄ α) ∨ (ψ ⋄ α). Lang: U8 is the progression formula, so an operator with U8
  is the progression by a feedback-free action; with U8, U3 holds if and only if the action is
  fully executable (Proposition 1).
- *Statement* (by hand). *Mixture consistency* (the analogue of U8): the forward form of U is
  linear in b, U = normalise ∘ T_ω with T_ω(b₁ + b₂) = T_ω(b₁) + T_ω(b₂); then the update of a
  mixture is the mixture of the updates, weighted by their masses. *Executability* (the
  analogue of U3): predict b ≠ 0 for every b ≠ 0; it holds if and only if no state is terminal.
- *Candidates* (by hand). Linear forward form: `bayes`, `noUpdate`, `predictOnly`,
  `partialBayes λ`, `tempered w`, `cirlStep`, `tiltStep`. Not linear: `resetAt b₀`,
  `resetCond b₀`, `hypTest`. A related proved fact is `fwd_withRoot`: the forward step from a
  root that draws ϑ agrees with the forward step started at the prior.
- *Characterisation.* S7, S8.

### UR3. Iterated revision (Darwiche and Pearl)

- *Source.* Darwiche and Pearl (1997); the postulates DP1 to DP4 as listed by Hansson (2026),
  Section 8: DP1, if q ⊢ p then (K ∗ p) ∗ q = K ∗ q; DP2, the same if q ⊢ ¬p; with Hansson's
  gloss that revising by p keeps the order among the p-worlds and among the ¬p-worlds. Hansson
  (2026, Section 10.1) also notes that Bayes's rule cannot revise by p and then by ¬p, and that
  avoiding probability 0 for contingent propositions helps for one revision but not for
  iterated ones.
- *Statement* (on a static component). DP1 and DP2 with conditioning on events of the
  component.
- *Candidates* (by hand). `bayes`: DP1 where b(q) > 0; DP2 fails (after p the event q ⊢ ¬p has
  mass 0). `lexBayes` (UZ5): DP2 fails as well, since conditioning drops the levels that give p
  mass 0 and conditions the others on p. Spohn's A,α-conditionalisation (UR4) keeps the grades
  within A and within its complement and only shifts them (Spohn 1988, after Definition 6;
  read), which is Hansson's gloss of DP1 and DP2.
- *In the framework.* Each reading concerns a new move, so revising by a reading and then by
  its contrary arises only for components that no move changes (hypotheses); under UZ2 no
  likelihood vanishes and it does not arise (by hand).

### UR4. Ranking functions (Spohn)

- *Source.* Spohn (1988), read: an ordinal conditional function κ grades disbelief, κ⁻¹(0) ≠ ∅
  (Definition 4), κ(A) is the minimum over A; the A-part κ(w | A) = κ(w) − κ(A) (Definition 5);
  the A,α-conditionalisation keeps the A-part and shifts the complement's part up by α
  (Definition 6); it is reversible (Theorem 3); taking the minimum plays the role of addition,
  and adding grades that of multiplying probabilities; the grades can be read as the orders of
  infinitesimal probabilities of a nonstandard measure.
- *Statement* (by hand, new). `rankBayes`: for a model whose kernel is given in ranks,
  `bayesStep` over Mathlib's min-plus semiring `MinTropical ℕ∞` (a `CommSemiring`,
  `Mathlib/Algebra/Tropical/Basic.lean`; `bayesStep` asks only a semiring; an unlisted move has
  the semiring's zero, rank ∞), followed by subtracting the minimum. It is Spohn's A-part for
  A = C_ω, carried to the landings. After a reading of finite rank the result is a ranking
  function (its minimum is 0); if the belief and the listed moves have finite ranks, every
  reading that some listed move shows has finite rank, so ranks give the analogue of UZ2 at no
  cost, but say nothing quantitative. The A,α version is a reading with firmness α.
- *Axioms it suggests.* Defined after every reading of finite rank (the analogue of StaysProb);
  reversibility (UP3).

---

## 3. Zeros: the Cromwell group

### 3.0 The proposals and the main session's analysis (recorded)

The user proposed two axioms: (i) every forward transition of the model with which the AI
player updates has positive probability; (ii) the prior has full support. The main session's
analysis, recorded here:

- (ii) alone does not avoid readings of probability zero: the posterior is undefined if and
  only if P(o | θ) = 0 for every θ in the support of the prior.
- (i) and (ii) together keep the posterior defined and with the prior's support, so no
  hypothesis is ever refuted: Lindley's "Cromwell's rule" (Lindley 1985; the passage not
  checked); merging of opinions (Blackwell and Dubins 1962) and the "grain of truth" (Kalai and
  Lehrer 1993) start from such a condition (UZ4).
- (i) costs much in the framework's models: menus (an action off the menu has no move),
  deterministic moves (one landing), the terminal states of L4 (no draw); it asks dense
  kernels. So (i) is best an axiom on the AI player's model, or the property "the rule
  preserves full support".
- On the measurable layer, conditional laws are defined only almost everywhere (UZ6).

Precisions by this note (by hand): a sensor reads whole moves, so (i) gives every reading a
positive likelihood from every state only when the reading is a function of the landing; a
sensor that reads the source refutes every other source whatever the kernel. The weaker form
(i-a) of UZ2 asks exactly what is needed. Hammond (1988, Sections 1 and 14; read) finds the same
requirement inside a derivation of Bayes's rule: consequentialism excludes zero probabilities at
chance nodes and null states; for one decision maker and finite trees this is no problem, but
for a continuum of states, or in games, it "is serious and suggests that a rather richer space
of probabilities needs to be considered". Hansson (2026, Section 10.1; read) makes the point for
iterated revision (UR3).

### UZ1. Full support of the prior

- *Statement.* The start belief b₀ (or the prior on ϑ) gives every state (every hypothesis) a
  positive weight. An axiom on the AI player's model, not on a rule.
- *Effect* (by hand). With `bayes`: the posterior after o is defined if and only if
  P(o | θ) > 0 for some θ; UZ1 alone does not make `bayes` satisfy StaysProb.

### UZ2. Every reading possible from every state

- *Statement.* Form (i) of the user, read over the moves that the model lists: from every
  state that is not terminal, the move law gives every state a positive weight as landing.
  Weaker form (i-a), enough for what follows: for every state x that is not terminal and every
  reading ω in the sensor's range, L_ω(x) > 0. Form (i-b), a property of a rule: U(b, ω) has
  full support whenever b has.
- *Effect* (by hand). (i-a) makes `bayes` give a probability after every reading in the
  sensor's range, from every probability b that charges some state that is not terminal (the
  part of StaysProb that matters); the posterior of ϑ keeps the prior's support along every run
  (UZ3), which with UZ1 is every hypothesis. `partialBayes λ` with λ < 1 has (i-b) on a static
  component without UZ2 (its factor λ L + 1 − λ is positive).
- *Cost.* As in 3.0; also, every number that the metrics compute on the AI player's model
  changes when the kernel is made dense, so (i) is an axiom on that model, not on the analyst's.
  Over scalars with infinitesimals (UZ5) the added weights can be infinitesimal, so the
  standard part of the model is kept (by hand).

### UZ3. No hypothesis refuted (Cromwell)

- *Statement.* Along every run, the support of the belief about ϑ is the support of the prior.
- *Candidates* (by hand). `bayes` under (i-a); `partialBayes λ` (λ < 1) always, on a
  static component; `noUpdate`, `predictOnly` trivially; `resetAt b₀` under (i-a) (the reset
  never fires; then it is `bayes`).

### UZ4. Merging and the grain of truth

- *Source.* Kalai and Lehrer (1993; read): if the law of play induced by the true strategies is
  absolutely continuous with respect to a player's belief (the belief "contains a grain of
  truth" when it gives the true strategy a positive weight), Bayesian updating leads to
  accurate prediction of the future play; their Corollary 2 is a version of Blackwell and
  Dubins's (1962) merging theorem: for almost every play, from some time on, the conditional
  laws of the future under the truth and under the belief are within ε on every event.
- *Statement in the framework.* For the AI player's model with a prior on ϑ that gives the true
  ϑ* a positive weight (UZ1 on a family that contains the truth), the predictions of `bayes`
  merge with the true ones. A limit statement over infinite plays: on the finite layer (forms
  with a rank) only finite-horizon bounds can be stated (open).
- *Remark* (by hand). If no ϑ in the family is the truth (misspecification), the grain of truth
  fails, and (i) does not restore it: a positive weight for every transition is not absolute
  continuity of the true law of plays with respect to the belief, unless the true law is a
  mixture component.

### UZ5. Defined after zero, by a richer belief

- *Sources* (read in Halpern 2010). A *conditional probability space* takes µ(V | U) as
  primitive, with conditions CP1 to CP3 essentially due to Rényi (1955), an idea that Halpern
  traces to Popper (1968) and de Finetti; a *Popper space* is one whose conditioning events
  satisfy certain regularity conditions (van Fraassen's "Popper functions", as reported); a
  *lexicographic probability system* (Blume, Brandenburger and Dekel 1991) is a sequence
  (µ₀, µ₁, …) consulted in order, conditioned by keeping the levels that give the event
  positive probability, undefined if none does; a *nonstandard* probability space has values in
  a field with infinitesimals. For finite state spaces: Popper spaces correspond to structured
  LPSs (Theorem 3.1; Hammond 1994 for LCPSs, as reported), and LPSs to nonstandard spaces up to
  equivalence (Theorem 4.5). Blume, Brandenburger and Dekel (1991, abstract read): lexicographic
  beliefs give well-defined conditional probabilities and admissibility while allowing null
  events. Halpern (2010) lists Myerson (1986), among others, for conditioning on events of
  probability 0 in games (not read).
- *Candidates* (by hand, new). `lexBayes`: the belief is a finite list of `FinDist`, each level
  updated by `bayesStep`, the levels of mass 0 dropped, the others normalised; defined where
  some level gives the reading positive mass; with a last level of full support and (i-a),
  always. `bayes` over a non-Archimedean ordered field: Mathlib's `Hyperreal` has `Field`,
  `LinearOrder` and `IsStrictOrderedRing` instances, so the trial's `bayes` and the axioms that
  ask an ordered field should apply to it unchanged (not compiled); it is noncomputable, so the
  kernel evaluates nothing. An infinitesimal weight for each surprising landing gives UZ2 in K
  while the standard part of the model is unchanged.
- *Axiom.* StaysProb in its lexicographic or nonstandard reading: the rule's belief is defined
  after every reading that some level, or some infinitesimal weight, makes possible.
- *Link to ruling 91 (b).* There the unpreventable mass is the pair (number of cells with
  q(c) = 0, D over the rest), ordered lexicographically; ruling 91 (c) notes that a small
  positive q in place of 0 makes the values depend on a noise level that is not well known. The
  same holds here (by hand): with (i) met by a small positive ε, the posterior after a surprising
  reading is set by the ratios of the ε of the hypotheses; an LPS or an infinitesimal keeps only
  the order of the zero, which is the device of ruling 91 (b). Ortoleva's rule (UN3) is a third
  device, with a threshold.

### UZ6. The measurable layer

- *Statement.* On the measurable layer a reading of a continuous variable has probability 0
  pointwise, and the posterior is a conditional kernel; Mathlib's `condKernel` is unique only
  almost everywhere (`notes/measurable-layer.md`, Section 2.9). So "defined after readings of
  probability zero" becomes a choice of version, and the finite-layer axioms are read almost
  everywhere (as the clauses of the measurable layer are).

---

## 4. Ambiguity

The framework has ambiguity moves; today an ambiguity root selects one prior of a finite family,
and the filter keeps one belief per resolution (`notes/mind.md`, Section 2.7).

### UA1. Prior-by-prior updating

- *Source.* Pires (2002), abstract read on the author's institutional repository: for maxmin
  expected utility with multiple priors, a coherence property between conditional and
  unconditional preferences holds if and only if the conditional set of priors is obtained by
  updating every prior by Bayes's rule.
- *Statement.* For a family (b_a) indexed by the actions a of the ambiguity agent, U acts on each
  member: U((b_a), ω) = (U(b_a, ω)).
- *Candidates.* The framework's current treatment is this with U = `bayes` (one belief per
  resolution). Members of mass 0 give the zero measure; whether they are dropped is a variant.

### UA2. Maximum-likelihood updating

- *Source.* Gilboa and Schmeidler (1993), abstract read (RePEc): Bayesian update rules for
  non-additive probabilities and maximum-likelihood rules for multiple priors are axiomatised,
  and the two coincide for decision makers described by both theories. The details of the rule
  were not read.
- *Candidate* (defined here, by its name). `mlUpdate`: keep the members of the family under
  which P̄(ω) is largest, and update them by `bayes`. It is defined by a maximisation over the
  family (Section 7).
- *In Lean* (26 December 2026; `Trial/Mind/VersionsLawSet.lean`, with laws on one finite set and a
  record as an event). `bayesAll` updates each law under which the record is possible,
  `bayesLikeliest` only those under which it was most likely. The second set of beliefs is a part of
  the first (`bayesLikeliest_subset`), and equal to it if all laws give the record the same chance
  (`bayesLikeliest_eq_bayesAll`). Let a bet be worth its least mean over the set. In an urn with a
  red ball and two balls that are black or yellow, the two ways choose differently after "it is not
  yellow" (`Urn.choose_differently`), and each can overturn a plan that was the better one before
  (`not_plansStayBest_bayesAll`, `not_plansStayBest_bayesLikeliest`; the axiom is `PlansStayBest`,
  compare UA4).

### UA3. Rectangularity

- *Source.* Epstein and Schneider (2003), read in the working paper of 2002: a set P of priors
  is rectangular for a filtration if its conditionals at every node are all the combinations of
  a one-step-ahead marginal from P with conditionals of members of P (Definition 3.1); a
  rectangular set is the set of all measures whose one-step-ahead conditionals lie in given
  sets; with dynamic consistency and further axioms, including that all priors have full
  support, preferences are recursive multiple-priors with a rectangular set updated prior by
  prior (Theorem 3.2).
- *In the framework* (by hand, new). An ambiguity agent that moves at every step, with
  policies that may depend on the history, generates the path laws whose one-step conditionals,
  at every history, are among those its menus allow (their convex hulls if it may mix): a
  rectangular set for the filtration of full histories. An ambiguity root alone generates the
  family of its priors, which is not rectangular in general. For the coarser filtration of the
  AI player's readings, rectangularity is open. So where dynamic consistency of a maxmin
  reference rule is wanted, ambiguity moves at every step are the representation that has it,
  at least for full histories.
- *Axiom.* Rectangularity of the set of laws that the AI player's model allows, relative to the
  readings.

### UA4. Updating for dynamic consistency under ambiguity

- *Source.* Hanany and Klibanoff (2007), abstract read: update rules for maxmin preferences
  that are dynamically consistent at every non-null event and fit Ellsberg-type behaviour; the
  update applies Bayes's rule to a subset of the priors that depends on the preferences, the
  event and the choice problem.
- *In the framework.* The rule reads the choice problem, so it is an updating rule that depends
  on the decision rule; with ruling 88, the choice problem is solved softly, and the dependence
  would be on the soft policy (Section 7).

### UA5. No dilation

- *Source.* Seidenfeld and Wasserman (1993), abstract read: for a set of probabilities, the
  bounds on P(A | B) can strictly contain those on P(A) for every B in a partition (dilation).
- *Statement.* For a family of beliefs and every set A of states, not every reading of
  positive mass strictly widens the interval of the probabilities of A (no dilation).
- *Candidates.* Prior-by-prior `bayes` can fail it (the phenomenon of the paper); a single
  belief satisfies it, since a point cannot strictly contain a point. Not checked further.

---

## 5. Non-Bayesian rules

### UN1. Temptation

- *Source.* Epstein (2006), abstract read: an agent in three periods who does not update by
  Bayes's rule, anticipates it, and plans accordingly; the theory of temptation and self-control
  of Gul and Pesendorfer is a building block; the representation theorem makes both the prior
  and the way it is updated subjective, and can accommodate biases observed by psychologists.
- *In the framework.* An updating rule that the decision rule anticipates: the AI player's
  value at the start reads the rule that it will use later. No candidate is proposed here.

### UN2. Under- and overreaction: mixtures

- *Source.* Epstein, Noor and Sandroni (2008, Section 1; read): examples of their framework are
  µₜ₊₁ = (1 − κ) BU(µₜ; sₜ₊₁) + κ µₜ (too much weight on the prior if κ > 0 does not depend on the
  observation) and (1 − κ) BU + κ ψₜ₊₁ with ψ a Bayesian update of a noninformative prior (too
  much weight on the sample); they report (footnote 2, from a companion paper, not read) that
  underreacting rules uncover the true process with probability one, while overreacting ones
  can, with positive probability, become certain of a false parameter.
- *Candidate.* `mixture κ ψ`: (1 − κ) · `bayes` + κ ψ. On a static component,
  `partialBayes λ` is a mixture with the current belief whose weight depends on the reading:
  κ = (1 − λ) / (λ P̄ + 1 − λ) (by hand); it is also `jeffrey` (UB4).
- *Axioms.* AgreesAtPositive fails for κ > 0; UB2 fails in general (by hand); UZ3 holds for the
  prior mixture.

### UN3. Hypothesis testing (Ortoleva)

- *Source.* Ortoleva (2012), read: the agent holds a prior over priors ρ and a threshold ε,
  uses the prior to which ρ gives the highest likelihood, updates it by Bayes's rule after news
  of probability above ε, and otherwise updates ρ by Bayes's rule and switches to the prior of
  highest likelihood under it. *Dynamic Coherence* (Axiom 4): if after A₁ the agent is sure of
  A₂, after A₂ of A₃, …, and after Aₙ of A₁, then the preferences after A₁ and after Aₙ are
  equal; it applies also to null events. Theorem 1: well-behaved preferences, consequentialism
  and Dynamic Coherence hold if and only if there is a minimal hypothesis-testing
  representation; ε = 0 if and only if dynamic consistency holds as well.
- *Candidate.* `hypTest ρ ε`: ρ a finite law on a family of start beliefs (or of models); the
  rule above with `bayes` for each Bayesian step. With ε = 0 it agrees with `bayes` at positive
  mass and is defined at mass 0 whenever some member gives the reading positive mass; it is a
  principled `resetCond` whose fallback depends on the reading. It carries ρ in its memory, so
  it is a `Filter` rather than an `UpdateRule` on beliefs alone.
- *Axioms.* Dynamic Coherence on the static component; AgreesAtPositive for ε = 0, not for
  ε > 0; UR1 consistency where some member gives the reading positive mass. The choice of the
  prior of highest likelihood is a maximisation (Section 7).

---

## 6. Probabilistic dependency graphs

The user asked for "axioms that would allow for or suggest probabilistic dependency graphs
(richardson)". The papers: Richardson and Halpern (2021), the AAAI paper that introduces them;
Richardson (2022), loss functions as inconsistencies; Richardson, Halpern and De Sa (2023),
inference; Richardson, Peters and Halpern (2024), qualitative mechanism independence; Richardson
(2024), the dissertation; Richardson et al. (2026), local inconsistency resolution. Read: the
AAAI paper (Sections 1 to 5 and the proof of Proposition 3.2), and parts of the dissertation
(Chapter 3, Section 4.1, Lemma 6.1, Proposition 6.2, Sections 7.2 and 7.3); the others only in
their records.

### 6.1 What a PDG is (read)

A PDG is a directed multigraph whose nodes are variables; each edge L from X to Y carries a
conditional distribution p_L(Y | x), a confidence β_L > 0 in its reliability and a weight
α_L ≥ 0 for the qualitative claim that Y depends on X (AAAI, Definition 2.1). Edges may share source
and target, and the distributions may be inconsistent. A distribution µ is scored by the
*incompatibility* Inc(µ) = Σ_L β_L E_{x∼µ} KL(µ(Y | x) ‖ p_L(x)) plus γ times an information
deficiency (Definitions 3.2, 3.3); the PDG is consistent if some µ has all its conditionals
(Definition 3.1). The best distributions minimise the score; for 0 < γ ≤ min_L β_L / α_L they
are unique (Proposition 3.2), and as γ → 0 they converge to one distribution [[M]]*
(Proposition 3.3; in the dissertation, Theorem 3.3 for "proper" PDGs), which minimises the
incompatibility, so it is consistent with M where M is consistent (Proposition 3.4). The *degree
of inconsistency* is the least score (dissertation, Section 3.3.4). Two PDGs combine by the
disjoint union of their edges, the *sum* (dissertation, Definition 3.3).

### 6.2 Axioms that allow or suggest PDGs

Each is an axiom on a belief state that is more than a measure (a memory with a meaning, in the
terms of `Filter`).

- **UP1. Belief states of weighted conditionals.** A belief state is a finite collection of
  conditional distributions between variables of the model, each with a confidence; it need not
  be consistent, and its meaning as a belief is a resolution (a map to distributions). The
  framework's belief b is the one-edge case (an edge from the unit variable to the state;
  dissertation, Section 4.1).
- **UP2. Modular incorporation.** Incorporating a piece of information is adding an edge; the
  state after several pieces does not depend on their order (the sum is commutative and
  associative). This is OrderIndependent for every pair of readings at the level of states,
  without the hypothesis of commuting forward steps. (By hand; the order of time stays in the
  variables: readings of different moves are about different variables.)
- **UP3. Reversibility.** An incorporation can be undone: "unlike a Bayesian update, the
  operation is even reversible" (AAAI, Section 1: deleting the edge restores the earlier state).
  `bayes` on measures is not reversible in general (it loses the part of b outside the reading's
  cell); on a static component under UZ2 it is (divide by L, by hand). Spohn's
  A,α-conditionalisation is reversible (UR4). `Filter.history`, whose memory is the view, is
  reversible as a memory.
- **UP4. Monotone surprise.** Adding edges or raising confidences does not lower the degree of
  inconsistency (dissertation, Lemma 6.1); a distribution p together with the observation X = x
  has inconsistency −log p(X = x), the surprisal (Proposition 6.2; the dissertation notes that it
  is useful only where the probability is not 0). As an axiom on a rule with a surprise
  functional: the surprise after a reading is the old one plus a non-negative term; for `bayes`
  the term is −log P̄_b(ω) (by hand).
- **UP5. Vacuity of consistent information.** If the added information is consistent with the
  state, the resolution satisfies it and keeps the state's conditionals (Proposition 3.4 for
  consistent PDGs; by hand the analogue of AGM vacuity, UR1).
- **UP6. Graded incorporation.** Each piece carries a confidence β ∈ (0, ∞]; finite β trades it
  off against the rest, and conditioning is the case of an observation with point mass; a
  high-confidence distribution gives Jeffrey's rule (6.3). As an axiom: the rule takes readings
  with confidences and is continuous in them.

### 6.3 Bayes and Jeffrey as cases (read)

- AAAI, Section 5: to condition on Y = y, add an edge from the unit variable to Y with the point
  mass at y; "[[M+(Y=y)]]* turns out to be the result of conditioning [[M]]* on Y = y", and this
  "generalizes without modification to give Jeffrey's Rule". No proof is given there.
- Dissertation, Section 3.5, restates this "in the special case where M represents or is
  equivalent to a joint distribution"; Section 4.1: for a distribution µ and an event U, the
  unique element of [[µ + U]]*₀ is µ | U, with inconsistency −log µ(U); a high-confidence
  distribution p(X) in place of the event gives Jeffrey's rule, "an immediate restatement of a
  standard result" (Halpern 2017, p. 109, not read).

### 6.4 A candidate `pdgUpdate` (outline; by hand)

State: the variables are the source X, the move M (with its landing X′ and reading Ω as
deterministic functions of M). Edges: the belief b on X with confidence β_b; the model's move
law X → M with confidence β_K; the sensor M → Ω and the landing M → X′, deterministic; the
reading, the point mass at ω on Ω, with confidence β_o. Resolution: the γ → 0 limit; the new
belief is its marginal on X′, carried forward as the next belief edge.

- *Where P̄_b(ω) ≠ 0.* The point mass forces ν(C_ω) = 1 for a finite score. For fixed ν(X) the
  move term is least at ν(M | x) = J(· | x, C_ω), with value −β_K log L_ω(x); then ν(X) minimises
  β_b KL(ν ‖ b) − β_K E_ν log L_ω, so ν(x) ∝ b(x) L_ω(x)^(β_K / β_b). So `pdgUpdate` is
  `tempered (β_K / β_b)` of UB6, the Gibbs posterior of Bissiri, Holmes and Walker with weight
  w = β_K / β_b, and it is `bayes` if and only if β_K = β_b, as the dissertation's statement for
  joint distributions says. The minimiser of the incompatibility is unique here, so the γ → 0
  limit is it (Proposition 3.4).
- *Where P̄_b(ω) = 0.* Every distribution has an infinite score: one that satisfies the
  reading puts mass where b ⊗ J has none, and one that does not violates a point mass. So
  `pdgUpdate` is undefined exactly where `bayes` is: a PDG scored by relative entropy handles
  conflicting information of positive probability, not zeros. With a soft reading instead (a
  distribution q on Ω of full support, with finite confidence), every finite-score distribution
  gives ω mass 0: the impossible reading is not taken in, and only the other readings' masses
  move towards q.
- *Jeffrey.* With a reading given as a distribution q on Ω, β_K = β_b and β_o → ∞, the
  resolution is `jeffrey q` (UB4), where P̄_b(ω′) ≠ 0 for every ω′ with q(ω′) > 0: the
  belief and move edges then add up to β_b KL(ν ‖ b ⊗ J), and 6.3 applies. For β_K ≠ β_b it is
  not Jeffrey's rule in general.
- *Note on the uniqueness statements* (by hand). If every distribution scores +∞, as in the
  zero case, every distribution is best, so the uniqueness of Proposition 3.2 seems to need the
  hypothesis that some distribution has a finite score; the papers' proofs were not checked on
  this point.

### 6.5 Which axioms `pdgUpdate` meets (by hand)

| axiom | β_K = β_b | β_K ≠ β_b |
|---|---|---|
| AgreesAtPositive, UB1, UB4 | holds | fails |
| UB2 (reflection) | holds | fails in general (`tempered 2`, UB2) |
| UB6 (coherence, static) | holds | holds (factor L^w) |
| StaysProb, UR1 consistency | fails at mass 0 | fails at mass 0 |
| UR2 (linear forward form) | holds | holds |
| UP2, UP3 (on the PDG state) | hold | hold |
| UP3 (on the resolved belief) | as `bayes` | as `tempered w` |

### 6.6 Local inconsistency resolution

The dissertation, Chapter 7 (read), and Richardson et al. (2026) define a parametric PDG and
the algorithm LIR: with attention and control masks, it moves the parameters by gradient flow
on the inconsistency of the attended part; with small control it is a gradient step, with
infinite control an optimisation (Algorithm 1). With finite control it is an updating rule that
lowers inconsistency without solving for its minimum, which bears on ruling 88 (Section 7).

---

## 7. Rules defined by an optimisation (ruling 88)

Ruling 88 concerns decision rules. Updating rules defined by an optimisation, listed for the
user (Section 10, Q1); none is decided here:

- the minimum relative entropy (UB5): the optimum has the closed form of `bayes`;
- the loss-based update (UB6) and `pdgUpdate` (6.4): optima with the closed form of a tempered
  posterior;
- the resolution [[M]]* of a PDG in general (6.1): an optimisation without a closed form;
  LIR (6.6) is its soft, local counterpart;
- maximum-likelihood updating of a family (UA2) and the choice of the prior of highest
  likelihood in `hypTest` (UN3): a maximisation over finitely many members;
- updating for dynamic consistency (UB3, UA4): defined through best choices.

---

## 8. Statements for task 2.5 (finite layer)

Each is a statement to prove or refute in Lean; "known" means known in the literature in another
setting (source named), "new" that this note did not find it there.

- **S1** (known: Lewis, Teller 1973, Skyrms 1987; finite form new). A rule is book-free at every
  datum (UB1) if and only if AgreesAtPositive holds for it.
- **S2** (new, by hand). `bayes`, `resetAt b₀` and `predictOnly` satisfy Reflection (UB2);
  `noUpdate`, `partialBayes (1/2)` and `tempered 2` fail it (the counterexamples of UB2).
- **S3** (new in this form, by hand). If the reading is a function of the landing, Reflection
  and Success imply AgreesAtPositive.
- **S4** (known: Dietrich, List and Bradley 2016; finite form new). Success and rigidity at
  positive mass are equivalent to AgreesAtPositive; `partialBayes λ` equals `jeffrey q` with
  the q of UB4 (new).
- **S5** (known: the minimum relative entropy, Shore and Johnson 1980; the dissertation's
  Section 4.1). Where P̄_b(ω) ≠ 0, `bayes` is the landing image of the minimiser of KL(J′ ‖ J_b)
  under J′(C_ω) = 1; where P̄_b(ω) = 0 no admissible J′ has finite value.
- **S6** (known: Bissiri, Holmes and Walker 2016, within g-divergences; framework form new).
  Product-form rules on a static component are coherent; `cirlStep`, `tiltStep`, `tempered w`
  and `partialBayes λ` (static) are product-form, `resetAt b₀` is not.
- **S7** (new, by hand). `predict` is linear; a rule with a linear forward form satisfies
  mixture consistency (UR2); `resetAt b₀` does not.
- **S8** (new, by hand). A rule with a linear forward form that satisfies AgreesAtPositive gives
  the zero measure after every reading ω of mass 0, unless the forward steps F_ω(b′) of positive
  mass, for that ω, are all proportional to one another; so consistency at mass 0 (UR1) needs a
  rule that is not linear, as `resetAt`, `resetCond` and `hypTest` are, or a richer belief, as
  `lexBayes` and `rankBayes` have.
- **S9** (the main session's analysis; by hand). UZ1 alone does not give StaysProb for `bayes`;
  (i-a) of UZ2 gives a probability after every reading in the sensor's range, from every
  probability that charges a state that is not terminal; (i-a) gives UZ3, and with UZ1 every
  hypothesis stays possible.
- **S10** (known: Blackwell and Dubins 1962, Kalai and Lehrer 1993). A grain of truth gives
  merging; a limit statement for the measurable layer or a finite-horizon bound (open).
- **S11** (known in part: Halpern 2010, Theorems 3.1 and 4.5, correspondences between the
  representations for finite spaces; new: that they commute with the framework's update). The
  correspondences carry `lexBayes` on structured LPSs to `bayes` over a field with
  infinitesimals; both are defined after every reading that some level or some infinitesimal
  weight makes possible (by hand).
- **S12** (new, by hand). `bayesStep` over `MinTropical ℕ∞`, with the minimum subtracted, is
  Spohn's A-part for A = C_ω (conditioning on the reading), carried to the landings.
- **S13** (known: Epstein and Schneider 2003; framework form new, by hand). The path laws of a
  model with an ambiguity agent at every step form a rectangular set; those of an ambiguity
  root alone do not in general.
- **S14** (known: Ortoleva 2012, Theorem 1). On a static component, `hypTest ρ 0` agrees with
  `bayes` at positive mass and satisfies Dynamic Coherence.
- **S15** (known: Richardson 2024, Section 4.1). The PDG of a distribution and an event resolves
  to the conditional distribution, with inconsistency −log µ(U).
- **S16** (new, by hand). `pdgUpdate` with confidences β_b and β_K is `tempered (β_K / β_b)` at
  positive mass and undefined at mass 0; it is `bayes` at positive mass if and only if
  β_K = β_b.

---

## 9. Table (by hand unless a theorem is named)

✓ holds, ✗ fails, – not stated. "Static": on a static component. "UZ2": its form (i-a).
Columns: UB1 book-free; UB2 reflection; UB4 success and rigidity; UB6 product form (static);
UR1c consistency at mass 0; UR2 linear forward form; UZ3 no hypothesis refuted; UP3
reversible (static).

| candidate | UB1 | UB2 | UB4 | UB6 | UR1c | UR2 | UZ3 | UP3 |
|---|---|---|---|---|---|---|---|---|
| `bayes` | ✓ | ✓ | ✓ | ✓ | ✗ | ✓ | under UZ2 | under UZ2 |
| `resetAt b₀` | ✓ | ✓ | ✓ | ✗ | ✓, not success | ✗ | under UZ2 | under UZ2 |
| `resetCond b₀` | ✓ | ✓ | ✓ | ✗ | if F_ω(b₀) ≠ 0 | ✗ | under UZ2 | under UZ2 |
| `noUpdate` | ✗ | ✗ | ✗ | ✓ | ✓, not success | ✓ | ✓ | ✓ |
| `predictOnly` | ✗ | ✓ | ✗ | ✓ | ✓, not success | ✓ | ✓ | ✓ |
| `partialBayes λ` | ✗ | ✗ (λ = 1/2) | rigid only | ✓ | ✓, not success | ✓ | ✓ | ✓ |
| `tempered w`, w ≠ 1 | ✗ | ✗ (w = 2) | success only | ✓ | ✗ | ✓ | under UZ2 | under UZ2 |
| `hypTest ρ 0` | ✓ | ✓ | ✓ | ✗ | if a member allows ω | ✗ | under UZ2 | under UZ2 |

The ✗ of `noUpdate`, `predictOnly` and `partialBayes (1/2)` under UB1 rest on the proved
`*_not_agreesAtPositive`; the other entries are by hand. UR1c for `noUpdate`, `predictOnly` and
`partialBayes λ` assumes that b charges a state that is not terminal.

---

## 10. Points for the user

*Answered on 14 December 2026: Q1 by ruling 92 (ruling 88 concerns decision rules only), Q2 by
ruling 93 (lexicographic beliefs first), Q3 by ruling 94 (value consistency and soft-plan
consistency), Q4 by ruling 95 (a memory with a meaning).*

- **Q1. Ruling 88 and updating rules defined by an optimisation (Section 7).** Options:
  (a) ruling 88 concerns decision rules only; updating rules defined by an optimisation are
  candidates like the others; (b) such rules are admitted where the optimum has a closed form
  (Bayes, Jeffrey, the tempered posterior), the optimisation being a characterisation and not a
  computation of the robot; (c) updating rules must be soft as well (for example LIR with finite
  control, or a Gibbs law over beliefs in place of the best belief).
- **Q2. Which device for zeros task 2.5 formalises first**, for S9 to S12 (L9 itself stays
  open until Stage 5, ruling 79; every device stays a candidate). Options: (a) none: UZ1 and
  UZ2 (i-a) as hypotheses of the statements; (b) lexicographic beliefs (`lexBayes`, a list of
  `FinDist`); (c) scalars with infinitesimals (`Hyperreal`: no new definitions, no kernel
  evaluation); (d) ranks (`MinTropical ℕ∞`: computable, qualitative only); (e) hypothesis
  testing (`hypTest`).
- **Q3. Dynamic consistency for soft rules (UB3).** Options: (a) valuation consistency (the
  value recursion with the rule's belief; `tiltStep` has it); (b) soft-policy consistency;
  (c) only for an optimising reference rule, as a reference point.
- **Q4. Where PDG belief states sit.** Options: (a) as a memory with a meaning (a `Filter` whose
  memory is a PDG and whose meaning is its resolution), with no change of `UpdateRule`; (b) a
  new type of rule on PDG states; (c) only the measure-level `pdgUpdate` of Section 6.4.

---

## 11. Findings

1. `partialBayes λ` is a Jeffrey update on the partition of readings: rigid, not successful
   (UB4); on a static component it is also a product-form, coherent rule (UB6) that never
   refutes a hypothesis (UZ3).
2. `pdgUpdate` is the tempered posterior with weight β_K / β_b; it is undefined exactly where
   `bayes` is (6.4). PDGs scored by relative entropy do not escape zeros.
3. A linear forward form and agreement with Bayes at positive mass exclude consistency after
   readings of mass 0, except in degenerate cases (S8); a rule that agrees with Bayes and is
   defined there is non-linear or carries a richer belief.
4. The tilted update meets the coherence axiom of Bissiri, Holmes and Walker in form, with the
   caveats of UB6.
5. Ambiguity moves at every step give rectangular sets; an ambiguity root alone does not (UA3).
6. Outside this note: `notes/assistance-games.md`, Section 3.3 ("Consequences"), calls rules
   that maximise the value candidate decision rules (and cites ruling 54, which is on updating
   rules); after ruling 88 they are reference points. The martingale property of ruling 89 (c)
   holds under the AI player's own predictive law (under the analyst's law only if the two
   agree), and only for rules that satisfy UB2: not for `tempered w` or `partialBayes λ`. The
   AAAI paper states the PDG account of conditioning for every PDG; the dissertation restricts
   it to PDGs that represent a joint distribution (6.3). The uniqueness statements for PDGs
   seem to need a finite score (6.4).

---

## References

Checked against a primary page (publisher record or DOI registration, arXiv, PMLR, the
author's or institution's page). "Unchecked" marks a reference whose record was not found on
such a page; "content" notes say what was read.

- Alchourrón, C. E., Gärdenfors, P. and Makinson, D. (1985) 'On the logic of theory change:
  partial meet contraction and revision functions', *Journal of Symbolic Logic* 50(2),
  510–530. <https://doi.org/10.2307/2274239> (content through Hansson 2026)
- Bissiri, P. G., Holmes, C. C. and Walker, S. G. (2016) 'A general framework for updating
  belief distributions', *Journal of the Royal Statistical Society Series B* 78(5), 1103–1130.
  <https://doi.org/10.1111/rssb.12158>; read as arXiv:1306.6430.
- Blackwell, D. and Dubins, L. (1962) 'Merging of opinions with increasing information',
  *Annals of Mathematical Statistics* 33(3), 882–886. <https://doi.org/10.1214/aoms/1177704456>
  (content through Kalai and Lehrer 1993)
- Blume, L., Brandenburger, A. and Dekel, E. (1991) 'Lexicographic probabilities and choice
  under uncertainty', *Econometrica* 59(1), 61–79. <https://doi.org/10.2307/2938240> (abstract)
- Darwiche, A. and Pearl, J. (1997) 'On the logic of iterated belief revision', *Artificial
  Intelligence* 89(1–2), 1–29. <https://doi.org/10.1016/S0004-3702(96)00038-0> (content through
  Hansson 2026)
- Diaconis, P. and Zabell, S. L. (1982) 'Updating subjective probability', *Journal of the
  American Statistical Association* 77(380), 822–830.
  <https://doi.org/10.1080/01621459.1982.10477893> (abstract)
- Dietrich, F., List, C. and Bradley, R. (2016) 'Belief revision generalized: a joint
  characterization of Bayes' and Jeffrey's rules', *Journal of Economic Theory* 162, 352–371.
  <https://doi.org/10.1016/j.jet.2015.11.006> (abstract)
- Epstein, L. G. (2006) 'An axiomatic model of non-Bayesian updating', *Review of Economic
  Studies* 73(2), 413–436. <https://doi.org/10.1111/j.1467-937X.2006.00381.x> (abstract)
- Epstein, L. G. and Le Breton, M. (1993) 'Dynamically consistent beliefs must be Bayesian',
  *Journal of Economic Theory* 61(1), 1–22. <https://doi.org/10.1006/jeth.1993.1056> (title only)
- Epstein, L. G., Noor, J. and Sandroni, A. (2008) 'Non-Bayesian updating: a theoretical
  framework', *Theoretical Economics* 3(2), 193–229. <https://econtheory.org> (Section 1)
- Epstein, L. G. and Schneider, M. (2003) 'Recursive multiple-priors', *Journal of Economic
  Theory* 113(1), 1–31. <https://doi.org/10.1016/S0022-0531(03)00097-8>; read in the working
  paper of September 2002 on the first author's page.
- Friedman, N. and Halpern, J. Y. (1999) 'Modeling belief in dynamic systems, part II: revision
  and update', *Journal of Artificial Intelligence Research* 10, 117–167.
  <https://doi.org/10.1613/jair.506> (content through Lang 2007)
- Gallow, J. D. (2019) 'Diachronic Dutch books and evidential import', *Philosophy and
  Phenomenological Research* 99(1), 49–80. <https://doi.org/10.1111/phpr.12471> (content through
  Vineberg 2022)
- Ghirardato, P. (2002) 'Revisiting Savage in a conditional world', *Economic Theory* 20(1),
  83–92. <https://doi.org/10.1007/s001990100188> (content through Ortoleva 2012)
- Gilboa, I. and Schmeidler, D. (1993) 'Updating ambiguous beliefs', *Journal of Economic
  Theory* 59(1), 33–49. <https://doi.org/10.1006/jeth.1993.1003> (abstract)
- Grove, A. (1988) 'Two modellings for theory change', *Journal of Philosophical Logic* 17(2),
  157–170. <https://doi.org/10.1007/BF00247909> (pages from OpenAlex; content through Hansson
  2026)
- Halpern, J. Y. (2010) 'Lexicographic probability, conditional probability, and nonstandard
  probability', *Games and Economic Behavior* 68(1), 155–179.
  <https://doi.org/10.1016/j.geb.2009.03.013>; read as arXiv:cs/0306106 (version 2, 2009).
- Halpern, J. Y. (2017) *Reasoning about Uncertainty*, 2nd edn. Cambridge, MA: MIT Press.
  <https://doi.org/10.7551/mitpress/10951.001.0001> (not read)
- Hammond, P. J. (1988) 'Consequentialist foundations for expected utility', *Theory and
  Decision* 25(1), 25–78. <https://doi.org/10.1007/BF00129168>; read in the preprint (April
  1987, revised October 1987) on the author's page.
- Hammond, P. J. (1994) 'Elementary non-Archimedean representations of probability for decision
  theory and games', in Humphreys, P. (ed.) *Patrick Suppes: Scientific Philosopher*, vol. 1.
  Dordrecht: Kluwer, 25–49. Unchecked (as cited by Halpern 2010).
- Hanany, E. and Klibanoff, P. (2007) 'Updating preferences with multiple priors', *Theoretical
  Economics* 2(3), 261–298. <https://econtheory.org> (abstract)
- Hansson, S. O. (2026) 'Logic of belief revision', *Stanford Encyclopedia of Philosophy*,
  substantive revision of 29 July 2026. <https://plato.stanford.edu/entries/logic-belief-revision/>
- Jeffrey, R. C. (1983) *The Logic of Decision*, 2nd edn. Chicago: University of Chicago Press
  (1st edn McGraw-Hill, 1965); both editions checked through the review in *Journal of Symbolic
  Logic* 50(1), 247–248, <https://doi.org/10.2307/2273812>.
- Kalai, E. and Lehrer, E. (1993) 'Rational learning leads to Nash equilibrium', *Econometrica*
  61(5), 1019–1045. <https://doi.org/10.2307/2951492>
- Katsuno, H. and Mendelzon, A. O. (1991) 'Propositional knowledge base revision and minimal
  change', *Artificial Intelligence* 52(3), 263–294.
  <https://doi.org/10.1016/0004-3702(91)90069-V> (not read)
- Katsuno, H. and Mendelzon, A. O. (1992) 'On the difference between updating a knowledge base
  and revising it', in Gärdenfors, P. (ed.) *Belief Revision*. Cambridge: Cambridge University
  Press, 183–203. <https://doi.org/10.1017/CBO9780511526664.007> (first at KR 1991, pp. 387–394,
  as cited by Lang 2007; content through Lang 2007)
- Lang, J. (2007) 'Belief update revisited', *Proceedings of the Twentieth International Joint
  Conference on Artificial Intelligence (IJCAI 2007)*, 2517–2521.
  <https://ijcai.org/proceedings/2007/405>
- Lewis, D. (1999) 'Why conditionalize?', in *Papers in Metaphysics and Epistemology*.
  Cambridge: Cambridge University Press, 403–407. <https://doi.org/10.1017/CBO9780511625343.024>
  (content through Vineberg 2022)
- Lindley, D. V. (1985) *Making Decisions*, 2nd edn. London: Wiley. Checked through the review
  by Carroll (1986), *Journal of the Institute of Actuaries* 113(1), 192,
  <https://doi.org/10.1017/S002026810004244X>; the passage on Cromwell's rule unchecked.
- Myerson, R. B. (1986) 'Multistage games with communication', *Econometrica* 54(2), 323–358.
  <https://doi.org/10.2307/1913154> (not read)
- Ortoleva, P. (2012) 'Modeling the change of paradigm: non-Bayesian reactions to unexpected
  news', *American Economic Review* 102(6), 2410–2436. <https://doi.org/10.1257/aer.102.6.2410>
- Pires, C. P. (2002) 'A rule for updating ambiguous beliefs', *Theory and Decision* 53(2),
  137–152. <https://doi.org/10.1023/A:1021255808323> (abstract)
- Popper, K. R. (1968) *The Logic of Scientific Discovery*, 2nd edn. London: Hutchinson (first
  as *Logik der Forschung*, 1934). Unchecked (as cited by Halpern 2010).
- Rényi, A. (1955) 'On a new axiomatic theory of probability', *Acta Mathematica Academiae
  Scientiarum Hungaricae* 6(3–4), 285–335. <https://doi.org/10.1007/BF02024393> (content through
  Halpern 2010)
- Richardson, O. and Halpern, J. Y. (2021) 'Probabilistic dependency graphs', *Proceedings of the
  AAAI Conference on Artificial Intelligence* 35(13), 12174–12181.
  <https://doi.org/10.1609/aaai.v35i13.17445>; read as arXiv:2012.10800.
- Richardson, O. E. (2022) 'Loss as the inconsistency of a probabilistic dependency graph:
  choose your model, not your loss function', *Proceedings of the 25th International Conference
  on Artificial Intelligence and Statistics*, PMLR 151, 2706–2735. arXiv:2202.11862 (content
  through Richardson 2024, Chapter 6)
- Richardson, O. E., Halpern, J. Y. and De Sa, C. (2023) 'Inference for probabilistic dependency
  graphs', *Proceedings of the 39th Conference on Uncertainty in Artificial Intelligence*, PMLR
  216, 1741–1751. arXiv:2311.05580 (not read)
- Richardson, O., Peters, S. and Halpern, J. (2024) 'Qualitative mechanism independence',
  *Advances in Neural Information Processing Systems 37*, 69471–69504.
  <https://doi.org/10.52202/079017-2219> (not read)
- Richardson, O. E. (2024) *A Unified Theory of Probabilistic Modeling, Dependence, and
  Inconsistency*. PhD dissertation, Cornell University.
  <https://orichardson.github.io/files/oli-dissertation.pdf>
- Richardson, O. E., Samiei, M., Shakerinava, M., Viviano, J. D., El Kabid, A., Parviz, A. and
  Bengio, Y. (2026) 'Local inconsistency resolution: the interplay between attention and control
  in probabilistic models', *Proceedings of the 29th International Conference on Artificial
  Intelligence and Statistics*, PMLR 300, 4141–4149. arXiv:2604.17140 (content through
  Richardson 2024, Chapter 7)
- Seidenfeld, T. and Wasserman, L. (1993) 'Dilation for sets of probabilities', *Annals of
  Statistics* 21(3), 1139–1154. <https://doi.org/10.1214/aos/1176349254> (abstract)
- Shore, J. E. and Johnson, R. W. (1980) 'Axiomatic derivation of the principle of maximum
  entropy and the principle of minimum cross-entropy', *IEEE Transactions on Information Theory*
  26(1), 26–37. <https://doi.org/10.1109/TIT.1980.1056144> (abstract)
- Skyrms, B. (1987) 'Dynamic coherence and probability kinematics', *Philosophy of Science*
  54(1), 1–20. <https://doi.org/10.1086/289350> (abstract)
- Spohn, W. (1988) 'Ordinal conditional functions: a dynamic theory of epistemic states', in
  Harper, W. L. and Skyrms, B. (eds.) *Causation in Decision, Belief Change, and Statistics II*.
  Dordrecht: Kluwer, 105–134. <https://doi.org/10.1007/978-94-009-2865-7_6>; read in the copy of
  the University of Konstanz repository.
- Teller, P. (1973) 'Conditionalization and observation', *Synthese* 26(2), 218–258.
  <https://doi.org/10.1007/BF00873264> (content through Vineberg 2022)
- van Fraassen, B. C. (1984) 'Belief and the will', *Journal of Philosophy* 81(5), 235–256.
  <https://doi.org/10.2307/2026388> (content through Vineberg 2022)
- Vineberg, S. (2022) 'Dutch book arguments', *Stanford Encyclopedia of Philosophy*, substantive
  revision of 14 May 2022. <https://plato.stanford.edu/entries/dutch-book/>
