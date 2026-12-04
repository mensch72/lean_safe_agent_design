# Models after the rulings of 3 and 4 December 2026: specification, Version 2

Status: a specification for the user's review (plan Section 8.7, rule 35: specification before
code). Nothing in it is applied: no Lean file, no decision text of `plan.md` and no entry of
`DECISIONS.md` is changed by this note. Version 2 replaces Version 1 (commit `d7766eb`). It
follows rulings 1 to 20 of `what-belongs-where.md` and answers every finding of the three
independent checks of Version 1 (its mathematics, its Lean, its conformance with the rulings and
the sources); Section 12 lists them one by one. The batch that applies the specification is
described in Section 10 and is not started (ruling 14).

How to read it.

- Each section first says, in mathematics and plain words, what is defined and what each
  statement says; then it gives the Lean shape; then it says what changes in the files.
- **The Lean code of this note is compiled.** Every snippet stands, as printed, in a scratch
  file outside the repository that type-checks against the built library. The scratch files are
  in private storage, folder `reviews/2026-12-04-model-design/lean-scratch-v2/` (`V2Time`,
  `V2Form`, `V2Goals`, `V2Sync`, `V2Objects`; no `sorry`), and build on the Lean reviewer's
  port of the core (`lean-scratch/` beside them). In the scratch files the part of the core that
  does not read waiting times is that port, reached through a coercion; in the batch there is
  one form and no coercion.
- Marks. **[compiled]**: the snippet type-checks. **[proved in scratch]**: the statement is
  proved there without `sorry`. **[checked]**: verified by a second route, which is named.
  **[one route]**: derived by hand once and not checked otherwise. A design statement without a
  mark is a proposal.
- "Today" is the state of `plan.md`, `DECISIONS.md` and the Lean files at commit `5584934`
  (unchanged since). "Plan n" is line n of `plan.md` there.
- Notation: K the scalars; S a signature (`GameSig`); X the states; G an event game form; W a
  world model; x a state; (e, y) a draw, that is an event type and a pre-event state; a an
  action; m = (x; e, y, a, x′) a move; ω the discount rate of a metric, per unit of real time;
  u the time unit of a model, in real time.

## 0. Who holds what (rulings 9, 10, 13, 17)

- **A modeller** is a robot, or the analyst when the analyst evaluates a metric. Every model is
  one modeller's. Each robot has its own models, goal sets for the humans, relevant humans and
  beliefs about behaviour; nothing is one model that all agents have in common. In the analyst's
  finest model, which stands for reality, a robot's models are attributes of that robot's state
  (how they are stored there is the work of Stages 5 and 6 and is not designed here).
- **What a modeller holds** (`model-families.md`, Section 2): models, each a world model
  (Section 4) with a record of the other players (Section 6); links between its models
  (Section 9); the inputs at the blind spots of its models, held next to the metric that it uses
  (Section 7); and its belief about the present state (Section 7).
- **Whose behaviour is open** (ruling 17). In a modeller's model only the policy of the
  modeller's own movers is open: it is the argument of the metrics. The behaviour of every other
  player, human or robot, is believed and stands in the record. For the analyst the own movers
  are those whose policies the analyst varies (decision 13); in the first domain this is the one
  robot.
- **Who is a human** may depend on the state, and a robot may be unsure of it. The relevant
  humans are therefore a function of the state (Section 6), and the uncertainty is part of the
  robot's belief about the present state (Section 7.3).
- **A metric** is a function of one modeller's models and of the metric's own parameters. It may
  read the modeller's whole family of models (ruling 10). A metric that reads one model is the
  special case that this note types; Section 9 says what was examined beyond it.
- **Each robot has its own decision procedure** (ruling 10), which may combine several metrics.
  Reading, to be corrected if wrong: the metrics a robot uses, and their parameters, are then per
  robot too. No type depends on this reading.
- **"Shared"** is used of code only: a type in a module common to the libraries `Power`, `CIRL`,
  `Steerability` and later `Responsibility` (ruling 8). It never means a model common to agents.

## 1. What a model contains (rulings 7, 13, 15, 16, 18)

### 1.1 A model is a summary of a part of reality

Two independent things describe a model (ruling 13): the part of reality that it covers (the
situations from which it starts and those at which it stops, its exits), and how coarsely it
describes that part (which states it lumps, which agents it lumps into groups or leaves to
chance, which small events it skips).

### 1.2 Where each datum belongs

| Datum | Belongs to | Section |
|---|---|---|
| Movers, states, event types, menus, information maps, the law of the next draw, the landing kernel, the waypoint flag, the rank | world model | 2.5 |
| The law of the duration of every move; the time unit in real time | world model | 2 |
| The importance measure Ψ | world model | 4 |
| Which movers are the modeller's own; the relevant humans; for each human a family of goals (meaning, aims, and for goal sets their volume; cells and p₀ of a trajectory goal set); the believed behaviour of the other players (one joint policy for each aim of each human, and one that is not conditioned) | the modeller's record of the other players | 5, 6 |
| The modeller's own policy; the resolution of ambiguity; the belief about the present state; the inputs at blind spots; the list of the humans counted | arguments of an evaluation | 7 |
| ω; the exponents ζ, ξ, η, ρ; scale constants; in a generic field the factor γ per time unit of each model | parameters of a metric | 2.7 |
| β_r; the tie rule | parameters of a decision rule | none |
| Where a finer model starts beneath a coarser one, and to which coarse state each of its exits belongs | a link between two models | 9 |

Corrections of the sorting of `what-belongs-where.md` (its Section 3): the aiming map is believed
behaviour and belongs to the record (ruling 19); the belief about the present state, the
resolution of ambiguity and the inputs at blind spots are added as arguments.

### 1.3 Behaviour inside a coarse world model (ruling 18)

- A coarse model cannot avoid containing assumed behaviour: that of agents which it leaves to
  chance, and whatever agents do inside the steps that it skips. "No behaviour in the world
  model" (rulings 4 and 7) means: none at the model's own decision points.
- What the model does not resolve is folded into its chance laws and its durations, or, where no
  probabilities are believed, into **ambiguity**: a set of possibilities, the moves of the
  ambiguity agent. Three things of this note are the same idea: the special case "contained" of
  two descriptions (Section 1.4), an input that is only a bracket (Section 7.2), and the
  resolution of ambiguity in an evaluation (Section 7.4).
- If a human h is a player of the coarse model, and what h does inside a skipped stretch depends
  on the goal of h, then that dependence must appear as a coarse action of h. Otherwise the
  coarse world model would differ from goal to goal. If h is left to chance, the power of h
  cannot be computed in that model and enters as an input at a blind spot (Section 7.2).
- **An action of a discrete model stands for a partial strategy on the finer level.** It may use
  the information that arrives during the coarse step. Two consequences: "simultaneous" is about
  the selection of coarse actions only (Section 3.1), and an action runs for a while, so that the
  duration belongs to the whole step (Section 2.5).
- Hence the dynamics and the durations of a summary depend on the behaviour at the states that
  were eliminated (the mathematics review, item 12; the conformance review, item 14). This is
  what ruling 18 says and no defect. It does exclude one thing: eliminating a state at which a
  player of the coarse model has a choice that depends on its goal.

### 1.4 Two models of one modeller (ruling 15)

The types put no constraint on two models of one robot that describe a common part of reality:
they are separate beliefs and may disagree, and a metric that reads both says which one it uses
where. Two named special cases: *consistent* (the coarse description of the common part is
exactly the summary of the fine one) and *contained* (the coarse description is a set of
possibilities, and the summary of the fine one lies in it). The same holds of everything that two
models both have: dynamics, durations, Ψ, goal sets, relevant humans, believed behaviour.
Statements of consistency in this note: `MergedAlong` for Ψ (Section 4), `GoalSet.IsMerge` for
goal sets (Section 5.5), the summary of waiting times (Section 2.10).

## 2. Time (rulings 1, 2, 20)

### 2.1 The rulings

- A world model holds no number of a metric: no discount weight, no occupation mass (ruling 1).
  It says how long things take. Discounting is the metric's (ruling 2).
- **Ruling 20 (i).** The law of the duration is attached to the whole step: start state, event,
  action, end state. In a coarse model an action is a partial strategy that runs for a while.
  The finest model is the special case in which the action takes no time and the duration
  depends on the state and the event only.
- **Ruling 20 (ii).** Real time is common to all models. Each model states its time unit u in
  real time. A metric has one discount rate ω per unit of real time for all models of a robot;
  its factor per time unit of a model, γ = e^(−ωu), is not a separate choice.

### 2.2 The race

At a state there are clocks i = 1, …, k with rates λ_i > 0 per unit of real time, and possibly one
event that the state triggers for sure after the time c. The clocks are independent and
exponential; Λ = Σ_i λ_i. The first clock rings at a time that is exponential with the rate Λ, and
it is clock i with probability λ_i/Λ, whatever the time. So the waiting time is
D = min(Exp(Λ), c). Write s = e^(−Λc) for the probability that no clock rings before c, and
g = e^(−ωc).

1. The triggered event comes with probability s; its waiting time is c, its factor g.
2. Clock i comes first with probability (λ_i/Λ)(1 − s). Given that a clock comes first, the
   waiting time has the density Λ e^(−Λt)/(1 − s) on [0, c), the same for every i, and the
   factor E[e^(−ωD) | a clock first] = Λ/(Λ + ω) · (1 − s g)/(1 − s).
3. In total E[e^(−ωD)] = (Λ + ω s g)/(Λ + ω), and the discounted length of the step is
   E[∫₀^D e^(−ωt) dt] = (1 − s g)/(Λ + ω).
4. Without discounting: E[D] = (1 − s)/Λ; given that a clock comes first the mean is
   1/Λ − c s/(1 − s).

Limits: c → ∞ gives the factor Λ/(Λ + ω) and the length 1/(Λ + ω); Λ → 0 gives the factor g and
the length (1 − g)/ω; ω = 0 gives the factor 1. **[checked]** by the mathematics review:
quadrature at four parameter sets and a simulation of 2 000 000 draws.

### 2.3 The family of laws

Given the move, the wait of a race is one of three *pieces*:

- **n time units**: a fixed time, n times the time unit u of the model;
- **a clock of rate Λ**: an exponential time;
- **a clock of rate Λ cut off before n time units, with survival probability s**: an exponential
  time, given that it is shorter than n units; s is the probability that the clock does not ring
  within the n units. The model states s as a number, since a field has no exponential.

A **law of a waiting time** is a finite mixture of finite sequences of pieces: with the listed
probabilities one of the sequences is taken, and its pieces are waited for one after another,
independently. The empty sequence is "no wait".

```lean
inductive WaitPiece (K : Type) : Type
  | units (n : ℕ)
  | clock (rate : K)
  | cut (rate : K) (n : ℕ) (surv : K)

abbrev WaitLaw (K : Type) : Type := FinDist K (List (WaitPiece K))

def none [One K] : WaitLaw K := FinDist.pure []
def units [One K] (n : ℕ) : WaitLaw K := FinDist.pure [WaitPiece.units n]
def seq [Mul K] (l₁ l₂ : WaitLaw K) : WaitLaw K := l₁.bind fun p => l₂.map fun q => p ++ q
def mix [Mul K] {ι : Type} (d : FinDist K ι) (l : ι → WaitLaw K) : WaitLaw K := d.bind l

def WaitPiece.WF [Zero K] [One K] [LT K] : WaitPiece K → Prop
  | .units _ => True
  | .clock Λ => 0 < Λ
  | .cut Λ n s => 0 < Λ ∧ 0 < n ∧ 0 < s ∧ s < 1

def WaitLaw.WF [Semiring K] [PartialOrder K] (l : WaitLaw K) : Prop :=
  l.IsProb ∧ ∀ ps, l.Charges ps → ∀ p ∈ ps, p.WF
```

**[compiled]** (the Lean reviewer's file `SpecWait`; the four operations are in the namespace
`WaitLaw`; `WaitPiece.mapK` and `WaitLaw.mapK`, the change of scalars, are there too).

- `seq` and `mix` of well-formed laws are well-formed, `none` and `units n` are well-formed, in
  an ordered semiring (`IsOrderedRing K`). **[proved in scratch]** (the Lean review).
- A sum of mixtures is a mixture of sums, so the laws built from pieces by sums and mixtures are
  exactly the type above.
- *How a race is written.* The triggered move has the probability s and the law `units n`; a
  move of clock i has the probability (λ_i/Λ)(1 − s) and the law `pure [cut Λ n s]`; without a
  triggered event the probabilities are λ_i/Λ and the law is `pure [clock Λ]`.
- *The number s occurs twice*: as a probability in the law of the next draw and inside the
  pieces. That the two agree is a named property of a state that is one race, not a law of the
  type: it is lost under sums and mixtures (the conformance review, item 5).
- *A rate that changes during the wait* is covered: with the rate λ₁ during the first n units
  and λ₂ afterwards, the law is the mixture of `[cut λ₁ n s₁]` with the weight 1 − s₁ and of
  `[units n, clock λ₂]` with the weight s₁.
- *Not in the family*: the race of two composite laws, for example the minimum of a sum of two
  clocks and a fixed time. **[checked]** for one time unit by the mathematics review; for
  n ≥ 2 units not checked. It would be needed for a product of models without common steps.
- Fixed times are whole numbers of the time unit of the model. A model whose fixed times have
  no common unit is not covered.

### 2.4 Real time, the time unit and the mean duration

A model states its time unit u in real time (ruling 20): the field `unit` of the world model
(Section 4). Rates are per unit of real time, and u is measured in the same unit of real time.
The mean duration of a piece is n u for n units, 1/Λ for a clock, and 1/Λ − n u s/(1 − s) for a
cut clock (item 4 of Section 2.2 with c = n u).

```lean
def _root_.Spec.WaitPiece.mean [Field K] (u : K) : WaitPiece K → K
  | .units n => n * u
  | .clock Λ => 1 / Λ
  | .cut Λ n s => 1 / Λ - n * u * s / (1 - s)

def _root_.Spec.WaitLaw.mean [Field K] (u : K) (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map (WaitPiece.mean u)).sum

theorem cut_mean_nonneg_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Λ s u : K} {n : ℕ}
    (hΛ : 0 < Λ) (hs : s < 1) :
    0 ≤ (WaitPiece.cut Λ n s).mean u ↔ Λ * n * u * s ≤ 1 - s
```

**[proved in scratch]** So the mean of a cut clock is a duration only under the condition
Λ n u s ≤ 1 − s, a link between three numbers of the model (the mathematics review, item 10:
Λ = n = u = 1, s = 9/10 gives −8). The true value s = e^(−Λnu) satisfies it
(`exact_fit_mean_nonneg`, **[proved in scratch]** over the real numbers). In a generic field it
is a named property of the model.

### 2.5 The law is attached to the whole move

The world model has one law of a waiting time for each move m = (x; e, y, a, x′): the law of the
time that the step takes, given where it starts, which event comes, what is done and where it
ends.

```lean
structure EventGameForm (S : GameSig) (X : Type) (K : Type) where
  info : S.M → X → S.B
  pre : X → FinDist K (S.E × X)
  land : S.E → X → S.A → FinDist K X
  hold : Move S X → WaitLaw K
  wp : S.E → X → Bool
  rank : X → ℕ

structure WF [PartialOrder K] : Prop where
  base : G.toBase.WF
  hold_wf : ∀ m, G.IsMove m → (G.hold m).WF

def DrawOnly : Prop :=
  ∀ m m', G.IsMove m → G.IsMove m' → m.src = m'.src → m.e = m'.e → m.y = m'.y →
    G.hold m = G.hold m'
```

**[compiled]** `base` stands for the clauses of today's `WF` that are not about discounting
(in the batch they are listed, as today). The type parameter `Rate` and the fields `disc` and
`occ` go.

- *The finest model* is the named special case `DrawOnly`: the law depends on the state and the
  draw only. The form of Version 1, which had the law per draw, is this case: `ofDraw` maps such
  a form to one of Version 2, with `ofDraw_drawOnly`. **[proved in scratch]**
- *An event of several sub-moves has one duration, and it sits on the move that ends the event*
  (the waypoint move): only that move knows the joint action and where the event lands. The
  sub-moves before it take no time.

```lean
def EventGameForm.InstantSubmoves [Semiring K] (G : EventGameForm S X K) : Prop :=
  ∀ m, G.IsMove m → G.wp m.e m.y = false →
    G.hold m = WaitLaw.none ∧ ∀ p, (G.pre m.dst).Charges p → p.2 = m.dst
```

**[compiled]** This changes Version 1 and today's code, where the first draw of an event is the
one that is discounted. Values at the states between events are the same, because a weight
function multiplies along a play (Section 2.6); values at states inside an event differ by the
factor of the event.

### 2.6 The metric's side: a weight for every move

A metric brings a **weight function** δ on laws of waiting times, in mathematics
δ(l) = E[e^(−ωD)] for D with the law l. The weight of a move is δ of its law:

```lean
def weight (δ : WaitLaw K → K) : Move S X → K := fun m => δ (G.hold m)

def moveLawAt (w : Move S X → K) (σ : StatePolicy S X K) (x : X) : FinDist K (Move S X) :=
  (G.moveLaw σ x).reweight w

def stepAt (w : Move S X → K) (σ : StatePolicy S X K) : FinKernel K X X := fun x =>
  (G.moveLawAt w σ x).map Move.dst

def UnitWeight [PartialOrder K] (w : Move S X → K) : Prop :=
  ∀ m, G.IsMove m → 0 ≤ w m ∧ w m ≤ 1

theorem moveLawAt_isSubProb [PartialOrder K] [IsOrderedRing K] (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.Legal G) {w : Move S X → K} (hw : G.UnitWeight w) (x : X) :
    (G.moveLawAt w σ x).IsSubProb

noncomputable def linValue [AddCommMonoid V] [Module K V] (w : Move S X → K)
    (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) : X → V :=
  G.toBase.linValue (fun _ => 1) σ (fun m => w m • cm m) (fun m => w m * κ m) cont

theorem linValue_eq [AddCommMonoid V] [Module K V] (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (x : X) :
    G.linValue w σ cm κ cont x
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLawAt w σ x).expect fun m => cm m + κ m • G.linValue w σ cm κ cont m.dst
```

**[proved in scratch]** (both theorems, and `stepAt_isSubProb`). σ is a policy that reads the
pre-event state (Section 3.2); `G.moveLaw σ x` is the law of one move without discounting.

**The decision, and what it costs.** The machinery takes a weight w for every move, and the
world model's `hold` is read in one place, `weight`.

- With the law on the whole move, the weight is known only when the landing state is drawn. So
  the reweighting of the draw (`preAt`) goes, and `moveLawAt` reweights the finished move.
- The linear recursion needs no weight of its own: the value with the weight w is the value
  without discounting for the contribution w(m)·cm(m) and the factor w(m)·κ(m). This is option
  (c) of Section 9.1, item 1, of Version 1, with one wrapper (`linValue`) so that no metric
  multiplies by hand. `linValue_eq` is the defining equation in the form that the metrics use.
- On a form with the law per draw the two designs agree: every expectation of one move is the
  same (`ofDraw_expect`, **[proved in scratch]**; it needs a commutative semiring).
- A weight per move is also what an input at a skipped step is (Section 7.2): no further
  argument of the core is needed for it.
- Cost. The sub-probability lemmas get the hypothesis `UnitWeight w` over moves. The lemmas on
  the change of scalars get the hypothesis `∀ m, w′ m = φ (w m)`, which is simpler than a link
  between two weight functions. `Staged.linear`, `linConst`, `linKernel` lose their rate
  argument. What was compiled is this layer on the reviewer's port at the weight 1: the
  definitions, sub-probability, the defining equation, the agreement with the form per draw, and
  the capabilities of Section 5. The lemmas on updates of a group, on tables and on choices by
  `min` and `max` were not ported to weights per move; they are the port's at the weight 1 with
  scaled arguments. **[one route]**

### 2.7 The standard weight, and how a model's numbers fit a metric's

```lean
def WaitLaw.weightOf [CommSemiring K] (w : WaitPiece K → K) (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map w).prod

def WaitPiece.discount [Field K] (ω γ : K) : WaitPiece K → K
  | .units n => γ ^ n
  | .clock Λ => Λ / (Λ + ω)
  | .cut Λ n s => Λ / (Λ + ω) * ((1 - s * γ ^ n) / (1 - s))

def WaitLaw.discount [Field K] (ω γ : K) : WaitLaw K → K :=
  WaitLaw.weightOf (WaitPiece.discount ω γ)

def WaitLaw.length [Field K] (ω γ : K) (l : WaitLaw K) : K := (1 - l.discount ω γ) / ω
```

**[compiled]** `weightOf w` is multiplicative: it gives a sequence the product and a mixture the
average of the weights, and `none` the weight 1. `discount ω γ` is the weight function of a
metric with the rate ω, where γ stands for the factor per time unit, e^(−ωu). At ω = 0, γ = 1
every well-formed law has the weight 1; weights are not negative for ω ≥ 0 and 0 ≤ γ ≤ 1; `units`
and `clock` have weights of at most 1. `length` is the discounted length of the wait; along a
sequence the lengths add up with the earlier weights as factors. **[proved in scratch]** (all,
by the Lean review).

**One rate for all models of a robot (ruling 20).** Over the real numbers γ is defined by ω and
the model. In a generic field, which has no exponential, γ is a number supplied with the pair of
a metric and a model, and that it stands for e^(−ωu) is a hypothesis.

```lean
noncomputable def unitFactor (ω u : ℝ) : ℝ := Real.exp (-(ω * u))

noncomputable def cutSurv (Λ : ℝ) (n : ℕ) (u : ℝ) : ℝ := Real.exp (-(Λ * n * u))

def WorldModel.FactorFits {S : GameSig} {X : Type} (W : WorldModel S X ℝ) (ω γ : ℝ) : Prop :=
  γ = unitFactor ω W.unit
```

**[compiled]** A metric is not free to discount differently in two models of one robot: for two
models with the units u₁ and u₂ the factors are e^(−ωu₁) and e^(−ωu₂).

**The weight of a cut clock.** It is at most 1 exactly if Λ s (1 − γⁿ) ≤ ω (1 − s), for ω ≥ 0
(**[proved in scratch]**, the Lean review; with Λ = 1, n = 1, s = 9/10, ω = 1/10, γ = 1/2 the
weight is 5). So `UnitWeight` for a standard weight is a link between the numbers of the model
and those of the metric.

1. *The exact values fit.* With γ = e^(−ωu) and s = e^(−Λnu) the weight is at most 1 for every
   ω ≥ 0, and the mean is not negative. **[proved in scratch]** (`exact_fit_cut_le_one`,
   `exact_fit_mean_nonneg`).
2. *The algebraic form.* If ω b = Λ n a for natural numbers a, b, the exact values satisfy
   s^a = γ^b. **[proved in scratch]** (`exact_fit_pow`). For rational rates such a, b always
   exist, so there are rational pairs (s, γ) that fit exactly.
3. *The bound from the algebraic form, in every ordered field.* If s = t^p and γⁿ = t^q for some
   0 ≤ t ≤ 1, and ω p = Λ q, then the weight is at most 1:

```lean
theorem cut_discount_le_one_of_fit {ω γ Λ s t : K} {n p q : ℕ} (hω : 0 ≤ ω)
    (hp : (WaitPiece.cut Λ n s).WF) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hs : s = t ^ p) (hγ : γ ^ n = t ^ q) (hlink : ω * p = Λ * q) :
    (WaitPiece.cut Λ n s).discount ω γ ≤ 1
```

   **[proved in scratch]** The link ω p = Λ q is needed: t = 1/2, p = q = 1, Λ = 10, ω = 1 gives
   5/2 > 1/2 (**[checked]**, the mathematics review).
4. *What stays an approximation.* For rational γ in (0, 1) and ω ≠ 0 the unit u = −ln γ/ω is not
   rational. So a rational model that states u, as the mean duration requires, cannot fit a
   rational γ exactly through `FactorFits`. The relations of items 2 and 3 can hold exactly.
   This corrects Version 1, which called every rational model with clocks and fixed times an
   approximation.
5. `UnitWeight` is a hypothesis of statements, not a law of the world model, so no world model
   is inadmissible because of a metric. It is sufficient and not necessary: at a race state the
   total discounted mass is (Λ + ω s γⁿ)/(Λ + ω) ≤ 1 even where the cut clock has a weight
   above 1 (**[checked]**, the mathematics review).

No measure of the quality of a fit is specified.

### 2.8 When two laws count as the same

Literal equality of two laws is too fine, and so is "the same weight under every multiplicative
weight function" (Version 1): it separates two units in a row from `units 2`, and a clock from
the mixture "it survives n units and starts afresh, or it rings before" (the mathematics review,
item 15). The equivalence proposed:

```lean
def _root_.Spec.WaitLaw.SameDiscount [Field K] (l₁ l₂ : WaitLaw K) : Prop :=
  ∀ ω γ, l₁.discount ω γ = l₂.discount ω γ
```

**[compiled]** It identifies both pairs (`units_seq_sameDiscount`, `clock_split`,
**[proved in scratch]**). `InstantSubmoves` and the clauses of the first domain keep literal
equality (`= WaitLaw.none`, `= WaitLaw.units 1`), which the images of the interpretation satisfy
by definition; `SameDiscount` is for statements of consistency between two models.

### 2.9 The terminal hazard

Decision 11 speaks of "the count at the discount rate ω_h + λ_∂". Restated: a hazard that ends
the world at the rate λ acts on every discounted quantity as a change of the weight function
from (ω, γ) to (ω + λ, γσ), where σ = e^(−λu).

- Piece by piece: the probability that the hazard does not strike during a piece, times the
  weight at (ω, γ) of the piece's law given survival, is the weight of the piece at
  (ω + λ, γσ). Given survival, n units stay n units, a clock of rate Λ becomes one of rate Λ + λ,
  and a cut clock (Λ, n, s) becomes (Λ + λ, n, s σⁿ). **[proved in scratch]** (`hazard_piece`, in
  every field).
- For models: build the hazard model by multiplying the probability of every move by its
  survival probability, replacing its law by the law given survival, and adding one move to a
  new terminal state with the remaining mass. Then kernels between waypoints, capabilities and
  counts of the hazard model at (ω, γ) are those of the model at (ω + λ, γσ). **[checked]** by
  the mathematics review on 60 random models with the law per draw (exact arithmetic); for laws
  per move **[one route]**: the survival probability then depends on the whole move, so the
  hazard model is a form only if `pre` and `land` can carry it, which `DrawOnly` secures.
- Hypotheses: the move to the new terminal state is not a waypoint; every capability is 0 at
  that state (boundary value 0 there); `UnitWeight` holds at (λ, σ), or else the hazard move
  has negative mass. With the old laws in place of the laws given survival the statement fails
  (59 of 60 models). It does not extend to the discounted length of a step (4/21 against 2/7).

### 2.10 Summaries

When states are eliminated, a coarse move stands for a set of fine paths. Its law of the waiting
time is the mixture, over those paths, of the `seq` of their waits, with the conditional
probabilities of the paths as weights (division is needed). The family is closed under this:
the mixture is finite and there are no cycles, by the rank law.

- This is exact because the law is attached to the whole move, which fixes the landing state.
  **[checked]** by the mathematics review for the law attached to the pair of start and landing
  state (40 random models, three weight functions); for a move, which fixes in addition the
  first draw and action, **[one route]**.
- Attached to the first fine draw only, as in Version 1, it is not exact: {t₂: 1/4, t₁: 1/2}
  against {3/8, 3/8} (the mathematics review, item 12).
- The conditional probabilities depend on the behaviour at the eliminated states (Section 1.3).

### 2.11 The first domain, and products

- In the first domain the move that ends a round has the law `units 1`, the sub-moves before it
  `none` (`toGame_hold_waypoint`, `toGame_hold_sub`, `toGame_hold_wf`, `toGame_instantSubmoves`,
  **[proved in scratch]** for the interpretation of Section 8.2, with no hypothesis).
- A model of the first domain has no real time of its own. Its time unit is 1 by convention, and
  γ is the paper's factor per step. All models of the domain have the same unit, so a metric has
  one γ there.
- Products exist for models with equal horizons only (ruling 5). The product has a move only
  where both components have one at the same stage, and the two laws agree there (`units 1` or
  `none`); it takes the law of the first. The kernel of a round of the product is
  δ(`units 1`) times the product of the kernels without discounting: the factor enters once, not
  twice. **[checked]** by the mathematics review (it uses only δ(`none`) = 1) and
  **[proved in scratch]** by the Lean review for the agreement of the laws, both with the law
  per draw. Outside the domain the choice "of the first" would be arbitrary; the true law, a
  race of two composite laws, is not in the family (Section 2.3).

### 2.12 What changes in the files

| Declaration (today) | After |
|---|---|
| `EventGameForm S X Rate K`; fields `disc`, `occ` | `EventGameForm S X K`; field `hold` on moves |
| `WF.disc_unit`, `WF.occ_nonneg`; `wfB`, `wfB_iff` with `[Enum Rate]` | `WF.hold_wf` over moves; the checker without `[Enum Rate]` (it needs `WaitLaw.wfB`, which the Lean review supplies) |
| `InstantSubmoves` (through `disc = 1`) | on `hold`, for the moves that do not end an event (Section 2.5) |
| `preAt ω x` | goes |
| `moveLawAt ω π x`, `stepAt ω π` | `moveLawAt w σ x`, `stepAt w σ`: reweightings of `moveLaw` |
| `moveLawAt_isSubProb`, `stepAt_isSubProb`, `stepAt_toFinsupp_isSubProb` | with the hypothesis `G.UnitWeight w` |
| `moveLawAt_updateGroup`, `stepAt_updateGroup`, `stepAt_update`, `moveLawAt_charges` | w in place of ω; no hypothesis on w |
| `Staged.linear`, `linConst`, `linKernel`, `linValue`, `linKernel_rankDecreasing`, `linValue_eq`, `Staged.linear_step`, `Staged.linear_value` | without a rate; `linValue w` is the wrapper of Section 2.6 |
| `mapK`, `wf_mapK_iff` | `hold` is mapped by `WaitLaw.mapK`; `WaitLaw.wf_mapK_iff` and `isProb_map_iff` are new core lemmas |
| `moveLawAt_mapK`, `stepAt_mapK`, `linValue_mapK`, `Staged.linear_withChoice_step_mapK` | with weights w, w′ and `∀ m, w′ m = φ (w m)` |
| `moveWeight`, `pathWeight`, `PrefixWeightAgrees` and their `mapK` lemmas | take a state policy (they read the policy, not the rate) |
| `Metrics/Goals.lean`: `gacBelow`, `gac`, `gacKernel`, `gacStaged`, `gacTable`, `gacMinOver`, `gacMaxOver`, `gacChoiceTable`, `seqKernel`, `seqConst`, `seqCap`, `capability` and their lemmas | w in place of ω; `seqKernel` and `seqCap` take stages (Section 5.3); `seqConst` takes boundary values by the number of cells passed (Section 7.2) |
| `Bridges/Mathlib.lean`: `stepAtPMF` | with `hw : G.UnitWeight w` and a legal state policy |
| `Examples/Toy.lean`: `disc`, `occ` | `hold` (`units 1` on the move that ends the event, `none` before); the same values under `WaitLaw.discount 0 (9/10)` |
| `Trial/Power/Waypoints.lean`: `nextWaypointAt ω π`, `nextWaypointAt_eq` | `nextWaypointAt w σ`; the same equation |
| `Trial/Power/Sync.lean`: `toGame F factor mass` and its statements | `toGame F` (Section 8.2); no hypotheses on `factor` and `mass`; `toGame_nextWaypointAt` with the factor δ(`units 1`) |
| `Trial/Power/Operations.lean`: `syncProd`; `IsSync.prod_nextWaypointAt` | `hold` of the first component; the statement without discounting |

Corrections of the counts of Version 1 (the Lean review, item 12): the fields `occ` are also
filled in `Trial/Power/Sync.lean` and read in `Trial/Power/Operations.lean`; of the 141
declarations of `Core/Fin.lean`, 24 have no parameter `Rate`; the table of Version 1 named 32
declarations with a rate, not 27, and five of them change in substance (`EventGameForm`, `WF`,
`InstantSubmoves`, `mapK`, `wf_mapK_iff`).

## 3. Joint policies (rulings 4, 12, 17, 18)

### 3.1 The mathematics

The modeller believes, for each aim of each human (Section 5.3) and once without any condition,
one **joint policy of the other players**, that is of all players except the modeller's own
movers. At an event it is one law of the joint action of those who select there, given the tuple
of their information states, "the product of all the information states" (ruling 12). It reads
nothing else of the state.

There is no difficulty in this. In a discrete model an action stands for a partial strategy on
the finer level; at the discrete time point the players select such actions, and what they learn
and do during the step is inside the actions and the landing (ruling 18). "Simultaneous" is about
the selection only. In a coarse model the selection may be correlated, because the model may not
resolve the means by which the agents correlate; only in the analyst's finest model must it be
uncorrelated (Section 3.5).

*Example.* Two humans, each with the actions L and R. The believed joint policy gives (L, L) the
probability 1/2 and (R, R) the probability 1/2. Each human chooses L half of the time, and the
law is not a product.

### 3.2 The type: what a joint policy reads holds by construction

```lean
abbrev StatePolicy (S : GameSig) (X K : Type) : Type := S.E → X → FinDist K S.A

abbrev InfoPolicy (S : GameSig) (K : Type) : Type := S.E → (S.M → Option S.B) → FinDist K S.A

def infoTuple (grp : S.M → Bool) (y : X) : S.M → Option S.B :=
  fun i => if grp i = true then some (G.info i y) else none

def liftInfo (grp : S.M → Bool) (τ : InfoPolicy S K) : StatePolicy S X K :=
  fun e y => τ e (G.infoTuple grp y)

def StatePolicy.ReadsInfo (G : EventGameForm S X K) (grp : S.M → Bool)
    (σ : StatePolicy S X K) : Prop :=
  ∀ e, grp (S.owner e) = true → ∀ y y',
    (∀ i, grp i = true → G.info i y = G.info i y') → σ e y = σ e y'
```

**[compiled]**

- A believed joint policy is an `InfoPolicy`: for an event, a law of the action given the tuple
  of the information states of the group (`none` for the movers outside it).
- The machinery of the core is defined on a `StatePolicy`, which reads the pre-event state. A
  profile of individual policies lifts to one (`G.lift π`, as in Version 1), and an `InfoPolicy`
  lifts by `liftInfo`.
- The law of ruling 12 is `ReadsInfo`. A lifted `InfoPolicy` has it by construction
  (`liftInfo_readsInfo`), and every state policy that has it is the lift of one
  (`readsInfo_iff`). **[proved in scratch]** (the Lean review; the second with classical choice).

### 3.3 Writing a simultaneous selection move by move

The core has one mover per move, and a simultaneous selection is written as successive sub-moves
that the movers do not see of each other (requirement R6). This is bookkeeping, and it meets
correlation at one point.

- A product is written by letting each sub-move draw from its own factor.
- A correlated selection needs the later draw to depend on the earlier one. In the example the
  first human draws L or R with probability 1/2 each, and the second human must then get the
  same action for sure. The joint policy reads information states only. So the earlier draw must
  be in the tuple of information states.
- Today nobody's information changes inside an event (`toGame.info := fun _ x => x.base`, and
  the clause `hidden` of `IsSync` holds of every mover). Then only products can be written: for
  today's interpretation "reads the information states" and "is a product" are equivalent
  (**[proved in scratch]**, the Lean review, `toGame_readsInfo_iff_uncorrelated`).
- **The repair: every mover's information state records its own sub-move of the current event,
  and nobody else's.** The tuple of the group's information states then determines the sub-moves
  made so far, and the law of the next sub-move given them is a function of the tuple. In the
  example the second human does not see the first one's draw; the *joint* policy does, because
  it reads both information states. This is what "joint" means.

```lean
def info' : SyncMover n → SyncState St Ar Ah → St × Option Ah
  | .human k, y => (y.base, (subs y)[k.val]?)
  | _, y => (y.base, none)

@[reducible] def sig2 (F : SyncForm n St Ar Ah K) [DecidableEq St] [DecidableEq Ar]
    [DecidableEq Ah] : GameSig where
  M := SyncMover n
  E := SyncMover n
  B := St × Option Ah
  A := SyncAct Ar Ah
  kind := F.sig.kind
  owner := id
  menu := fun e b => F.sig.menu e b.1
```

**[compiled]** For this information map: a sub-move of one human changes no other mover's
information; the robot and chance learn nothing inside a round, and nobody learns the robot's
action; the tuple of the humans' information states determines the state of the round and the
sub-moves made (`info'_hidden`, `info'_no_robot_action`, `info'_tuple_determines`, by the Lean
review; `recorded_infoTuple`). **[proved in scratch]**

**The conditional laws.** A joint law d of the humans' joint action becomes, move by move, the
law of the next entry given the earlier ones. Where the earlier ones have the mass 0, the law of
that entry alone is taken:

```lean
def prefixMass [AddMonoid K] [DecidableEq Ah] (d : FinDist K (List Ah)) (as : List Ah) : K :=
  (d.filter fun l => decide (as <+: l)).mass

def coordMass [AddMonoid K] [DecidableEq Ah] (d : FinDist K (List Ah)) (k : ℕ) (a : Ah) : K :=
  (d.filter fun l => decide (l[k]? = some a)).mass

def condNext [DivisionRing K] [DecidableEq K] [DecidableEq Ah] (d : FinDist K (List Ah))
    (as : List Ah) (menu : List Ah) : FinDist K Ah :=
  if prefixMass d as = 0 then ⟨menu.map fun a => (a, coordMass d as.length a)⟩
  else ⟨menu.map fun a => (a, prefixMass d (as ++ [a]) / prefixMass d as)⟩

def bothSame : FinDist ℚ (List Bool) := ⟨[([true, true], 1/2), ([false, false], 1/2)]⟩

example : (condNext bothSame [] [true, false]).entries = [(true, 1/2), (false, 1/2)] := by
  decide +kernel
example : (condNext bothSame [true] [true, false]).entries = [(true, 1), (false, 0)] := by
  decide +kernel
```

**[proved in scratch]** (the two values of the example; `true` stands for L).

- *Chain rule.* For a joint law on joint actions, the products of the conditional laws along
  the sub-moves give back the law, so the kernel of a round is that of the joint law.
  **[checked]** by the mathematics review for correlated laws with n = 1, 2, 3 humans (exact;
  the laws must charge lists of length n only, and menus must have no repetitions).
- *The default at prefixes of mass 0.* Version 1 took the first action of the menu there. Then
  the interpretation of a product differed from the product at states that are not reached, and
  was not uncorrelated (the mathematics review, item 1). With the law of the entry alone, a
  product of probabilities gives its factor at every prefix. **[one route]**
- *Legality at every pair (e, y).* `Legal` asks a probability at every pair of an event type and
  a pre-event state with a non-empty menu, also where the form has no draw: a human's event at
  a state where another human is to move, or at a terminal state. No interpretation of a joint
  law is a probability there by itself (the Lean review, item 10). Proposed: legality of a
  believed policy is asked at the draws of the form only (Section 11.1, item 3).

**Alternatives considered.** (a) A law over histories ("reads the group's information and its
own record within the event"): it needs a start state as an argument, and every use is an
induction over histories (the Lean review, item 3). (b) A new datum that maps a state to the
record: new laws. (c) The own sub-move in the information state: chosen; the ruling is then
literal, and the core does not change. (d) One mover who stands for the group and draws the
joint action in one move: this is available as a model, but the power of the members is then an
input (Section 7.2). (e) A chance move that draws the correlation: the world model would then
contain the believed behaviour, another one for each aim.

### 3.4 Closing a model with believed behaviour and an own policy

```lean
def believed (S : GameSig) (own : S.M → Bool) (i : S.M) : Bool :=
  decide (S.kind i = Kind.player) && !own i

def closeWith (G : EventGameForm S X K) (own : S.M → Bool) (π : Profile S K)
    (τ : InfoPolicy S K) : StatePolicy S X K := fun e y =>
  if believed S own (S.owner e) = true then G.liftInfo (believed S own) τ e y
  else π e (G.infoAt e y)

def _root_.SpecP.InfoPolicy.LegalOn {S : GameSig} {X K : Type} [Semiring K] [PartialOrder K]
    (τ : InfoPolicy S K) (G : EventGameForm S X K) (grp : S.M → Bool) : Prop :=
  (G.liftInfo grp τ).LegalOn G grp

theorem EventGameForm.closeWith_legal {S : GameSig} {X K : Type} [Semiring K] [PartialOrder K]
    (G : EventGameForm S X K) (own : S.M → Bool) {π : Profile S K} (hπ : π.Legal)
    {τ : InfoPolicy S K} (hτ : τ.LegalOn G (believed S own)) :
    (G.closeWith own π τ).Legal G
```

**[proved in scratch]** `own` says which movers are the modeller's own (ruling 17); it replaces
the flag "is an AI player" of Version 1 and of today's `PowerData`. The players that are not
the modeller's own follow the believed joint policy τ, which reads the tuple of *their*
information states. The modeller's own movers follow the profile π, the argument of the metric
(decision 13). The profile also covers chance, which has a single action, and the ambiguity
agent, whose part of π is a resolution of ambiguity (Section 7.4).

### 3.5 Named properties

```lean
def _root_.SpecP.InfoPolicy.Uncorrelated {S : GameSig} {K : Type} [Semiring K]
    (τ : InfoPolicy S K) (grp : S.M → Bool) : Prop :=
  ∃ π : Profile S K, ∀ e, grp (S.owner e) = true → ∀ t b, t (S.owner e) = some b →
    (τ e t).toFinsupp = (π e b).toFinsupp
```

**[compiled]**

- *Uncorrelated on a group*: every mover's law is a function of its own information state. It
  is stated up to denotation (`toFinsupp`), not as equality of weighted lists (the mathematics
  review, item 1).
- *Uncorrelated in the analyst's finest model* is a named requirement on that model (the user,
  answer 3). The finite layer can ask it of a finite model that the analyst designates as
  finest. That every coarser joint policy arises from uncorrelated finer ones cannot be stated
  before the continuous layer exists (Stage 7).
- *Consequence for the bridges.* The extensive-form view and the bridge into `GameTheory` are
  about profiles. A model closed with a correlated joint policy has no image there;
  "uncorrelated" is a condition of every bridge (decision 8, choice L16; Section 10.2).

### 3.6 What changes in the files

- Core: `StatePolicy`, `lift`, `OnMenu`, `Legal` (relative to the form), with `updateGroup`,
  `update`, `mapK` and the companions of `onMenu_mapK_iff` and `legal_mapK_iff`; `InfoPolicy`,
  `liftInfo`, `ReadsInfo`; `closeWith`. The machinery is defined on state policies. By signature
  48 declarations of `Core/Fin.lean` take a profile today (52 with those that take it through a
  `variable`); it enters in `moveLaw`, `moveLawAt`, `moveWeight` and `Staged.linear`. `Profile`
  stays, for own policies and for individuals. The Lean review ported `Core/Fin.lean` and
  `Metrics/Goals.lean` with every proof kept.
- First domain: `SyncForm.sig` (the information states), `toGame.info`, `toProfile` (an
  individual policy reads the first component), the clause `hidden` of `IsSync` (for movers
  other than the owner of the sub-move) and its uses in `Trial/Power/Operations.lean`.
- Design principle 1 ("a correlated joint choice needs a chance sub-move") and requirement R6
  are reworded (Section 10.1).

## 4. The world model and the importance measure Ψ

### 4.1 Ψ

- Ψ is a finite measure on the states and a datum of the world model (the user, answer 2). It
  need not sum to one and in general does not; the counting measure is an example (ruling 12).
- Everything reads Ψ through the quotient Ψ/p₀, where p₀ is the parameter of a trajectory goal
  set (Section 5.2). So only the pair (Ψ, p₀) up to a common positive factor matters
  (`GoalSet.trajectory_scale`, **[proved in scratch]**), and p₀ ranges over (0, Ψ(X)].
- *Whose Ψ.* A world model is one modeller's, so its Ψ is. The user called Ψ "the analyst's
  choice", and the trajectory note asks that it be fixed independently of the system that the
  metric constrains. Whether a robot's own models may carry another Ψ than the analyst's is not
  settled (Section 11.3, question 1). No type depends on the answer.

```lean
def MergedAlong [Semiring K] (p : X → Y) (Ψ : FinDist K X) (Ψ' : FinDist K Y) : Prop :=
  Ψ'.toFinsupp = (Ψ.map p).toFinsupp
```

**[compiled]** Ψ is a weighted list. `MergedAlong p Ψ Ψ'` says that Ψ′ is the image of Ψ under a
map p of states: the consistency of the importance measures of two models (Section 1.4). Then
the mass of a set of coarse states is the mass of its preimage (`MergedAlong.mass_filter`,
**[proved in scratch]**, the Lean review).

### 4.2 The record

```lean
structure WorldModel (S : GameSig) (X K : Type) extends EventGameForm S X K where
  importance : FinDist K X
  unit : K

structure WorldModel.WF {S : GameSig} {X K : Type} [Semiring K] [PartialOrder K]
    (W : WorldModel S X K) : Prop where
  form : W.toEventGameForm.WF
  importance_nonneg : W.importance.NonNeg
  unit_pos : 0 < W.unit

def WorldModel.meanDuration {S : GameSig} {X K : Type} [Field K] (W : WorldModel S X K)
    (m : Move S X) : K := (W.hold m).mean W.unit
```

**[compiled]**

- **The laws, the abstract objects and the domains take the world model**, not the bare form
  (the conformance review, item 7). A domain is a set of pairs of a world model and a record of
  Section 6.
- *How the volumes of trajectory goals stay tied to Ψ.* The trajectory goal set is a function of
  the world model (`GoalSet.trajectory W cell p₀`). A record stores goal sets as values, so the
  tie is a named property of the pair of a world model and a record (`TrajectoryGoals`,
  Section 6.3), which the statements about trajectory goals take as a hypothesis.
- Today no weight on states exists in `SafeAgents/`; `stateWeight` and `LandingBound` are in
  `Trial/Power/Data.lean` only. `PowerData.stateWeight` goes: the weight is Ψ/p₀.

## 5. Goals (rulings 3, 8, 19, 21)

### 5.1 Goal families of every kind

What is common to all kinds (ruling 21): for each human a collection of goals, what each goal
means, and the believed joint behaviour given the goal (for sequence goals given the next target,
Section 5.3). Only the lumpy kinds, state-set goals and trajectory goals, have a volume in
addition (ruling 3: a volume, not a probability; volumes add up when goals are merged).

```lean
structure GoalFamily (Γ A M : Type) where
  carrier : Γ → Prop
  meaning : Γ → M
  aims : Γ → List A

structure GoalSet (Γ A X K : Type) extends GoalFamily Γ A (Meaning X) where
  volume : Γ → K

structure GoalSet.WF [Zero K] [LT K] (𝒢 : GoalSet Γ A X K) : Prop where
  volume_pos : ∀ g, 𝒢.carrier g → 0 < 𝒢.volume g
  aims_reach : ∀ g t, 𝒢.carrier g → 𝒢.meaning g = Meaning.reach t → (𝒢.aims g).length = 1
  aims_waypoints : ∀ g cells, 𝒢.carrier g → 𝒢.meaning g = Meaning.waypoints cells →
    (𝒢.aims g).length = cells.length
```

**[compiled]** Γ are the goal labels, A the aim labels, M the kind of meaning. `Meaning X` is
today's type: a set of states to be reached, or a list of cells to be passed at successive
waypoints.

- *Labels before states* (decision 10): Γ and A do not depend on the states. A label gets its
  meaning from each model, so one label can be a goal in several models of a robot.
- The carrier is a predicate, because a trajectory goal set has infinitely many goals. The
  price: `GoalSet.WF` has no Boolean checker in general (the Lean review, item 14); for a
  listed set the carrier is decidable.
- **Goals of the utility kind** (`CIRL`) are a `GoalFamily` whose kind of meaning M is designed
  in task 2.4. They have no volume. The prior over them is a probability and belongs to `CIRL`,
  not to the family. A human's own discounting in an assistance game is part of the utility goal
  itself: it will sit in the meaning of the goal, beside the reward, and is neither a parameter
  of a metric nor part of the world model. This is how the exception of ruling 2 is read.
- Prevention goals (task 2.2) are not designed here.
- **How the common record serves all kinds** (Section 6): it is generic in the type F of the
  goal families that it stores, and its laws read a family through the base type. Compiled for
  F a `GoalSet` and for F a bare `GoalFamily`, so no volume is asked of `CIRL`. Alternatives: the
  record stores base families and a power metric gets the volumes as a separate argument (the
  volumes and the carrier are then two things to keep in step); or one record type for each
  kind (then no type is common, against ruling 8). Recommended: the generic record.
- One label type Γ serves all humans of a record. Two humans may give a label different
  meanings; nothing uses this freedom.

### 5.2 The two kinds with volume

```lean
def GoalSet.listed (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K) :
    GoalSet Γ Γ X K where
  carrier := fun g => g ∈ goals
  meaning := fun g => Meaning.reach (target g)
  aims := fun g => [g]
  volume := volume

def GoalSet.trajectory [DivisionRing K] [LT K] (W : WorldModel S X K) (cell : C → X → Bool)
    (p₀ : K) : GoalSet (List C) C X K where
  carrier := fun l => ∀ c ∈ l, 0 < (W.importance.filter (cell c)).mass
  meaning := fun l => Meaning.waypoints (l.map cell)
  aims := fun l => l
  volume := fun l => (l.map fun c => (W.importance.filter (cell c)).mass / p₀).prod

def GoalSet.Unweighted [One K] (𝒢 : GoalSet Γ A X K) : Prop :=
  ∀ g, 𝒢.carrier g → 𝒢.volume g = 1
```

**[compiled]**

- *Listed state-set goals*: finitely many labels, each with a target set and a volume. The aim
  of a goal is the goal. In the first domain every volume is 1 (ruling 12).
- *The trajectory goal set of a world model*, with cells indexed by labels C and the precision
  p₀: the goals are the finite sequences of cells of positive measure; the volume of a sequence
  is the product of Ψ(cell)/p₀ over its cells; its aims are its cells. It is well-formed for
  p₀ > 0 (`GoalSet.trajectory_wf`, **[proved in scratch]**). The empty sequence has the volume
  1 and the capability 1 (`seqCap_nil`, **[proved in scratch]**).
- The trajectory note takes the cells of one resolution as a partition of the states. The type
  does not ask this; it is a named property where a statement needs it.
- *The yardstick.* Cells and p₀ are parameters of the goal set. The types leave them free for
  each human and each model; the trajectory note warns that they must not be chosen to suit the
  system that is constrained. `TrajectoryGoals` (Section 6.3) is the named property "one
  yardstick for all relevant humans". Who sets it is question 1 of Section 11.3.

### 5.3 Aims, and the assumption "one target at a time" (ruling 19)

- The believed behaviour is one joint behaviour for each *target*: "while the next target of h
  is A". The index is an **aim label**. A state-set goal has one aim, itself. A sequence goal
  has its cells as aims, in order.
- **Assumption T (one target at a time).** While A₁ is the next target of h, the believed
  behaviour does not depend on the targets that follow A₁. This is an assumption of the
  modeller's belief. In the user's words it is "a very convenient but not perfectly realistic
  assumption", "justified by the extreme simplification it allows". It is not a fact about
  humans. The record has no belief for a whole sequence; that is where the assumption enters,
  and every statement that rests on it cites it by name.
- The believed behaviour of the *others* may depend on the current target of h: the policy for
  an aim is a joint policy (Section 6).
- The aiming map is therefore believed behaviour, a part of the record, and not an argument of
  a metric (ruling 19, which corrects the sorting).

The capability of a sequence goal is derived stage by stage. A stage is the policy in force
while a cell is the next target, with that cell:

```lean
abbrev Stage (S : GameSig) (X K : Type) : Type := StatePolicy S X K × (X → Bool)

def seqKernel (w : Move S X → K) (stages : List (Stage S X K)) :
    FinKernel K (X × ℕ) (X × ℕ) := fun s =>
  match stages[s.2]? with
  | none => FinDist.zero
  | some st =>
      ((G.moveLawAt w st.1 s.1).reweight fun m =>
        if G.wp m.e m.y && !st.2 m.dst then 0 else 1).map fun m =>
          (m.dst, if G.wp m.e m.y then s.2 + 1 else s.2)

def seqConst (len : ℕ) (cont : X → ℕ → K) (s : X × ℕ) : K :=
  if len ≤ s.2 then 1 else if G.isTerminal s.1 then cont s.1 s.2 else 0

noncomputable def seqCap (w : Move S X → K) (stages : List (Stage S X K)) (cont : X → ℕ → K)
    (x : X) : K :=
  linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst stages.length cont)
    (G.seqKernel w stages).toKern (x, 0)
```

**[compiled]** The system runs on pairs of a state and the number of cells passed: a waypoint
move must land in the next cell, or the goal is lost; other moves keep the number. `cont x j` is
the boundary value at a terminal state x when j cells are passed (Section 7.2). The capability
of a sequence is defined under Assumption T.

Stages are needed and are no convenience (the mathematics review, item 13). At the finest
resolution one policy that reads the state can replace them (next target: the first cell still
reachable), and gives the same capability from every state (**[checked]**, 56 064 cases, exact).
At a coarser resolution no such policy exists: for the sequence (A, A, B) the stages reach 1 and
every single policy at most 1/2.

### 5.4 Integration over a goal set

A metric integrates over the goals of a human with their volumes. The contribution of a goal g
with the volume μ(g) > 0 and the capability C(g) is μ(g)·(C(g)/μ(g))^ζ = μ(g)^(1−ζ)·C(g)^ζ.

```lean
def GoalFamily.HasIntegral [AddCommMonoid V] (𝒢 : GoalFamily Γ A M) (f : Γ → V) (v : V) :
    Prop :=
  ∃ l : List Γ, l.Nodup ∧ (∀ g ∈ l, 𝒢.carrier g) ∧
    (∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ l) ∧ (l.map f).sum = v
```

**[compiled]** The integral of f is v if some finite list of goals contains every goal at which
f is not 0, and f sums to v over it. The value is unique (`GoalFamily.HasIntegral.unique`,
**[proved in scratch]**). For a listed set without repetitions the list of the goals serves.

**Existence for a trajectory goal set**, in a finite model: the sequences with a contribution
other than 0 must be finitely many. This holds under three hypotheses.

1. ζ ≠ 0. At ζ = 0 the contribution is μ(g), which is not 0 at any sequence (the Lean review,
   item 9).
2. The boundary values are 0. With a boundary value other than 0 at a terminal state, every
   extension of a sequence that reaches it has a capability other than 0 (the mathematics
   review, item 6: 1, 6, 36, 216, 1296 sequences of the lengths 0 to 4 in one model). So with
   exits (Section 9) the count is not this integral.
3. Finitely many cell labels meet the states that can be reached.

Then no sequence longer than the rank of the start state contributes. **[checked]** by the
mathematics review on finite models.

**The count by its kernel** (trajectory note). At the finest resolution, where the cells are the
single states, the count is V = Σ_n Kⁿ 1 with K(x, x′) = μ([x′])^(1−ζ)·q(x′ | x)^ζ, where q is the
kernel to the next waypoint under the policy for the target x′, and K(x, x′) = 0 where
Ψ({x′}) = 0 (there [x′] is no goal; the literal formula would give q at ζ = 1).

**The agreement theorem**: the count by its kernel is the integral of the contributions over
the trajectory goal set at the finest resolution. It holds under Assumption T, with boundary
values 0 and with K = 0 at the states of measure 0. **[checked]** by the mathematics review for
ζ = 1, 2, 3 on random finite models (exact). At a coarser resolution the integral is another
number (644761/409600 against 198961/160000 in one model): the resolution is part of the goal
set. The proof is task 3.2; its statement changes form with this section. The limit over
partitions in the continuous setting of the note was not checked.

### 5.5 "Volumes add up when goals are merged"

This is the consistency of two goal sets (ruling 15), a named property and not a law:

```lean
structure GoalSet.IsMerge [AddCommMonoid K] (m : Γ → Γ') (𝒢 : GoalSet Γ A X K)
    (𝒢' : GoalSet Γ' C Y K) : Prop where
  carrier : ∀ g', 𝒢'.carrier g' ↔ ∃ g, 𝒢.carrier g ∧ m g = g'
  volume : ∀ g', 𝒢'.carrier g' →
    ∃ l : List Γ, l.Nodup ∧ (∀ g, g ∈ l ↔ 𝒢.carrier g ∧ m g = g') ∧
      (l.map 𝒢.volume).sum = 𝒢'.volume g'
```

**[compiled]** The two goal sets may live on different state types X and Y, with different aim
labels.

1. Coarser cells merge trajectory goals: the trajectory goal set of the coarser cells is the
   merge of that of the finer cells, along the map of sequences. **[checked]** by the
   mathematics review for the lengths 0 to 3 (it needs Ψ ≥ 0).
2. Merging states merges goals: if Ψ′ is merged from Ψ along p, the trajectory goal sets of
   corresponding cells have the same carriers and volumes. **[proved in scratch]** by the Lean
   review, for the goal set of Version 1; the definition of the volume is unchanged.
3. Contributions. Let a goal with the volume Σ μ_i and the capability Σ C_i be merged from parts
   with μ_i > 0 and C_i ≥ 0. At ζ = 1 the contribution of the merged goal equals the sum of the
   contributions of the parts, always. For ζ > 1 the parts contribute at least as much, with
   equality exactly if all C_i/μ_i are equal. For ζ < 1 the inequality is reversed.
   **[checked]** by the mathematics review (6000 random cases, exact). This corrects Version 1,
   which said that the two differ whenever the ratios differ.

### 5.6 Capability at most volume

```lean
def GoalSet.CapBelowVolume [LE K] (𝒢 : GoalSet Γ A X K) (cap : Γ → X → K) (D : X → Prop) :
    Prop :=
  ∀ g, 𝒢.carrier g → ∀ x, D x → cap g x ≤ 𝒢.volume g
```

**[compiled]** The property is stated at the states of a set D. Over all states it would force
a volume of at least 1 on every state-set goal that is not empty, because the capability is 1
inside the target (the Lean review, item 11); for such goals D excludes the target. For
sequences D may be all states.

*The landing bound implies it.* At the finest resolution, let the kernel to the next waypoint
satisfy q(x′ | x) ≤ Ψ({x′})/p₀ for every policy. Then every sequence has a capability of at most
its volume, under these hypotheses: boundary values 0 (or at most the volume of the cells not
yet passed), `UnitWeight`, and Assumption T. **[checked]** by the mathematics review (0
violations in 112 320 cases; with the boundary value 1, 27 336 violations). The landing bound is
the finite counterpart of Assumption P of the trajectory note and is a different statement from
`CapBelowVolume` at one resolution; the two keep different names. A smaller p₀ keeps the
property and changes the count by the factor p₀^(ζ−1) for each event.

### 5.7 What becomes of today's declarations

- `GoalSpec` (with `weight`) is replaced by `GoalSet`.
- `GoalPolicy`, `AimPolicy` and `GoalPolicy.aimVia` (the last in `Trial/Power/Data.lean`) go:
  the believed behaviour for an aim label stands in the record. Eight declarations of
  `Metrics/Goals.lean` take an aiming map today.
- `seqKernel` and `seqCap` take stages; `seqConst` takes the boundary values by the number of
  cells passed; `capability` reads the meaning and the aims of a goal (Section 6.4).

## 6. The modeller's record of the other players

### 6.1 The record

```lean
structure HumanModel (S : GameSig) (F A X K : Type) where
  own : S.M → Bool
  relevant : X → List S.M
  goals : S.M → F
  cond : S.M → A → InfoPolicy S K
  joint : InfoPolicy S K

abbrev HumanModel.others (H : HumanModel S F A X K) : S.M → Bool := believed S H.own
```

**[compiled]** One record belongs to one modeller and one world model of that modeller.
`HumanModel` is a working name: after ruling 17 the record is about all other players, robots
included.

- `own`: which movers are the modeller's own. All other players are the *others*.
- `relevant x`: the humans whose power counts at the state x (ruling 12: a field, a function of
  the state, and in addition an argument of the metrics that aggregate over humans). Whether a
  player is a human may thus depend on the state.
- `goals h`: the goal family of h, of the type F (Section 5.1).
- `cond h a`: the believed joint policy of the others while h aims at a. It includes the
  behaviour of h itself, of the other humans and of the other robots.
- `joint`: the believed joint policy of the others when no goal is conditioned on.

`cond h a` for an aim that h does not have is a belief about what would happen if h had it. In
the analyst's finest model, too, the family is the analyst's assumption; the actual behaviour
there is one policy.

### 6.2 Its laws

```lean
structure HumanModel.WF [Semiring K] [PartialOrder K] (G : EventGameForm S X K)
    (fam : F → GoalFamily Γ A M) (H : HumanModel S F A X K) : Prop where
  own_player : ∀ i, H.own i = true → S.kind i = Kind.player
  relevant_nodup : ∀ x, (H.relevant x).Nodup
  relevant_other : ∀ x, ∀ h ∈ H.relevant x, H.others h = true
  joint_legal : H.joint.LegalOn G H.others
  cond_legal : ∀ x, ∀ h ∈ H.relevant x, ∀ g, (fam (H.goals h)).carrier g →
    ∀ a ∈ (fam (H.goals h)).aims g, (H.cond h a).LegalOn G H.others

def HumanModel.stage (H : HumanModel S F A X K) (G : EventGameForm S X K) (π : Profile S K)
    (h : S.M) (a : A) : StatePolicy S X K :=
  G.closeWith H.own π (H.cond h a)

def HumanModel.plain (H : HumanModel S F A X K) (G : EventGameForm S X K) (π : Profile S K) :
    StatePolicy S X K :=
  G.closeWith H.own π H.joint
```

**[compiled]** The laws are relative to a form, and read the goal families through `fam`. They
ask nothing of a volume. With them, the policy under which a metric evaluates the model is
legal: `H.stage G π h a` for every aim of every goal of a relevant human, and `H.plain G π`
(`HumanModel.stage_legal`, `HumanModel.plain_legal`, **[proved in scratch]**). The well-formedness
of the goal sets is a separate clause for records over goal sets (`GoalSet.WF`).

### 6.3 Named properties

No law relates `cond h a` to `joint`, or the policies of two aims (the conformance review, item
9). What statements need is named:

```lean
def HumanModel.OthersIgnoreAim [Semiring K] (H : HumanModel S F A X K) (h : S.M) : Prop :=
  ∀ a a' e, S.owner e ≠ h → ∀ t, (H.cond h a e t).toFinsupp = (H.cond h a' e t).toFinsupp

def HumanModel.OthersAsJoint [Semiring K] (H : HumanModel S F A X K) (h : S.M) : Prop :=
  ∀ a e, S.owner e ≠ h → ∀ t, (H.cond h a e t).toFinsupp = (H.joint e t).toFinsupp

def HumanModel.Uncorrelated [Semiring K] (H : HumanModel S F A X K) : Prop :=
  H.joint.Uncorrelated H.others ∧ ∀ h a, (H.cond h a).Uncorrelated H.others

def HumanModel.Unweighted [One K] (H : HumanModel S (GoalSet Γ A X K) A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, (H.goals h).Unweighted

def HumanModel.TrajectoryGoals [DivisionRing K] [LT K]
    (H : HumanModel S (GoalSet (List C) C X K) C X K) (W : WorldModel S X K)
    (cell : C → X → Bool) (p₀ : K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, H.goals h = GoalSet.trajectory W cell p₀
```

**[compiled]**

- *The others do not react to the aim of h* (`OthersIgnoreAim`), and the stronger *the others
  behave as under the policy that is not conditioned* (`OthersAsJoint`; it implies the first,
  **[proved in scratch]**). Ruling 4 expects the first to hold often. The second is what the
  operation that adds a human needs (Section 8.4). Whether it should be a law is question 2 of
  Section 11.3.
- *Uncorrelated*, *unweighted* (every goal of every relevant human has the volume 1; the first
  domain), and *trajectory goals with one yardstick* (Sections 4.2 and 5.2).

### 6.4 The capability of a goal, read from the record

```lean
noncomputable def HumanModel.capability [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) : Meaning X → List A → X → K
  | .reach t, [a] => G.gac w (H.stage G π h a) t fun x => cont x 0
  | .waypoints cells, as => G.seqCap w ((as.map (H.stage G π h)).zip cells) cont
  | .reach _, _ => fun _ => 0

noncomputable def HumanModel.cap [Semiring K] (H : HumanModel S (GoalSet Γ A X K) A X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) (g : Γ) : X → K :=
  H.capability G w π h cont ((H.goals h).meaning g) ((H.goals h).aims g)
```

**[compiled]** A state-set goal is evaluated under the policy of its one aim, with today's
`gac`; a sequence goal stage by stage (Assumption T).

### 6.5 What leaves the record of today

Against `PowerData` (`Trial/Power/Data.lean`): `ai` becomes `own`; `humans` becomes `relevant`;
the goal specification with its weights becomes the goal families; the individual policies for a
goal become the joint policies for an aim; `avg`, with `avg_prob`, `avg_goals`, `avg_uniform`
and `AvgReadsInfo`, goes without a successor (ruling 3); `stateWeight` goes (Section 4.2).

## 7. What an evaluation takes

### 7.1 The arguments

An evaluation of a metric at a state of one model takes:

1. the model: a world model W and a record H of the same modeller;
2. the modeller's own policy π (decision 13);
3. the parameters of the metric: ω and the exponents; in a generic field also the factor γ for
   this model (Section 2.7). From them comes the weight of every move,
   `W.weight (WaitLaw.discount ω γ)`;
4. the inputs at the blind spots of the model (Section 7.2);
5. the modeller's belief about the present state (Section 7.3);
6. the resolution of ambiguity (Section 7.4);
7. the humans that are counted: an argument of the metrics that aggregate over humans; by
   default `H.relevant x` (ruling 12).

### 7.2 Inputs at blind spots (ruling 16)

A coarse model leaves out what happens beyond its exits, inside the steps that it skips, and
inside a player that stands for several people. A power metric needs numbers there, and they
depend on the metric's parameters, so they are not part of a model. They are inputs of the
metric's formula. Where the robot has a finer model of the blind spot, the metric computes them
from it (Section 9). Where it has none, they are the robot's own estimate, possibly only a
bracket. The robot holds them next to the metric that it uses.

```lean
structure Inputs (S : GameSig) (X K V : Type) where
  skipped : Move S X → Bool
  weight : Move S X → K
  const : Move S X → V
  exit : X → ℕ → V
  group : S.M → X → V

def EventGameForm.weightWith (G : EventGameForm S X K) (δ : WaitLaw K → K)
    (I : Inputs S X K V) : Move S X → K :=
  fun m => if I.skipped m then I.weight m else δ (G.hold m)

structure Bracket (S : GameSig) (X K V : Type) where
  lower : Inputs S X K V
  upper : Inputs S X K V
```

**[compiled]** With no move marked, `weightWith` is the weight of Section 2.6 (by `rfl`).

| Blind spot | Input | What the core's arguments carry today | What is needed in addition |
|---|---|---|---|
| Beyond an exit: a terminal state at which the description ends although reality goes on | the value there (`exit`); for a sequence goal it depends on the number of cells passed | `cont : X → V` of `Staged.linear` and `linValue`; `cont : X → K` of ten declarations of `Metrics/Goals.lean` | `cont : X → ℕ → K` in `seqConst` and `seqCap` (Section 5.3). **[checked]** by the mathematics review: at one exit the value is 81/200 with two cells passed and 0 with one |
| Inside a skipped step: a move beneath which the robot has a finer description or an estimate | for each marked move a weight in place of the model's own (`weight`) and a contribution (`const`) | `cm` and `κ` for each move, in the linear recursion | with the weight per move of Section 2.6 nothing; the limit is that the coarse model must give a probability other than 0 to every landing state that the finer description reaches (Section 9.2) |
| Inside a player that stands for several people | a value for each such player and state (`group`), for instance the members' additive quantity | nothing: it enters where a metric aggregates over humans | an argument of the aggregating metrics; not designed here |

- *Brackets.* A formula that is monotone in its inputs is evaluated at the lower and at the
  upper inputs. The linear recursion is monotone in boundary values and contributions for
  kernels that are not negative (`linSolve_mono` exists in the core). An input that is only a
  set of possibilities is the same idea as ambiguity inside a model (ruling 18).
- *The plan stores such numbers with each level*, as "annotations per metric". Section 10.2
  lists the passages.

**A terminal state** of a model is a state where its description ends. Whether the world ends
there too is not in the types; the difference is the boundary value that is passed. Where the
world ends, the value follows from the metric's rule. These places read a terminal state as the
end of the world, that is, they hold with boundary values 0 only:

1. the kernel to the next waypoint (`nextWaypointAt` passes 0);
2. the statement on the terminal hazard (Section 2.9), at the state to which the hazard leads;
3. the existence of the integral over a trajectory goal set (Section 5.4);
4. the agreement theorem (Section 5.4);
5. "the landing bound implies capability at most volume" (Section 5.6);
6. the twelve abstract objects and the 35 axioms, which are stated first for models without
   exits (ruling 12; Section 8.1).

Version 1 listed three such places; items 3 to 5 were missing (the mathematics review, item 4).

### 7.3 The belief about the present state, and where a model starts

- The modeller's belief about the present state is a law b on the states of its model. It is
  the modeller's and changes with what it observes. It is an argument of an evaluation and no
  part of a world model. A robot that is unsure who is a human holds a belief over states that
  differ in `relevant`.
- For a quantity that is linear in chance the evaluation at b is the mean. In general it is, by
  definition, the metric's value at the start of the model preceded by one chance move that
  draws the state from b; this is the chance move at the start in the trajectory note.
  **[one route]**

```lean
def atBelief [Semiring K] [AddCommMonoid V] [Module K V] (b : FinDist K X) (v : X → V) : V :=
  b.expect v
```

  **[compiled]**
- Where a finer model starts beneath a coarser one is the entry law of a link between the two
  models (Section 9.1). It is in neither world model.
- *What the single-level types need:* nothing. A world model has no start state; an evaluation
  is a function of the state, and b is applied outside. The named properties that speak of a
  start state (no absent-mindedness, perfect recall) take it as an argument, as today.

### 7.4 The resolution of ambiguity

- The moves of the ambiguity agent stand for what the model does not resolve and for which the
  modeller believes no probabilities (ruling 18).
- *Its class.* A resolution is no part of the world model and no believed behaviour: if the
  modeller believed a law, the move would be a chance move. It belongs to an evaluation, in one
  of two forms. Either the metric or the decision rule has a rule for it, the worst or the best
  case over the moves of the ambiguity agent (in the recursion: the core's `withChoice`, and
  `gacMinOver`, `gacMaxOver`); the two cases bracket the value. Or a resolution is given: a
  policy of the ambiguity agent, an argument of the evaluation.
- *Where it enters.* A given resolution is the part of the profile π at the ambiguity agent
  (Section 3.4); today it rides in the profile without being named. A rule enters the recursion
  as a choice at the moves of the ambiguity agent.
- Which rule each power metric uses is not specified here (Section 11.2).

## 8. The abstract objects, the first domain, the operations, the paper

### 8.1 The abstract objects

```lean
structure GACObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → K → Profile S K → S.M → Γ → X → K

structure LPObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → K → Profile S K → Profile S K → List S.M → X → K

structure SyncGACObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → Γ → St → K
```

**[compiled]** (all twelve; `IPObject`, `CountObject`, `PPObject`, `TPObject` and the other
objects of the first domain follow the same pattern).

- A general object takes the world model, the record over goal sets with volume, the factor γ
  of this model (Section 2.7), the modeller's own policy, then what it evaluates. The objects of
  the first domain take no γ: all models of that domain have the same time unit
  (Section 2.11), and their signatures are those of today with the new `SyncModel`.
- The objects are objects of models without exits and without inputs (Section 7.2).
- What a general object evaluates for a goal of a human, as a term: the capability under the
  record's policies, `H.cap W.toEventGameForm (W.weight (WaitLaw.discount ω γ)) π h
  (fun _ _ => 0) g` (**[compiled]**). In `LPObject` the law of the paths is generated by
  `H.plain W.toEventGameForm ρ`.
- `CountObject` is polymorphic in the labels. Statements about the count on trajectory goals
  take `TrajectoryGoals` as a hypothesis. (In Version 1 the count read `H.cond h [c]`, which
  type-checks only for labels that are lists; the Lean review, item 14. Aim labels remove
  this.)

### 8.2 The first domain as a type, and its interpretation

```lean
structure SyncModel (n : ℕ) (St Ar Ah Γ K : Type) extends SyncForm n St Ar Ah K where
  goals : Fin n → List Γ
  target : Γ → St → Bool
  cond : Fin n → Γ → St → FinDist K (List Ah)
  joint : St → FinDist K (List Ah)

def IsJoint [Semiring K] [PartialOrder K] (F : SyncForm n St Ar Ah K)
    (σ : St → FinDist K (List Ah)) : Prop :=
  ∀ s, F.terminal s = false →
    (σ s).IsProb ∧ ∀ as, (σ s).Charges as → F.JointAction s as

def stepLaw [Mul K] (F : SyncForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (σ : St → FinDist K (List Ah)) (s : St) : FinDist K St :=
  (πr s).bind fun ar => (σ s).bind fun as => F.trans s ar as
```

**[compiled]** A model of the first domain is given directly with the two kinds of believed
behaviour (ruling 4): `cond h g`, the joint law of the humans' joint action while h has the goal
g, and `joint`. Each is one law of the joint action per state (Section 3.1). Goals are state-set
goals with the volume 1, so the aim of a goal is the goal.

- The laws: the form is well-formed; no goal is listed twice; `joint` and every `cond h g` of a
  listed goal satisfy `IsJoint`; coverage. The product of individual policies on their menus is
  a joint law (`prodJoint_isJoint`), and the step law of a product is today's term
  (`stepLaw_prodJoint`, by `rfl`). **[proved in scratch]** (the Lean review).
- **The interpretation** `toGame F` is today's, with two changes: the information map is
  `info'` over the signature `sig2 F` (Section 3.3), and
  `hold := fun m => if m.e = SyncMover.chance then WaitLaw.units 1 else WaitLaw.none`. It has
  no further arguments. **[compiled]**; the statements on `hold` and `InstantSubmoves` are
  **[proved in scratch]** (Section 2.11).

```lean
def recorded (F : SyncForm n St Ar Ah K) (t : (sig2 F).M → Option (sig2 F).B) : List Ah :=
  (List.finRange n).filterMap fun j => (t (SyncMover.human j)).bind Prod.snd

def toInfoPolicy [DivisionRing K] [DecidableEq K] (F : SyncForm n St Ar Ah K)
    (σ : St → FinDist K (List Ah)) : InfoPolicy (sig2 F) K := fun e t =>
  match e with
  | .human k =>
      match t (SyncMover.human k) with
      | some b => (condNext (σ b.1) (recorded F t) (F.humanMenu k b.1)).map SyncAct.h
      | none => FinDist.zero
  | _ => FinDist.zero

def SyncModel.toHumanModel [Field K] [DecidableEq K] (M : SyncModel n St Ar Ah Γ K) :
    HumanModel (sig2 M.toSyncForm) (GoalSet Γ Γ (SyncState St Ar Ah) K) Γ
      (SyncState St Ar Ah) K where
  own := fun i => decide (i = SyncMover.robot)
  relevant := fun _ => (List.finRange n).map SyncMover.human
  goals := fun i =>
    match i with
    | .human h => GoalSet.listed (M.goals h)
        (fun g x => decide (x.stage = 0) && M.target g x.base) fun _ => 1
    | _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun i g =>
    match i with
    | .human h => toInfoPolicy M.toSyncForm (M.cond h g)
    | _ => toInfoPolicy M.toSyncForm M.joint
  joint := toInfoPolicy M.toSyncForm M.joint
```

**[compiled]** A joint law becomes a policy that reads the tuple of the humans' information
states: human k draws from the conditional law of entry k given the recorded sub-moves
(Section 3.3). The record of a model: the robot is the modeller's own mover; the relevant humans
are the n humans at every state. That the interpreted policies are legal is not claimed
(Section 3.3, the last point on legality).

### 8.3 The first domain as a predicate

`IsSync W H r humans stage`. The list of the players of a round is an argument beside the robot
r, because the order of the sub-moves is a fact about the form and not about whom the modeller
counts.

| Clause | After |
|---|---|
| `gameWF`, `draw_same`, `stage_le`, `owner_robot`, `owner_human`, `owner_chance`, `wp_iff`, `stage_next`, `observed` | unchanged, with `humans` for `D.humans` |
| `hidden` | for the movers other than the owner of the sub-move (Section 3.3) |
| `dataWF` | the laws of the record (Section 6.2) and of its goal sets |
| `flat` | unweighted (Section 6.3) |
| `reach`, `coverage` | the same, with the carrier of the goal set |
| `robot` | `H.own i = true` exactly for `i = r` (`H.own` for `D.ai`) |
| new: who counts | `H.relevant x = humans` at every state |
| new: finitely many goals | the goal set of every human is listed |
| new: time | a move that ends a round has the law `units 1`, every other move `none` |

- Version 1 added the clause "the players other than the robot are exactly the listed humans".
  It is false in every product: the signature of a product has pairs of movers, and the pair of
  a human and the other component's robot is a player outside the list (**[proved in
  scratch]** by the Lean review on today's code). It is dropped. What it was meant to say is
  said of the owners of charged draws by `owner_robot`, `owner_human` and `owner_chance`.
- Version 1 added a clause on what the joint policies read, over histories "from the start
  state", which `IsSync` does not have. It is dropped: the policies read the tuple of
  information states by their type (Section 3.2).

### 8.4 The operations

| Operation | After | Hypotheses of its statements |
|---|---|---|
| `addGoal M h t σ` | σ is the joint law of the humans while h has the new goal | `IsJoint` for σ |
| `addHuman M menu goals' target' cond' joint'` | takes the joint laws of the n + 1 humans | under each of them the first n humans act as under the old law; for the laws conditioned on a goal of the new human the old model has nothing to compare with, so the hypothesis there is "as under the old `joint`" (`OthersAsJoint`, Section 6.3) |
| `delay M s₀ ar ah` | at the new state every joint law is the point mass on the joint action in which each human plays `ah` | none |
| `prod M₁ M₂` | `cond` and `joint` are products: two independent draws of joint actions, zipped | `prod_stepLaw` for two joint laws needs `IsJoint` for both: the zip cuts lists of unequal length (the mathematics review, item 9: with one human and a list of length 2 the product law gives (1, 1) and the product of the laws (2, 1)) |
| `HumanModel.addGoal H h m v σ` | the volume v in place of the weight; σ a believed joint policy for the new aim; no `avg'` | as today |
| `GameSig.prod`, `Profile.prod`, `syncProdStage`, `EventGameForm.syncProd` | unchanged but for `hold` (Section 2.11) | as today |
| `HumanModel.prod` | `relevant` is the zip of the two lists at the pair of states; a goal is a pair of goals; `cond` and `joint` are products | see below |

**Volumes under the product.** For listed goal sets the volume of a pair of goals is the product
of the volumes; in the first domain it is 1. For trajectory goal sets this is a statement with
hypotheses (the mathematics review, item 8): the product model has the measure Ψ₁ × Ψ₂ and
cells that are products of cells; a goal of its trajectory goal set is a sequence of pairs of
cells; a pair of sequences is such a goal only if the two have the same length; and the volume
of the zipped sequence is the product of the two volumes exactly if p₀ = p₀₁·p₀₂.
**[checked]** by the mathematics review (exact).

### 8.5 What survives of the statements

| Statements | Today | After |
|---|---|---|
| `SyncForm.okPrefix_iff`, `toProfile_legal`; `delay_form_wf`, `delay_not_wf`; `prod_jointAction`, `prod_hasHorizon`, `prod_horizon_eq`, `prod_terminal_eq`; `FinDist.Charges.of_prod`, `syncProd_isMove`, `syncProd_isTerminal`; `IsSync.prod_hasHorizon`, `IsSync.prod_horizon_eq`; the lemmas of `Trial/Power/Data.lean` that are not about the record | proved | unchanged in content |
| `toPowerData_flat`; `addGoal_wf`; the toy data | proved | restated for the record (`toHumanModel_unweighted`; the clause on policies); `powerData_avgReadsInfo` goes |
| the examples by computation (`stepLaw_zero`, `pathLaw_eq_stepLaw`, `game_closed`, `pathLaw_eq_stepLaw2`, `stepLaw2_zero`) | proved | restated with `prodJoint`; the example of Section 3.1 is added |
| `toGame_wf`, `toGame_waypointBeforeEnd`, `toPowerData_wf`, `toGame_isSync` | open | restated without `factor` and `mass`, for `toHumanModel` and the new `IsSync` |
| `toGame_instantSubmoves` | open | **[proved in scratch]** (Section 2.11) |
| `toGame_nextWaypointAt` | open | restated: the factor is δ(`units 1`), the policy a joint law with `IsJoint` |
| `nextWaypointAt_eq` | proved | the same equation with w and σ |
| `addHuman_wf`, `addHuman_stepLaw`, `prod_wf`, `prod_stepLaw`, `IsSync.addGoal`, `IsSync.prod`, `IsSync.prod_nextWaypointAt` | open | restated with the hypotheses of Section 8.4; the last without discounting |
| `FinDist.uniformOn`, `uniformOn_isProb` | proved | no longer used; kept or removed, to be said in the batch |

### 8.6 The paper

- The paper's behaviour object π_ℋ(s, g) is indexed by a *profile* of goals, one for each human,
  and its equations average over the goals of the others. After ruling 4 there is no averaging:
  a model of the first domain is given directly with the two kinds of believed behaviour
  (Section 8.2). Version 1 said that the paper's object "is admitted as it stands"; that was
  false of its index (the conformance review, item 8).
- *Which models the embedding theorem covers.* It is a statement about models of the first
  domain as given here. A model of the paper, with a behaviour for every profile of goals and a
  prior over goals, yields such a model by the paper's own averages; that step is outside the
  framework, and whether the two kinds of behaviour arise as averages is irrelevant for the
  analysis (the user, ruling 4). States, simultaneous moves, the quantities, and γ_h, γ_r as
  parameters of metrics agree with the paper.
- *Axiom (C1)* as printed speaks of the others' behaviour "averaged" over their goals. On the
  primitives it speaks of the others' part of `cond h g`: the believed behaviour of the others
  while h has the goal g. The restated wording belongs to part (e) of task 2.1.
- Passages of the plan that say "as printed" or use the average: Section 3.3 (plan 333, "the
  other humans' policy averaged over their possible goals"); task 3.8 (c) (plan 3780, "The
  axioms as printed"); the glossary of axioms (plan 3814, the source "as printed, modified,
  new"). (C1) becomes "modified".

## 9. Models of partial scope (rulings 11, 13, 15, 16)

### 9.1 What a family of models is

A robot holds models, links between them, inputs at blind spots, and a belief about where it is
(`model-families.md`, Sections 1 and 2). A link from a coarse model to a fine one says which
pairs of a pre-event state and an action of the coarse model the fine model describes, where the
fine model then starts (the entry law), and to which coarse state each terminal state of the
fine model belongs (the exit map):

```lean
structure Link (S₁ : GameSig) (X₁ X₀ K : Type) where
  beneath : S₁.E → X₁ → S₁.A → Bool
  entry : S₁.E → X₁ → S₁.A → FinDist K X₀
  exit : X₀ → X₁
```

**[compiled]** (the type only; no law, no statement). Links are outside the single-level types
and are designed at Stage 6.

### 9.2 What was examined

1. *A fine model of a region of a coarse one*, with exits where the coarse state changes: the
   user's example of two levels, worked on paper in `model-families.md`, Section 3.
   **[one route]** It needs boundary values, the exit map, and inputs for group players.
2. *A fine model beneath one pair of a coarse state and a coarse action* (the case of the
   nested-model drafts; `model-families.md`, Section 6). The coarse step is replaced by the affine summary of the
   fine model: a constant c* and a kernel K* onto the coarse landing states, both computed by
   the metric. Two routes: c* and K* as inputs at the coarse move (Section 7.2), or one spliced
   model. They agree: **[checked]** with exact arithmetic on 300 random instances
   (`v2-scripts/refine_pair.py` in private storage). The first route needs nothing of the core
   beyond the weight per move, and reaches only landing states to which the coarse model gives
   a probability other than 0. The second needs an operation on models that is not designed.
3. *Universes.* A map from codes to models of different types lies one universe up, and the
   codes stay in `Type`. **[compiled]** (the Lean review).

Not examined: a metric that reads two models neither of which contains the other; more than two
levels; sequence goals across levels (how the waypoints of a fine model count for a coarse
goal); the choice between coarse actions when each has its own fine model; ambiguity across
levels; how a family is stored in a robot's state and updated.

### 9.3 What the single-level types permit, and what they leave out

- *Exits.* A terminal state is a state where the description ends. The boundary values are an
  argument (Section 7.2). No marker for exits is added now (Section 11.1, item 6).
- *Skipped steps.* A weight and a contribution for a marked move (Section 7.2).
- *One discount rate.* The factors of two models are e^(−ωu₁) and e^(−ωu₂) (ruling 20), so a
  metric over two levels discounts consistently; boundary values are values at a moment and
  need no conversion.
- *One record for each model.* Nothing presupposes one record per world. Reading: "per robot"
  (ruling 9) means a record for each model that the robot holds. Labels of goals and aims do
  not depend on the states, so two models can use the same labels.
- *Left out, for Stage 6:* links; the correspondence of the movers of two models; over which
  goals a metric on two levels integrates (`model-families.md`, Section 4); the spliced model.
- *No constraint between two models* is in the types (ruling 15).

*Sections 4 to 12 of Version 2 follow in the next commits.*
