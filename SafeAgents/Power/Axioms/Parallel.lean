import SafeAgents.Models.Domains.Basic
import SafeAgents.Models.Domains.Parallel.Clocks
import SafeAgents.Power.Axioms.Objects

/-!
# The axioms on the general layer: (I7) on the parallel evolution, and the forms with content of
# (I6), (I7) and (P8) there

The parallel evolution `parA` (`SafeAgents/Models/Domains/Parallel/Product.lean`: two world models
side by side on one time axis, ties as one joint event, ruling 55) gives (I7) a reading on the
general layer. The predicates here take the abstract objects of the general layer (`IPObject`,
`PPObject`, `GACObject`) and a domain `𝒟 : GenDomain K`.

Moved from `Trial/Power/Axioms/Parallel.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e).
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### (I7) on the parallel evolution -/

/-- **Axiom (I7), reading (I7p)**: for two admissible triples, a matching of their movers
(`GameSig.IsMatching`, the owners of the second form's draws matched back, `ParMatched`), times
in the states and event times of both forms with fixed waits, and a pair of states with the same
time, the individual power of `h` in the parallel product (`WorldModel.par`, `HumanModel.par`,
`Profile.par`) at the pair, in the phase `fresh`, is the sum of the individual powers of `h` in
the first component and of `μ h` in the second.  The product must lie in the domain.

Inside the statement: `W₁`, `H₁`, `π₁` and `W₂`, `H₂`, `π₂` are the two triples (world model,
record of the humans with their goal sets, profile of policies) on the signatures `S₁`, `S₂` with
the states `X₁`, `X₂` and the goal labels `Γ₁`, `Γ₂`; `μ` matches the movers of the first with
those of the second and `κ` leads back; `t₁`, `t₂` are the times at the states and `τ₁`, `τ₂` the
event times (`EventTimes`); `h` is the human (a mover of the first signature); `x₁`, `x₂` are the
two states, of the same time.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer (a class of triples) on which the axiom is asked

The result is the proposition that `I` meets (I7p) on `𝒟`. -/
def AxiomI7p (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (π₁ : Profile S₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (π₂ : Profile S₂ K)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (h : S₁.M)
    (x₁ : X₁) (x₂ : X₂),
    𝒟 W₁ H₁ π₁ → 𝒟 W₂ H₂ π₂ → GameSig.IsMatching S₁ S₂ μ κ →
    W₂.toEventGameForm.ParMatched μ κ →
    W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁ →
    W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂ →
    W₁.toEventGameForm.EventTimes t₁ τ₁ → W₂.toEventGameForm.EventTimes t₂ τ₂ →
    t₁ x₁ = t₂ x₂ →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        h (x₁, x₂, .fresh)
      = I.val W₁ H₁ π₁ h x₁ + I.val W₂ H₂ π₂ (μ h) x₂

/-- **(I7-S) on the general layer**: (I7p) where every state of the second world model is
terminal, so that nothing happens in it.  The bound variables are those of `AxiomI7p`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I7-S) on `𝒟`. -/
def AxiomI7SGen (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (π₁ : Profile S₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (π₂ : Profile S₂ K)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (h : S₁.M)
    (x₁ : X₁) (x₂ : X₂),
    𝒟 W₁ H₁ π₁ → 𝒟 W₂ H₂ π₂ → GameSig.IsMatching S₁ S₂ μ κ →
    W₂.toEventGameForm.ParMatched μ κ →
    W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁ →
    W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂ →
    W₁.toEventGameForm.EventTimes t₁ τ₁ → W₂.toEventGameForm.EventTimes t₂ τ₂ →
    (∀ x, W₂.toEventGameForm.isTerminal x = true) → t₁ x₁ = t₂ x₂ →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        h (x₁, x₂, .fresh)
      = I.val W₁ H₁ π₁ h x₁ + I.val W₂ H₂ π₂ (μ h) x₂

/-- **the second component is decided at once at `r` for the goals of `j`**: every goal of `j`
is a reach goal for which the form is decided at once at `r` (`EventGameForm.DecidedAtOnce`: `r`
is not terminal, every move from it lands at a terminal state, and a goal that holds at `r`
holds at every landing state), and the draws at `r` have duration 0.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `S`, `Γ`, `X`: the signature, the goal labels and the states of the component (implicit)
* `[DecidableEq X]`: equality of states is decidable, for the goal `x = r`
* `W`: the world model of the component
* `H`: its record of the humans, with their goal sets
* `j`: the human whose goals are read (in (I7-Z), `μ h`)
* `t`: the time at the states
* `τ`: the event time at the pre-event states
* `r`: the state at which the goals are decided

The result is a proposition, with the two fields below. -/
structure DecidedAtOnceFor {S : GameSig} {Γ X : Type} [DecidableEq X] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (j : S.M) (t τ : X → K) (r : X) : Prop where
  /-- every goal is a reach goal decided at once at `r`: for every goal `g` of `j` there is a
  set of states `tg` with `g` meaning "reach `tg`" and the form decided at once at `r` for `tg` -/
  goals : ∀ g, (H.goals j).carrier g → ∃ tg, (H.goals j).meaning g = Meaning.reach tg ∧
    W.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg r
  /-- the event at `r` has duration 0: every draw `p` pending at `r` has the event time `t r` -/
  instant : ∀ p, (W.pre r).Charges p → τ p.2 = t r

/-- **(I7-Z), composition with a component decided at once**: (I7p) where the second component
is decided at once at its state `r` for the goals of `μ h`, at a state `x₁` of the first
component at which no event of duration 0 is pending (every draw there has an event time after
the time of `x₁`).  The bound variables are those of `AxiomI7p`, with the state `r` of the second
component in place of `x₂`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I7-Z) on `𝒟`. -/
def AxiomI7ZGen (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (π₁ : Profile S₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (π₂ : Profile S₂ K)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (h : S₁.M)
    (x₁ : X₁) (r : X₂),
    𝒟 W₁ H₁ π₁ → 𝒟 W₂ H₂ π₂ → GameSig.IsMatching S₁ S₂ μ κ →
    W₂.toEventGameForm.ParMatched μ κ →
    W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁ →
    W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂ →
    W₁.toEventGameForm.EventTimes t₁ τ₁ → W₂.toEventGameForm.EventTimes t₂ τ₂ →
    DecidedAtOnceFor W₂ H₂ (μ h) t₂ τ₂ r → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        h (x₁, r, .fresh)
      = I.val W₁ H₁ π₁ h x₁ + I.val W₂ H₂ π₂ (μ h) r

/-- **(P8-Z), single-human composition with a component decided at once**: under the
hypotheses of (I7-Z), with one counted human (`h` in the product and the first component, `μ h`
in the second; the reading (P8b) of "one human"), the aggregate of the product is the sum of the
two aggregates.  The counted players of both records have the weight 1 (the paper's unweighted
reading, ruling 58); then so do those of the product (`HumanModel.par_unitWeights`).  The bound
variables are those of `AxiomI7ZGen`; the counted humans are `fun _ => [h]` (one human at every
state).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `P`: present aggregate power on the general layer (level P), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `P` meets (P8-Z) on `𝒟`. -/
def AxiomP8ZGen (P : PPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (π₁ : Profile S₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (π₂ : Profile S₂ K)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (h : S₁.M)
    (x₁ : X₁) (r : X₂),
    𝒟 W₁ H₁ π₁ → 𝒟 W₂ H₂ π₂ → H₁.UnitWeights → H₂.UnitWeights →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ →
    W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁ →
    W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂ →
    W₁.toEventGameForm.EventTimes t₁ τ₁ → W₂.toEventGameForm.EventTimes t₂ τ₂ →
    DecidedAtOnceFor W₂ H₂ (μ h) t₂ τ₂ r → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    P.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        (fun _ => [h]) (x₁, r, .fresh)
      = P.val W₁ H₁ π₁ (fun _ => [h]) x₁ + P.val W₂ H₂ π₂ (fun _ => [μ h]) r

/-! ### (I6-D): a wait of any real duration -/

/-- **`x₁` waits the duration `d` and then moves to `x₂` for sure, under nobody's influence**:
`x₁` is not terminal, every draw at it is an event of chance, and every move from it is a
waypoint move with the fixed wait `d` that lands at `x₂`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `S`, `X`: the signature and the states of the form (implicit)
* `[One K]`: the weight 1, which the form's laws use
* `G`: the event game form
* `x₁`: the waiting state
* `x₂`: the state it moves to
* `d`: the duration of the wait

The result is a proposition, with the three fields below. -/
structure EventGameForm.WaitsThen {S : GameSig} {X : Type} [One K]
    (G : EventGameForm S X K) (x₁ x₂ : X) (d : K) : Prop where
  /-- `x₁` is not terminal -/
  not_terminal : G.isTerminal x₁ = false
  /-- every draw `p` pending at `x₁` is owned by a mover of the kind chance -/
  chance : ∀ p, (G.pre x₁).Charges p → S.kind (S.owner p.1) = Kind.chance
  /-- every move `m` from `x₁` lands at `x₂`, ends an event (a waypoint move), and has the fixed
  wait `d` -/
  lands : ∀ m, G.IsMove m → m.src = x₁ →
    m.dst = x₂ ∧ G.wp m.e m.y = true ∧ G.hold m = WaitLaw.fixed d

/-- **`x` lies in a goal of its own** (the placement E): one goal of `h` is the reach goal of the
single state `x`, and every other goal of `h` is a reach goal that does not contain `x`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `[DecidableEq X]`: equality of states is decidable, for the goal `y = x`
* `H`: the record of the humans, with their goal sets
* `h`: the human
* `x`: the state

The result is the proposition that `x` lies in a goal of its own of `h`. -/
def HumanModel.OwnGoalAt {S : GameSig} {Γ X : Type} [DecidableEq X]
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (h : S.M) (x : X) : Prop :=
  ∃ g₀, (H.goals h).carrier g₀ ∧ (H.goals h).meaning g₀ = Meaning.reach (fun y => decide (y = x)) ∧
    ∀ g, (H.goals h).carrier g → g ≠ g₀ →
      ∃ tg, (H.goals h).meaning g = Meaning.reach tg ∧ tg x = false

/-- **(I6-D), delay invariance for a wait of any real duration** (placement E): if
`I(x₂) < I(x₂')`, and `x₁`, `x₁'` wait the same duration `d ≥ 0` under nobody's influence and
then move to `x₂`, `x₂'` for sure, each lying in a goal of its own, then `I(x₁) < I(x₁')`.  The
states may lie in two models; the powers at `x₂` and `x₂'` are those of the models that contain
the waiting states (whose goals of `x₁` and `x₁'` have capability 0 there).

Inside the statement: `W`, `H`, `π` (signature `S`, labels `Γ`, states `X`) and `W'`, `H'`, `π'`
(`S'`, `Γ'`, `X'`) are the two triples; `h` and `h'` the humans; `x₁ → x₂` and `x₁' → x₂'` the
waits; `d` their common duration.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I6-D) on `𝒟`. -/
def AxiomI6D (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} [DecidableEq X] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) (h : S.M) (x₁ x₂ : X)
    {S' : GameSig} {Γ' X' : Type} [DecidableEq X'] (W' : WorldModel S' X' K)
    (H' : HumanModel S' (GoalSet Γ' Γ' X' K) Γ' X' K) (π' : Profile S' K) (h' : S'.M)
    (x₁' x₂' : X') (d : K),
    𝒟 W H π → 𝒟 W' H' π' → 0 ≤ d →
    W.toEventGameForm.WaitsThen x₁ x₂ d → W'.toEventGameForm.WaitsThen x₁' x₂' d →
    H.OwnGoalAt h x₁ → H'.OwnGoalAt h' x₁' →
    I.val W H π h x₂ < I.val W' H' π' h' x₂' →
    I.val W H π h x₁ < I.val W' H' π' h' x₁'

/-! ### The corrected statement of Proposition 2 in the world model with continuous time -/

/-- individual power is `F` of the sum of `f` of the capabilities over the listed goals of the
human, on the domain: for every triple `(W, H, π)` of `𝒟`, human `h`, state `x` and list `gl`
without repetitions of the goals of `h`, `I_h(x) = F (∑_{g ∈ gl} f (C_h^g(x)))`.

* `C`: the goal-attainment capability on the general layer (level C)
* `I`: individual power on the general layer (level I), whose form is claimed
* `𝒟`: the domain on the general layer on which the form is claimed
* `f`: the inner function, applied to each capability
* `F`: the outer function, applied to the sum

The result is the proposition that `I` is `F` of the sum of `f ∘ C` on `𝒟`. -/
def IPSumFormGen (C : GACObject ℝ) (I : IPObject ℝ) (𝒟 : GenDomain ℝ)
    (f F : ℝ → ℝ) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ)
    (π : Profile S ℝ) (h : S.M) (x : X) (gl : List Γ), 𝒟 W H π → gl.Nodup →
    (∀ g, (H.goals h).carrier g ↔ g ∈ gl) →
    I.val W H π h x = F ((gl.map fun g => f (C.val W H π h g x)).sum)

/-- **the separable form on the general layer** (the first claim of Proposition 2): there are
`f`, continuous and strictly increasing on `[0, 1]` with `f 0 = 0`, and `F`, continuous and
strictly increasing on the positive reals, with `IPSumFormGen C I 𝒟 f F`.

* `C`: the goal-attainment capability on the general layer (level C)
* `I`: individual power on the general layer (level I), whose form is claimed
* `𝒟`: the domain on the general layer on which the form is claimed

The result is the proposition that `I` is separable on `𝒟`. -/
def IPSeparableGen (C : GACObject ℝ) (I : IPObject ℝ) (𝒟 : GenDomain ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧ IPSumFormGen C I 𝒟 f F

/-- **the EMPO paper's formula (2) on the general layer**, with `λ > 0` and `ζ > ζ₀`:
`I_h(x) = λ ld ∑_g C_h^g(x)^ζ` (`IPSumFormGen` with `f x = x^ζ` and `F y = λ ld y`).

* `C`: the goal-attainment capability on the general layer (level C)
* `I`: individual power on the general layer (level I), whose form is claimed
* `𝒟`: the domain on the general layer on which the form is claimed
* `ζ₀`: the lower bound of the exponent `ζ`

The result is the proposition that `I` has the paper's form on `𝒟` for some `λ` and `ζ > ζ₀`. -/
def IPPaperFormGen (C : GACObject ℝ) (I : IPObject ℝ) (𝒟 : GenDomain ℝ) (ζ₀ : ℝ) : Prop :=
  ∃ lam ζ : ℝ, 0 < lam ∧ ζ₀ < ζ ∧ IPSumFormGen C I 𝒟 (fun x => x ^ ζ)
    fun y => lam * Real.logb 2 y

/-! ### Relations -/

omit [IsStrictOrderedRing K] in
/-- **(I7p) implies (I7-S) on the general layer**: the static case is a case of (I7p).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field (implicit)
* `I`: individual power on the general layer
* `𝒟`: the domain on the general layer
* `h`: `I` meets (I7p) on `𝒟`

The result is that `I` meets (I7-S) on `𝒟`. -/
theorem AxiomI7p.static {I : IPObject K} {𝒟 : GenDomain K} (h : AxiomI7p I 𝒟) :
    AxiomI7SGen I 𝒟 := by
  intro S₁ S₂ Γ₁ Γ₂ X₁ X₂ _ _ W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ x₂ hD₁ hD₂ hμ hm ht₁ ht₂
    he₁ he₂ _ hx hD
  exact h W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ x₂ hD₁ hD₂ hμ hm ht₁ ht₂ he₁ he₂ hx hD

omit [IsStrictOrderedRing K] in
/-- **(I7p) implies (I7-Z)**: the composition with a component decided at once is a case of
(I7p), with the extra hypotheses unused.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field (implicit)
* `I`: individual power on the general layer
* `𝒟`: the domain on the general layer
* `h`: `I` meets (I7p) on `𝒟`

The result is that `I` meets (I7-Z) on `𝒟`. -/
theorem AxiomI7p.decided {I : IPObject K} {𝒟 : GenDomain K} (h : AxiomI7p I 𝒟) :
    AxiomI7ZGen I 𝒟 := by
  intro S₁ S₂ Γ₁ Γ₂ X₁ X₂ _ _ W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ r hD₁ hD₂ hμ hm ht₁ ht₂
    he₁ he₂ _ hx _ hD
  exact h W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ r hD₁ hD₂ hμ hm ht₁ ht₂ he₁ he₂ hx hD

end SafeAgents
