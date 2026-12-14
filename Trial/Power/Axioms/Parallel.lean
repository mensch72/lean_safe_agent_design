import Trial.Power.Axioms.FirstTheorems
import Trial.Parallel.Clocks

/-!
# Trial: the axioms of part (e) on the general layer: (I7) on the parallel evolution, and the
# forms with content of (I6), (I7) and (P8) there

The parallel evolution `parA` of task 2.19 (`Trial/Parallel/Product.lean`: two world models side
by side on one time axis, ties as one joint event, ruling 55) gives (I7) a reading on the general
layer.  The predicates here take the abstract objects of the general layer (`IPObject`,
`PPObject`, `GACObject`), a domain `𝒟 : GenDomain K` of triples of a world model, a record and
a profile, and the pair `dr dh : Discount K` of the EMPO paper's discount rule
(`DiscountRule.paper`).  The objects still take the discount rule as an input; ruling 57 (the
rule is a part of the object) is applied later, and the statements here keep the current types.

* **(I7p)**, `AxiomI7p`: (I7) on `parA`, with the product record `HumanModel.par` and the product
  profile `Profile.par`, at a pair of states with the same time and the phase `fresh`; human
  `h` of the product is `h` in the first component and its match `μ h` in the second.
* **(I7-S) on the general layer**, `AxiomI7SGen`: (I7p) where the second component is static
  (every state terminal).
* **(I7-Z)**, `AxiomI7ZGen`, and **(P8-Z)**, `AxiomP8ZGen`: (I7p) and (P8) where the second
  component is decided at once at its root `r` (`DecidedAtOnceFor`: a single event of duration 0
  that lands at terminal states, and every goal that contains `r` contains every state after it),
  at states of the first component with no event of duration 0 pending.  The suffix `Gen` sets
  them apart from the readings of the same forms on the main domain
  (`Trial/Power/MainReadings.lean`).
* **(I6-D)**, `AxiomI6D`: a wait of any real duration: if `I(x₂) < I(x₂')`, and `x₁`, `x₁'` wait
  the same duration under nobody's influence and then move to `x₂`, `x₂'` for sure, each lying
  in a goal of its own, then `I(x₁) < I(x₁')`.
* **`FirstTheoremIPZ`**: the corrected statement of Proposition 2 in the world model with
  continuous time and one rate of the humans: with the EMPO paper's capability (`paperGAC`), the
  separable form and (I7-Z) give the formula (2) on the coverage domain (`coverageDomain`); the
  second route is (I7-S) with (I6-D), without events of duration 0.
-/

namespace SafeAgents

/-! ### Domains on the general layer -/

/-- **A domain on the general layer**: a class of triples of a world model, a record whose goal
sets are over the labels (aims are labels, as for listed goals) and a profile, for all
signatures, labels and states.  The binders are strict-implicit, as in `SyncDomain`. -/
abbrev GenDomain (K : Type) : Type 1 :=
  ∀ ⦃S : GameSig⦄ ⦃Γ X : Type⦄, WorldModel S X K → HumanModel S (GoalSet Γ Γ X K) Γ X K →
    Profile S K → Prop

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### (I7) on the parallel evolution -/

/-- **Axiom (I7), reading (I7p)**: for two admissible triples, a matching of their movers
(`GameSig.IsMatching`, the owners of the second form's draws matched back, `ParMatched`), times
in the states and event times of both forms with fixed waits, and a pair of states with the same
time, the individual power of `h` in the parallel product (`WorldModel.par`, `HumanModel.par`,
`Profile.par`) at the pair, in the phase `fresh`, is the sum of the individual powers of `h` in
the first component and of `μ h` in the second.  The product must lie in the domain. -/
def AxiomI7p (I : IPObject K) (𝒟 : GenDomain K) (dr dh : Discount K) : Prop :=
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
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (DiscountRule.paper dr dh)
        (Profile.par S₁ S₂ κ π₁ π₂) h (x₁, x₂, .fresh)
      = I.val W₁ H₁ (DiscountRule.paper dr dh) π₁ h x₁
        + I.val W₂ H₂ (DiscountRule.paper dr dh) π₂ (μ h) x₂

/-- **(I7-S) on the general layer**: (I7p) where every state of the second world model is
terminal, so that nothing happens in it. -/
def AxiomI7SGen (I : IPObject K) (𝒟 : GenDomain K) (dr dh : Discount K) : Prop :=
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
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (DiscountRule.paper dr dh)
        (Profile.par S₁ S₂ κ π₁ π₂) h (x₁, x₂, .fresh)
      = I.val W₁ H₁ (DiscountRule.paper dr dh) π₁ h x₁
        + I.val W₂ H₂ (DiscountRule.paper dr dh) π₂ (μ h) x₂

/-- **the second component is decided at once at `r` for the goals of `j`**: every goal of `j`
is a reach goal for which the form is decided at once at `r` (`EventGameForm.DecidedAtOnce`: `r`
is not terminal, every move from it lands at a terminal state, and a goal that holds at `r`
holds at every landing state), and the draws at `r` have duration 0 -/
structure DecidedAtOnceFor {S : GameSig} {Γ X : Type} [DecidableEq X] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (j : S.M) (t τ : X → K) (r : X) : Prop where
  /-- every goal is a reach goal decided at once at `r` -/
  goals : ∀ g, (H.goals j).carrier g → ∃ tg, (H.goals j).meaning g = Meaning.reach tg ∧
    W.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg r
  /-- the event at `r` has duration 0 -/
  instant : ∀ p, (W.pre r).Charges p → τ p.2 = t r

/-- **(I7-Z), composition with a component decided at once**: (I7p) where the second component
is decided at once at its state `r` for the goals of `μ h`, at a state `x₁` of the first
component at which no event of duration 0 is pending (every draw there has an event time after
the time of `x₁`). -/
def AxiomI7ZGen (I : IPObject K) (𝒟 : GenDomain K) (dr dh : Discount K) : Prop :=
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
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (DiscountRule.paper dr dh)
        (Profile.par S₁ S₂ κ π₁ π₂) h (x₁, r, .fresh)
      = I.val W₁ H₁ (DiscountRule.paper dr dh) π₁ h x₁
        + I.val W₂ H₂ (DiscountRule.paper dr dh) π₂ (μ h) r

/-- **(P8-Z), single-human composition with a component decided at once**: under the
hypotheses of (I7-Z), with one counted human (`h` in the product and the first component, `μ h`
in the second; the reading (P8b) of "one human"), the aggregate of the product is the sum of the
two aggregates. -/
def AxiomP8ZGen (P : PPObject K) (𝒟 : GenDomain K) (dr dh : Discount K) : Prop :=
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
    P.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (DiscountRule.paper dr dh)
        (Profile.par S₁ S₂ κ π₁ π₂) (fun _ => [h]) (x₁, r, .fresh)
      = P.val W₁ H₁ (DiscountRule.paper dr dh) π₁ (fun _ => [h]) x₁
        + P.val W₂ H₂ (DiscountRule.paper dr dh) π₂ (fun _ => [μ h]) r

/-! ### (I6-D): a wait of any real duration -/

/-- **`x₁` waits the duration `d` and then moves to `x₂` for sure, under nobody's influence**:
`x₁` is not terminal, every draw at it is an event of chance, and every move from it is a
waypoint move with the fixed wait `d` that lands at `x₂` -/
structure EventGameForm.WaitsThen {S : GameSig} {X : Type} [One K]
    (G : EventGameForm S X K) (x₁ x₂ : X) (d : K) : Prop where
  not_terminal : G.isTerminal x₁ = false
  chance : ∀ p, (G.pre x₁).Charges p → S.kind (S.owner p.1) = Kind.chance
  lands : ∀ m, G.IsMove m → m.src = x₁ →
    m.dst = x₂ ∧ G.wp m.e m.y = true ∧ G.hold m = WaitLaw.fixed d

/-- **`x` lies in a goal of its own** (the placement E): one goal of `h` is the reach goal of the
single state `x`, and every other goal of `h` is a reach goal that does not contain `x` -/
def HumanModel.OwnGoalAt {S : GameSig} {Γ X : Type} [DecidableEq X]
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (h : S.M) (x : X) : Prop :=
  ∃ g₀, (H.goals h).carrier g₀ ∧ (H.goals h).meaning g₀ = Meaning.reach (fun y => decide (y = x)) ∧
    ∀ g, (H.goals h).carrier g → g ≠ g₀ →
      ∃ tg, (H.goals h).meaning g = Meaning.reach tg ∧ tg x = false

/-- **(I6-D), delay invariance for a wait of any real duration** (placement E): if
`I(x₂) < I(x₂')`, and `x₁`, `x₁'` wait the same duration `d ≥ 0` under nobody's influence and
then move to `x₂`, `x₂'` for sure, each lying in a goal of its own, then `I(x₁) < I(x₁')`.  The
states may lie in two models; the powers at `x₂` and `x₂'` are those of the models that contain
the waiting states (whose goals of `x₁` and `x₁'` have capability 0 there). -/
def AxiomI6D (I : IPObject K) (𝒟 : GenDomain K) (dr dh : Discount K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} [DecidableEq X] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) (h : S.M) (x₁ x₂ : X)
    {S' : GameSig} {Γ' X' : Type} [DecidableEq X'] (W' : WorldModel S' X' K)
    (H' : HumanModel S' (GoalSet Γ' Γ' X' K) Γ' X' K) (π' : Profile S' K) (h' : S'.M)
    (x₁' x₂' : X') (d : K),
    𝒟 W H π → 𝒟 W' H' π' → 0 ≤ d →
    W.toEventGameForm.WaitsThen x₁ x₂ d → W'.toEventGameForm.WaitsThen x₁' x₂' d →
    H.OwnGoalAt h x₁ → H'.OwnGoalAt h' x₁' →
    I.val W H (DiscountRule.paper dr dh) π h x₂ < I.val W' H' (DiscountRule.paper dr dh) π' h' x₂' →
    I.val W H (DiscountRule.paper dr dh) π h x₁ < I.val W' H' (DiscountRule.paper dr dh) π' h' x₁'

/-! ### The corrected statement of Proposition 2 in the world model with continuous time -/

/-- **The EMPO paper's capability on the general layer**: for a reach goal with one aim `a`, the
goal-attainment capability of the record (`HumanModel.cap`: first-hit semantics, value 0 at
terminal states outside the goal) under the policy that closes the model with the believed
behaviour for `a`, each move weighted by the human's discount of its waiting time; the goals of
other kinds are read as the record reads them, with boundary values 0. -/
noncomputable def paperGAC : GACObject ℝ :=
  ⟨fun {_ _ _ _} W H d π h g x =>
    H.cap W.toEventGameForm (d.weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g x⟩

/-- **the coverage domain of the general layer**: well-formed world models, profiles that are
policies, and records whose goal sets of each human are finite lists of reach goals with themselves
as aims, such that every state lies in a goal of every relevant human (coverage (G1)) -/
def coverageDomain : GenDomain ℝ := fun _ Γ _ W H π =>
  W.WF ∧ π.IsPolicy ∧
  (∀ h, ∃ gl : List Γ, gl.Nodup ∧ ∀ g, (H.goals h).carrier g ↔ g ∈ gl) ∧
  (∀ h g, (H.goals h).carrier g →
    (∃ tg, (H.goals h).meaning g = Meaning.reach tg) ∧ (H.goals h).aims g = [g]) ∧
  (∀ x, ∀ h ∈ H.relevant x, ∃ g tg, (H.goals h).carrier g ∧
    (H.goals h).meaning g = Meaning.reach tg ∧ tg x = true)

/-- individual power is `F` of the sum of `f` of the capabilities over the listed goals of the
human, on the domain -/
def IPSumFormGen (C : GACObject ℝ) (I : IPObject ℝ) (𝒟 : GenDomain ℝ) (dr dh : Discount ℝ)
    (f F : ℝ → ℝ) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ)
    (π : Profile S ℝ) (h : S.M) (x : X) (gl : List Γ), 𝒟 W H π → gl.Nodup →
    (∀ g, (H.goals h).carrier g ↔ g ∈ gl) →
    I.val W H (DiscountRule.paper dr dh) π h x
      = F ((gl.map fun g => f (C.val W H (DiscountRule.paper dr dh) π h g x)).sum)

/-- **the separable form on the general layer** (the first claim of Proposition 2) -/
def IPSeparableGen (C : GACObject ℝ) (I : IPObject ℝ) (𝒟 : GenDomain ℝ) (dr dh : Discount ℝ) :
    Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧ IPSumFormGen C I 𝒟 dr dh f F

/-- **the EMPO paper's formula (2) on the general layer**, with `λ > 0` and `ζ > ζ₀` -/
def IPPaperFormGen (C : GACObject ℝ) (I : IPObject ℝ) (𝒟 : GenDomain ℝ) (dr dh : Discount ℝ)
    (ζ₀ : ℝ) : Prop :=
  ∃ lam ζ : ℝ, 0 < lam ∧ ζ₀ < ζ ∧ IPSumFormGen C I 𝒟 dr dh (fun x => x ^ ζ)
    fun y => lam * Real.logb 2 y

/-- **Proposition 2 corrected in the world model with continuous time**: with one rate `ω > 0`
of the humans (the robot's discount `dr` arbitrary) and the EMPO paper's capability, on the
coverage domain: (a) the separable form and (I7-Z) give the formula (2) with `ζ > 0`; (b) the
separable form, (I7-S) and (I6-D) give the same, without events of duration 0.

Status [by hand]: (a) with a component decided at once whose root lies in the goal of all its
states and one further goal holds at an outcome of probability `p ∈ (0, 1)`, the profile at the
pair is the profile of the first component together with its multiple by `p`, so (I7-Z) gives
`f(p y) = a(p) f(y)` and `F((1 + p^ζ) X) = F(X) + F(α (1 + p^ζ))`; the logarithmic equation (named
hypothesis Q3) gives `F = λ ld (· / α)`.  (b) every wait multiplies the capabilities of the
other goals by `e^(−ω d)`, which fills `(0, 1]`.  With (I5) on the general layer, `ζ > 1`; that
form of (I5) is not stated here. -/
def FirstTheoremIPZ : Prop :=
  AdditiveOuter →
  ∀ (I : IPObject ℝ) (ω : ℝ) (dr : Discount ℝ), 0 < ω →
    (IPSeparableGen paperGAC I coverageDomain dr (Discount.ofRate ω) →
      AxiomI7ZGen I coverageDomain dr (Discount.ofRate ω) →
      IPPaperFormGen paperGAC I coverageDomain dr (Discount.ofRate ω) 0) ∧
    (IPSeparableGen paperGAC I coverageDomain dr (Discount.ofRate ω) →
      AxiomI7SGen I coverageDomain dr (Discount.ofRate ω) →
      AxiomI6D I coverageDomain dr (Discount.ofRate ω) →
      IPPaperFormGen paperGAC I coverageDomain dr (Discount.ofRate ω) 0)

/-! ### Relations -/

omit [IsStrictOrderedRing K] in
/-- **(I7p) implies (I7-S) on the general layer**: the static case is a case of (I7p) -/
theorem AxiomI7p.static {I : IPObject K} {𝒟 : GenDomain K} {dr dh : Discount K}
    (h : AxiomI7p I 𝒟 dr dh) : AxiomI7SGen I 𝒟 dr dh := by
  intro S₁ S₂ Γ₁ Γ₂ X₁ X₂ _ _ W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ x₂ hD₁ hD₂ hμ hm ht₁ ht₂
    he₁ he₂ _ hx hD
  exact h W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ x₂ hD₁ hD₂ hμ hm ht₁ ht₂ he₁ he₂ hx hD

omit [IsStrictOrderedRing K] in
/-- **(I7p) implies (I7-Z)** -/
theorem AxiomI7p.decided {I : IPObject K} {𝒟 : GenDomain K} {dr dh : Discount K}
    (h : AxiomI7p I 𝒟 dr dh) : AxiomI7ZGen I 𝒟 dr dh := by
  intro S₁ S₂ Γ₁ Γ₂ X₁ X₂ _ _ W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ r hD₁ hD₂ hμ hm ht₁ ht₂
    he₁ he₂ _ hx _ hD
  exact h W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ hh x₁ r hD₁ hD₂ hμ hm ht₁ ht₂ he₁ he₂ hx hD

end SafeAgents
