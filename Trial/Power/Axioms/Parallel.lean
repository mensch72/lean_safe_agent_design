import SafeAgents.Power.Axioms.Parallel
import Trial.Parallel.Clocks
import Trial.Power.Axioms.FirstTheorems

/-!
# Trial: the axioms of part (e) on the general layer: (I7) on the parallel evolution, and the
# forms with content of (I6), (I7) and (P8) there

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Basic.lean` and
`SafeAgents/Power/Axioms/Parallel.lean`. What stays here: the claims (`def … : Prop`), which move
once proved and the paper's formulas and what reads them (Phase B). Added on 15 December 2026,
for review (rule 37): the corrected statement `FirstTheoremIPZRel` of `notes/phase-a-gac-ip.md`,
Section 7, with its axioms `AxiomI7ZGenRel` and `AxiomI7SGenRel` and its conclusion
`IPPaperFormGenRel`.

The parallel evolution `parA` of task 2.19 (`Trial/Parallel/Product.lean`: two world models side
by side on one time axis, ties as one joint event, ruling 55) gives (I7) a reading on the general
layer.  The predicates here take the abstract objects of the general layer (`IPObject`,
`PPObject`, `GACObject`) and a domain `𝒟 : GenDomain K` of triples of a world model, a record and
a profile (`GenDomain` is in `Common.lean`).

*14 December 2026, rulings 57 and 58* (`notes/model-design.md`, Section 8.1a).  The rule is a
part of each object: the predicates no longer take the pair `dr dh : Discount K` of the EMPO
paper's rule, at which they evaluated the objects; they read the objects as they are, and say
the same.  `paperGAC` takes its rule family, and `FirstTheoremIPZ` uses it with the paper's
family `RuleFamily.paper dr (Discount.ofRate ω)`.  Scope changed: (P8-Z) is asked where the
counted players of both records have the weight 1, the paper's unweighted reading, since P may
now read the record's weights.

* **(I7p)**, `AxiomI7p`: (I7) on `parA`, with the product record `HumanModel.par` and the product
  profile `Profile.par`, at a pair of states with the same time and the phase `fresh`; human
  `h` of the product is `h` in the first component and its match `μ h` in the second.
* **(I7-S) on the general layer**, `AxiomI7SGen`: (I7p) where the second component is static
  (every state terminal).
* **(I7-Z)**, `AxiomI7ZGen`, and **(P8-Z)**, `AxiomP8ZGen`: (I7p) and (P8) where the second
  component is decided at once at its root `r` (`DecidedAtOnceFor`: a single event of duration 0
  that lands at terminal states, and every goal that contains `r` contains every state after it),
  at states of the first component with no event of duration 0 pending.  The suffix `Gen` sets
  them apart from the readings of the same forms on the Tick domain
  (`Trial/Power/TickReadings.lean`).
* **(I6-D)**, `AxiomI6D`: a wait of any real duration: if `I(x₂) < I(x₂')`, and `x₁`, `x₁'` wait
  the same duration under nobody's influence and then move to `x₂`, `x₂'` for sure, each lying
  in a goal of its own, then `I(x₁) < I(x₁')`.
* **`FirstTheoremIPZ`**: the corrected statement of Proposition 2 in the world model with
  continuous time and one rate of the humans: with the EMPO paper's capability (`paperGAC`), the
  separable form and (I7-Z) give the formula (2) on the coverage domain (`coverageDomain`); the
  second route is (I7-S) with (I6-D), without events of duration 0.  It holds emptily; its
  corrected form, `FirstTheoremIPZRel`, asks (I7-Z) and (I7-S) only for humans relevant in both
  components (`AxiomI7ZGenRel`, `AxiomI7SGenRel`, codes (I7-Zr) and (I7-Sr)) and concludes
  formula (2) for relevant humans (`IPPaperFormGenRel`).
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The corrected statement of Proposition 2 in the world model with continuous time -/

/-- **The EMPO paper's capability on the general layer**: for a reach goal with one aim `a`, the
goal-attainment capability of the record (`HumanModel.cap`: first-hit semantics, value 0 at
terminal states outside the goal) under the policy that closes the model with the believed
behaviour for `a`, each move weighted by the human's discount of its waiting time; the goals of
other kinds are read as the record reads them, with boundary values 0.  The rule is the
family `ρ`; the paper's is `RuleFamily.paper dr dh`.
In a formula: `C_h^g(x)` is `H.cap` at `x` with the weight per move `(ρ W).weight` for the human `h`
(`E[e^{−ω_h T_m}]` for the wait `T_m` of the move `m`) and the continuation 0.

* `ρ`: the rule family, a discount rule for each world model (the object's field `rule`)

The result is an object of the capability on the general layer over ℝ, with the rule `ρ`. -/
noncomputable def paperGAC (ρ : RuleFamily ℝ) : GACObject ℝ where
  rule := ρ
  val := fun {_ _ _ _} W H π h g x =>
    H.cap W.toEventGameForm ((ρ W).weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g x

/-- **Proposition 2 corrected in the world model with continuous time**: with one rate `ω > 0`
of the humans (the robot's discount `dr` arbitrary) and the EMPO paper's capability with the
paper's family of rules, on the coverage domain: (a) the separable form and (I7-Z) give the
formula (2) with `ζ > 0`; (b) the separable form, (I7-S) and (I6-D) give the same, without events
of duration 0.

Status [proved in Lean: `firstTheoremIPZ`, from `FindingIPZEmpty`, both in
`Trial/Power/Axioms/Counters.lean`] (`notes/phase-a-gac-ip.md`, Section 7): **holds emptily**,
since its hypotheses contradict each other.
`IPSumFormGen` covers every mover of a member of `coverageDomain`, one
without goals included (value `F 0`), while `coverageDomain` asks coverage only of relevant humans
and `HumanModel.par` makes a human relevant in the product only where it is relevant in both
components.  With `h` relevant at a terminal state `x₁` that lies in `k` goals, and a second
component with one terminal state `r` at which `μ h` has no goals and is not relevant, the pair
has no goals for `h`, and (I7-S) and (I7-Z) give `F 0 = F (k f 1) + F 0` for every `k`, against
`StrictMonoOn F (Set.Ioi 0)`; the finding is `FindingIPZEmpty` (`Trial/Power/Axioms/Counters.lean`,
step T7).  Kept as stated (rule 37);
the corrected statement is `FirstTheoremIPZRel`.
The claim has no parameters; inside it, the named hypothesis Q3 (`AdditiveOuter`) comes first,
then for every object `I` of individual power on the general layer, every rate `ω > 0` of the
humans and every discount `dr` of the robot, with `C = paperGAC (RuleFamily.paper dr
(Discount.ofRate ω))` and the domain `coverageDomain`: (a) the separable form (`IPSeparableGen`)
and (I7-Z) (`AxiomI7ZGen`) give formula (2) with `ζ > 0` (`IPPaperFormGen C I coverageDomain 0`);
(b) the separable form, (I7-S) (`AxiomI7SGen`) and (I6-D) (`AxiomI6D`) give the same.  Its
conclusion is the conjunction of (a) and (b). -/
def FirstTheoremIPZ : Prop :=
  AdditiveOuter →
  ∀ (I : IPObject ℝ) (ω : ℝ) (dr : Discount ℝ), 0 < ω →
    let C := paperGAC (RuleFamily.paper dr (Discount.ofRate ω))
    (IPSeparableGen C I coverageDomain → AxiomI7ZGen I coverageDomain →
      IPPaperFormGen C I coverageDomain 0) ∧
    (IPSeparableGen C I coverageDomain → AxiomI7SGen I coverageDomain →
      AxiomI6D I coverageDomain → IPPaperFormGen C I coverageDomain 0)

/-- **(I7-Zr), (I7-Z) for relevant humans** (`notes/phase-a-gac-ip.md`, Section 7; the code in
`notes/power-axiomatics.md`, Section 2): `AxiomI7ZGen` where `h` is relevant at `x₁` in the
first component and `μ h` is relevant at `r` in the second, so that `h` is relevant at the pair
in the product (`HumanModel.par`), as the reading on the SemiMarkov domain asks `h ∈ σ₁.humans`
(`AxiomI7ZSM`).
In a formula: for two members `(W₁, H₁, π₁)`, `(W₂, H₂, π₂)` of `𝒟` with a matching `μ`, `κ` of
their movers (`GameSig.IsMatching`, `ParMatched`), times in the state `t₁`, `t₂` and event times
`τ₁`, `τ₂`, a human `h` of the first, a state `x₁` at which every pending draw has an event time
after `t₁ x₁`, and a state `r` of the second with the same time at which the second is decided at
once for `μ h` (`DecidedAtOnceFor`): if `h ∈ H₁.relevant x₁`, `μ h ∈ H₂.relevant r` and the parallel
evolution `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂` with the product record and profile lies in `𝒟`, then `I_h(x₁,
r, fresh) = I_h(x₁) + I_{μ h}(r)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I7-Zr) on `𝒟`. -/
def AxiomI7ZGenRel (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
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
    h ∈ H₁.relevant x₁ → μ h ∈ H₂.relevant r →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        h (x₁, r, .fresh)
      = I.val W₁ H₁ π₁ h x₁ + I.val W₂ H₂ π₂ (μ h) r

/-- **(I7-Sr), (I7-S) on the general layer, for relevant humans** (`notes/phase-a-gac-ip.md`,
Section 7; the code in `notes/power-axiomatics.md`, Section 2): `AxiomI7SGen` where `h` is
relevant at `x₁` in the first component and `μ h` is relevant at `x₂` in the second, as in
`AxiomI7ZGenRel`.
In a formula: as in `AxiomI7ZGenRel`, with the second component static (every state terminal) and
any state `x₂` of the same time as `x₁` in place of `r` (no condition on pending draws): if `h ∈
H₁.relevant x₁`, `μ h ∈ H₂.relevant x₂` and the parallel evolution with the product record and
profile lies in `𝒟`, then `I_h(x₁, x₂, fresh) = I_h(x₁) + I_{μ h}(x₂)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I7-Sr) on `𝒟`. -/
def AxiomI7SGenRel (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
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
    h ∈ H₁.relevant x₁ → μ h ∈ H₂.relevant x₂ →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        h (x₁, x₂, .fresh)
      = I.val W₁ H₁ π₁ h x₁ + I.val W₂ H₂ π₂ (μ h) x₂

/-- **formula (2) for relevant humans** (added 15 December 2026, for review, rule 37):
`IPPaperFormGen` asked only of a human relevant at the state.  On `coverageDomain` such a human
has a goal that contains the state, of capability 1 under `paperGAC` (`gac` is 1 in the goal),
so the sum is at least 1 [by hand].  At a sum 0 formula (2) has no value (`log₂ 0` is undefined;
`Real.logb 2 0 = 0` is a convention of Lean).
In a formula: there are `λ > 0` and `ζ > ζ₀` with `I_h(x) = λ log₂ ∑_{g ∈ gl} C_h^g(x)^ζ` for every
member `(W, H, π)` of `𝒟`, every human `h` relevant at `x`, and the list `gl` without repetitions of
the goal labels of `h`.

* `C`: the goal-attainment capability on the general layer (level C)
* `I`: individual power on the general layer (level I), whose form is claimed
* `𝒟`: the domain on the general layer on which the form is claimed
* `ζ₀`: the lower bound of the exponent `ζ`

The result is the proposition that `I` has the paper's form for relevant humans on `𝒟`, for some
`λ` and `ζ > ζ₀`. -/
def IPPaperFormGenRel (C : GACObject ℝ) (I : IPObject ℝ) (𝒟 : GenDomain ℝ) (ζ₀ : ℝ) : Prop :=
  ∃ lam ζ : ℝ, 0 < lam ∧ ζ₀ < ζ ∧
    ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (x : X)
      (gl : List Γ), 𝒟 W H π → h ∈ H.relevant x → gl.Nodup →
      (∀ g, (H.goals h).carrier g ↔ g ∈ gl) →
      I.val W H π h x = lam * Real.logb 2 ((gl.map fun g => C.val W H π h g x ^ ζ).sum)

/-- **Proposition 2 corrected in the world model with continuous time, for relevant humans**
(`notes/phase-a-gac-ip.md`, Section 7, the correction proposed there): `FirstTheoremIPZ` with
(I7-Z) and (I7-S) asked only for humans relevant in both components (`AxiomI7ZGenRel`,
`AxiomI7SGenRel`), and formula (2) concluded only for relevant humans (`IPPaperFormGenRel`).
For review (rule 37).

The argument intended [by hand]: (a) with a component decided at once whose root lies in the goal
of all its states and one further goal holds at an outcome of probability `p ∈ (0, 1)`, the
profile at the pair is the profile of the first component together with its multiple by `p`, so
(I7-Z) gives `f(p y) = a(p) f(y)` and `F((1 + p^ζ) X) = F(X) + F(α (1 + p^ζ))`; the logarithmic
equation (named hypothesis Q3) gives `F = λ ld (· / α)`.  (b) every wait multiplies the
capabilities of the other goals by `e^(−ω d)`, which fills `(0, 1]`.  With (I5) on the general
layer, `ζ > 1`; that form of (I5) is not stated here.

Why the conclusion is for relevant humans [a sketch, 15 December 2026]: the separable form
leaves `F 0` free (`F` is asked on the positive reals only), the value at a mover without goals
or with all its capabilities 0 (the robot among them), where formula (2) has no value; and the
restricted (I7-Z) and (I7-S) speak only of relevant humans, whose sums are at least `f 1`, so `F`
is fixed on `[f 1, ∞)` only.  A conclusion at every positive sum would fail: a human that is not
relevant can have a sum in `(0, f 1)`, where `F` is free.  `F 0 = 0` is not assumed.
The claim has no parameters; inside it, as in `FirstTheoremIPZ`: Q3 (`AdditiveOuter`), then for
every `I`, every rate `ω > 0` and robot discount `dr`, with `C = paperGAC (RuleFamily.paper dr
(Discount.ofRate ω))` on `coverageDomain`: (a) the separable form and (I7-Zr) (`AxiomI7ZGenRel`)
give `IPPaperFormGenRel C I coverageDomain 0`; (b) the separable form, (I7-Sr) (`AxiomI7SGenRel`)
and (I6-D) give the same.  Its conclusion is the conjunction of (a) and (b). -/
def FirstTheoremIPZRel : Prop :=
  AdditiveOuter →
  ∀ (I : IPObject ℝ) (ω : ℝ) (dr : Discount ℝ), 0 < ω →
    let C := paperGAC (RuleFamily.paper dr (Discount.ofRate ω))
    (IPSeparableGen C I coverageDomain → AxiomI7ZGenRel I coverageDomain →
      IPPaperFormGenRel C I coverageDomain 0) ∧
    (IPSeparableGen C I coverageDomain → AxiomI7SGenRel I coverageDomain →
      AxiomI6D I coverageDomain → IPPaperFormGenRel C I coverageDomain 0)

end SafeAgents
