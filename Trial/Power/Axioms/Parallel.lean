import SafeAgents.Power.Axioms.Parallel
import Trial.Parallel.Clocks
import Trial.Power.Axioms.FirstTheorems

/-!
# Trial: the axioms of part (e) on the general layer: (I7) on the parallel evolution, and the
# forms with content of (I6), (I7) and (P8) there

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Basic.lean` and
`SafeAgents/Power/Axioms/Parallel.lean`. What stays here: the claims (`def … : Prop`), which move
once proved and the paper's formulas and what reads them (Phase B).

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
  second route is (I7-S) with (I6-D), without events of duration 0.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The corrected statement of Proposition 2 in the world model with continuous time -/

/-- **The EMPO paper's capability on the general layer**: for a reach goal with one aim `a`, the
goal-attainment capability of the record (`HumanModel.cap`: first-hit semantics, value 0 at
terminal states outside the goal) under the policy that closes the model with the believed
behaviour for `a`, each move weighted by the human's discount of its waiting time; the goals of
other kinds are read as the record reads them, with boundary values 0.  The rule is the
family `ρ`; the paper's is `RuleFamily.paper dr dh`. -/
noncomputable def paperGAC (ρ : RuleFamily ℝ) : GACObject ℝ where
  rule := ρ
  val := fun {_ _ _ _} W H π h g x =>
    H.cap W.toEventGameForm ((ρ W).weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g x

/-- **Proposition 2 corrected in the world model with continuous time**: with one rate `ω > 0`
of the humans (the robot's discount `dr` arbitrary) and the EMPO paper's capability with the
paper's family of rules, on the coverage domain: (a) the separable form and (I7-Z) give the
formula (2) with `ζ > 0`; (b) the separable form, (I7-S) and (I6-D) give the same, without events
of duration 0.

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
    let C := paperGAC (RuleFamily.paper dr (Discount.ofRate ω))
    (IPSeparableGen C I coverageDomain → AxiomI7ZGen I coverageDomain →
      IPPaperFormGen C I coverageDomain 0) ∧
    (IPSeparableGen C I coverageDomain → AxiomI7SGen I coverageDomain →
      AxiomI6D I coverageDomain → IPPaperFormGen C I coverageDomain 0)

end SafeAgents
