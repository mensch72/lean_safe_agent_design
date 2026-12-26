import SafeAgents.Models.Round

/-!
# The abstract objects of the power metrics

A level of a metric first exists as an abstract object: a function on the models of a domain,
without a formula (plan decision 16). Here are the discount rules of rulings 57 and 58 (`Discount`,
`DiscountRule`, `RuleFamily`), the objects of the general layer (`GACObject` to `LPObject`) and
those of the Round domain as a type (`RoundGACObject` to `RoundILPObject`). No formula is here, and
nothing here is a metric.

Specification: `notes/model-design.md`, Sections 8.1 and 8.1a, with Section 6.7.

The arguments that recur below: `S : GameSig` is the signature of a model (its movers `S.M`,
event types, information states and actions); `X` its states; `K` the scalars; `Γ` the goal
labels and `A` the aim labels of the record's goal sets; `W` a world model (an event game form
with the importance weight Ψ); `H` the modeller's record of the other players (`HumanModel`);
`π` the own policy, a profile (`Profile S K`: a finite law of the action for each event type and
information state) of which the metric uses the part of the modeller's own movers (`H.own`).

## How an object takes discounting

* **The rates belong to the metric, not to the model** (rulings 27 and 38). `Discount` is a rate
  with its factor function, where `factor d` stands for `e^(−rate·d)` at the duration `d`;
  `Discount.Fits` says so over the real numbers, and `Discount.ofRate` is the pair that fits.
  `DiscountRule` gives a `Discount` for the robot (`none`) and for each human (`some h`) at each
  state, `DiscountRule.weight` the weight per move that follows, and `DiscountRule.paper` the rule
  of the EMPO paper's candidate: one pair for the robot and one for all humans.
* **The rule is part of the object** (ruling 57): `RuleFamily`, a rule for each world model, is the
  field `rule` of every general object, and which of its entries the object reads is its own. "The
  same rates in all models of one modeller" is `RuleFamily.SameAlong`, a relation between the rules
  of two models along the modeller's correspondence of players and states
  (`DiscountRule.AgreeAlong`); `RuleFamily.paper` meets it along every correspondence.
* **The objects of the Round domain take no rule**: every round has the duration 1, so the factors
  of a round are fixed with the object.

## What the objects read

* **The modeller's own policy** (plan decision 13): on a `RoundModel` the robot's policy, on the
  general layer a profile, of which the parts of the modeller's own movers are read. `LPObject` and
  `ILPObject` take a second profile, which generates the law of the paths.
* **The humans whose power counts** (ruling 12) are an argument of the aggregating objects: on the
  general layer a function of the state, by default the field `relevant` of the record; in the
  Round domain, whose population is constant, one list. Which of them an object sums at which state
  is the rule of its candidate (ruling 28).
* The objects of the levels P, T and L may read the weights of the record (ruling 58). `ITPObject`
  and `ILPObject` are a human's power along one trajectory, and over time and trajectories (ruling
  36). `GACObjectAt` serves models with blind spots (ruling 30); the others are objects of models
  without exits and without blind spots.

## Remarks on the representation

* An object is a function on all models, also on those outside a domain, where no axiom speaks
  about it. The alternative, a function that takes a proof of membership, would make every
  statement carry that proof.
* A structure with the field `val` is used instead of a plain function type, because a variable of
  a function type with implicit arguments is elaborated with these arguments filled in at once.
-/

namespace SafeAgents

/- `S`: the signature of the models; `X`: their states; `K`: the scalars (used by the
declarations below that name them; each docstring lists them). -/
variable {S : GameSig} {X K : Type}

/-! ### How an object takes discounting (ruling 27) -/

/-- **one rate of a metric with its factor function**: the rate per unit of time, and the
factor of every duration, which stands for `e^(−rate·d)` (the paper's candidate has two such
pairs: one for the robot, one for all humans).  Mathematically a pair `(ω, χ)` of a rate `ω` and
a function `χ` with `χ(d)` standing for the discount factor `e^{−ωd}` of a fixed duration `d`;
over ℝ, `Fits` says that `χ` is exactly that function.

* `K`: the scalars, the type of the rate and of durations and factors

The result is the type of such pairs. -/
structure Discount (K : Type) where
  /-- the rate per unit of time, `ω` -/
  rate : K
  /-- the factor of a duration: `factor d`, `χ(d)`, stands for `e^{−ωd}` -/
  factor : K → K

/-- the weight function on laws of waiting times that it gives: to a law `l` of the waiting time
`T` of a move, the discount weight that stands for `E_l[e^{−ωT}]`, computed piece by piece by
`WaitLaw.discount` (a fixed duration `d` weighs `χ(d)`, an exponential clock of rate `Λ` weighs
`Λ/(Λ+ω)`).

* `K`: the scalars
* `[Field K]`: the scalars form a field (the clock pieces divide)
* `d`: the pair `(ω, χ)` of rate and factor function

The result is the function from laws of waiting times `WaitLaw K` to scalars. -/
def Discount.weight [Field K] (d : Discount K) : WaitLaw K → K :=
  WaitLaw.discount d.rate d.factor

/-- **over the real numbers the factor function is the one that the rate determines**,
`t ↦ e^(−ωt)`, at every duration.  No model is mentioned.  In a formula:
`∀ t ≥ 0, χ(t) = e^{−ωt}` (`expFactor ω t`).

* `d`: the pair `(ω, χ)` over ℝ

The result is that proposition. -/
def Discount.Fits (d : Discount ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → d.factor t = expFactor d.rate t

/-- the pair of a rate over the real numbers that fits: `(ω, t ↦ e^{−ωt})`.

* `ω`: the rate per unit of time

The result is the pair of `ω` and its exponential factor function. -/
noncomputable def Discount.ofRate (ω : ℝ) : Discount ℝ := ⟨ω, expFactor ω⟩

/-- the pair `Discount.ofRate ω` fits (by definition).

* `ω`: the rate per unit of time

The result is `(Discount.ofRate ω).Fits`. -/
theorem Discount.ofRate_fits (ω : ℝ) : (Discount.ofRate ω).Fits := fun _ _ => rfl

/-- **how a metric discounts in a model** (ruling 27): for the robot (`none`) and for each human
(`some h`) a rate and its factor function, both of which may depend on the state at which a move
starts.  Mathematically a family `(ω_i(x), χ_i(x))` of pairs as in `Discount`, indexed by the
person `i ∈ {robot} ∪ M` and the state `x`.

* `S`: the signature of the model; its movers `S.M` are the persons, `none` the robot
* `X`: the states of the model
* `K`: the scalars

The result is the type of such rules. -/
structure DiscountRule (S : GameSig) (X K : Type) where
  /-- the rate per unit of time, for a person at a state: `rate i x` is `ω_i(x)`, for the person
  `i` (`none` the robot, `some h` the human `h`) at the state `x` -/
  rate : Option S.M → X → K
  /-- its factor function: `factor i x d` is `χ_i(x)(d)`, standing for `e^{−ω_i(x) d}`, for the
  person `i` at the state `x` and the duration `d` -/
  factor : Option S.M → X → K → K

/-- the weight per move that the rule gives for the robot or for a human: to a move `m`, the
discount weight (`WaitLaw.discount`) of the law of its waiting time `G.hold m`, at the rate and
factor of the person `i` at the move's source state, standing for `E[e^{−ω_i(m.src) T_m}]`.

* `S`, `X`: the signature and the states of the model
* `K`: the scalars
* `[Field K]`: the scalars form a field
* `d`: the discount rule
* `G`: the event game form whose laws of waiting times `G.hold` are read
* `i`: the person (`none` the robot, `some h` the human `h`)

The result is the weight function on moves, `Move S X → K`. -/
def DiscountRule.weight [Field K] (d : DiscountRule S X K) (G : EventGameForm S X K)
    (i : Option S.M) : Move S X → K :=
  fun m => WaitLaw.discount (d.rate i m.src) (d.factor i m.src) (G.hold m)

/-- over the real numbers every factor function is the one that its rate determines:
`∀ i x, ∀ t ≥ 0, χ_i(x)(t) = e^{−ω_i(x) t}`.

* `S`, `X`: the signature and the states of the model
* `d`: the discount rule over ℝ

The result is that proposition. -/
def DiscountRule.Fits {S : GameSig} {X : Type} (d : DiscountRule S X ℝ) : Prop :=
  ∀ i x, ∀ t : ℝ, 0 ≤ t → d.factor i x t = expFactor (d.rate i x) t

/-- **the rule of the paper's candidate**: one pair for the robot and one for all humans, the
same at every state; the pair of two rates is a parameter of this candidate only.  In a formula:
`(ω_i(x), χ_i(x)) = dh` for every human `i` and `= dr` for the robot.

* `S`, `X`: the signature and the states of the model
* `K`: the scalars
* `dr`: the robot's pair of rate and factor function
* `dh`: the pair of all humans

The result is that discount rule. -/
def DiscountRule.paper (dr dh : Discount K) : DiscountRule S X K where
  rate := fun i _ => if i.isSome then dh.rate else dr.rate
  factor := fun i _ => if i.isSome then dh.factor else dr.factor

/-- for a human it gives the weight of the humans' pair, for the robot that of the robot's.

* `S`, `X`: the signature and the states of the model
* `K`: the scalars
* `[Field K]`: the scalars form a field
* `dr`, `dh`: the robot's pair and the humans' pair
* `G`: the event game form whose laws of waiting times are read
* `h`: a human

The result: the weight of the paper's rule for `some h` is `G.weight dh.weight`, and for the
robot `G.weight dr.weight`. -/
theorem DiscountRule.paper_weight [Field K] (dr dh : Discount K) (G : EventGameForm S X K)
    (h : S.M) :
    (DiscountRule.paper dr dh).weight G (some h) = G.weight dh.weight ∧
      (DiscountRule.paper dr dh).weight G none = G.weight dr.weight := by
  constructor <;> funext m <;> rfl

/-- the paper's rule of two pairs that fit is a rule that fits.

* `S`, `X`: the signature and the states of the model
* `dr`, `dh`: the robot's pair and the humans' pair, over ℝ
* `hr`: the robot's pair fits (`Discount.Fits`)
* `hh`: the humans' pair fits

The result is `(DiscountRule.paper dr dh).Fits`. -/
theorem DiscountRule.paper_fits {S : GameSig} {X : Type} {dr dh : Discount ℝ} (hr : dr.Fits)
    (hh : dh.Fits) : (DiscountRule.paper dr dh : DiscountRule S X ℝ).Fits := by
  intro i x t ht
  cases i with
  | none => exact hr t ht
  | some _ => exact hh t ht

/-! ### The rule of an object, for each model (ruling 57) -/

/-- **a discount rule for each world model** (ruling 57): the component `rule` of every general
object, the metric's rule in each model, written in terms of that model's players and states.  It
reads the world model, not the record (Section 8.1a, choice (a)).  Mathematically a map
`W ↦ ρ(W)` from world models (of any signature `S` and states `X`) to discount rules on them.

* `K`: the scalars

The result is the type of such families (in `Type 1`, since it quantifies over signatures and
state types). -/
abbrev RuleFamily (K : Type) : Type 1 :=
  ∀ ⦃S : GameSig⦄ ⦃X : Type⦄, WorldModel S X K → DiscountRule S X K

/-- **two rules agree along a map of the persons and a map of the states**: the rate and the
factor function of a person at a state are those of its image at the image state (the robot is
sent to the robot).  In a formula: `ω¹_i(x) = ω²_{μ i}(ψ x)` and `χ¹_i(x) = χ²_{μ i}(ψ x)` for
every person `i` and state `x` (with `μ` extended by robot ↦ robot, `Option.map`).

* `S₁`, `S₂`: the signatures of the two models
* `X₁`, `X₂`: their states
* `K`: the scalars
* `d₁`, `d₂`: the two discount rules
* `μ`: the map of the movers of the first model to those of the second
* `ψ`: the map of the states of the first model to those of the second

The result is that proposition. -/
def DiscountRule.AgreeAlong {S₁ S₂ : GameSig} {X₁ X₂ : Type} (d₁ : DiscountRule S₁ X₁ K)
    (d₂ : DiscountRule S₂ X₂ K) (μ : S₁.M → S₂.M) (ψ : X₁ → X₂) : Prop :=
  ∀ i x, d₁.rate i x = d₂.rate (i.map μ) (ψ x) ∧ d₁.factor i x = d₂.factor (i.map μ) (ψ x)

/-- **the same rates in two models of one modeller** (ruling 20 (ii)), along the modeller's
correspondence between them, a map `μ` of the players and a map `ψ` of the states: the property
of the rule component, stated per modeller (Section 8.1a, choice (d)).  In a formula:
`ρ(W₁)` and `ρ(W₂)` agree along `μ` and `ψ` (`DiscountRule.AgreeAlong`).

* `K`: the scalars
* `ρ`: the family of discount rules
* `S₁`, `S₂`: the signatures of the two models
* `X₁`, `X₂`: their states
* `W₁`, `W₂`: the two world models
* `μ`: the map of the players of `W₁` to those of `W₂`
* `ψ`: the map of the states of `W₁` to those of `W₂`

The result is that proposition. -/
def RuleFamily.SameAlong (ρ : RuleFamily K) {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K) (μ : S₁.M → S₂.M) (ψ : X₁ → X₂) :
    Prop :=
  (ρ W₁).AgreeAlong (ρ W₂) μ ψ

/-- **the family of the paper's candidate**: the paper's rule, one pair for the robot and one for
all humans, in every model: `ρ(W) = DiscountRule.paper dr dh`.

* `K`: the scalars
* `dr`: the robot's pair of rate and factor function
* `dh`: the pair of all humans

The result is that family. -/
def RuleFamily.paper (dr dh : Discount K) : RuleFamily K :=
  fun _ _ _ => DiscountRule.paper dr dh

/-- **the paper's family has the same rates along every correspondence**

* `K`: the scalars
* `dr`, `dh`: the robot's pair and the humans' pair
* `S₁`, `S₂`: the signatures of the two models
* `X₁`, `X₂`: their states
* `W₁`, `W₂`: the two world models
* `μ`: any map of the players of `W₁` to those of `W₂`
* `ψ`: any map of the states of `W₁` to those of `W₂`

The result is `(RuleFamily.paper dr dh).SameAlong W₁ W₂ μ ψ`. -/
theorem RuleFamily.paper_sameAlong (dr dh : Discount K) {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K) (μ : S₁.M → S₂.M) (ψ : X₁ → X₂) :
    (RuleFamily.paper dr dh).SameAlong W₁ W₂ μ ψ := by
  intro i x
  cases i <;> exact ⟨rfl, rfl⟩

/-! ### On the general layer

Each general object has two fields: `rule`, its discount rule for each model (ruling 57), and
`val`, its value, which no longer takes a rule.  The objects of the levels P, T and L may read the
weights of the record (ruling 58).

In each `val` the implicit arguments are those of the model: `S` the signature, `Γ` the goal
labels, `A` the aim labels, `X` the states; then come the world model `W`, the record `H` (with
goal sets `GoalSet Γ A X K`) and the own policy `π` (see the module docstring). -/

/-- **The goal-attainment capability as an abstract object**: `val W H π h g x` is the
capability of the human `h` for the goal `g` at the state `x`, under the own policy `π`.
Mathematically a function `(W, H, π, h, g, x) ↦ C_h^g(x)` on the models of every signature, with
a discount rule per model.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure GACObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π h g x`, with `W` the world model, `H` the record,
  `π` the own policy, `h` the human, `g` the goal label, `x` the state; the result is the
  capability `C_h^g(x)` -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → S.M → Γ → X → K

/-- **Individual power as an abstract object**: `val W H π h x`, the power `I_h(x)` of the human
`h` at the state `x`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure IPObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π h x`, with `W` the world model, `H` the record,
  `π` the own policy, `h` the human, `x` the state; the result is `I_h(x)` -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → S.M → X → K

/-- **The trajectory count as an abstract object**: `val W H π h x`.  It is polymorphic in the
labels; statements about the count on trajectory goals take `HumanModel.TrajectoryGoals` as a
hypothesis.  It has the type of `IPObject`; the two differ in the axioms stated for them.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure CountObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π h x`, with `W` the world model, `H` the record,
  `π` the own policy, `h` the human, `x` the state; the result is the count `V_h(x)` -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → S.M → X → K

/-- **Present aggregate power as an abstract object**: `val W H π who x`, for the humans `who`
whose power counts (ruling 12); it may read the record's weights (ruling 58).  It stands for the
paper's `P(x)`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure PPObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π who x`, with `W` the world model, `H` the record,
  `π` the own policy, `who` the humans whose power counts at each state, `x` the state; the
  result is `P(x)` -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → (X → List S.M) → X → K

/-- **Trajectory-specific aggregate power as an abstract object**: `val W H π who x hist`, for
the history `hist` from the state `x`.  It stands for the paper's `T(s_{≥t})`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure TPObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π who x hist`, with `W` the world model, `H` the
  record, `π` the own policy, `who` the humans whose power counts at each state, `x` the start
  state, `hist` the moves of the trajectory from `x`; the result is `T` of that trajectory -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → (X → List S.M) → X →
      List (Move S X) → K

/-- **Long-term aggregate power as an abstract object**: `val W H π π′ who x`.  The first
profile is the own policy under which the capabilities are evaluated; the second generates the
law of the paths, `H.plain W.toEventGameForm π′` (plan decision 13).  It stands for the paper's
`L(x)`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure LPObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π π′ who x`, with `W` the world model, `H` the record,
  `π` the own policy of the capabilities, `π′` the profile that generates the law of the paths,
  `who` the humans whose power counts at each state, `x` the state; the result is `L(x)` -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → Profile S K → (X → List S.M) → X → K

/-- **An object for models with blind spots**: the candidate fixes the type `D` of the data that
it takes there (ruling 30); the data are given for each human and goal, since they depend on the
believed behaviour under the goal, on its target and on the human's rate.  The replacement
candidate takes `StepInputs S X K K` for each human and goal.

* `K`: the scalars, the type of the values
* `D`: the type of the data at the blind spots, for each signature `S` and states `X`

The result is the type of such objects. -/
structure GACObjectAt (K : Type) (D : GameSig → Type → Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H data π h g x`, with `W` the world model, `H` the
  record, `data h g` the data at the blind spots for the human `h` and the goal `g`, `π` the own
  policy, `h` the human, `g` the goal label, `x` the state; the result is `C_h^g(x)` -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → (S.M → Γ → D S X) → Profile S K → S.M → Γ → X → K

/-! ### The objects per human of the other orders of aggregation (Section 6.7, ruling 36) -/

/-- **Individual trajectory power as an abstract object**: one human's power along one
trajectory, `val W H π h x hist`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure ITPObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π h x hist`, with `W` the world model, `H` the
  record, `π` the own policy, `h` the human, `x` the start state, `hist` the moves of the
  trajectory from `x`; the result is the power of `h` along that trajectory -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → S.M → X → List (Move S X) → K

/-- **Individual long-term power as an abstract object**: one human's power over time and over
the trajectories, `val W H π π′ h x`; the second profile generates the law of the paths, as in
`LPObject`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure ILPObject (K : Type) where
  /-- the discount rule, for every world model -/
  rule : RuleFamily K
  /-- the value, for every model: `val W H π π′ h x`, with `W` the world model, `H` the record,
  `π` the own policy of the capabilities, `π′` the profile that generates the law of the paths,
  `h` the human, `x` the state; the result is the long-term power of `h` from `x` -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → Profile S K → S.M → X → K

/-! ### On the models of the Round domain as a type

In each `val` the implicit arguments are those of the Round model: `n` the number of humans
(the humans are `Fin n`), `St` the states, `Ar` the robot's actions, `Ah` the humans' actions,
`Γ` the goal labels; then come the model `M` and the robot's policy `πr`, a finite law of the
robot's action at each state. -/

/-- **The goal-attainment capability as an abstract object** on the models of the Round domain:
`val M πr h g s` stands for the paper's `C_h^g(s)` in the model `M` under the robot's policy
`πr`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundGACObject (K : Type) where
  /-- the value, for every model: `val M πr h g s`, with `M` the model, `πr` the robot's
  policy, `h` the human, `g` the goal label, `s` the state; the result is `C_h^g(s)` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → Γ → St → K

/-- **Individual power as an abstract object** on the models of the Round domain:
`val M πr h s` stands for the paper's `I_h(s)`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundIPObject (K : Type) where
  /-- the value, for every model: `val M πr h s`, with `M` the model, `πr` the robot's policy,
  `h` the human, `s` the state; the result is `I_h(s)` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

/-- **The trajectory count as an abstract object** on the models of the Round domain:
`val M πr h s` stands for the count `V_h(s)` of the trajectory-power note.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundCountObject (K : Type) where
  /-- the value, for every model: `val M πr h s`, with `M` the model, `πr` the robot's policy,
  `h` the human, `s` the state; the result is `V_h(s)` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

/-- **Present aggregate power as an abstract object** on the models of the Round domain:
`val M πr who s` stands for the paper's `P(s)`, for the humans `who` whose power counts.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundPPObject (K : Type) where
  /-- the value, for every model: `val M πr who s`, with `M` the model, `πr` the robot's
  policy, `who` the humans whose power counts, `s` the state; the result is `P(s)` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → K

/-- **Trajectory-specific aggregate power as an abstract object** on the models of the Round
domain: `val M πr who s rest` stands for the paper's `T(s_{≥t})`, for the trajectory that starts
in `s` and continues with the states `rest`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundTPObject (K : Type) where
  /-- the value, for every model: `val M πr who s rest`, with `M` the model, `πr` the robot's
  policy, `who` the humans whose power counts, `s` the start state, `rest` the later states of
  the trajectory; the result is `T(s_{≥t})` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → List St → K

/-- **Long-term aggregate power as an abstract object** on the models of the Round domain:
`val M πr who s` stands for the paper's `L(s)`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundLPObject (K : Type) where
  /-- the value, for every model: `val M πr who s`, with `M` the model, `πr` the robot's
  policy, `who` the humans whose power counts, `s` the state; the result is `L(s)` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → K

/-- **Individual trajectory power as an abstract object** on the models of the Round domain:
`val M πr h s rest`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundITPObject (K : Type) where
  /-- the value, for every model: `val M πr h s rest`, with `M` the model, `πr` the robot's
  policy, `h` the human, `s` the start state, `rest` the later states of the trajectory; the
  result is the power of `h` along that trajectory -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → List St → K

/-- **Individual long-term power as an abstract object** on the models of the Round domain:
`val M πr h s`.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure RoundILPObject (K : Type) where
  /-- the value, for every model: `val M πr h s`, with `M` the model, `πr` the robot's policy,
  `h` the human, `s` the state; the result is the long-term power of `h` from `s` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

end SafeAgents
