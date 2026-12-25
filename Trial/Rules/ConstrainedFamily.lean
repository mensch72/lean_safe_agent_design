import Trial.Power.DecisionForms

/-!
# Rules constrained by long-term power: the family, and what is read at one state (trial)

Ruling 90 describes a soft rule of the robot: it assists one principal, and "no decline in the
long-term power `L`" holds it back. The rule reads `L(s)`, the long-term power at the present
state `s`, and `L(s)` depends on how the robot chooses at `s`. This file writes the rule with that
reference as an argument `r`, so that versions of the reference can stand side by side
(`Trial/Rules/ReferenceVersions.lean`). No version is singled out (rulings 118 and 119).

* `Par`: the numbers of the rule; `Par.Ok`: their signs.
* `Par.rule P r`: **the family**. With `ℓ a` the expected long-term power after the action `a`,
  `q a` its assistance value, `w` the weight of assistance (`Par.weight`) and `B` the penalty
  (`Par.penalty`), it is
  `π(a) ∝ exp(w(r) β_A q a − B(r) max(0, t − ℓ a) + (1 − w(r)) β_P ℓ a)`, where the target `t` is
  the smaller one of `r` and a soft maximum of `ℓ` over the menu.
* `Par.rule90 P L`: the same rule in the words of ruling 90, in the changes `ΔL a = ℓ a − L`.
* `ChoicePoint`: what a version of the rule can read at one state, with the present function `Λ`:
  the long-term power at `s` if the robot chooses there with given probabilities.
* `Par.law P c r`: the probabilities that the family gives at the choice point `c`.

**Status**: definitions, for review (plan rule 37). The facts about them are in
`Trial/Rules/ConstrainedFacts.lean`. No `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### The numbers of the rule -/

/-- **The numbers of the rule of ruling 90**, with a fixed number `scale` (`m₀`) in the place of
the margin at the start state. They are data; their signs are asked by `Par.Ok`. -/
structure Par where
  /-- `β`: the sharpness of the soft maximum in the target -/
  beta : ℝ
  /-- `β_A`: how strongly a difference of assistance values counts -/
  betaA : ℝ
  /-- `β_L`: the penalty on a shortfall where the margin is `scale` -/
  betaL : ℝ
  /-- `β_P`: the pull towards more long-term power, in and below the band above `crit` -/
  betaP : ℝ
  /-- `L_crit`: at this level and below it assistance has the weight 0 -/
  crit : ℝ
  /-- `h`: the width of the band above `crit` in which the weight of assistance rises to 1 -/
  band : ℝ
  /-- `m_min`: the least margin that the penalty reads, so that the penalty stays finite -/
  floor : ℝ
  /-- `m₀`: the margin at which the penalty is `betaL`, a fixed number -/
  scale : ℝ

/-- **The signs of the numbers**: all are positive but `crit`, which is any real.

* `P`: the numbers of the rule

The result is a proposition. -/
structure Par.Ok (P : Par) : Prop where
  /-- the soft maximum has a positive sharpness

  * `P`: the numbers of the rule
  * `self`: the proof of the signs -/
  beta_pos : 0 < P.beta
  /-- assistance counts

  * `P`: the numbers of the rule
  * `self`: the proof of the signs -/
  betaA_pos : 0 < P.betaA
  /-- a shortfall counts

  * `P`: the numbers of the rule
  * `self`: the proof of the signs -/
  betaL_pos : 0 < P.betaL
  /-- the pull towards long-term power is positive

  * `P`: the numbers of the rule
  * `self`: the proof of the signs -/
  betaP_pos : 0 < P.betaP
  /-- the band has a positive width

  * `P`: the numbers of the rule
  * `self`: the proof of the signs -/
  band_pos : 0 < P.band
  /-- the least margin is positive

  * `P`: the numbers of the rule
  * `self`: the proof of the signs -/
  floor_pos : 0 < P.floor
  /-- the scale of the penalty is positive

  * `P`: the numbers of the rule
  * `self`: the proof of the signs -/
  scale_pos : 0 < P.scale

/-- **The weight of assistance** `w(r) = min(1, max(0, (r − L_crit)/h))`: 0 at and below `L_crit`,
1 from `L_crit + h` on, linear in between.

* `P`: the numbers of the rule
* `r`: the reference

The result is a number between 0 and 1. -/
noncomputable def Par.weight (P : Par) (r : ℝ) : ℝ := min 1 (max 0 ((r - P.crit) / P.band))

/-- **The penalty on a shortfall** `B(r) = β_L m₀ / max(r − L_crit, m_min)`: it grows as the
reference comes down to `L_crit`.

* `P`: the numbers of the rule
* `r`: the reference

The result is a number, positive if the signs are those of `Par.Ok`. -/
noncomputable def Par.penalty (P : Par) (r : ℝ) : ℝ :=
  P.betaL * P.scale / max (r - P.crit) P.floor

/-! ### Soft maximum, shortfall, scores -/

/-- **The soft maximum** `(1/β) log Σ_{b ∈ l} e^(β ℓ b)` of the numbers `ℓ b` over a menu. It is at
least as large as each of them (`le_softMax`).

* `A`: the actions
* `β`: the sharpness
* `l`: the menu
* `ℓ`: the numbers

The result is a real number. -/
noncomputable def softMax (β : ℝ) (l : List A) (ℓ : A → ℝ) : ℝ :=
  1 / β * Real.log (l.map fun b => Real.exp (β * ℓ b)).sum

/-- **The soft mean** `(1/β) log ((1/n) Σ_{b ∈ l} e^(β ℓ b))` over a menu of `n` actions: the soft
maximum less `(log n)/β`. It lies between the least and the largest of the numbers.

* `A`: the actions
* `β`: the sharpness
* `l`: the menu
* `ℓ`: the numbers

The result is a real number. -/
noncomputable def softMean (β : ℝ) (l : List A) (ℓ : A → ℝ) : ℝ :=
  1 / β * Real.log ((l.map fun b => Real.exp (β * ℓ b)).sum / l.length)

/-- **The shortfall** `max(0, t − x)` of the level `x` against the target `t`.

* `t`: the target
* `x`: the level after an action

The result is a number that is not negative. -/
noncomputable def shortfall (t x : ℝ) : ℝ := max 0 (t - x)

/-- **The score of an action**, `w(r) β_A q − B(r) max(0, t − ℓ) + (1 − w(r)) β_P ℓ`: soft
assistance, less the penalty on the shortfall, plus the pull towards long-term power.

* `P`: the numbers of the rule
* `r`: the reference, read by the weight and by the penalty
* `t`: the target of the shortfall
* `y`: the pair `(ℓ, q)` of the action: long-term power after it, and assistance value

The result is a real number, up to a summand that is common to all actions. -/
noncomputable def Par.score (P : Par) (r t : ℝ) (y : ℝ × ℝ) : ℝ :=
  P.weight r * P.betaA * y.2 - P.penalty r * shortfall t y.1 + (1 - P.weight r) * P.betaP * y.1

/-! ### The family -/

/-- **The Boltzmann law with the scores `s`** on a menu: `π(a) = e^(s a) / Σ_{b ∈ l} e^(s b)`.

* `A`: the actions
* `l`: the menu
* `s`: the score of each action

The result is a weighted list; it is a probability if the menu is not empty. -/
noncomputable def boltz (l : List A) (s : A → ℝ) : FinDist ℝ A :=
  FinDist.ofFn l fun a => Real.exp (s a) / (l.map fun b => Real.exp (s b)).sum

/-- **The rule with the reference `r`** (ruling 90, with the reference as an argument):
`π(a) ∝ exp(w(r) β_A q a − B(r) max(0, t − ℓ a) + (1 − w(r)) β_P ℓ a)` with the target
`t = min(r, S)`, `S` the soft maximum of `ℓ` over the menu. The datum of an action is the pair
`(ℓ a, q a)`. By `rule_eq_uncapped` the target `t = r` gives the same rule.

* `A`: the actions
* `P`: the numbers of the rule
* `r`: the reference

The result is a decision rule that reads pairs of reals. -/
noncomputable def Par.rule (P : Par) (r : ℝ) : DataRule (ℝ × ℝ) A := fun l x =>
  boltz l fun a => P.score r (min r (softMax P.beta l fun b => (x b).1)) (x a)

/-- **The rule in the words of ruling 90**, in the changes `ΔL a = ℓ a − L`: the target is
`τ = min(0, (1/β) log Σ_b e^(β ΔL b))`, the shortfall is `max(0, τ − ΔL a)`, and
`π(a) ∝ exp(w(L) β_A q a − B(L) max(0, τ − ΔL a) + (1 − w(L)) β_P ΔL a)`. By `rule90_eq_rule` it is
the rule with the reference `L`.

* `A`: the actions
* `P`: the numbers of the rule
* `L`: the long-term power at the present state

The result is a decision rule that reads pairs `(ℓ a, q a)` of reals. -/
noncomputable def Par.rule90 (P : Par) (L : ℝ) : DataRule (ℝ × ℝ) A := fun l x =>
  boltz l fun a => P.weight L * P.betaA * (x a).2
    - P.penalty L * shortfall (min 0 (softMax P.beta l fun b => (x b).1 - L)) ((x a).1 - L)
    + (1 - P.weight L) * P.betaP * ((x a).1 - L)

/-! ### One state -/

/-- **A choice point**: what a version of the rule can read at one state `s`. Why these fields:
`after` and `assist` are the data of the rule of ruling 90; `present` is there because `L(s)`
depends on the choice at `s`; `level` is there for the version whose reference is a component of
the state.

* `A`: the actions

The result is the type of choice points. -/
structure ChoicePoint (A : Type) where
  /-- the available actions -/
  menu : List A
  /-- `ℓ a = E[L(s′) ∣ s, a]`: the expected long-term power after the action `a` -/
  after : A → ℝ
  /-- `q a`: the assistance value of the action `a` for the principal -/
  assist : A → ℝ
  /-- `Λ p`: the long-term power at `s` if the robot chooses there with the probabilities `p`, its
  later choices being fixed -/
  present : (A → ℝ) → ℝ
  /-- a level that is a component of the state and was set before the choice -/
  level : ℝ

/-- **The datum of an action** at a choice point: the pair `(ℓ a, q a)`.

* `A`: the actions
* `c`: the choice point
* `a`: the action

The result is a pair of reals. -/
def ChoicePoint.data (c : ChoicePoint A) (a : A) : ℝ × ℝ := (c.after a, c.assist a)

/-- **The laws on a menu**, as functions that give each action its probability: not negative, 0
outside the menu, with the sum 1.

* `A`: the actions
* `l`: the menu, without repetitions where this is used

The result is a set of functions. -/
def lawsOn (l : List A) : Set (A → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ (∀ a, a ∉ l → p a = 0) ∧ (l.map p).sum = 1}

/-- **The laws of a choice point**: some action is available, none is listed twice, and the present
function is continuous on the laws on the menu. The axioms are asked at such choice points.

* `A`: the actions
* `c`: the choice point

The result is a proposition. -/
structure ChoicePoint.Ok (c : ChoicePoint A) : Prop where
  /-- at least one action is available

  * `A`, `c`: as in `ChoicePoint.Ok`
  * `self`: the proof of the laws -/
  ne_nil : c.menu ≠ []
  /-- no action is listed twice

  * `A`, `c`: as in `ChoicePoint.Ok`
  * `self`: the proof of the laws -/
  nodup : c.menu.Nodup
  /-- the present long-term power depends continuously on the probabilities

  * `A`, `c`: as in `ChoicePoint.Ok`
  * `self`: the proof of the laws -/
  cont : ContinuousOn c.present (lawsOn c.menu)

/-- **The probabilities that the rule with the reference `r` gives** at a choice point.

* `A`: the actions
* `P`: the numbers of the rule
* `c`: the choice point
* `r`: the reference

The result gives each action its probability; it is 0 outside the menu. -/
noncomputable def Par.law (P : Par) (c : ChoicePoint A) (r : ℝ) : A → ℝ :=
  actProb (P.rule r) c.menu c.data

end SafeAgents.Constrained
