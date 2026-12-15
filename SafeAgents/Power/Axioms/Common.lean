import SafeAgents.Models.Domains.Operations

/-!
# What the axioms of the power strand share

The trajectories of a round form and their laws (`RoundForm.restLaw`, `RoundForm.IsPlay`,
`RoundForm.reachProb`, `RoundForm.hitLaw`), the laws of values and their comparisons (`valueLaw`,
`RaisesLaw`, `cdf`, `NearLaw`, `DominatesLaw`, `NearList`, `NearProfile`), `SameHorizon`, the
one-shot situations (`OneShotAt`, `OneShot`), `OnInputs`, and the discounted sum of a sequence
(`discSum`). Nothing here is a metric.

Moved from `Trial/Power/Axioms/Common.lean` and `Trial/Power/Axioms/Paper.lean` in Phase A, step 1
(`notes/phase-a-move.md`), with names, statements, proofs and documentation comments unchanged.
Specification: plan task 2.1 (e).
-/

namespace SafeAgents

/- `K`: the scalars, the type of weights, probabilities and values. -/
variable {K : Type}

/-! ### Trajectories -/

namespace RoundForm

/- `n`: the number of humans; `St`: the states; `Ar`: the robot's actions; `Ah`: the humans'
actions. -/
variable {n : ℕ} {St Ar Ah : Type}

/-- the law of the states that follow `s`, for at most `k` further steps: the law of the list
`[s₁, …, s_j]` of the next states, each drawn by `F.stepLaw πr ν` from the one before, stopped at
a terminal state or after `k` steps.

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions
* `[One K]`, `[Mul K]`: a 1 and a product on the scalars, for the point masses and the products
  of weights
* `F`: the round form
* `πr`: the robot's policy, a finite law of its action at each state
* `ν`: the joint law of the humans' joint action (the list of their actions) at each state

The result is a function of the bound `k` and the start state `s`, with values the finite laws
of the lists of the following states. -/
def restLawAux [One K] [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) : ℕ → St → FinDist K (List St)
  | 0, _ => FinDist.pure []
  | k + 1, s =>
    if F.terminal s then FinDist.pure []
    else (F.stepLaw πr ν s).bind fun s' => (restLawAux F πr ν k s').map fun rest => s' :: rest

/-- **The law of the trajectories from `s`** under the robot's policy `πr` and the joint law
`ν` of the humans: the law of the list of the states that follow `s`, up to a terminal state.
The rank of `s` bounds the number of steps.

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions
* `[One K]`, `[Mul K]`: a 1 and a product on the scalars
* `F`: the round form
* `πr`: the robot's policy, a finite law of its action at each state
* `ν`: the joint law of the humans' joint action at each state
* `s`: the start state

The result is the finite law of the list `[s₁, s₂, …]` of the states after `s`. -/
def restLaw [One K] [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (s : St) : FinDist K (List St) :=
  F.restLawAux πr ν (F.rank s) s

/-- **A possible trajectory**: the states `rest` follow `s` in a play that ends in a terminal
state; every step is charged by the transition kernel at actions of the menus.  No policy is
mentioned.  In a formula, for `rest = [s₁, …, s_k]` and `s₀ = s`: `s_k` is terminal, no earlier
`s_j` is, and for each `j < k` there are a robot action `a_r` of the menu at `s_j` and a joint
action `a_H` of the humans' menus with `T(s_{j+1} | s_j, a_r, a_H) ≠ 0`.

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions
* `[Zero K]`: the scalars have a 0 (a charged state has weight other than 0)
* `F`: the round form

The result is a predicate on the start state `s` and the list `rest` of the following states. -/
def IsPlay [Zero K] (F : RoundForm n St Ar Ah K) : St → List St → Prop
  | s, [] => F.terminal s = true
  | s, s' :: rest => F.terminal s = false ∧
      (∃ ar ∈ F.robotMenu s, ∃ as, F.JointAction s as ∧ (F.trans s ar as).Charges s') ∧
      IsPlay F s' rest

/-- **The probability that a trajectory from `s` visits the set `t`** (at `s` or later), under
`πr` and `ν`: `E[1{∃ u, s_u ∈ t}]` under the law `F.restLaw πr ν s`, with `s₀ = s`.

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions
* `[Semiring K]`: the scalars form a semiring
* `F`: the round form
* `πr`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `t`: the set of states to visit, as its indicator
* `s`: the start state

The result is that probability, a scalar. -/
def reachProb [Semiring K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (t : St → Bool) (s : St) : K :=
  (F.restLaw πr ν s).expect fun rest => if (s :: rest).any t then (1 : K) else 0

/-- **The law of the first time at which a trajectory from `s` visits the set `t`**, under `πr`
and `ν`: `some u` if the `u`-th state is the first in `t` (`s` itself is the 0-th), `none` if no
state is.  In a formula: the image of `F.restLaw πr ν s` under `τ = min {u : s_u ∈ t}`.

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions
* `[One K]`, `[Mul K]`: a 1 and a product on the scalars
* `F`: the round form
* `πr`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `t`: the set of states to visit, as its indicator
* `s`: the start state

The result is the finite law of the first hitting time, on `Option ℕ`. -/
def hitLaw [One K] [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (t : St → Bool) (s : St) : FinDist K (Option ℕ) :=
  (F.restLaw πr ν s).map fun rest => (s :: rest).findIdx? t

end RoundForm

/-! ### Laws, sequences and profiles of values -/

/-- **the law of a value**: the image of the law `d` under the value `v`, as a measure on the
scalars.  Equal measures: the same total weight on every value.  In a formula: `v_* d`, with
weight `∑_{a : v(a) = y} d(a)` at each value `y`.

* `K`: the scalars, which are also the values
* `[Semiring K]`: the scalars form a semiring
* `α`: the outcomes
* `d`: the finite law of the outcomes
* `v`: the value of each outcome

The result is a finite measure on the scalars (`Meas K K`). -/
noncomputable def valueLaw [Semiring K] {α : Type} (d : FinDist K α) (v : α → K) : Meas K K :=
  (d.map v).toFinsupp

/-- **`ℓ'` arises from `ℓ` by moving a mass `p > 0` from a value `x` to a larger value `y`**:
the step in which "strictly increasing" is written for a dependence on a law.  In a formula:
`∃ μ, p > 0, x < y` with `ℓ = μ + p δ_x` and `ℓ' = μ + p δ_y`.

* `K`: the scalars, which are also the values
* `[Semiring K]`, `[LT K]`: a semiring with a strict order
* `ℓ`: the law before the move
* `ℓ'`: the law after it

The result is that proposition. -/
def RaisesLaw [Semiring K] [LT K] (ℓ ℓ' : Meas K K) : Prop :=
  ∃ (μ : Meas K K) (p x y : K), 0 < p ∧ x < y ∧
    ℓ = μ + Finsupp.single x p ∧ ℓ' = μ + Finsupp.single y p

/-- the distribution function of a measure on the scalars: the weight of the values up to `t`,
`F_ℓ(t) = ∑_{x ≤ t} ℓ(x)`.

* `K`: the scalars, which are also the values
* `[Semiring K]`, `[LinearOrder K]`: a semiring with a linear order
* `ℓ`: the finite measure on the values
* `t`: the threshold

The result is the scalar `F_ℓ(t)`. -/
noncomputable def cdf [Semiring K] [LinearOrder K] (ℓ : Meas K K) (t : K) : K :=
  ℓ.sum fun x w => if x ≤ t then w else 0

/-- **the two laws are within `δ`**, in the sense of the Lévy distance: the distribution
function of one lies between that of the other shifted by `δ` to either side and moved by `δ`
up or down.  Over the real numbers this distance gives the weak convergence of laws.  In a
formula: `∀ t, F_ℓ(t − δ) − δ ≤ F_ℓ'(t) ≤ F_ℓ(t + δ) + δ`.

* `K`: the scalars, which are also the values
* `[Ring K]`, `[LinearOrder K]`: a ring with a linear order
* `δ`: the tolerance
* `ℓ`, `ℓ'`: the two finite measures on the values

The result is that proposition. -/
def NearLaw [Ring K] [LinearOrder K] (δ : K) (ℓ ℓ' : Meas K K) : Prop :=
  ∀ t : K, cdf ℓ (t - δ) - δ ≤ cdf ℓ' t ∧ cdf ℓ' t ≤ cdf ℓ (t + δ) + δ

/-- **`ℓ'` dominates `ℓ` stochastically, and the two differ**: the two measures have the same
mass, the distribution function of `ℓ'` lies nowhere above that of `ℓ`, and `ℓ ≠ ℓ'`.  The step
in which "strictly increasing" is written for first-order stochastic dominance.  In a formula:
`ℓ(K) = ℓ'(K) ∧ ∀ t, F_ℓ'(t) ≤ F_ℓ(t) ∧ ℓ ≠ ℓ'`.

* `K`: the scalars, which are also the values
* `[Ring K]`, `[LinearOrder K]`: a ring with a linear order
* `ℓ`: the dominated law
* `ℓ'`: the dominating law

The result is that proposition. -/
def DominatesLaw [Ring K] [LinearOrder K] (ℓ ℓ' : Meas K K) : Prop :=
  Meas.mass ℓ = Meas.mass ℓ' ∧ (∀ t : K, cdf ℓ' t ≤ cdf ℓ t) ∧ ℓ ≠ ℓ'

/-- the two sequences have the same length and differ by less than `δ` entry by entry:
`|x_i − y_i| < δ` for every `i`.

* `K`: the scalars
* `[Ring K]`, `[LinearOrder K]`: a ring with a linear order (for the absolute value)
* `δ`: the tolerance
* `xs`, `ys`: the two sequences

The result is that proposition. -/
def NearList [Ring K] [LinearOrder K] (δ : K) (xs ys : List K) : Prop :=
  List.Forall₂ (fun x y => |x - y| < δ) xs ys

/-- the two profiles (multisets) can be listed so that they differ by less than `δ` entry by
entry: there are listings `xs` of `m` and `ys` of `m'` with `NearList δ xs ys`.

* `K`: the scalars
* `[Ring K]`, `[LinearOrder K]`: a ring with a linear order
* `δ`: the tolerance
* `m`, `m'`: the two multisets of values

The result is that proposition. -/
def NearProfile [Ring K] [LinearOrder K] (δ : K) (m m' : Multiset K) : Prop :=
  ∃ xs ys : List K, (xs : Multiset K) = m ∧ (ys : Multiset K) = m' ∧ NearList δ xs ys

/-! ### Time horizons (ruling 5) -/

section Horizon

/- `n`: the number of humans; `St₁ Ar₁ Ah₁ Γ₁` and `St₂ Ar₂ Ah₂ Γ₂`: the states, the robot's
actions, the humans' actions and the goal labels of the first and the second model. -/
variable {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **Both models have a time horizon, and the horizons agree at the pair of states** (ruling 5:
a product is considered only for components with the same time horizon).  In a formula:
`∃ T₁ T₂` horizons (`HasHorizon`: `T s` steps remain at `s`) of `M₁` and `M₂` with
`T₁(s₁) = T₂(s₂)`.

* `K`: the scalars
* `n`: the number of humans of both models
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: the states, robot's actions, humans' actions, goal labels of `M₁`
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of `M₂`
* `[Zero K]`: the scalars have a 0
* `M₁`, `M₂`: the two models of the Round domain
* `s₁`, `s₂`: a state of each

The result is that proposition. -/
def SameHorizon [Zero K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K)
    (s₁ : St₁) (s₂ : St₂) : Prop :=
  ∃ (T₁ : St₁ → ℕ) (T₂ : St₂ → ℕ), M₁.HasHorizon T₁ ∧ M₂.HasHorizon T₂ ∧ T₁ s₁ = T₂ s₂

/-- **The model is one-shot at the state**: it has a time horizon, and one step remains:
`∃ T` a horizon of `M` with `T(s) = 1`.

* `K`: the scalars
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: the states, robot's actions, humans' actions, goal labels
* `[Zero K]`: the scalars have a 0
* `M`: the model of the Round domain
* `s`: the state

The result is that proposition. -/
def OneShotAt [Zero K] (M : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (s : St₁) : Prop :=
  ∃ T : St₁ → ℕ, M.HasHorizon T ∧ T s = 1

/-- **The whole model is one-shot**: it has a time horizon, and at most one step remains at every
state: `∃ T` a horizon of `M` with `T(s) ≤ 1` for all `s`.

* `K`: the scalars
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: the states, robot's actions, humans' actions, goal labels
* `[Zero K]`: the scalars have a 0
* `M`: the model of the Round domain

The result is that proposition. -/
def OneShot [Zero K] (M : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) : Prop :=
  ∃ T : St₁ → ℕ, M.HasHorizon T ∧ ∀ s, T s ≤ 1

end Horizon

/-! ### A function on a named set of inputs -/

/-- **The realised pairs of `R` extend to a function `Φ` on the set `S` of inputs, and `Φ` has
the property `Q`.**  The alternative way of reading a dependence: an axiom about it is then a
statement about one function on a named set of inputs, not only about the inputs that models of
the domain realise.  In a formula: `∃ Φ : α → K, (∀ x v, R x v → x ∈ S ∧ Φ(x) = v) ∧ Q(Φ)`.

* `K`: the values
* `α`: the inputs
* `R`: the realised pairs: `R x v` says that the input `x` is realised with the value `v`
* `S`: the named set of inputs (not a signature here)
* `Q`: the property asked of the function

The result is that proposition. -/
def OnInputs {α : Type} (R : α → K → Prop) (S : Set α) (Q : (α → K) → Prop) : Prop :=
  ∃ Φ : α → K, (∀ x v, R x v → x ∈ S ∧ Φ x = v) ∧ Q Φ

end SafeAgents

namespace SafeAgents

/-- the discounted sum `∑_u γ^u x_u` of a sequence (indices from 0)

* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `γ`: the discount factor per step
* `xs`: the sequence `x₀, x₁, …`

The result is the scalar `∑_u γ^u x_u`. -/
def discSum {K : Type} [Semiring K] (γ : K) (xs : List K) : K :=
  (xs.mapIdx fun u x => γ ^ u * x).sum

end SafeAgents
