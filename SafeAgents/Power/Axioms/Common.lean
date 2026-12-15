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

variable {K : Type}

/-! ### Trajectories -/

namespace RoundForm

variable {n : ℕ} {St Ar Ah : Type}

/-- the law of the states that follow `s`, for at most `k` further steps -/
def restLawAux [One K] [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) : ℕ → St → FinDist K (List St)
  | 0, _ => FinDist.pure []
  | k + 1, s =>
    if F.terminal s then FinDist.pure []
    else (F.stepLaw πr ν s).bind fun s' => (restLawAux F πr ν k s').map fun rest => s' :: rest

/-- **The law of the trajectories from `s`** under the robot's policy `πr` and the joint law
`ν` of the humans: the law of the list of the states that follow `s`, up to a terminal state.
The rank of `s` bounds the number of steps. -/
def restLaw [One K] [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (s : St) : FinDist K (List St) :=
  F.restLawAux πr ν (F.rank s) s

/-- **A possible trajectory**: the states `rest` follow `s` in a play that ends in a terminal
state; every step is charged by the transition kernel at actions of the menus.  No policy is
mentioned. -/
def IsPlay [Zero K] (F : RoundForm n St Ar Ah K) : St → List St → Prop
  | s, [] => F.terminal s = true
  | s, s' :: rest => F.terminal s = false ∧
      (∃ ar ∈ F.robotMenu s, ∃ as, F.JointAction s as ∧ (F.trans s ar as).Charges s') ∧
      IsPlay F s' rest

/-- **The probability that a trajectory from `s` visits the set `t`** (at `s` or later), under
`πr` and `ν`. -/
def reachProb [Semiring K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (t : St → Bool) (s : St) : K :=
  (F.restLaw πr ν s).expect fun rest => if (s :: rest).any t then (1 : K) else 0

/-- **The law of the first time at which a trajectory from `s` visits the set `t`**, under `πr`
and `ν`: `some u` if the `u`-th state is the first in `t` (`s` itself is the 0-th), `none` if no
state is. -/
def hitLaw [One K] [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (t : St → Bool) (s : St) : FinDist K (Option ℕ) :=
  (F.restLaw πr ν s).map fun rest => (s :: rest).findIdx? t

end RoundForm

/-! ### Laws, sequences and profiles of values -/

/-- **the law of a value**: the image of the law `d` under the value `v`, as a measure on the
scalars.  Equal measures: the same total weight on every value. -/
noncomputable def valueLaw [Semiring K] {α : Type} (d : FinDist K α) (v : α → K) : Meas K K :=
  (d.map v).toFinsupp

/-- **`ℓ'` arises from `ℓ` by moving a mass `p > 0` from a value `x` to a larger value `y`**:
the step in which "strictly increasing" is written for a dependence on a law. -/
def RaisesLaw [Semiring K] [LT K] (ℓ ℓ' : Meas K K) : Prop :=
  ∃ (μ : Meas K K) (p x y : K), 0 < p ∧ x < y ∧
    ℓ = μ + Finsupp.single x p ∧ ℓ' = μ + Finsupp.single y p

/-- the distribution function of a measure on the scalars: the weight of the values up to `t` -/
noncomputable def cdf [Semiring K] [LinearOrder K] (ℓ : Meas K K) (t : K) : K :=
  ℓ.sum fun x w => if x ≤ t then w else 0

/-- **the two laws are within `δ`**, in the sense of the Lévy distance: the distribution
function of one lies between that of the other shifted by `δ` to either side and moved by `δ`
up or down.  Over the real numbers this distance gives the weak convergence of laws. -/
def NearLaw [Ring K] [LinearOrder K] (δ : K) (ℓ ℓ' : Meas K K) : Prop :=
  ∀ t : K, cdf ℓ (t - δ) - δ ≤ cdf ℓ' t ∧ cdf ℓ' t ≤ cdf ℓ (t + δ) + δ

/-- **`ℓ'` dominates `ℓ` stochastically, and the two differ**: the two measures have the same
mass, the distribution function of `ℓ'` lies nowhere above that of `ℓ`, and `ℓ ≠ ℓ'`.  The step
in which "strictly increasing" is written for first-order stochastic dominance. -/
def DominatesLaw [Ring K] [LinearOrder K] (ℓ ℓ' : Meas K K) : Prop :=
  Meas.mass ℓ = Meas.mass ℓ' ∧ (∀ t : K, cdf ℓ' t ≤ cdf ℓ t) ∧ ℓ ≠ ℓ'

/-- the two sequences have the same length and differ by less than `δ` entry by entry -/
def NearList [Ring K] [LinearOrder K] (δ : K) (xs ys : List K) : Prop :=
  List.Forall₂ (fun x y => |x - y| < δ) xs ys

/-- the two profiles (multisets) can be listed so that they differ by less than `δ` entry by
entry -/
def NearProfile [Ring K] [LinearOrder K] (δ : K) (m m' : Multiset K) : Prop :=
  ∃ xs ys : List K, (xs : Multiset K) = m ∧ (ys : Multiset K) = m' ∧ NearList δ xs ys

/-! ### Time horizons (ruling 5) -/

section Horizon

variable {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **Both models have a time horizon, and the horizons agree at the pair of states** (ruling 5:
a product is considered only for components with the same time horizon). -/
def SameHorizon [Zero K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K)
    (s₁ : St₁) (s₂ : St₂) : Prop :=
  ∃ (T₁ : St₁ → ℕ) (T₂ : St₂ → ℕ), M₁.HasHorizon T₁ ∧ M₂.HasHorizon T₂ ∧ T₁ s₁ = T₂ s₂

/-- **The model is one-shot at the state**: it has a time horizon, and one step remains. -/
def OneShotAt [Zero K] (M : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (s : St₁) : Prop :=
  ∃ T : St₁ → ℕ, M.HasHorizon T ∧ T s = 1

/-- **The whole model is one-shot**: it has a time horizon, and at most one step remains at every
state. -/
def OneShot [Zero K] (M : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) : Prop :=
  ∃ T : St₁ → ℕ, M.HasHorizon T ∧ ∀ s, T s ≤ 1

end Horizon

/-! ### A function on a named set of inputs -/

/-- **The realised pairs of `R` extend to a function `Φ` on the set `S` of inputs, and `Φ` has
the property `Q`.**  The alternative way of reading a dependence: an axiom about it is then a
statement about one function on a named set of inputs, not only about the inputs that models of
the domain realise. -/
def OnInputs {α : Type} (R : α → K → Prop) (S : Set α) (Q : (α → K) → Prop) : Prop :=
  ∃ Φ : α → K, (∀ x v, R x v → x ∈ S ∧ Φ x = v) ∧ Q Φ

end SafeAgents

namespace SafeAgents

/-- the discounted sum `∑_u γ^u x_u` of a sequence -/
def discSum {K : Type} [Semiring K] (γ : K) (xs : List K) : K :=
  (xs.mapIdx fun u x => γ ^ u * x).sum

end SafeAgents
