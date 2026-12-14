import Trial.Power.Objects
import Trial.Power.Operations

/-!
# Trial: what the files of the axioms of part (e) share

Part (e) of plan task 2.1 states the axioms of the EMPO paper as predicates on the abstract
objects of `Trial/Power/Objects.lean`, every reading a predicate of its own (ruling 46).  This
file has what the predicates need besides the models (`RoundModel`), the objects
(`RoundGACObject` and the others) and the operations (`RoundModel.addGoal`, `addHuman`, `delay`,
`prod`, `prodPolicy`, `RoundForm.HasHorizon`).  Nothing here is a metric.

## What is here

* `RoundDomain`, `roundDomain`, `SubDomain`, `Adm`: a domain, and the pairs of a model and a
  policy of the robot over which every axiom quantifies; `GenDomain`, a domain on the general
  layer (moved here from `Parallel.lean` on 14 December 2026, for `Weighted.lean`);
* `RoundForm.restLaw`, `RoundForm.IsPlay`, `RoundForm.reachProb`: the law of the trajectories from a
  state, the possible trajectories, and the probability that a set of states is reached;
* `valueLaw`, `RaisesLaw`, `cdf`, `NearLaw`, `NearList`, `NearProfile`: the law of a value, and
  the relations between laws, sequences and profiles of values in which "strictly increasing" and
  "continuous" are written;
* `RoundForm.hitLaw`: the law of the first time at which a set of states is visited;
* `DominatesLaw`: first-order stochastic dominance, for a reading of "strictly increasing";
* `SameHorizon`, `OneShotAt`, `OneShot`: the hypotheses on time horizons of the axioms about
  products (ruling 5);
* `OnInputs`: the alternative way of reading a dependence, as one function on a named set of
  inputs in place of the pairs of inputs and values that models of the domain realise.

## Conventions of the files of the axioms

* Every predicate is stated over a linearly ordered field `K`; continuity is written with ε and
  δ.  Logarithms and real powers occur only over ℝ (`FirstTheorems.lean`, `Findings.lean`).
* An axiom with one reading keeps the bare name (`AxiomC3`); an axiom with two or more readings
  has only lettered predicates (`AxiomC4a`, `AxiomC4b`), none of them a default.  Statements
  compiled beside an axiom that are not readings of it keep codes of their own ((C3w), (CM),
  (I6d), (I7o), (P5d), (P8o), (T8b), (L2b), (L5b)); corrected forms carry a suffix ((I7-S) is
  `AxiomI7S`).  The suffix `On` marks the reading with `OnInputs`.
* Each level has one relation that says what the models of the domain realise: `GACStep`,
  `IPAt`, `PPAt`, `TPAt`, `LPAt`.  "The value depends only on the input" is read as: two
  realised pairs with equal inputs have equal values (pooled over all models of the domain).
* The objects of the Round domain take no discount rule.  On the general layer the rule is a
  part of each object (ruling 57, applied on 14 December 2026; `notes/model-design.md`, Section
  8.1a): the statements read the object's `rule` where they read a rule.
-/

namespace SafeAgents

/-! ### Domains and admissible pairs -/

/-- **A domain**: a class of models of the type `RoundModel`, for all numbers of humans and all
types of states, actions and labels.  The binders are strict-implicit, so that `𝒟 M` can be
written and `𝒟` can be passed on as it is. -/
abbrev RoundDomain (K : Type) : Type 1 :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄, RoundModel n St Ar Ah Γ K → Prop

/-- **The Round domain as a type**: the models that satisfy the laws `RoundModel.WF`, among them
coverage (G1). -/
def roundDomain (K : Type) [Semiring K] [PartialOrder K] : RoundDomain K :=
  fun _ _ _ _ _ M => M.WF

variable {K : Type}

/-- the domain `𝒟` is a part of the domain `𝒟'` -/
def SubDomain (𝒟 𝒟' : RoundDomain K) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄ (M : RoundModel n St Ar Ah Γ K), 𝒟 M → 𝒟' M

/-- **A domain on the general layer**: a class of triples of a world model, a record whose goal
sets are over the labels (aims are labels, as for listed goals) and a profile, for all
signatures, labels and states.  The binders are strict-implicit, as in `RoundDomain`. -/
abbrev GenDomain (K : Type) : Type 1 :=
  ∀ ⦃S : GameSig⦄ ⦃Γ X : Type⦄, WorldModel S X K → HumanModel S (GoalSet Γ Γ X K) Γ X K →
    Profile S K → Prop

/-- **An admissible pair**: a model of the domain and a policy of its robot.  The axioms of the
EMPO paper quantify over all goals and all policies; here the believed behaviour of the humans
is part of the model (`cond` and `joint`, rulings 4, 22 and 26), and the robot's policy is the
parameter (plan decision 13). -/
def Adm [Semiring K] [PartialOrder K] (𝒟 : RoundDomain K) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) : Prop :=
  𝒟 M ∧ IsPolicy M.robotMenu πr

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
