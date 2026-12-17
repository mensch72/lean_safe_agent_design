import SafeAgents.Power.Axioms.Realise

/-!
# The two-state models of the conflicts of (I7) under coverage

Step U2 of `notes/phase-a-ip-findings.md`, Section 7: the models `A`, `B` and `X` of Section 2.1
of that note. One human, one action for the robot and one for the human, two states `s` and `t`;
`s` moves to `t` surely and `t` is terminal; every believed behaviour is the point mass on the
one joint action, as in R1 (`succModel`). The goal labels are those of `TwoStateGoal`, with one
map of their sets for all models (`twoStateTarget`): `A` has the goal `{s, t}`, `B` the goals
`{s}` and `{t}`, `X` the goals `{s, t}` and `{t}` (`twoStateA`, `twoStateB`, `twoStateX`, all
instances of `twoStateModel`).

Each lies in the Round domain (`_wf`, `_adm`), is one-shot at `s` (`twoStateModel_oneShotAt`),
and from `s` the law of the next state is the point mass at `t` and the law of the trajectories
the point mass at `[t]`. In the product of two of them (`RoundModel.prod`, under
`RoundModel.prodPolicy`) the pair `(s, s)` moves surely to `(t, t)`, which is terminal; a pair
goal is attained where both of its goals are (`twoStateModel_prod_target`), so it is reached
from `(s, s)` with probability 1 if `(s, s)` or `(t, t)` lies in it, and 0 otherwise. The laws
are stated for the believed behaviour under a goal (`cond`), the one that (C1a), (C2a) and (C4a)
read; the scalars are any ordered semiring. Step U8 proves `ConflictI7Coverage`,
`ConflictI7CoverageArch` and `ConflictC3I7` with these lemmas.
-/

namespace SafeAgents

/-! ### The states, the goal labels and the models -/

/-- **The states of the two-state models**: the start state `s` and the terminal state `t`.

The result is the type of the two states; its constructors are below. -/
inductive TwoStateSt : Type
  /-- the state where the one step starts -/
  | s
  /-- the terminal state, to which `s` moves -/
  | t
  deriving DecidableEq

/-- **The goal labels of the two-state models**: the goals `{s}`, `{t}` and `{s, t}`, with the
sets of `twoStateTarget`.

The result is the type of the three labels; its constructors are below. -/
inductive TwoStateGoal : Type
  /-- the goal `{s}` -/
  | sOnly
  /-- the goal `{t}` -/
  | tOnly
  /-- the goal `{s, t}` of both states -/
  | both
  deriving DecidableEq

/-- **The set of states of each goal label**, one map for all two-state models: `sOnly` is
`{s}`, `tOnly` is `{t}`, `both` is `{s, t}`.

* `g`: the goal label
* `x`: the state

The result is `true` if `x` lies in the goal `g`. -/
def twoStateTarget (g : TwoStateGoal) (x : TwoStateSt) : Bool :=
  match g with
  | .sOnly => decide (x = .s)
  | .tOnly => decide (x = .t)
  | .both => true

/-- **The two-state model with the goal labels `goals`** (`notes/phase-a-ip-findings.md`,
Section 2.1): one human, the single action `()` for the robot and for the human; the state `s`
moves to `t` surely, `t` is terminal; the ranks are 1 and 0; every believed behaviour, under
each goal and without a goal, is the point mass on the joint action `[()]`, as in R1
(`succModel`); the human has the labels `goals`, with the sets of `twoStateTarget`; the weight is
the counting measure on the two states.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses
* `goals`: the goal labels of the human, in their order

The result is a model of the Round domain as a type, with one human. -/
def twoStateModel (K : Type) [One K] (goals : List TwoStateGoal) :
    RoundModel 1 TwoStateSt Unit Unit TwoStateGoal K where
  terminal x := match x with
    | .s => false
    | .t => true
  robotMenu _ := [()]
  humanMenu _ _ := [()]
  trans x _ _ := match x with
    | .s => FinDist.pure .t
    | .t => FinDist.zero
  rank x := match x with
    | .s => 1
    | .t => 0
  goals _ := goals
  target := twoStateTarget
  cond _ _ _ := FinDist.pure [()]
  joint _ := FinDist.pure [()]
  weight := countingWeight [.s, .t]

/-- **The model `A`** of Section 2.1: the two-state model with the one goal `{s, t}`.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses

The result is `twoStateModel K [both]`. -/
abbrev twoStateA (K : Type) [One K] : RoundModel 1 TwoStateSt Unit Unit TwoStateGoal K :=
  twoStateModel K [.both]

/-- **The model `B`** of Section 2.1: the two-state model with the goals `{s}` and `{t}`.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses

The result is `twoStateModel K [sOnly, tOnly]`. -/
abbrev twoStateB (K : Type) [One K] : RoundModel 1 TwoStateSt Unit Unit TwoStateGoal K :=
  twoStateModel K [.sOnly, .tOnly]

/-- **The model `X`** of Section 2.1: the two-state model with the goals `{s, t}` and `{t}`.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses

The result is `twoStateModel K [both, tOnly]`. -/
abbrev twoStateX (K : Type) [One K] : RoundModel 1 TwoStateSt Unit Unit TwoStateGoal K :=
  twoStateModel K [.both, .tOnly]

/-! ### The two-state models lie in the Round domain and are one-shot at `s` -/

/-- **The two-state model lies in the Round domain** if its goal labels are listed without
repetition and cover both states: the menus are `[()]`, the step from `s` is the point mass at
`t`, which lowers the rank from 1 to 0, every believed behaviour is a joint law, and coverage
(G1) is the hypothesis `hcov`.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `goals`: the goal labels of the human (implicit)
* `hnd`: no label is listed twice
* `hcov`: every state lies in the goal of some listed label

The result is `(twoStateModel K goals).WF`. -/
theorem twoStateModel_wf {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {goals : List TwoStateGoal} (hnd : goals.Nodup)
    (hcov : ∀ x, ∃ g ∈ goals, twoStateTarget g x = true) : (twoStateModel K goals).WF := by
  have hj : (twoStateModel K goals).toRoundForm.IsJoint fun _ => FinDist.pure [()] :=
    (twoStateModel K goals).toRoundForm.isJoint_pure_singleton (a := fun _ => ())
      fun _ _ => List.mem_singleton.2 rfl
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, ?_, ?_⟩,
    fun _ => hnd, fun _ _ _ => hj, hj, fun _ x => hcov x⟩
  · rintro (_ | _) hs ar _ as _
    · exact FinDist.isProb_pure _
    · exact absurd hs (by simp [twoStateModel])
  · rintro (_ | _) hs ar _ as _ y hy
    · obtain rfl := FinDist.Charges.of_pure hy
      simp [twoStateModel]
    · exact absurd hs (by simp [twoStateModel])

/-- **The robot's policy of the two-state models is a policy**: `unitPolicy` plays the one
action `()` of the menu surely.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `goals`: the goal labels of the human

The result is that `unitPolicy` is a policy on the robot's menus of `twoStateModel K goals`. -/
theorem twoStateModel_isPolicy {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (goals : List TwoStateGoal) :
    IsPolicy (twoStateModel K goals).robotMenu (unitPolicy (K := K)) :=
  unitPolicy_isPolicy _ fun _ => rfl

/-- **The two-state model with its robot's policy is an admissible pair of the Round domain**,
for goal labels listed without repetition that cover both states.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `goals`: the goal labels of the human (implicit)
* `hnd`: no label is listed twice
* `hcov`: every state lies in the goal of some listed label

The result is `Adm (roundDomain K) (twoStateModel K goals) unitPolicy`. -/
theorem twoStateModel_adm {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {goals : List TwoStateGoal} (hnd : goals.Nodup)
    (hcov : ∀ x, ∃ g ∈ goals, twoStateTarget g x = true) :
    Adm (roundDomain K) (twoStateModel K goals) unitPolicy :=
  ⟨twoStateModel_wf hnd hcov, twoStateModel_isPolicy goals⟩

/-- **The two-state model is one-shot at `s`**: the rank is a time horizon (`t` is terminal and
has 0 steps left, the step from `s` to `t` takes one), and one step remains at `s`.

* `K`: the scalars (implicit)
* `[Zero K]`, `[One K]`: the weights 0 and 1, of which "charged" and the point masses speak
* `goals`: the goal labels of the human

The result is `OneShotAt (twoStateModel K goals) s`. -/
theorem twoStateModel_oneShotAt {K : Type} [Zero K] [One K] (goals : List TwoStateGoal) :
    OneShotAt (twoStateModel K goals) .s := by
  refine ⟨(twoStateModel K goals).rank, ⟨fun x => ?_, fun x hs ar _ as _ y hy => ?_⟩, rfl⟩
  · cases x <;> simp [twoStateModel]
  · cases x
    · obtain rfl := FinDist.Charges.of_pure hy
      rfl
    · exact absurd hs (by simp [twoStateModel])

/-- **`A` lies in the Round domain.**

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring

The result is `(twoStateA K).WF`. -/
theorem twoStateA_wf (K : Type) [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    (twoStateA K).WF :=
  twoStateModel_wf (by decide) fun _ => ⟨.both, by simp, rfl⟩

/-- **`B` lies in the Round domain.**

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring

The result is `(twoStateB K).WF`. -/
theorem twoStateB_wf (K : Type) [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    (twoStateB K).WF :=
  twoStateModel_wf (by decide) fun x => by cases x <;> decide

/-- **`X` lies in the Round domain.**

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring

The result is `(twoStateX K).WF`. -/
theorem twoStateX_wf (K : Type) [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    (twoStateX K).WF :=
  twoStateModel_wf (by decide) fun _ => ⟨.both, by simp, rfl⟩

/-- **`A` with its robot's policy is an admissible pair of the Round domain.**

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring

The result is `Adm (roundDomain K) (twoStateA K) unitPolicy`. -/
theorem twoStateA_adm (K : Type) [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    Adm (roundDomain K) (twoStateA K) unitPolicy :=
  ⟨twoStateA_wf K, twoStateModel_isPolicy _⟩

/-- **`B` with its robot's policy is an admissible pair of the Round domain.**

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring

The result is `Adm (roundDomain K) (twoStateB K) unitPolicy`. -/
theorem twoStateB_adm (K : Type) [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    Adm (roundDomain K) (twoStateB K) unitPolicy :=
  ⟨twoStateB_wf K, twoStateModel_isPolicy _⟩

/-- **`X` with its robot's policy is an admissible pair of the Round domain.**

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring

The result is `Adm (roundDomain K) (twoStateX K) unitPolicy`. -/
theorem twoStateX_adm (K : Type) [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    Adm (roundDomain K) (twoStateX K) unitPolicy :=
  ⟨twoStateX_wf K, twoStateModel_isPolicy _⟩

/-- **A label is a goal of the human of the two-state model exactly if it is listed**; with
`decide` on the right this settles the membership that the axioms ask.

* `K`: the scalars (implicit)
* `[One K]`: the weight 1 of the point masses
* `goals`: the goal labels of the human (implicit)
* `h`: the human (implicit)
* `g`: the label (implicit)

The result is `g ∈ (twoStateModel K goals).goals h ↔ g ∈ goals`. -/
theorem twoStateModel_mem_goals {K : Type} [One K] {goals : List TwoStateGoal} {h : Fin 1}
    {g : TwoStateGoal} : g ∈ (twoStateModel K goals).goals h ↔ g ∈ goals :=
  Iff.rfl

/-! ### The laws from `s` -/

/-- **From `s` the next state is `t` surely**: under `unitPolicy` and the believed behaviour
under any goal, the law of the next state at `s` is the point mass at `t`.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals`: the goal labels of the human
* `h`: the human
* `g`: the goal label whose believed behaviour is used

The result is `(twoStateModel K goals).stepLaw unitPolicy (cond h g) s = FinDist.pure t`. -/
theorem twoStateModel_stepLaw {K : Type} [Semiring K] (goals : List TwoStateGoal) (h : Fin 1)
    (g : TwoStateGoal) :
    (twoStateModel K goals).stepLaw unitPolicy ((twoStateModel K goals).cond h g) .s =
      FinDist.pure .t := by
  ext1
  simp [RoundForm.stepLaw, twoStateModel, unitPolicy, FinDist.bind, FinDist.pure]

/-- **The law of the trajectories from `s` is the point mass at `[t]`**, under `unitPolicy` and
the believed behaviour under any goal.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals`: the goal labels of the human
* `h`: the human
* `g`: the goal label whose believed behaviour is used

The result is `(twoStateModel K goals).restLaw unitPolicy (cond h g) s = FinDist.pure [t]`. -/
theorem twoStateModel_restLaw {K : Type} [Semiring K] (goals : List TwoStateGoal) (h : Fin 1)
    (g : TwoStateGoal) :
    (twoStateModel K goals).restLaw unitPolicy ((twoStateModel K goals).cond h g) .s =
      FinDist.pure [.t] := by
  have hs : (twoStateModel K goals).terminal .s = false := rfl
  show (twoStateModel K goals).restLawAux unitPolicy _ 1 .s = _
  simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte, twoStateModel_stepLaw]
  ext1
  simp [FinDist.bind, FinDist.pure, FinDist.map]

/-- **The probability of reaching a set from `s`** is 1 if `s` or `t` lies in it, and 0
otherwise, under `unitPolicy` and the believed behaviour under any goal.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals`: the goal labels of the human
* `h`: the human
* `g`: the goal label whose believed behaviour is used
* `τ`: the set to reach, as its indicator

The result is `reachProb unitPolicy (cond h g) τ s = if τ s ∨ τ t then 1 else 0`. -/
theorem twoStateModel_reachProb {K : Type} [Semiring K] (goals : List TwoStateGoal) (h : Fin 1)
    (g : TwoStateGoal) (τ : TwoStateSt → Bool) :
    (twoStateModel K goals).reachProb unitPolicy ((twoStateModel K goals).cond h g) τ .s =
      if τ .s = true ∨ τ .t = true then 1 else 0 := by
  rw [RoundForm.reachProb, twoStateModel_restLaw]
  simp

/-- **The law of a value at the next state from `s`** is the point mass at its value at `t`, the
form in which (C4a) (`GACStep`) reads the law of the capability at the next state.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals`: the goal labels of the human
* `h`: the human
* `g`: the goal label whose believed behaviour is used
* `v`: the value of each state (in `GACStep`, the capability `C.val M πr h g`)

The result is `valueLaw (stepLaw unitPolicy (cond h g) s) v = Meas.pure (v t)`. -/
theorem twoStateModel_valueLaw {K : Type} [Semiring K] (goals : List TwoStateGoal) (h : Fin 1)
    (g : TwoStateGoal) (v : TwoStateSt → K) :
    valueLaw ((twoStateModel K goals).stepLaw unitPolicy ((twoStateModel K goals).cond h g) .s) v
      = Meas.pure (v .t) := by
  rw [twoStateModel_stepLaw, valueLaw]
  exact FinDist.toFinsupp_pure _

/-! ### Products of two two-state models at `(s, s)` -/

/-- **The product of the robot's policies is a policy** on the product's robot menus, which
offer the one pair `((), ())`.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `goals₁`, `goals₂`: the goal labels of the human in the two components

The result is that `prodPolicy unitPolicy unitPolicy` is a policy on the robot's menus of the
product of `twoStateModel K goals₁` and `twoStateModel K goals₂`. -/
theorem twoStateModel_prod_isPolicy {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (goals₁ goals₂ : List TwoStateGoal) :
    IsPolicy ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).robotMenu
      (RoundModel.prodPolicy (unitPolicy (K := K)) (unitPolicy (K := K))) := by
  intro x
  refine ⟨fun a _ => ?_, fun _ => (FinDist.isProb_pure _).prod (FinDist.isProb_pure _)⟩
  obtain ⟨⟨⟩, ⟨⟩⟩ := a
  exact List.pair_mem_product.2 ⟨List.mem_singleton.2 rfl, List.mem_singleton.2 rfl⟩

/-- **The product of two two-state models of the Round domain, with the product of the robot's
policies, is an admissible pair of the Round domain** (the model by `RoundModel.prod_wf`).

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `goals₁`, `goals₂`: the goal labels of the human in the two components (implicit)
* `h₁`, `h₂`: the two components lie in the Round domain (`WF`)

The result is `Adm (roundDomain K) P (prodPolicy unitPolicy unitPolicy)`, with `P` the product
of `twoStateModel K goals₁` and `twoStateModel K goals₂`. -/
theorem twoStateModel_prod_adm {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {goals₁ goals₂ : List TwoStateGoal} (h₁ : (twoStateModel K goals₁).WF)
    (h₂ : (twoStateModel K goals₂).WF) :
    Adm (roundDomain K) ((twoStateModel K goals₁).prod (twoStateModel K goals₂))
      (RoundModel.prodPolicy unitPolicy unitPolicy) :=
  ⟨RoundModel.prod_wf _ _ h₁ h₂, twoStateModel_prod_isPolicy goals₁ goals₂⟩

/-- **In the product, `(s, s)` is not terminal and `(t, t)` is.**

* `K`: the scalars (implicit)
* `[One K]`, `[Mul K]`: the point masses of the components and the products of weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components

The result is the conjunction `terminal (s, s) = false` and `terminal (t, t) = true` in the
product of `twoStateModel K goals₁` and `twoStateModel K goals₂`. -/
theorem twoStateModel_prod_terminal {K : Type} [One K] [Mul K]
    (goals₁ goals₂ : List TwoStateGoal) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).terminal (.s, .s) = false ∧
      ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).terminal (.t, .t) = true :=
  ⟨rfl, rfl⟩

/-- **A pair goal of the product is attained where both of its goals are.**

* `K`: the scalars (implicit)
* `[One K]`, `[Mul K]`: the point masses of the components and the products of weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components
* `g`: the pair of goal labels
* `x`: the pair of states

The result is `target g x = (twoStateTarget g.1 x.1 && twoStateTarget g.2 x.2)` in the product of
`twoStateModel K goals₁` and `twoStateModel K goals₂`. -/
theorem twoStateModel_prod_target {K : Type} [One K] [Mul K]
    (goals₁ goals₂ : List TwoStateGoal) (g : TwoStateGoal × TwoStateGoal)
    (x : TwoStateSt × TwoStateSt) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).target g x =
      (twoStateTarget g.1 x.1 && twoStateTarget g.2 x.2) :=
  rfl

/-- **A pair of labels is a goal of the human of the product exactly if each is listed in its
component**; with `decide` on the right this settles the membership that the axioms ask.

* `K`: the scalars (implicit)
* `[One K]`, `[Mul K]`: the point masses of the components and the products of weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components (implicit)
* `h`: the human (implicit)
* `g`: the pair of labels (implicit)

The result is `g ∈ P.goals h ↔ g.1 ∈ goals₁ ∧ g.2 ∈ goals₂`, with `P` the product of
`twoStateModel K goals₁` and `twoStateModel K goals₂`. -/
theorem twoStateModel_prod_mem_goals {K : Type} [One K] [Mul K]
    {goals₁ goals₂ : List TwoStateGoal} {h : Fin 1} {g : TwoStateGoal × TwoStateGoal} :
    g ∈ ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).goals h ↔
      g.1 ∈ goals₁ ∧ g.2 ∈ goals₂ :=
  List.pair_mem_product

/-- **From `(s, s)` the product moves to `(t, t)` surely**: under the product of the robot's
policies and the believed behaviour of the product under any pair goal (`prodJointLaw` of the
components'), the law of the next state at `(s, s)` is the point mass at `(t, t)`.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components
* `h`: the human
* `g`: the pair goal whose believed behaviour is used

The result is `P.stepLaw π (P.cond h g) (s, s) = FinDist.pure (t, t)`, with `P` the product
of `twoStateModel K goals₁` and `twoStateModel K goals₂` and
`π = prodPolicy unitPolicy unitPolicy`. -/
theorem twoStateModel_prod_stepLaw {K : Type} [Semiring K] (goals₁ goals₂ : List TwoStateGoal)
    (h : Fin 1) (g : TwoStateGoal × TwoStateGoal) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).stepLaw
        (RoundModel.prodPolicy unitPolicy unitPolicy)
        (((twoStateModel K goals₁).prod (twoStateModel K goals₂)).cond h g) (.s, .s) =
      FinDist.pure (.t, .t) := by
  ext1
  simp [RoundForm.stepLaw, RoundModel.prod, RoundModel.prodPolicy, RoundModel.prodJointLaw,
    FinDist.prod, twoStateModel, unitPolicy, FinDist.bind, FinDist.map, FinDist.pure]

/-- **The law of the trajectories of the product from `(s, s)` is the point mass at
`[(t, t)]`**, under the product of the robot's policies and the believed behaviour of the
product under any pair goal.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components
* `h`: the human
* `g`: the pair goal whose believed behaviour is used

The result is `P.restLaw π (P.cond h g) (s, s) = FinDist.pure [(t, t)]`, with `P` the product
of `twoStateModel K goals₁` and `twoStateModel K goals₂` and
`π = prodPolicy unitPolicy unitPolicy`. -/
theorem twoStateModel_prod_restLaw {K : Type} [Semiring K] (goals₁ goals₂ : List TwoStateGoal)
    (h : Fin 1) (g : TwoStateGoal × TwoStateGoal) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).restLaw
        (RoundModel.prodPolicy unitPolicy unitPolicy)
        (((twoStateModel K goals₁).prod (twoStateModel K goals₂)).cond h g) (.s, .s) =
      FinDist.pure [(.t, .t)] := by
  have hs := (twoStateModel_prod_terminal (K := K) goals₁ goals₂).1
  have ht := (twoStateModel_prod_terminal (K := K) goals₁ goals₂).2
  show RoundForm.restLawAux _ _ _ 2 (TwoStateSt.s, TwoStateSt.s) = _
  simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte,
    twoStateModel_prod_stepLaw]
  ext1
  simp [FinDist.bind, FinDist.pure, FinDist.map, ht]

/-- **The probability of reaching a set of pairs from `(s, s)`** is 1 if `(s, s)` or `(t, t)`
lies in it, and 0 otherwise, under the product of the robot's policies and the believed
behaviour of the product under any pair goal. With `twoStateModel_prod_target`: a pair goal is
reached surely if both of its goals contain `s` or both contain `t`, and never otherwise.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components
* `h`: the human
* `g`: the pair goal whose believed behaviour is used
* `τ`: the set of pairs to reach, as its indicator

The result is `P.reachProb π (P.cond h g) τ (s, s) = if τ (s, s) ∨ τ (t, t) then 1 else 0`,
with `P` the product of `twoStateModel K goals₁` and `twoStateModel K goals₂` and
`π = prodPolicy unitPolicy unitPolicy`. -/
theorem twoStateModel_prod_reachProb {K : Type} [Semiring K] (goals₁ goals₂ : List TwoStateGoal)
    (h : Fin 1) (g : TwoStateGoal × TwoStateGoal) (τ : TwoStateSt × TwoStateSt → Bool) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).reachProb
        (RoundModel.prodPolicy unitPolicy unitPolicy)
        (((twoStateModel K goals₁).prod (twoStateModel K goals₂)).cond h g) τ (.s, .s) =
      if τ (.s, .s) = true ∨ τ (.t, .t) = true then 1 else 0 := by
  rw [RoundForm.reachProb, twoStateModel_prod_restLaw]
  simp

/-- **The law of a value at the next state of the product from `(s, s)`** is the point mass at
its value at `(t, t)`, the form in which (C4a) (`GACStep`) reads the law of the capability at
the next state.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components
* `h`: the human
* `g`: the pair goal whose believed behaviour is used
* `v`: the value of each pair of states (in `GACStep`, the capability of the product)

The result is `valueLaw (P.stepLaw π (P.cond h g) (s, s)) v = Meas.pure (v (t, t))`, with `P`
the product of `twoStateModel K goals₁` and `twoStateModel K goals₂` and
`π = prodPolicy unitPolicy unitPolicy`. -/
theorem twoStateModel_prod_valueLaw {K : Type} [Semiring K] (goals₁ goals₂ : List TwoStateGoal)
    (h : Fin 1) (g : TwoStateGoal × TwoStateGoal) (v : TwoStateSt × TwoStateSt → K) :
    valueLaw (((twoStateModel K goals₁).prod (twoStateModel K goals₂)).stepLaw
        (RoundModel.prodPolicy unitPolicy unitPolicy)
        (((twoStateModel K goals₁).prod (twoStateModel K goals₂)).cond h g) (.s, .s)) v =
      Meas.pure (v (.t, .t)) := by
  rw [twoStateModel_prod_stepLaw, valueLaw]
  exact FinDist.toFinsupp_pure _

end SafeAgents
