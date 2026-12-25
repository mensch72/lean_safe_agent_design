import SafeAgents.Power.Axioms.Bases
import Trial.Power.PolicyModelSwitch

/-!
# The change to a harmful policy, with a probability per unit of time (trial; plan task 3.6)

The switching basis of rulings 63, 69 (d) and 74 (c): the AI players follow one policy model and,
at most once and for good, change to an alternative (a reference policy, or the adversary of the
aim), with a given probability per unit of time.  Whether the change has happened is part of the
state **of the computation of capability**; the path law of the aggregate is that of `path` (the
planned basis of L, ruling 63 (b)).  So the flag is an index of the capability components and not
a component of the states of the form: each aim `g` has the component `(false, g)`, its
capability while the change has not happened, and `(true, g)`, its capability afterwards.

* `SwitchWeights`, `SwitchWeights.Splits`: for each aim and move, the weights of the continuation
  without and with a change during the move; they add up to the weight of the continuation.
* `SwitchWeights.perTime`: the weights for a change with a rate per unit of time, drawn jointly
  with the wait (ruling 75): the weight of "no change" is the discount weight at the sum of the
  two rates (`Discount.both`); `SwitchWeights.perTime_splits`.
* `switchStaged`, `switchValue`: the joint backward induction with the flag.  Before the change
  the model `planned g` acts, afterwards `alt g`; the power at a state of the path reads the
  components `(false, g)`.
* `switchStaged_existsUnique`: the induction has exactly one solution (question D10).

In `Trial/Power/PolicyModelChangeLaws.lean`:

* `switchValue_after`: after the change a component is the capability under the alternative: the
  change happens at most once and for good.
* `switchValue_never`: with probability 0 of a change the basis is the one without a change.

In `Trial/Power/PolicyModelChangeBinding.lean`:

* `bindingGainsNothing_change`: the candidate theorem, for models before and after the change
  that read the capability components only.
* `switchValue_adversary_le`: if the model before the change reads no metric, the adversary of the
  aim gives the least capability among all alternatives; `switchValue_adversary_le_planned`: a
  possible change to the adversary never raises capability.

`Trial/Power/PolicyModelFlagForm.lean` compares this recursion with a form whose states carry the
flag.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-! ### The weights of a change during a move -/

/-- The **weights of a change** during a move, for each aim: how much the capability component
after the move counts if the change does not happen during the move (`stay`), and if it does
(`leave`).

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `Γ`: the aims

The result is a structure. -/
structure SwitchWeights (S : GameSig) (X K Γ : Type) where
  /-- the weight of the continuation without a change during the move

  * `S`, `X`, `K`, `Γ`: as in `SwitchWeights`
  * `self`: the weights -/
  stay : Γ → Move S X → K
  /-- the weight of the continuation with a change during the move

  * `S`, `X`, `K`, `Γ`: as in `SwitchWeights`
  * `self`: the weights -/
  leave : Γ → Move S X → K

/-- The two weights of a change **split the weight of the continuation**: together they are the
weight `J.κ` with which the component after the move counts when no change is modelled.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `[Add K]`: weights are added
* `w`: the weights of the change
* `J`: the data of the joint recursion

The result is the proposition `w.stay g m + w.leave g m = J.κ g m` for all `g` and `m`. -/
def SwitchWeights.Splits [Add K] (w : SwitchWeights S X K Γ) (J : JointData S X K Γ) : Prop :=
  ∀ g m, w.stay g m + w.leave g m = J.κ g m

/-- Two rates at once: the pair of the **sum of the rates** and the product of the factor
functions.  Its weight of a law of the waiting time `T` stands for `E[e^(−(ω + λ) T)]`.

* `K`: the scalars
* `[Add K]`, `[Mul K]`: rates are added, factors multiplied
* `d`: the rate `ω` with its factor function
* `sw`: the rate `λ` with its factor function

The result is the pair of the two rates together. -/
def Discount.both [Add K] [Mul K] (d sw : Discount K) : Discount K :=
  ⟨d.rate + sw.rate, fun t => d.factor t * sw.factor t⟩

/-- The weights of a change that happens **with a rate per unit of time**, drawn jointly with the
wait (ruling 75).  With the discount rate `ω` of the aim, the rate `λ` of the change and the wait
`T` of the move, "no change" has the weight `E[e^(−(ω + λ) T)]` and "a change" the rest of
`E[e^(−ω T)]`, both times `miss g m` (0 if the move reaches the goal, else 1).  A move without a
wait carries no change.

* `S`, `X`, `K`: the signature, states and scalars
* `Γ`: the aims
* `[Field K]`: the scalars form a field
* `G`: the event game form (it gives the laws of the waiting times)
* `d`: for each aim, its discount rate with the factor function
* `sw`: the rate of the change per unit of time with its factor function
* `miss`: whether the component of the aim goes on after the move, as a scalar

The result is the pair of weights. -/
def SwitchWeights.perTime [Field K] (G : EventGameForm S X K) (d : Γ → Discount K)
    (sw : Discount K) (miss : Γ → Move S X → K) : SwitchWeights S X K Γ where
  stay g m := ((d g).both sw).weight (G.hold m) * miss g m
  leave g m := ((d g).weight (G.hold m) - ((d g).both sw).weight (G.hold m)) * miss g m

/-- The weights of a change with a rate per unit of time split the discount weight of the move.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `[Field K]`: the scalars form a field
* `G`: the event game form
* `J`: the data of the joint recursion
* `d`: for each aim, its discount rate with the factor function
* `sw`: the rate of the change per unit of time with its factor function
* `miss`: whether the component of the aim goes on after the move, as a scalar
* `h`: the weight of the continuation is the discount weight of the move times `miss`

The result is `(SwitchWeights.perTime G d sw miss).Splits J`. -/
theorem SwitchWeights.perTime_splits [Field K] (G : EventGameForm S X K) (J : JointData S X K Γ)
    (d : Γ → Discount K) (sw : Discount K) (miss : Γ → Move S X → K)
    (h : ∀ g m, J.κ g m = (d g).weight (G.hold m) * miss g m) :
    (SwitchWeights.perTime G d sw miss).Splits J := fun g m => by
  show ((d g).both sw).weight (G.hold m) * miss g m
    + ((d g).weight (G.hold m) - ((d g).both sw).weight (G.hold m)) * miss g m = J.κ g m
  rw [h g m, ← add_mul, add_sub_cancel]

/-! ### The joint backward induction with the flag -/

/-- What a policy model sees with the flag `b`: the capability components with this flag, and the
aggregate.

* `K`, `Γ`: the scalars and the aims
* `b`: whether the change has happened
* `v`: a value of the recursion with the flag

The result is the pair of the components `(b, g)` and the aggregate. -/
def atFlag (b : Bool) (v : (Bool × Γ → K) × K) : (Γ → K) × K := (fun g => v.1 (b, g), v.2)

/-- A policy model that reads the values with the flag `b`.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `b`: whether the change has happened
* `p`: the policy model, on values without a flag

The result is the policy model `fun e y q => p e y fun a => atFlag b (q a)`. -/
def PolicyModel.atFlag (b : Bool) (p : PolicyModel S X K ((Γ → K) × K)) :
    PolicyModel S X K ((Bool × Γ → K) × K) := fun e y q => p e y fun a => SafeAgents.atFlag b (q a)

/-- The policy models of the components with the flag: before the change `planned g`, afterwards
`alt g`.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `planned`, `alt`: for each aim, the policy models before and after the change

The result is the function from pairs of the flag and an aim to policy models. -/
def switchEval (planned alt : Γ → PolicyModel S X K ((Γ → K) × K)) :
    Bool × Γ → PolicyModel S X K ((Bool × Γ → K) × K)
  | (true, g) => (alt g).atFlag true
  | (false, g) => (planned g).atFlag false

/-- The data of the joint recursion with the flag as an index of the capability components.  The
per-state term of the aggregate reads the components `(false, g)`: at a state of the path the
change has not happened.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `J`: the data of the joint recursion

The result is the data with the aims `Bool × Γ`. -/
def JointData.flagged (J : JointData S X K Γ) : JointData S X K (Bool × Γ) where
  ai := J.ai
  cm p := J.cm p.2
  κ p := J.κ p.2
  cont p := J.cont p.2
  σ p := J.σ p.2
  F x c := J.F x fun g => c (false, g)
  κ₀ := J.κ₀
  σ₀ := J.σ₀

/-- The weighted capability components after a move.  After the change the component goes on as
without a flag; before it, it goes on with `stay` as unchanged and with `leave` as changed.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `[Semiring K]`: weights are added and multiplied
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `m`: the move
* `v`: the value at the landing state

The result is the function from pairs of the flag and an aim to scalars. -/
def switchNext [Semiring K] (J : JointData S X K Γ) (w : SwitchWeights S X K Γ) (m : Move S X)
    (v : (Bool × Γ → K) × K) : Bool × Γ → K
  | (true, g) => J.κ g m * v.1 (true, g)
  | (false, g) => w.stay g m * v.1 (false, g) + w.leave g m * v.1 (true, g)

/-- The **joint backward induction under the switching basis**: values are the capability
components with the flag and the aggregate.  Draw and action stage are those of `jointStaged` for
the components with the flag; `path` sees the components before the change.  Only the landing
stage differs: a component before the change goes on as `switchNext` says.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`: weights are added and multiplied
* `G`: the event game form
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `planned`, `alt`: for each aim, the policy models before and after the change, under which its
  capability is evaluated
* `path`: the policy model that generates the path law

The result is a staged recursion with values in `(Bool × Γ → K) × K` at all three stages. -/
def switchStaged [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (w : SwitchWeights S X K Γ) (planned alt : Γ → PolicyModel S X K ((Γ → K) × K))
    (path : PolicyModel S X K ((Γ → K) × K)) :
    Staged G ((Bool × Γ → K) × K) ((Bool × Γ → K) × K) ((Bool × Γ → K) × K) where
  draw := (jointStaged G J.flagged (switchEval planned alt) (path.atFlag false)).draw
  act := (jointStaged G J.flagged (switchEval planned alt) (path.atFlag false)).act
  land x e y a v :=
    (fun p => (G.land e y a).expect fun x' =>
        J.cm p.2 ⟨x, e, y, a, x'⟩ + switchNext J w ⟨x, e, y, a, x'⟩ (v x') p,
      (G.land e y a).expect fun x' => J.κ₀ ⟨x, e, y, a, x'⟩ * (v x').2)

/-- The **value of the joint backward induction under the switching basis**.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`: weights are added and multiplied
* `G`: the event game form
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `planned`, `alt`: for each aim, the policy models before and after the change
* `path`: the policy model that generates the path law

The result is the function from states to the components with the flag and the aggregate. -/
def switchValue [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (w : SwitchWeights S X K Γ) (planned alt : Γ → PolicyModel S X K ((Γ → K) × K))
    (path : PolicyModel S X K ((Γ → K) × K)) : X → (Bool × Γ → K) × K :=
  (switchStaged G J w planned alt path).value fun _ => (fun _ => 0, 0)

/-- A policy model that reads the values with a flag obeys the laws of a policy model.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `p`: the policy model
* `b`: whether the change has happened
* `hp`: `p` obeys the laws of a policy model on `G`

The result is `(p.atFlag b).IsModel G`. -/
theorem PolicyModel.atFlag_isModel [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    {p : PolicyModel S X K ((Γ → K) × K)} (b : Bool) (hp : p.IsModel G) :
    (p.atFlag b).IsModel G where
  onMenu e y _ a h := hp.onMenu e y _ a h
  reads e y _ _ h := hp.reads e y _ _ fun a ha => congrArg (SafeAgents.atFlag b) (h a ha)
  prob x d hd hne _ := hp.prob x d hd hne _

/-- The policy models of the components with the flag obey the laws of a policy model.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `planned`, `alt`: for each aim, the policy models before and after the change
* `hpl`, `ha`: they obey the laws of a policy model on `G`
* `p`: the flag and the aim

The result is `(switchEval planned alt p).IsModel G`. -/
theorem switchEval_isModel [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    {planned alt : Γ → PolicyModel S X K ((Γ → K) × K)} (hpl : ∀ g, (planned g).IsModel G)
    (ha : ∀ g, (alt g).IsModel G) : ∀ p, (switchEval planned alt p).IsModel G
  | (true, g) => PolicyModel.atFlag_isModel true (ha g)
  | (false, g) => PolicyModel.atFlag_isModel false (hpl g)

/-- The recursion under the switching basis is **local** when the policy models obey their laws
and the behaviour of the other players is on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `planned`, `alt`, `path`: the policy models before and after the change and for the path law
* `hpl`, `ha`, `hp`: they obey the laws of a policy model on `G`
* `hσ`, `hσ₀`: the behaviours of the other players are on the menu

The result is `(switchStaged G J w planned alt path).Local`. -/
theorem switchStaged_local [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (J : JointData S X K Γ) (w : SwitchWeights S X K Γ)
    {planned alt : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path : PolicyModel S X K ((Γ → K) × K)} (hpl : ∀ g, (planned g).IsModel G)
    (ha : ∀ g, (alt g).IsModel G) (hp : path.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) : (switchStaged G J w planned alt path).Local where
  draw := (jointStaged_local G J.flagged (switchEval_isModel hpl ha)
    (PolicyModel.atFlag_isModel false hp) (fun p => hσ p.2) hσ₀).draw
  act := (jointStaged_local G J.flagged (switchEval_isModel hpl ha)
    (PolicyModel.atFlag_isModel false hp) (fun p => hσ p.2) hσ₀).act
  land x e y a v v' h := by
    simp only [switchStaged]
    rw [Prod.mk.injEq]
    exact ⟨funext fun p => expect_congr_charges _ _ _ fun x' hx' => by rw [h x' hx'],
      expect_congr_charges _ _ _ fun x' hx' => by rw [h x' hx']⟩

/-- **One backward induction, one solution** under the switching basis (question D10): the
equations of the recursion have exactly one solution, `switchValue`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `hG`: every move lowers the rank
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `planned`, `alt`, `path`: the policy models before and after the change and for the path law
* `hpl`, `ha`, `hp`: they obey the laws of a policy model on `G`
* `hσ`, `hσ₀`: the behaviours of the other players are on the menu

The result: exactly one `v` obeys `v x = (switchStaged G J w planned alt path).step x v` for all
states `x`. -/
theorem switchStaged_existsUnique [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (J : JointData S X K Γ) (w : SwitchWeights S X K Γ)
    {planned alt : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path : PolicyModel S X K ((Γ → K) × K)} (hpl : ∀ g, (planned g).IsModel G)
    (ha : ∀ g, (alt g).IsModel G) (hp : path.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) :
    ∃! v : X → (Bool × Γ → K) × K, ∀ x, v x = (switchStaged G J w planned alt path).step x v :=
  ExistsUnique.intro (switchValue G J w planned alt path)
    (fun x => Staged.value_eq hG (switchStaged_local G J w hpl ha hp hσ hσ₀) _ x)
    fun v hv => Staged.value_unique hG (switchStaged_local G J w hpl ha hp hσ hσ₀) _ v hv

end SafeAgents
