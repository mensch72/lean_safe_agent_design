import Trial.Power.PolicyModel

/-!
# The joint backward induction under two policy models (trial; plan task 3.6)

Power evaluated under a policy model of the AI players that may read the metrics, computed by
one backward induction (decision 13).  The two parameters are kept apart:

* `eval`: the policy model under which power is evaluated (one model for each aim, so that an
  adversary of one aim is an instance);
* `path`: the policy model that generates the law of the path along which the aggregate is
  taken.

The value at a state is the pair of the capability components (one for each aim) and the
aggregate.  The aggregate stage is the linear one (the case ρ = 1 of the paper: the per-state
term plus the weighted mean of the aggregate after the move).

* `JointData`: the data of the recursion that are not policy models of the AI players.
* `jointStaged`, `jointValue`: the recursion as a staged recursion of the core, and its value.
* `jointStaged_local`: the recursion is local when the models obey their laws.
* `jointValue_eq`, `jointStaged_existsUnique`: the value solves the equations of the backward
  induction, and it is their only solution (question D10): since a policy model is a function
  (a decision rule with its tie rule), no choice is left open.

The form follows the shape test (S5) of `Trial/Power/Shape.lean`, whose action stage has one
rule in both places; here the two places take two parameters.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-- The **data of the joint backward induction** that are not policy models of the AI players:
who the AI players are, the linear recursion of each capability component, the behaviour of the
other players, and the aggregate.

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `Γ`: the aims (the index of the capability components, for instance pairs of a human and a
  goal)

The result is a structure. -/
structure JointData (S : GameSig) (X K Γ : Type) where
  /-- the movers that are AI players: at their moves the two policy models act

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  ai : S.M → Bool
  /-- the term that a move adds to the capability component of an aim (for a reach goal: the
  weight of the move if the move reaches the goal)

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  cm : Γ → Move S X → K
  /-- the weight with which the capability component of an aim after the move enters (for a
  reach goal: the weight of the move if the move does not reach the goal)

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  κ : Γ → Move S X → K
  /-- the capability component of an aim at a terminal state

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  cont : Γ → X → K
  /-- the behaviour of the players that are not AI players under which the capability
  component of an aim is evaluated (the human pursues the goal of the aim)

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  σ : Γ → StatePolicy S X K
  /-- the per-state term of the aggregate, from the state and its capability components

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  F : X → (Γ → K) → K
  /-- the weight with which the aggregate after a move enters (the discount of the AI player)

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  κ₀ : Move S X → K
  /-- the behaviour of the players that are not AI players that generates the law of the path
  (the believed average behaviour)

  * `S`, `X`, `K`, `Γ`: as in `JointData`
  * `self`: the data -/
  σ₀ : StatePolicy S X K

/-- The capability components at a state from the values of its draws: the terminal value plus
the mean over the draws.  A device of `jointStaged`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `J`: the data of the joint recursion
* `x`: the state
* `qd`: the values of the draws
* `g`: the aim

The result is the capability component of `g` at `x`. -/
def jointCap [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ) (x : X)
    (qd : S.E → X → (Γ → K) × K) (g : Γ) : K :=
  (if G.isTerminal x then J.cont g x else 0) + (G.pre x).expect fun p => (qd p.1 p.2).1 g

/-- The **joint backward induction under two policy models**, as a staged recursion of the
core.  Values are pairs of the capability components and the aggregate.

* Draw stage: the capability components are `jointCap`; the aggregate is the per-state term
  `J.F x` of these components plus the mean of the aggregate over the draws.
* Action stage at a move of an AI player: the capability component of the aim `g` is the mean
  of the components of the actions under `eval g`, the aggregate is the mean of the aggregates
  of the actions under `path`; both models read the values of all actions.  At a move of
  another player: the means under `J.σ g` and `J.σ₀`.
* Landing stage: for the capability components the linear form `cm + κ · component`, for the
  aggregate the weight `κ₀` times the aggregate of the landing state, averaged over the landing
  states.

With `eval g = path` for all `g` power is evaluated under the planned policy (the paper's
form); with `eval g` a state policy, under a policy that does not depend on the metrics.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `J`: the data of the joint recursion
* `eval`: for each aim, the policy model of the AI players under which its capability component
  is evaluated
* `path`: the policy model of the AI players that generates the law of the path

The result is a staged recursion with values in `(Γ → K) × K` at all three stages. -/
def jointStaged [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (eval : Γ → PolicyModel S X K ((Γ → K) × K)) (path : PolicyModel S X K ((Γ → K) × K)) :
    Staged G ((Γ → K) × K) ((Γ → K) × K) ((Γ → K) × K) where
  draw x qd :=
    (jointCap G J x qd, J.F x (jointCap G J x qd) + (G.pre x).expect fun p => (qd p.1 p.2).2)
  act _ e y qa :=
    if J.ai (S.owner e) then
      (fun g => (eval g e y qa).expect fun a => (qa a).1 g,
        (path e y qa).expect fun a => (qa a).2)
    else
      (fun g => (J.σ g e y).expect fun a => (qa a).1 g, (J.σ₀ e y).expect fun a => (qa a).2)
  land x e y a v :=
    (fun g => (G.land e y a).expect fun x' =>
        J.cm g ⟨x, e, y, a, x'⟩ + J.κ g ⟨x, e, y, a, x'⟩ * (v x').1 g,
      (G.land e y a).expect fun x' => J.κ₀ ⟨x, e, y, a, x'⟩ * (v x').2)

/-- The **value of the joint backward induction**: at each state the pair of the capability
components (evaluated under `eval`) and the aggregate (along the path law of `path`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `J`: the data of the joint recursion
* `eval`: for each aim, the policy model under which its capability component is evaluated
* `path`: the policy model that generates the law of the path

The result is the function from states to pairs of capability components and aggregate. -/
def jointValue [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (eval : Γ → PolicyModel S X K ((Γ → K) × K)) (path : PolicyModel S X K ((Γ → K) × K)) :
    X → (Γ → K) × K :=
  (jointStaged G J eval path).value fun _ => (fun _ => 0, 0)

/-- auxiliary: two integrands that agree at the charged points have the same mean.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: the scalars form a semiring
* `d`: the weighted list
* `f`, `g`: the integrands
* `h`: `f a = g a` at every point `a` that `d` charges

The result is `d.expect f = d.expect g`. -/
theorem expect_congr_charges {α : Type} [Semiring K] (d : FinDist K α) (f g : α → K)
    (h : ∀ a, d.Charges a → f a = g a) : d.expect f = d.expect g :=
  FinDist.expect_congr d f g fun p hp hw => h p.1 ⟨p.2, hp, hw⟩

/-- The joint recursion is **local** when the policy models obey their laws and the behaviour of
the other players is on the menu: each stage reads its argument only where the form has weight.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `J`: the data of the joint recursion
* `eval`: for each aim, the policy model under which its capability component is evaluated
* `path`: the policy model that generates the law of the path
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hp`: `path` obeys the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is on the menu

The result is `(jointStaged G J eval path).Local`. -/
theorem jointStaged_local [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (J : JointData S X K Γ) {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path : PolicyModel S X K ((Γ → K) × K)} (he : ∀ g, (eval g).IsModel G)
    (hp : path.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.OnMenu G) :
    (jointStaged G J eval path).Local where
  draw x qd qd' h := by
    have hc : jointCap G J x qd = jointCap G J x qd' := funext fun g => by
      unfold jointCap
      rw [expect_congr_charges (G.pre x) (fun p => (qd p.1 p.2).1 g)
        (fun p => (qd' p.1 p.2).1 g) fun p hp => by rw [h p hp]]
    simp only [jointStaged]
    rw [hc, expect_congr_charges (G.pre x) (fun p => (qd p.1 p.2).2) (fun p => (qd' p.1 p.2).2)
      fun p hp => by rw [h p hp]]
  act x e y qa qa' h := by
    simp only [jointStaged]
    split_ifs
    · have h1 : ∀ g, ((eval g e y qa).expect fun a => (qa a).1 g)
          = (eval g e y qa').expect fun a => (qa' a).1 g := fun g => by
        rw [(he g).reads e y qa qa' h]
        exact expect_congr_charges _ _ _ fun a ha => by rw [h a ((he g).onMenu e y qa' a ha)]
      have h2 : ((path e y qa).expect fun a => (qa a).2)
          = (path e y qa').expect fun a => (qa' a).2 := by
        rw [hp.reads e y qa qa' h]
        exact expect_congr_charges _ _ _ fun a ha => by rw [h a (hp.onMenu e y qa' a ha)]
      rw [Prod.mk.injEq]
      exact ⟨funext h1, h2⟩
    · rw [Prod.mk.injEq]
      exact ⟨funext fun g => expect_congr_charges _ _ _ fun a ha => by rw [h a (hσ g e y a ha)],
        expect_congr_charges _ _ _ fun a ha => by rw [h a (hσ₀ e y a ha)]⟩
  land x e y a v v' h := by
    simp only [jointStaged]
    rw [Prod.mk.injEq]
    exact ⟨funext fun g => expect_congr_charges _ _ _ fun x' hx' => by rw [h x' hx'],
      expect_congr_charges _ _ _ fun x' hx' => by rw [h x' hx']⟩

/-- The value of the joint recursion **solves the equations of the backward induction**: at
every state it is one step of the recursion applied to itself.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `hG`: the rank law of `G`: every move lowers the rank
* `J`: the data of the joint recursion
* `eval`, `path`: the two policy models
* `he`, `hp`: the policy models obey their laws on `G`
* `hσ`, `hσ₀`: the behaviour of the other players is on the menu
* `x`: the state

The result is `jointValue G J eval path x = (jointStaged G J eval path).step x (jointValue …)`. -/
theorem jointValue_eq [Semiring K] [PartialOrder K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (J : JointData S X K Γ) {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path : PolicyModel S X K ((Γ → K) × K)} (he : ∀ g, (eval g).IsModel G)
    (hp : path.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.OnMenu G) (x : X) :
    jointValue G J eval path x
      = (jointStaged G J eval path).step x (jointValue G J eval path) :=
  Staged.value_eq hG (jointStaged_local G J he hp hσ hσ₀) _ x

/-- **Uniqueness of the joint backward induction** (question D10): when the policy models obey
their laws, the equations of the backward induction have exactly one solution, the value
`jointValue`.  A policy model is a function of the values (a decision rule with its tie rule
through `PolicyModel.ofRule`), so the equations leave no choice open; with a set-valued rule
(no tie rule) this fails.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `hG`: the rank law of `G`: every move lowers the rank
* `J`: the data of the joint recursion
* `eval`, `path`: the two policy models
* `he`, `hp`: the policy models obey their laws on `G`
* `hσ`, `hσ₀`: the behaviour of the other players is on the menu

The result: there is exactly one `v` with `v x = (jointStaged G J eval path).step x v` for all
states `x`. -/
theorem jointStaged_existsUnique [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (J : JointData S X K Γ) {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path : PolicyModel S X K ((Γ → K) × K)} (he : ∀ g, (eval g).IsModel G)
    (hp : path.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.OnMenu G) :
    ∃! v : X → (Γ → K) × K, ∀ x, v x = (jointStaged G J eval path).step x v :=
  ExistsUnique.intro (jointValue G J eval path) (fun x => jointValue_eq hG J he hp hσ hσ₀ x)
    fun v hv => Staged.value_unique hG (jointStaged_local G J he hp hσ hσ₀) _ v hv

end SafeAgents
