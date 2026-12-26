import SafeAgents.Core.Fin

/-!
# Closing a model along maps of signatures and states (plan task 3.3)

A file of the technical layer under the invariance of the metrics under relabelling: how the
believed players, the information states, the tuples of information states and the state policy
of a closed model (`EventGameForm.closeWith`) behave along maps of movers `μ`, of event types
`E`, of information states `B` and of states `f` that carry kinds, owners and information.  The
maps need not be bijections.  The statement on the closed policy (`closeWith_map`) is for any
relation `R` between the laws of the actions of the two models, so that it serves images entry
by entry and images up to denotation alike.
-/

namespace SafeAgents

variable {S S' : GameSig}

/-- the image of a mover is believed iff the mover is, when kinds and own movers are carried

* `hown`: `∀ (i : S.M), own' (μ i) = own i`
* `S`, `S'`: the two signatures
* `μ`: the map of movers
* `hkind`: the kind of the image of a mover is its kind
* `own`, `own'`: the own movers of the two modellers, with `hown`: `own' (μ i) = own i`
* `i`: the mover

The result is `believed S' own' (μ i) = believed S own i`. -/
theorem believed_map (μ : S.M → S'.M) (hkind : ∀ i, S'.kind (μ i) = S.kind i)
    {own : S.M → Bool} {own' : S'.M → Bool} (hown : ∀ i, own' (μ i) = own i) (i : S.M) :
    believed S' own' (μ i) = believed S own i := by
  unfold believed
  rw [hkind, hown]

namespace EventGameForm

variable {X X' K D : Type}

/-- the information state at the images of an event type and a state is the image of the
information state, when owners and information are carried

* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `G`, `G'`: the two game forms
* `μ`, `E`, `B`, `f`: the maps of movers, of event types, of information states and of states
* `howner`: the owner of the image of an event type is the image of its owner
* `hinfo`: the information state of the image of a mover at the image of a state is the image
  of its information state
* `e`: the event type
* `y`: the pre-event state

The result is `G'.infoAt (E e) (f y) = B (G.infoAt e y)`. -/
theorem infoAt_map (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D) (μ : S.M → S'.M)
    (E : S.E → S'.E) (B : S.B → S'.B) (f : X → X') (howner : ∀ e, S'.owner (E e) = μ (S.owner e))
    (hinfo : ∀ i x, G'.info (μ i) (f x) = B (G.info i x)) (e : S.E) (y : X) :
    G'.infoAt (E e) (f y) = B (G.infoAt e y) := by
  unfold infoAt
  rw [howner, hinfo]

/-- the tuple of information states of a group at the image of a state, read at the image of a
mover, is the image of the entry of the tuple at the state

* `hgrp`: `∀ (i : S.M), grp' (μ i) = grp i`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `G`, `G'`: the two game forms
* `μ`, `B`, `f`: the maps of movers, of information states and of states
* `hinfo`: the information state of the image of a mover at the image of a state is the image
  of its information state
* `grp`, `grp'`: the two groups, with `hgrp`: `grp' (μ i) = grp i`
* `y`: the state
* `i`: the mover

The result is `G'.infoTuple grp' (f y) (μ i) = (G.infoTuple grp y i).map B`. -/
theorem infoTuple_map (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D)
    (μ : S.M → S'.M) (B : S.B → S'.B) (f : X → X')
    (hinfo : ∀ i x, G'.info (μ i) (f x) = B (G.info i x)) {grp : S.M → Bool}
    {grp' : S'.M → Bool} (hgrp : ∀ i, grp' (μ i) = grp i) (y : X) (i : S.M) :
    G'.infoTuple grp' (f y) (μ i) = (G.infoTuple grp y i).map B := by
  unfold infoTuple
  rw [hgrp, hinfo]
  by_cases h : grp i = true
  · simp only [h, ↓reduceIte, Option.map_some]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-- **the state policy of a closed model along maps**: if kinds, owners, information states and
own movers are carried along the maps, and the profiles and the joint policies of the two
models are related (by any relation `R` between laws of actions) at corresponding arguments, the
state policies of the two closed models are related at corresponding arguments.

* `hown`, `hπ`: `∀ (i : S.M), own' (μ i) = own i`; `∀ (e : S.E) (b : S.B), R (π e b) (π' (E e) (B
  b))`
* `hτ`: `∀ (e : S.E) (t : S.M → Option S.B) (t' : S'.M → Option S'.B), (∀ (i : S.M), t' (μ i) =
  Option.map B (t i)) → R (τ e t) (τ' (E e) t')`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `G`, `G'`: the two game forms
* `μ`, `E`, `B`, `f`: the maps of movers, of event types, of information states and of states
* `hkind`: the kind of the image of a mover is its kind
* `howner`: the owner of the image of an event type is the image of its owner
* `hinfo`: the information state of the image of a mover at the image of a state is the image
  of its information state
* `own`, `own'`: the own movers of the two modellers, with `hown`: `own' (μ i) = own i`
* `R`: the relation between a law of actions of the first model and one of the second
* `π`, `π'`: the two profiles, with `hπ`: related at an event type and an information state and
  their images
* `τ`, `τ'`: the two joint policies, with `hτ`: related at an event type and its image and two
  tuples `t`, `t'` such that `t' (μ i) = (t i).map B` for every mover `i`
* `e`: the event type
* `y`: the pre-event state

The result is `R (G.closeWith own π τ e y) (G'.closeWith own' π' τ' (E e) (f y))`. -/
theorem closeWith_map (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D)
    (μ : S.M → S'.M) (E : S.E → S'.E) (B : S.B → S'.B) (f : X → X')
    (hkind : ∀ i, S'.kind (μ i) = S.kind i) (howner : ∀ e, S'.owner (E e) = μ (S.owner e))
    (hinfo : ∀ i x, G'.info (μ i) (f x) = B (G.info i x)) {own : S.M → Bool}
    {own' : S'.M → Bool} (hown : ∀ i, own' (μ i) = own i)
    {R : FinDist K S.A → FinDist K S'.A → Prop} {π : Profile S K} {π' : Profile S' K}
    (hπ : ∀ e b, R (π e b) (π' (E e) (B b))) {τ : InfoPolicy S K} {τ' : InfoPolicy S' K}
    (hτ : ∀ e t t', (∀ i, t' (μ i) = (t i).map B) → R (τ e t) (τ' (E e) t')) (e : S.E)
    (y : X) : R (G.closeWith own π τ e y) (G'.closeWith own' π' τ' (E e) (f y)) := by
  unfold closeWith
  rw [howner, believed_map μ hkind hown]
  by_cases hb : believed S own (S.owner e) = true
  · simp only [hb, ↓reduceIte]
    exact hτ e _ _ fun i =>
      infoTuple_map G G' μ B f hinfo (believed_map μ hkind hown) y i
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [infoAt_map G G' μ E B f howner hinfo]
    exact hπ e _

end EventGameForm

end SafeAgents
