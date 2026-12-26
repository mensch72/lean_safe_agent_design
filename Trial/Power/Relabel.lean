import SafeAgents.Power.RelabelLinear

/-!
# Trial: relabelling of models, signatures and game forms (plan task 3.3)

A relabelling renames the movers, the event types, the information states and the actions of a
signature and the states of a model, by bijections, and changes nothing else.  It is a relation
between two models (ruling 107), not an operation: `G.RelabelledAlong ρ f G'` says that `G'` is
`G` with the names changed along the relabelling of signatures `ρ` and the bijection of states
`f`.

* `GameSig.Relabelling`: the bijections of a signature, with the laws that kinds, owners and
  menus are carried; identity, inverse and composition (`refl`, `symm`, `trans`).
* `EventGameForm.RelabelledAlong`: the relation between two game forms; it holds along the
  identity, the inverse and the composition (`refl`, `symm`, `trans`).
* `StatePolicy.RelabelledAlong`: the same for state policies.
* Invariance, proved: terminal flags (`isTerminal_eq`), the law of one move up to denotation
  (`moveLaw_eq`), the weights of the waits (`weight_eq`), every linear metric of the core
  (`linValue_eq`) and GAC (`gac_eq`).  The proofs are the lemmas along maps of
  `SafeAgents/Power/RelabelLinear.lean`, which ask less: maps that need not be bijections, and
  laws that agree up to denotation.

## Choices to revisit (for review)

* **Entry by entry.**  The weighted lists of the second model are the images of those of the
  first, entry by entry and in the same order (the model is carried, not only what it denotes).
  The variant up to denotation relates more pairs (it also allows another listing of the same
  measure); the invariance theorems hold for it as well, by the same lemmas.  As an axiom on
  abstract objects the entrywise relation asks less.
* **The rank is carried.**  `G'.rank (f x) = G.rank x`.  The variant without this clause needs
  the rank law on both sides for the invariance of the values.
* **Menus are carried as lists**, in their order.
* **The laws of the waits are kept**, not renamed: both forms have the same type `D`.
-/

namespace SafeAgents

/-! ### Relabellings of signatures -/

/-- **a relabelling of signatures**: bijections of the movers, the event types, the information
states and the actions of `S` onto those of `S'` that carry the kind of every mover, the owner
of every event type and the menu of every event type and information state.  It is an
isomorphism of signatures: `S'` is `S` with other names.  The menus are carried as lists, in
their order, because a menu is a list.

* `S`: the first signature
* `S'`: the second signature

The result is the type of such relabellings; `GameSig.Relabelling.mk` makes one from the four
bijections and the three laws. -/
structure GameSig.Relabelling (S S' : GameSig) where
  /-- the bijection of the movers -/
  M : S.M ≃ S'.M
  /-- the bijection of the event types -/
  E : S.E ≃ S'.E
  /-- the bijection of the information states -/
  B : S.B ≃ S'.B
  /-- the bijection of the actions -/
  A : S.A ≃ S'.A
  /-- the kind of a mover is kept

  * `i`: the mover -/
  kind_eq : ∀ i, S'.kind (M i) = S.kind i
  /-- the owner of the image of an event type is the image of its owner

  * `e`: the event type -/
  owner_eq : ∀ e, S'.owner (E e) = M (S.owner e)
  /-- the menu at the images is the image of the menu, in the same order

  * `e`: the event type
  * `b`: the information state -/
  menu_eq : ∀ e b, S'.menu (E e) (B b) = (S.menu e b).map A

namespace GameSig.Relabelling

variable {S S' S'' : GameSig}

/-- the identity relabelling of a signature

* `S`: the signature

The result is the relabelling of `S` onto itself by the four identities. -/
def refl (S : GameSig) : S.Relabelling S where
  M := Equiv.refl _
  E := Equiv.refl _
  B := Equiv.refl _
  A := Equiv.refl _
  kind_eq _ := rfl
  owner_eq _ := rfl
  menu_eq e b := by simp

/-- the inverse of a relabelling of signatures

* `S`, `S'`: the two signatures
* `ρ`: the relabelling of `S` onto `S'`

The result is the relabelling of `S'` onto `S` by the four inverse bijections. -/
def symm (ρ : S.Relabelling S') : S'.Relabelling S where
  M := ρ.M.symm
  E := ρ.E.symm
  B := ρ.B.symm
  A := ρ.A.symm
  kind_eq i := by simpa using (ρ.kind_eq (ρ.M.symm i)).symm
  owner_eq e := by
    rw [Equiv.eq_symm_apply]
    simpa using (ρ.owner_eq (ρ.E.symm e)).symm
  menu_eq e b := by
    have h := ρ.menu_eq (ρ.E.symm e) (ρ.B.symm b)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, List.map_map]
    simp

/-- the composition of two relabellings of signatures

* `S`, `S'`, `S''`: the three signatures
* `ρ`: the relabelling of `S` onto `S'`
* `ρ'`: the relabelling of `S'` onto `S''`

The result is the relabelling of `S` onto `S''` by the four composed bijections. -/
def trans (ρ : S.Relabelling S') (ρ' : S'.Relabelling S'') : S.Relabelling S'' where
  M := ρ.M.trans ρ'.M
  E := ρ.E.trans ρ'.E
  B := ρ.B.trans ρ'.B
  A := ρ.A.trans ρ'.A
  kind_eq i := (ρ'.kind_eq (ρ.M i)).trans (ρ.kind_eq i)
  owner_eq e := (ρ'.owner_eq (ρ.E e)).trans (congrArg ρ'.M (ρ.owner_eq e))
  menu_eq e b := (ρ'.menu_eq (ρ.E e) (ρ.B b)).trans (by rw [ρ.menu_eq, List.map_map]; rfl)

end GameSig.Relabelling

/-! ### Small facts on images -/

section Images

variable {K α β γ : Type}

/-- the image of a weighted list under the identity is the list

* `K`: the scalars
* `α`: the points
* `d`: the weighted list

The result is `d.map id = d`. -/
private theorem findist_map_id (d : FinDist K α) : d.map id = d := by
  cases d
  simp [FinDist.map]

/-- images of weighted lists compose

* `K`: the scalars
* `α`, `β`, `γ`: the points of the three lists
* `d`: the weighted list
* `p`, `q`: the two maps

The result is `(d.map p).map q = d.map (q ∘ p)`. -/
private theorem findist_map_map (d : FinDist K α) (p : α → β) (q : β → γ) :
    (d.map p).map q = d.map (q ∘ p) := by
  cases d
  simp [FinDist.map]

end Images

/-! ### Game forms -/

/-- **a game form relabelled along bijections**: `G'` is `G` with the names of the signature
changed along `ρ` and the states renamed along `f`.  Every datum of `G'` at the images is the
image of the datum of `G`: information states, draws, landing laws (entry by entry, in the
same order), the laws of the waits (kept as they are), the waypoint flags and the rank.

Why this form: it is the isomorphism of the data, so nothing but the names differs; the weaker
variant up to denotation and the variant without the rank are discussed in the file's header.

* `S`, `S'`: the signatures
* `X`, `X'`: the states
* `K`, `D`: the scalars and the laws of waiting times (the same on both sides)
* `ρ`: the relabelling of the signatures
* `f`: the bijection of the states
* `G`: the first game form
* `G'`: the second game form

The result is a proposition, the conjunction of the six fields. -/
structure EventGameForm.RelabelledAlong {S S' : GameSig} {X X' K D : Type}
    (ρ : S.Relabelling S') (f : X ≃ X') (G : EventGameForm S X K D)
    (G' : EventGameForm S' X' K D) : Prop where
  /-- the information state of the image of a mover at the image of a state is the image of
  its information state

  * `i`: the mover
  * `x`: the state -/
  info : ∀ i x, G'.info (ρ.M i) (f x) = ρ.B (G.info i x)
  /-- the draws at the image of a state are the draws at the state, renamed entry by entry

  * `x`: the state -/
  pre : ∀ x, G'.pre (f x) = (G.pre x).map (Prod.map ρ.E f)
  /-- the landing law at the images is the landing law, renamed entry by entry

  * `e`: the event type
  * `y`: the pre-event state
  * `a`: the action -/
  land : ∀ e y a, G'.land (ρ.E e) (f y) (ρ.A a) = (G.land e y a).map f
  /-- the law of the wait of the image of a move is that of the move

  * `m`: the move -/
  hold : ∀ m, G'.hold (m.map ρ.E ρ.A f) = G.hold m
  /-- the waypoint flag at the images is the waypoint flag

  * `e`: the event type
  * `y`: the pre-event state -/
  wp : ∀ e y, G'.wp (ρ.E e) (f y) = G.wp e y
  /-- the rank of the image of a state is the rank of the state

  * `x`: the state -/
  rank : ∀ x, G'.rank (f x) = G.rank x

/-- **a state policy relabelled along bijections**: `σ'` at the images of an event type and a
pre-event state is `σ` there with the actions renamed, entry by entry.

* `S`, `S'`: the signatures
* `X`, `X'`: the states
* `K`: the scalars
* `ρ`: the relabelling of the signatures
* `f`: the bijection of the states
* `σ`: the first state policy
* `σ'`: the second state policy

The result is the proposition `∀ e y, σ' (ρ.E e) (f y) = (σ e y).map ρ.A`. -/
def StatePolicy.RelabelledAlong {S S' : GameSig} {X X' K : Type} (ρ : S.Relabelling S')
    (f : X ≃ X') (σ : StatePolicy S X K) (σ' : StatePolicy S' X' K) : Prop :=
  ∀ e y, σ' (ρ.E e) (f y) = (σ e y).map ρ.A

namespace EventGameForm.RelabelledAlong

variable {S S' S'' : GameSig} {X X' X'' K D : Type}

/-! #### Closure: identity, inverse, composition -/

/-- every game form is its own relabelling along the identities

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the game form

The result is `G.RelabelledAlong (GameSig.Relabelling.refl S) (Equiv.refl X) G`. -/
theorem refl (G : EventGameForm S X K D) :
    G.RelabelledAlong (GameSig.Relabelling.refl S) (Equiv.refl X) G where
  info _ _ := rfl
  pre x := (findist_map_id (G.pre x)).symm
  land e y a := (findist_map_id (G.land e y a)).symm
  hold _ := rfl
  wp _ _ := rfl
  rank _ := rfl

/-- the relation holds backwards along the inverse bijections

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`: the relabelling of the signatures
* `f`: the bijection of the states
* `G`, `G'`: the two game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`

The result is `G'.RelabelledAlong ρ.symm f.symm G`. -/
theorem symm {ρ : S.Relabelling S'} {f : X ≃ X'} {G : EventGameForm S X K D}
    {G' : EventGameForm S' X' K D} (h : G.RelabelledAlong ρ f G') :
    G'.RelabelledAlong ρ.symm f.symm G where
  info i x := by
    show G.info (ρ.M.symm i) (f.symm x) = ρ.B.symm (G'.info i x)
    rw [Equiv.eq_symm_apply]
    simpa using (h.info (ρ.M.symm i) (f.symm x)).symm
  pre x := by
    show G.pre (f.symm x) = (G'.pre x).map (Prod.map ρ.E.symm f.symm)
    have hx := h.pre (f.symm x)
    rw [Equiv.apply_symm_apply] at hx
    rw [hx, findist_map_map]
    have : (Prod.map ρ.E.symm f.symm ∘ Prod.map ρ.E f : S.E × X → S.E × X) = id := by
      funext ⟨e, y⟩
      simp
    rw [this, findist_map_id]
  land e y a := by
    show G.land (ρ.E.symm e) (f.symm y) (ρ.A.symm a) = (G'.land e y a).map f.symm
    have hx := h.land (ρ.E.symm e) (f.symm y) (ρ.A.symm a)
    simp only [Equiv.apply_symm_apply] at hx
    rw [hx, findist_map_map]
    have : (f.symm ∘ f : X → X) = id := by
      funext p
      simp
    rw [this, findist_map_id]
  hold m := by
    show G.hold (m.map ρ.E.symm ρ.A.symm f.symm) = G'.hold m
    have hm := h.hold (m.map ρ.E.symm ρ.A.symm f.symm)
    have : (m.map ρ.E.symm ρ.A.symm f.symm).map ρ.E ρ.A f = m := by
      cases m
      simp [Move.map]
    rw [this] at hm
    exact hm.symm
  wp e y := by
    show G.wp (ρ.E.symm e) (f.symm y) = G'.wp e y
    simpa using (h.wp (ρ.E.symm e) (f.symm y)).symm
  rank x := by
    show G.rank (f.symm x) = G'.rank x
    simpa using (h.rank (f.symm x)).symm

/-- the relation composes along the composed bijections

* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`: the signatures, the states, the scalars and the
  laws of waiting times
* `ρ`, `ρ'`: the two relabellings of the signatures
* `f`, `f'`: the two bijections of the states
* `G`, `G'`, `G''`: the three game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `h'`: `G''` is `G'` relabelled along `ρ'` and `f'`

The result is `G.RelabelledAlong (ρ.trans ρ') (f.trans f') G''`. -/
theorem trans {ρ : S.Relabelling S'} {ρ' : S'.Relabelling S''} {f : X ≃ X'} {f' : X' ≃ X''}
    {G : EventGameForm S X K D} {G' : EventGameForm S' X' K D} {G'' : EventGameForm S'' X'' K D}
    (h : G.RelabelledAlong ρ f G') (h' : G'.RelabelledAlong ρ' f' G'') :
    G.RelabelledAlong (ρ.trans ρ') (f.trans f') G'' where
  info i x := (h'.info (ρ.M i) (f x)).trans (congrArg ρ'.B (h.info i x))
  pre x := by
    show G''.pre (f' (f x)) = (G.pre x).map (Prod.map (ρ.E.trans ρ'.E) (f.trans f'))
    rw [h'.pre, h.pre, findist_map_map]
    rfl
  land e y a := by
    show G''.land (ρ'.E (ρ.E e)) (f' (f y)) (ρ'.A (ρ.A a)) = (G.land e y a).map (f.trans f')
    rw [h'.land, h.land, findist_map_map]
    rfl
  hold m := (h'.hold (m.map ρ.E ρ.A f)).trans (h.hold m)
  wp e y := (h'.wp (ρ.E e) (f y)).trans (h.wp e y)
  rank x := (h'.rank (f x)).trans (h.rank x)

/-! #### Invariance: flags, laws, linear metrics, GAC -/

variable {ρ : S.Relabelling S'} {f : X ≃ X'} {G : EventGameForm S X K D}
  {G' : EventGameForm S' X' K D}

/-- the image of a state is terminal iff the state is

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `x`: the state

The result is `G'.isTerminal (f x) = G.isTerminal x`. -/
theorem isTerminal_eq (h : G.RelabelledAlong ρ f G') (x : X) :
    G'.isTerminal (f x) = G.isTerminal x := by
  simp [EventGameForm.isTerminal, h.pre, FinDist.map]

/-- the weight of the wait of the image of a move is that of the move

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `δ`: the weight of a law of waiting time
* `m`: the move

The result is `G'.weight δ (m.map ρ.E ρ.A f) = G.weight δ m`. -/
theorem weight_eq (h : G.RelabelledAlong ρ f G') (δ : D → K) (m : Move S X) :
    G'.weight δ (m.map ρ.E ρ.A f) = G.weight δ m :=
  congrArg δ (h.hold m)

/-- **the law of one move is carried**, up to denotation: for relabelled forms and relabelled
state policies, the law of one move at the image of a state denotes the image of the law at the
state under the renaming of the moves.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `σ`, `σ'`: the two state policies
* `hσ`: `σ'` is `σ` relabelled along `ρ` and `f`
* `x`: the state

The result is the equation of the two measures on the moves of the second model. -/
theorem moveLaw_eq [Semiring K] (h : G.RelabelledAlong ρ f G') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K} (hσ : σ.RelabelledAlong ρ f σ') (x : X) :
    (G'.moveLaw σ' (f x)).toFinsupp
      = Meas.map (Move.map ρ.E ρ.A f) (G.moveLaw σ x).toFinsupp :=
  EventGameForm.moveLaw_toFinsupp_map G G' ρ.E ρ.A f
    (fun x => by rw [h.pre, FinDist.toFinsupp_map])
    (fun e y a => by rw [h.land, FinDist.toFinsupp_map])
    (fun e y => by rw [hσ e y, FinDist.toFinsupp_map]) x

/-- **every linear metric of the core is invariant under relabelling**: for relabelled forms
and state policies and data of the metric that agree at a move and its image, the values agree
at a state and its image.

* `hσ`, `hw`, `hcm`, `hκ`: `StatePolicy.RelabelledAlong ρ f σ σ'`; `∀ (m : Move S X), w' (Move.map
  (⇑ρ.E) (⇑ρ.A) (⇑f) m) = w m`; `∀ (m : Move S X), cm' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m) = cm m`; `∀
  (m : Move S X), κ' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m) = κ m`
* `hcont`: `∀ (x : X), cont' (f x) = cont x`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `σ`, `σ'`: the two state policies, with `hσ`: `σ'` is `σ` relabelled
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `cm`, `cm'`: the values collected at the moves, with `hcm`: equal at a move and its image
* `κ`, `κ'`: the factors of continuation, with `hκ`: equal at a move and its image
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) = cont x`
* `x`: the state

The result is `G'.linValue w' σ' cm' κ' cont' (f x) = G.linValue w σ cm κ cont x`. -/
theorem linValue_eq {V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (h : G.RelabelledAlong ρ f G') {σ : StatePolicy S X K} {σ' : StatePolicy S' X' K}
    (hσ : σ.RelabelledAlong ρ f σ') {w : Move S X → K} {w' : Move S' X' → K}
    (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) {cm : Move S X → V} {cm' : Move S' X' → V}
    (hcm : ∀ m, cm' (m.map ρ.E ρ.A f) = cm m) {κ : Move S X → K} {κ' : Move S' X' → K}
    (hκ : ∀ m, κ' (m.map ρ.E ρ.A f) = κ m) {cont : X → V} {cont' : X' → V}
    (hcont : ∀ x, cont' (f x) = cont x) (x : X) :
    G'.linValue w' σ' cm' κ' cont' (f x) = G.linValue w σ cm κ cont x :=
  EventGameForm.linValue_map G G' ρ.E ρ.A f (h.moveLaw_eq hσ) h.isTerminal_eq h.rank hw hcm hκ
    hcont x

/-- **GAC is invariant under relabelling**: for relabelled forms and state policies, weights
that agree at a move and its image, and goals and boundary values that agree at a state and its
image, the goal-attainment capabilities agree at a state and its image.

* `hσ`, `hw`, `hg`, `hcont`: `StatePolicy.RelabelledAlong ρ f σ σ'`; `∀ (m : Move S X), w' (Move.map
  (⇑ρ.E) (⇑ρ.A) (⇑f) m) = w m`; `∀ (x : X), g' (f x) = g x`; `∀ (x : X), cont' (f x) = cont x`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `σ`, `σ'`: the two state policies, with `hσ`: `σ'` is `σ` relabelled
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `g`, `g'`: the two goals, with `hg`: `g' (f x) = g x`
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) = cont x`
* `x`: the state

The result is `G'.gac w' σ' g' cont' (f x) = G.gac w σ g cont x`. -/
theorem gac_eq [Semiring K] (h : G.RelabelledAlong ρ f G') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K} (hσ : σ.RelabelledAlong ρ f σ') {w : Move S X → K}
    {w' : Move S' X' → K} (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) {g : X → Bool}
    {g' : X' → Bool} (hg : ∀ x, g' (f x) = g x) {cont : X → K} {cont' : X' → K}
    (hcont : ∀ x, cont' (f x) = cont x) (x : X) :
    G'.gac w' σ' g' cont' (f x) = G.gac w σ g cont x :=
  EventGameForm.gac_map G G' ρ.E ρ.A f (h.moveLaw_eq hσ) h.isTerminal_eq h.rank h.wp hw hg
    hcont x

/-- **GAC with the weights of the waits is invariant under relabelling**: the case of `gac_eq`
in which both weights are read from the laws of the waits by one function `δ`.

* `hσ`, `hg`: `StatePolicy.RelabelledAlong ρ f σ σ'`; `∀ (x : X), g' (f x) = g x`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `σ`, `σ'`: the two state policies, with `hσ`: `σ'` is `σ` relabelled
* `δ`: the weight of a law of waiting time
* `g`, `g'`: the two goals, with `hg`: `g' (f x) = g x`
* `x`: the state

The result is the equation of the two capabilities with boundary values 0. -/
theorem gac_weight_eq [Semiring K] (h : G.RelabelledAlong ρ f G') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K} (hσ : σ.RelabelledAlong ρ f σ') (δ : D → K) {g : X → Bool}
    {g' : X' → Bool} (hg : ∀ x, g' (f x) = g x) (x : X) :
    G'.gac (G'.weight δ) σ' g' (fun _ => 0) (f x) = G.gac (G.weight δ) σ g (fun _ => 0) x :=
  h.gac_eq hσ (h.weight_eq δ) hg (fun _ => rfl) x

end EventGameForm.RelabelledAlong

end SafeAgents
