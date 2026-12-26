import Trial.Power.RelabelTick

/-!
# Trial: the relations of relabelling are reflexive, symmetric and transitive (plan task 3.3)

"One model is another one relabelled" is a relation along bijections, stated entry by entry
(`Trial/Power/Relabel.lean`, `Trial/Power/RelabelModels.lean`).  Here the closure properties of
the relations between profiles, joint policies, goal sets, records, world models and the
situations of the SemiMarkov and the Tick domain: each holds along the identities, along the
inverse bijections in the other direction, and along composed bijections.  For the game forms
and the signatures this is in `Trial/Power/Relabel.lean`, for the Round domain in
`Trial/Power/RelabelRoundClosure.lean`.

So a candidate axiom of relabelling compares the members of a class of equivalent models.
Nothing here is a new definition.
-/

namespace SafeAgents

variable {S S' S'' : GameSig} {Γ Γ' Γ'' A A' A'' X X' X'' K D : Type}

/-! ### Images along composed maps -/

/-- the image under a map that moves nothing

* `K`, `α`: the scalars, the points (implicit)
* `d`: a law
* `p`: a map (implicit)
* `hp`: an element of `∀ (a : α), p a = a` -/
private theorem dist_map_id {α : Type} (d : FinDist K α) {p : α → α} (hp : ∀ a, p a = a) :
    d.map p = d := by
  obtain rfl : p = id := funext hp
  cases d
  simp [FinDist.map]

/-- the image of an image

* `K`, `α`, `β`, `γ`: the scalars, the points, the points of the second kind, the points of the
  third kind (implicit)
* `d`: a law
* `p`, `q`: a map -/
private theorem dist_map_map {α β γ : Type} (d : FinDist K α) (p : α → β) (q : β → γ) :
    (d.map p).map q = d.map fun a => q (p a) := by
  cases d
  simp [FinDist.map, Function.comp_def]

/-- a meaning read through a map that moves nothing

* `X`: the states (implicit)
* `m`: a meaning of the goals
* `p`: a map of the states (implicit)
* `hp`: an element of `∀ (x : X), p x = x` -/
private theorem comap_self (m : Meaning X) {p : X → X} (hp : ∀ x, p x = x) : m.comap p = m := by
  obtain rfl : p = id := funext hp
  cases m with
  | reach t => rfl
  | waypoints cells => simp [Meaning.comap]

/-- a meaning read through two maps

* `X`, `X'`, `X''`: the states, the states of the second model, the states of the third model
  (implicit)
* `m`: a meaning of the goals
* `p`, `q`: a map of the states -/
private theorem comap_comap_eq (m : Meaning X'') (p : X' → X'') (q : X → X') :
    (m.comap p).comap q = m.comap fun x => p (q x) := by
  cases m with
  | reach t => rfl
  | waypoints cells => simp [Meaning.comap, Function.comp_def]

/-! ### Profiles and joint policies -/

/-- a profile is itself relabelled along the identities

* `S`, `K`: the signature and the scalars
* `π`: the profile

The result is the relation of `π` to itself. -/
theorem Profile.RelabelledAlong.refl (π : Profile S K) :
    π.RelabelledAlong (GameSig.Relabelling.refl S) π :=
  fun e b => (dist_map_id (π e b) fun _ => rfl).symm

/-- the relation between profiles, in the other direction

* `h`: `Profile.RelabelledAlong ρ π π'`
* `S`, `S'`, `K`, `ρ`: the signatures, the scalars and the relabelling
* `π`, `π'`: the profiles, with `h`: `π'` is `π` relabelled

The result is that `π` is `π'` relabelled along the inverse. -/
theorem Profile.RelabelledAlong.symm {ρ : S.Relabelling S'} {π : Profile S K}
    {π' : Profile S' K} (h : π.RelabelledAlong ρ π') : π'.RelabelledAlong ρ.symm π := by
  intro e b
  show π (ρ.E.symm e) (ρ.B.symm b) = (π' e b).map ρ.A.symm
  have h1 := h (ρ.E.symm e) (ρ.B.symm b)
  rw [ρ.E.apply_symm_apply, ρ.B.apply_symm_apply] at h1
  rw [h1, dist_map_map]
  exact (dist_map_id _ fun a => ρ.A.symm_apply_apply a).symm

/-- the relations between profiles compose

* `h`, `h'`: `Profile.RelabelledAlong ρ π π'`; `Profile.RelabelledAlong ρ' π' π''`
* `S`, `S'`, `S''`, `K`, `ρ`, `ρ'`: the signatures, the scalars and the two relabellings
* `π`, `π'`, `π''`: the profiles, with `h`, `h'`: each is the one before it, relabelled

The result is that `π''` is `π` relabelled along the composition. -/
theorem Profile.RelabelledAlong.trans {ρ : S.Relabelling S'} {ρ' : S'.Relabelling S''}
    {π : Profile S K} {π' : Profile S' K} {π'' : Profile S'' K} (h : π.RelabelledAlong ρ π')
    (h' : π'.RelabelledAlong ρ' π'') : π.RelabelledAlong (ρ.trans ρ') π'' := by
  intro e b
  show π'' (ρ'.E (ρ.E e)) (ρ'.B (ρ.B b)) = (π e b).map fun a => ρ'.A (ρ.A a)
  rw [h' (ρ.E e) (ρ.B b), h e b, dist_map_map]

/-- a joint policy is itself relabelled along the identities

* `S`, `K`: the signature and the scalars
* `τ`: the joint policy

The result is the relation of `τ` to itself. -/
theorem InfoPolicy.RelabelledAlong.refl (τ : InfoPolicy S K) :
    InfoPolicy.RelabelledAlong (GameSig.Relabelling.refl S) τ τ := by
  intro e t t' ht
  have h1 : t' = t := funext fun i => (ht i).trans (by cases t i <;> rfl)
  show τ e t' = (τ e t).map fun a => a
  rw [h1]
  exact (dist_map_id (τ e t) fun _ => rfl).symm

/-- the relation between joint policies, in the other direction

* `h`: `InfoPolicy.RelabelledAlong ρ τ τ'`
* `S`, `S'`, `K`, `ρ`: the signatures, the scalars and the relabelling
* `τ`, `τ'`: the joint policies, with `h`: `τ'` is `τ` relabelled

The result is that `τ` is `τ'` relabelled along the inverse. -/
theorem InfoPolicy.RelabelledAlong.symm {ρ : S.Relabelling S'} {τ : InfoPolicy S K}
    {τ' : InfoPolicy S' K} (h : InfoPolicy.RelabelledAlong ρ τ τ') :
    InfoPolicy.RelabelledAlong ρ.symm τ' τ := by
  intro e t t' ht
  show τ (ρ.E.symm e) t' = (τ' e t).map ρ.A.symm
  have h1 := h (ρ.E.symm e) t' t fun i => by
    have h2 : t' (ρ.M.symm (ρ.M i)) = (t (ρ.M i)).map ρ.B.symm := ht (ρ.M i)
    rw [ρ.M.symm_apply_apply] at h2
    rw [h2, Option.map_map]
    cases t (ρ.M i) <;> simp
  rw [ρ.E.apply_symm_apply] at h1
  rw [h1, dist_map_map]
  exact (dist_map_id _ fun a => ρ.A.symm_apply_apply a).symm

/-- the relations between joint policies compose

* `h`, `h'`: `InfoPolicy.RelabelledAlong ρ τ τ'`; `InfoPolicy.RelabelledAlong ρ' τ' τ''`
* `S`, `S'`, `S''`, `K`, `ρ`, `ρ'`: the signatures, the scalars and the two relabellings
* `τ`, `τ'`, `τ''`: the joint policies, with `h`, `h'`: each is the one before it, relabelled

The result is that `τ''` is `τ` relabelled along the composition. -/
theorem InfoPolicy.RelabelledAlong.trans {ρ : S.Relabelling S'} {ρ' : S'.Relabelling S''}
    {τ : InfoPolicy S K} {τ' : InfoPolicy S' K} {τ'' : InfoPolicy S'' K}
    (h : InfoPolicy.RelabelledAlong ρ τ τ') (h' : InfoPolicy.RelabelledAlong ρ' τ' τ'') :
    InfoPolicy.RelabelledAlong (ρ.trans ρ') τ τ'' := by
  intro e t t'' ht
  show τ'' (ρ'.E (ρ.E e)) t'' = (τ e t).map fun a => ρ'.A (ρ.A a)
  have h1 := h e t (fun i => (t (ρ.M.symm i)).map ρ.B) fun i => by
    show (t (ρ.M.symm (ρ.M i))).map ρ.B = _
    rw [ρ.M.symm_apply_apply]
  have h2 := h' (ρ.E e) (fun i => (t (ρ.M.symm i)).map ρ.B) t'' fun i => by
    have h3 : t'' (ρ'.M (ρ.M (ρ.M.symm i))) = (t (ρ.M.symm i)).map fun b => ρ'.B (ρ.B b) :=
      ht (ρ.M.symm i)
    rw [ρ.M.apply_symm_apply] at h3
    rw [h3, Option.map_map]
    rfl
  rw [h2, h1, dist_map_map]

/-! ### Goal sets, records and world models -/

/-- a goal set is itself relabelled along the identities

* `Γ`, `A`, `X`, `K`: the goal labels, the aims, the states and the scalars
* `𝒢`: the goal set

The result is the relation of `𝒢` to itself. -/
theorem GoalSet.RelabelledAlong.refl (𝒢 : GoalSet Γ A X K) :
    𝒢.RelabelledAlong (Equiv.refl Γ) (Equiv.refl A) (Equiv.refl X) 𝒢 where
  carrier _ := Iff.rfl
  meaning g := (comap_self (𝒢.meaning g) fun _ => rfl).symm
  aims g := (List.map_id (𝒢.aims g)).symm
  volume _ := rfl

/-- the relation between goal sets, in the other direction

* `h`: `GoalSet.RelabelledAlong γ α f 𝒢 𝒢'`
* `Γ`, `Γ'`, `A`, `A'`, `X`, `X'`, `K`: the goal labels, the aims, the states and the scalars
* `γ`, `α`, `f`: the bijections of the goal labels, the aims and the states
* `𝒢`, `𝒢'`: the goal sets, with `h`: `𝒢'` is `𝒢` relabelled

The result is that `𝒢` is `𝒢'` relabelled along the inverses. -/
theorem GoalSet.RelabelledAlong.symm {γ : Γ ≃ Γ'} {α : A ≃ A'} {f : X ≃ X'}
    {𝒢 : GoalSet Γ A X K} {𝒢' : GoalSet Γ' A' X' K} (h : 𝒢.RelabelledAlong γ α f 𝒢') :
    𝒢'.RelabelledAlong γ.symm α.symm f.symm 𝒢 where
  carrier g := by simpa using (h.carrier (γ.symm g)).symm
  meaning g := by
    have h1 := h.meaning (γ.symm g)
    rw [γ.apply_symm_apply] at h1
    rw [h1, comap_comap_eq]
    exact (comap_self _ fun x => f.apply_symm_apply x).symm
  aims g := by
    have h1 := h.aims (γ.symm g)
    rw [γ.apply_symm_apply] at h1
    rw [h1, List.map_map]
    simp
  volume g := by simpa using (h.volume (γ.symm g)).symm

/-- the relations between goal sets compose

* `h`, `h'`: `GoalSet.RelabelledAlong γ α f 𝒢 𝒢'`; `GoalSet.RelabelledAlong γ' α' f' 𝒢' 𝒢''`
* `Γ`, `Γ'`, `Γ''`, `A`, `A'`, `A''`, `X`, `X'`, `X''`, `K`: the goal labels, the aims, the
  states and the scalars
* `γ`, `γ'`, `α`, `α'`, `f`, `f'`: the bijections of the goal labels, the aims and the states
* `𝒢`, `𝒢'`, `𝒢''`: the goal sets, with `h`, `h'`: each is the one before it, relabelled

The result is that `𝒢''` is `𝒢` relabelled along the compositions. -/
theorem GoalSet.RelabelledAlong.trans {γ : Γ ≃ Γ'} {γ' : Γ' ≃ Γ''} {α : A ≃ A'} {α' : A' ≃ A''}
    {f : X ≃ X'} {f' : X' ≃ X''} {𝒢 : GoalSet Γ A X K} {𝒢' : GoalSet Γ' A' X' K}
    {𝒢'' : GoalSet Γ'' A'' X'' K} (h : 𝒢.RelabelledAlong γ α f 𝒢')
    (h' : 𝒢'.RelabelledAlong γ' α' f' 𝒢'') :
    𝒢.RelabelledAlong (γ.trans γ') (α.trans α') (f.trans f') 𝒢'' where
  carrier g := (h'.carrier (γ g)).trans (h.carrier g)
  meaning g := by
    rw [h.meaning g, h'.meaning (γ g), comap_comap_eq]
    rfl
  aims g := by
    show 𝒢''.aims (γ' (γ g)) = _
    rw [h'.aims, h.aims, List.map_map]
    rfl
  volume g := (h'.volume (γ g)).trans (h.volume g)

/-- a record is itself relabelled along the identities

* `S`, `Γ`, `A`, `X`, `K`: the signature, the goal labels, the aims, the states and the scalars
* `H`: the record

The result is the relation of `H` to itself. -/
theorem HumanModel.RelabelledAlong.refl (H : HumanModel S (GoalSet Γ A X K) A X K) :
    H.RelabelledAlong (GameSig.Relabelling.refl S) (Equiv.refl Γ) (Equiv.refl A) (Equiv.refl X)
      H where
  own _ := rfl
  relevant x := (List.map_id (H.relevant x)).symm
  goals _ := GoalSet.RelabelledAlong.refl _
  cond _ _ := InfoPolicy.RelabelledAlong.refl _
  joint := InfoPolicy.RelabelledAlong.refl _
  weight _ := rfl

/-- the relation between records, in the other direction

* `h`: `HumanModel.RelabelledAlong ρ γ α f H H'`
* `S`, `S'`, `Γ`, `Γ'`, `A`, `A'`, `X`, `X'`, `K`: the signatures, the goal labels, the aims, the
  states and the scalars
* `ρ`, `γ`, `α`, `f`: the relabelling and the bijections
* `H`, `H'`: the records, with `h`: `H'` is `H` relabelled

The result is that `H` is `H'` relabelled along the inverses. -/
theorem HumanModel.RelabelledAlong.symm {ρ : S.Relabelling S'} {γ : Γ ≃ Γ'} {α : A ≃ A'}
    {f : X ≃ X'} {H : HumanModel S (GoalSet Γ A X K) A X K}
    {H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K} (h : H.RelabelledAlong ρ γ α f H') :
    H'.RelabelledAlong ρ.symm γ.symm α.symm f.symm H where
  own i := by
    have h1 := h.own (ρ.M.symm i)
    rw [ρ.M.apply_symm_apply] at h1
    exact h1.symm
  relevant x := by
    show H.relevant (f.symm x) = (H'.relevant x).map ρ.M.symm
    have h1 := h.relevant (f.symm x)
    rw [f.apply_symm_apply] at h1
    rw [h1, List.map_map]
    simp
  goals i := by
    have h1 := (h.goals (ρ.M.symm i)).symm
    rw [ρ.M.apply_symm_apply] at h1
    exact h1
  cond i a := by
    have h1 := (h.cond (ρ.M.symm i) (α.symm a)).symm
    rw [ρ.M.apply_symm_apply, α.apply_symm_apply] at h1
    exact h1
  joint := h.joint.symm
  weight i := by
    have h1 := h.weight (ρ.M.symm i)
    rw [ρ.M.apply_symm_apply] at h1
    exact h1.symm

/-- the relations between records compose

* `h`, `h'`: `HumanModel.RelabelledAlong ρ γ α f H H'`; `HumanModel.RelabelledAlong ρ' γ' α' f' H'
  H''`
* `S`, `S'`, `S''`, `Γ`, `Γ'`, `Γ''`, `A`, `A'`, `A''`, `X`, `X'`, `X''`, `K`: the signatures, the
  goal labels, the aims, the states and the scalars
* `ρ`, `ρ'`, `γ`, `γ'`, `α`, `α'`, `f`, `f'`: the relabellings and the bijections
* `H`, `H'`, `H''`: the records, with `h`, `h'`: each is the one before it, relabelled

The result is that `H''` is `H` relabelled along the compositions. -/
theorem HumanModel.RelabelledAlong.trans {ρ : S.Relabelling S'} {ρ' : S'.Relabelling S''}
    {γ : Γ ≃ Γ'} {γ' : Γ' ≃ Γ''} {α : A ≃ A'} {α' : A' ≃ A''} {f : X ≃ X'} {f' : X' ≃ X''}
    {H : HumanModel S (GoalSet Γ A X K) A X K} {H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K}
    {H'' : HumanModel S'' (GoalSet Γ'' A'' X'' K) A'' X'' K} (h : H.RelabelledAlong ρ γ α f H')
    (h' : H'.RelabelledAlong ρ' γ' α' f' H'') :
    H.RelabelledAlong (ρ.trans ρ') (γ.trans γ') (α.trans α') (f.trans f') H'' where
  own i := (h'.own (ρ.M i)).trans (h.own i)
  relevant x := by
    show H''.relevant (f' (f x)) = _
    rw [h'.relevant, h.relevant, List.map_map]
    rfl
  goals i := (h.goals i).trans (h'.goals (ρ.M i))
  cond i a := (h.cond i a).trans (h'.cond (ρ.M i) (α a))
  joint := h.joint.trans h'.joint
  weight i := (h'.weight (ρ.M i)).trans (h.weight i)

/-- a world model is itself relabelled along the identities

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `W`: the world model

The result is the relation of `W` to itself. -/
theorem WorldModel.RelabelledAlong.refl (W : WorldModel S X K D) :
    W.RelabelledAlong (GameSig.Relabelling.refl S) (Equiv.refl X) W where
  form := EventGameForm.RelabelledAlong.refl _
  importance := (dist_map_id W.importance fun _ => rfl).symm

/-- the relation between world models, in the other direction

* `h`: `WorldModel.RelabelledAlong ρ f W W'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`, `f`: the relabelling and the bijection of the states
* `W`, `W'`: the world models, with `h`: `W'` is `W` relabelled

The result is that `W` is `W'` relabelled along the inverses. -/
theorem WorldModel.RelabelledAlong.symm {ρ : S.Relabelling S'} {f : X ≃ X'}
    {W : WorldModel S X K D} {W' : WorldModel S' X' K D} (h : W.RelabelledAlong ρ f W') :
    W'.RelabelledAlong ρ.symm f.symm W where
  form := h.form.symm
  importance := by
    rw [h.importance, dist_map_map]
    exact (dist_map_id _ fun x => f.symm_apply_apply x).symm

/-- the relations between world models compose

* `h`, `h'`: `WorldModel.RelabelledAlong ρ f W W'`; `WorldModel.RelabelledAlong ρ' f' W' W''`
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`: the signatures, the states, the scalars and the
  laws of waiting times
* `ρ`, `ρ'`, `f`, `f'`: the relabellings and the bijections of the states
* `W`, `W'`, `W''`: the world models, with `h`, `h'`: each is the one before it, relabelled

The result is that `W''` is `W` relabelled along the compositions. -/
theorem WorldModel.RelabelledAlong.trans {ρ : S.Relabelling S'} {ρ' : S'.Relabelling S''}
    {f : X ≃ X'} {f' : X' ≃ X''} {W : WorldModel S X K D} {W' : WorldModel S' X' K D}
    {W'' : WorldModel S'' X'' K D} (h : W.RelabelledAlong ρ f W')
    (h' : W'.RelabelledAlong ρ' f' W'') :
    W.RelabelledAlong (ρ.trans ρ') (f.trans f') W'' where
  form := h.form.trans h'.form
  importance := by
    rw [h'.importance, h.importance, dist_map_map]
    rfl

end SafeAgents
