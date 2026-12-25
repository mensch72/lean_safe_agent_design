import Trial.Models.ReorderMetrics

/-!
# Trial: every order of a simultaneous event is a reordering (plan task 4.4)

`PlayedForm.IsReordering` is a closure of swaps between models on the same states.  This file shows
that it contains what the plan means by reordering the hidden sub-moves within an event, for any
number of sub-moves: in the models of `GroupEvents.game`, whose events are simultaneous moves of a
group written one after the other, any permutation of the order in which the group of one event
moves is a reordering, whatever profile is played (`GroupEvents.isModelReordering`, for orders that
differ at finitely many states).  The members of a group may be players and chance.  The waypoint
chain, the linear metrics that read the model at its waypoints only and GAC are the same for any two
orders, also if they differ at infinitely many states (`GroupEvents.waypointChain_eq`,
`GroupEvents.waypointValue_eq`, `GroupEvents.gac_eq`).

The states are pairs of a state between events and the record of the sub-moves already made in the
current event, so the middle states of every order are states of one and the same model.  The
movers see the state between events only.
-/

namespace SafeAgents

/-- **a model whose events are simultaneous moves of a group**, without the order in which the
members of a group are written down.  Each member of the group moves once in the event and sees
only the state before the event; what it does is recorded; the event ends when all have moved.

* `S`: the signature; a member of a group is an event type, moved by its owner
* `X`: the states between events
* `R`: the records of one sub-move
* `K`: the scalars

The result is a type of records. -/
structure GroupEvents (S : GameSig) (X R K : Type) where
  /-- what each mover sees at a state between events -/
  info : S.M → X → S.B
  /-- the law of the record of a sub-move, given the state before the event, the member and its
  action: for a player the action itself (`R = S.A`, a point mass), for chance the outcome -/
  draw : X → S.E → S.A → FinDist K R
  /-- the landing law of an event from the state before it, given the records of its group -/
  land : X → (S.E → Option R) → FinDist K X
  /-- the law of the waiting time of an event, given the states before and after it; what else it
  depends on has to be recorded in the state after it -/
  hold : X → X → WaitLaw K
  /-- the rank of a state between events -/
  rank : X → ℕ

namespace GroupEvents

variable {S : GameSig} {X R K : Type}

/-- the member of the group that moves next: the first one in the order with no record

* `S`, `R`: the signature and the records
* `l`: the order of the group
* `f`: the records so far

The result is an event type, or `none` if all have moved. -/
def next (l : List S.E) (f : S.E → Option R) : Option S.E := l.find? fun e => (f e).isNone

/-- all members of the group but `e` have moved, so that the sub-move of `e` ends the event

* `S`, `R`: the signature and the records
* `l`: the order of the group
* `f`: the records so far
* `e`: a member of the group

The result is a Boolean. -/
def isLast (l : List S.E) (f : S.E → Option R) (e : S.E) : Bool :=
  l.all fun e' => decide (e' = e) || (f e').isSome

/-- **the model in which the group of the event at `x` moves in the order `ord x`**: one hidden
sub-move for each member, which records what it does, and the last one lands by the law of the
event, as a waypoint, with an empty record.  A state with an empty group is terminal.  Only the
last sub-move takes time.

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[Semiring K]`: the scalars form a semiring
* `M`: the model without the orders
* `ord`: the order in which the group of the event at each state moves

The result is an event game form on the pairs of a state between events and a table of records. -/
def game [Semiring K] (M : GroupEvents S X R K) (ord : X → List S.E) :
    EventGameForm S (X × (S.E → Option R)) K where
  info i z := M.info i z.1
  pre z := (next (ord z.1) z.2).elim FinDist.zero fun e => FinDist.pure (e, z)
  land e z a := (M.draw z.1 e a).bind fun o =>
    if isLast (ord z.1) z.2 e then
      (M.land z.1 (Function.update z.2 e (some o))).map fun x' => (x', fun _ => none)
    else FinDist.pure (z.1, Function.update z.2 e (some o))
  hold m := if isLast (ord m.y.1) m.y.2 m.e then M.hold m.y.1 m.dst.1 else WaitLaw.none
  wp e z := isLast (ord z.1) z.2 e
  rank z := M.rank z.1 + (ord z.1).countP fun e => (z.2 e).isNone

/-- the laws of the orders: no member is listed twice, and an event lowers the rank by at least the
size of the next group, which leaves room for its sub-moves

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[Zero K]`: the weight 0
* `M`: the model without the orders
* `ord`: the order in which the group of the event at each state moves

The result is the proposition that both clauses below hold. -/
structure Law [Zero K] (M : GroupEvents S X R K) (ord : X → List S.E) : Prop where
  /-- no member is listed twice -/
  nodup : ∀ x, (ord x).Nodup
  /-- an event lowers the rank by at least the size of the next group -/
  rank : ∀ x f x', (M.land x f).Charges x' → M.rank x' + (ord x').length ≤ M.rank x

/-- a test of all entries does not depend on their order.

* `α`: the type of the entries
* `l`, `l'`: two lists
* `h`: `l'` is a permutation of `l`
* `p`: the test

The result is the equality of the two answers. -/
private theorem all_perm {α : Type} {l l' : List α} (h : l.Perm l') (p : α → Bool) :
    l.all p = l'.all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun a => by rw [h.mem_iff]

/-- a stronger test that fails at an entry where the weaker one holds counts fewer entries.

* `α`: the type of the entries
* `p`, `q`: the weaker and the stronger test
* `h`: `q` implies `p`
* `a`: an entry
* `hp`, `hq`: `p` holds and `q` fails at `a`
* `l`: a list that contains `a` (the unnamed hypothesis)

The result is the strict inequality of the two counts. -/
private theorem countP_lt {α : Type} {p q : α → Bool} (h : ∀ x, q x = true → p x = true) {a : α}
    (hp : p a = true) (hq : q a = false) :
    ∀ {l : List α}, a ∈ l → l.countP q < l.countP p
  | b :: l, hm => by
    have hle : l.countP q ≤ l.countP p := List.countP_mono_left fun x _ => h x
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [hp, hq]
      omega
    · have := countP_lt h hp hq hm
      have hb := h b
      simp only [List.countP_cons]
      split_ifs <;> simp_all

/-- the laws of the orders are kept by permutations

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[Zero K]`: the weight 0
* `M`: the model without the orders
* `ord`, `ord'`: two orders
* `h`: the laws for the first
* `hp`: at every state the second is a permutation of the first

The result is the laws for the second. -/
theorem Law.perm [Zero K] {M : GroupEvents S X R K} {ord ord' : X → List S.E} (h : M.Law ord)
    (hp : ∀ x, (ord x).Perm (ord' x)) : M.Law ord' where
  nodup x := (hp x).nodup_iff.1 (h.nodup x)
  rank x f x' hx := (hp x').length_eq ▸ h.rank x f x' hx

/-- every move of the model lowers the rank

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[Semiring K]`: the scalars form a semiring
* `M`: the model without the orders
* `ord`: the orders
* `h`: the laws of the orders

The result is the rank law of `M.game ord`. -/
theorem Law.rankLaw [Semiring K] {M : GroupEvents S X R K} {ord : X → List S.E} (h : M.Law ord) :
    (M.game ord).RankLaw := by
  rintro ⟨z, e, y, a, z'⟩ ⟨hp, -, hl⟩
  simp only [game] at hp hl ⊢
  cases hn : next (ord z.1) z.2 with
  | none =>
    rw [hn] at hp
    obtain ⟨_, hw, -⟩ := hp
    simp [FinDist.zero] at hw
  | some e₀ =>
    rw [hn] at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
    have hmem := List.mem_of_find?_eq_some hn
    have hnone := List.find?_some hn
    obtain ⟨o, _, hl⟩ := FinDist.Charges.of_bind hl
    split_ifs at hl with hd
    · obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 hl
      have h1 := h.rank _ _ _ hx'
      have h2 : 0 < (ord y.1).countP fun e => (y.2 e).isNone :=
        List.countP_pos_iff.2 ⟨e, hmem, hnone⟩
      simp only [Option.isNone_none, List.countP_true]
      omega
    · rw [FinDist.Charges.of_pure hl]
      refine Nat.add_lt_add_left (countP_lt (a := e) ?_ hnone (by simp) hmem) _
      intro x hx
      by_cases hxe : x = e
      · subst hxe; simp at hx
      · simpa [Function.update_of_ne hxe] using hx

/-! ### Two adjacent members of a group exchanged -/

section Swap

variable [CommSemiring K] {M : GroupEvents S X R K} {ord ord' : X → List S.E}

/-- which events are recorded after a new entry.

* `S`, `R`: the signature and the type of the recorded values
* `f`: the record
* `e`, `o`: the event that gets an entry, and the entry
* `e'`: the event that is read

The result: `e'` has an entry afterwards exactly when it is `e` or had one before. -/
private theorem isSome_update {f : S.E → Option R} {e : S.E} (o : R) (e' : S.E) :
    (Function.update f e (some o) e').isSome = (decide (e' = e) || (f e').isSome) := by
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

/-- where the same member moves next, the two models take the same step

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: two orders
* `hp`: at every state the second is a permutation of the first
* `δ`: the weight function on laws of waiting times
* `π`: the profile
* `z`: the state
* `hn`: the same member moves next at `z`

The result is that the two models, with `π` played, take the same step at `z`. -/
theorem isSameStepAt (hp : ∀ x, (ord x).Perm (ord' x)) (δ : WaitLaw K → K) (π : Profile S K)
    {z : X × (S.E → Option R)} (hn : next (ord z.1) z.2 = next (ord' z.1) z.2) :
    EventGameForm.IsSameStepAt (M.game ord) (M.game ord') ((M.game ord).lift π)
      ((M.game ord').lift π) ((M.game ord).weight δ) ((M.game ord').weight δ) z := by
  have hd : ∀ x f e, isLast (R := R) (ord x) f e = isLast (ord' x) f e :=
    fun x f e => all_perm (hp x) _
  refine .of_data (by simp only [game, hn]) (fun _ _ _ => rfl) (fun e y a _ => ?_)
    (fun e y _ => all_perm (hp y.1) _) (fun e y a x' _ => ?_)
  · simp only [game, hd]
  · simp only [EventGameForm.weight, game, hd]

/-- the weighted law of the state after the last two sub-moves considered, given all records

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `δ`: the weight function on laws of waiting times
* `x`: the state before the event
* `last`: the event ends here
* `g`: the records

The result is the landing law of the event with its weight if the event ends, and the point mass at
the records otherwise. -/
noncomputable def after (M : GroupEvents S X R K) (δ : WaitLaw K → K) (x : X) (last : Bool)
    (g : S.E → Option R) : Meas K (X × (S.E → Option R)) :=
  (if last then (M.land x g).map fun x' => (x', fun _ => none) else FinDist.pure (x, g)).expect
    fun z' => δ (if last then M.hold x z'.1 else WaitLaw.none) • Finsupp.single z' (1 : K)

/-- what a model does at a state where the group has moved up to two adjacent members: the first of
them moves, hidden, then the second, whatever the record of the first; and the composed landing law
of the two

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`: the orders
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `π`: the profile
* `z`: the state
* `l₁`, `l₂`, `e₁`, `e₂`, `hne`, `hl`: the order at `z.1` is `l₁`, `e₁`, `e₂`, `l₂`, with `e₁ ≠ e₂`
* `h₁`, `he₁`, `he₂`: all of `l₁` have moved, `e₁` and `e₂` have not

The result is the pair of hidden sub-moves at `z` and, for all actions, its composed landing law:
the two records are drawn independently and entered in the table. -/
theorem game_pair {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1) (π : Profile S K)
    {z : X × (S.E → Option R)} {l₁ l₂ : List S.E} {e₁ e₂ : S.E} (hne : e₁ ≠ e₂)
    (hl : ord z.1 = l₁ ++ e₁ :: e₂ :: l₂) (h₁ : ∀ e ∈ l₁, (z.2 e).isSome = true)
    (he₁ : z.2 e₁ = none) (he₂ : z.2 e₂ = none) :
    EventGameForm.IsHiddenPairAt (M.game ord) ((M.game ord).lift π) z e₁ e₂
        (fun _ => π e₂ (M.info (S.owner e₂) z.1))
        ((ord z.1).all fun e => decide (e = e₁) || decide (e = e₂) || (z.2 e).isSome) ∧
      ∀ a₁ a₂, ((M.game ord).pairLaw ((M.game ord).weight δ) z e₁ e₂ a₁ a₂).toFinsupp
        = (M.draw z.1 e₁ a₁).expect fun o₁ => (M.draw z.1 e₂ a₂).expect fun o₂ =>
            M.after δ z.1 ((ord z.1).all fun e => decide (e = e₁) || decide (e = e₂) ||
              (z.2 e).isSome)
              (Function.update (Function.update z.2 e₁ (some o₁)) e₂ (some o₂)) := by
  have hf : isLast (ord z.1) z.2 e₁ = false := by
    refine List.all_eq_false.2 ⟨e₂, by simp [hl], ?_⟩
    simp [he₂, hne.symm]
  have hn : next (ord z.1) z.2 = some e₁ := by
    have : l₁.find? (fun e => (z.2 e).isNone) = none :=
      List.find?_eq_none.2 fun e he => by simp [Option.isSome_iff_ne_none.1 (h₁ e he)]
    simp [next, hl, this, he₁]
  have hn₂ : ∀ o, next (ord z.1) (Function.update z.2 e₁ (some o)) = some e₂ := by
    intro o
    have : l₁.find? (fun e => (Function.update z.2 e₁ (some o) e).isNone) = none := by
      refine List.find?_eq_none.2 fun e he => ?_
      have := isSome_update (f := z.2) (e := e₁) o e
      rw [h₁ e he, Bool.or_true] at this
      simp [Option.isSome_iff_ne_none.1 this]
    simp [next, hl, this, Function.update_of_ne hne.symm, he₂]
  have hf₂ : ∀ o, isLast (ord z.1) (Function.update z.2 e₁ (some o)) e₂
      = (ord z.1).all fun e => decide (e = e₁) || decide (e = e₂) || (z.2 e).isSome := by
    intro o
    simp only [isLast, isSome_update]
    congr 1
    funext e
    cases decide (e = e₁) <;> cases decide (e = e₂) <;> rfl
  have hy : ∀ a₁ y, ((M.game ord).land e₁ z a₁).Charges y →
      ∃ o, y = (z.1, Function.update z.2 e₁ (some o)) := by
    intro a₁ y hy
    obtain ⟨o, _, hy⟩ := FinDist.Charges.of_bind hy
    rw [hf] at hy
    exact ⟨o, FinDist.Charges.of_pure hy⟩
  refine ⟨⟨by simp [game, hn], hf, fun a₁ _ y h => ?_, fun a₁ _ y h => ?_, fun a₁ _ y h => ?_⟩,
    fun a₁ a₂ => ?_⟩
  · obtain ⟨o, rfl⟩ := hy a₁ y h
    simp [game, hn₂]
  · obtain ⟨o, rfl⟩ := hy a₁ y h
    exact hf₂ o
  · obtain ⟨o, rfl⟩ := hy a₁ y h
    rfl
  · unfold FinDist.toFinsupp
    simp only [EventGameForm.pairLaw, EventGameForm.weight, game, FinDist.expect_bind,
      FinDist.expect_reweight, hf, hf₂, Bool.false_eq_true, ite_false, FinDist.expect_pure, hδ,
      one_mul, after]

/-- **exchanging two adjacent members of the group is a swap of hidden sub-moves** at the states
where the group has moved up to these two, whatever profile is played

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `hp`: at every state the second is a permutation of the first
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `π`: the profile
* `z`: the state
* `l₁`, `l₂`, `e₁`, `e₂`, `hne`, `hl`, `hl'`: at `z.1` the first order is `l₁`, `e₁`, `e₂`, `l₂`,
  the second `l₁`, `e₂`, `e₁`, `l₂`, with `e₁ ≠ e₂`
* `h₁`, `he₁`, `he₂`: all of `l₁` have moved, `e₁` and `e₂` have not

The result is that the swap relation holds at `z` for a flag, the two members acting
independently. -/
theorem exists_isHiddenSwapAt (hp : ∀ x, (ord x).Perm (ord' x)) {δ : WaitLaw K → K}
    (hδ : δ WaitLaw.none = 1) (π : Profile S K) {z : X × (S.E → Option R)}
    {l₁ l₂ : List S.E} {e₁ e₂ : S.E} (hne : e₁ ≠ e₂) (hl : ord z.1 = l₁ ++ e₁ :: e₂ :: l₂)
    (hl' : ord' z.1 = l₁ ++ e₂ :: e₁ :: l₂) (h₁ : ∀ e ∈ l₁, (z.2 e).isSome = true)
    (he₁ : z.2 e₁ = none) (he₂ : z.2 e₂ = none) :
    ∃ last, EventGameForm.IsHiddenSwapAt (M.game ord) (M.game ord') ((M.game ord).lift π)
      ((M.game ord').lift π) ((M.game ord).weight δ) ((M.game ord').weight δ) z e₁ e₂
      (fun _ => π e₂ (M.info (S.owner e₂) z.1)) (fun _ => π e₁ (M.info (S.owner e₁) z.1))
      last := by
  have hlast : ((ord' z.1).all fun e => decide (e = e₂) || decide (e = e₁) || (z.2 e).isSome)
      = (ord z.1).all fun e => decide (e = e₁) || decide (e = e₂) || (z.2 e).isSome := by
    rw [all_perm (hp z.1).symm]
    congr 1
    funext e
    cases decide (e = e₁) <;> cases decide (e = e₂) <;> rfl
  obtain ⟨p, pl⟩ := game_pair (M := M) hδ π hne hl h₁ he₁ he₂
  obtain ⟨q, ql⟩ := game_pair (M := M) hδ π hne.symm hl' h₁ he₂ he₁
  rw [hlast] at q
  refine ⟨_, p, q, EventGameForm.jointLaw_const _ _, fun a₁ _ a₂ _ => ?_⟩
  rw [pl, ql, hlast, FinDist.expect_comm]
  simp only [Function.update_comm hne]

end Swap

/-! ### Every permutation of the order of a group -/

section Main

variable [CommSemiring K] {M : GroupEvents S X R K} {ord ord' : X → List S.E}

/-- orders that differ at each state by at most one exchange of two adjacent members give a
reordering of models in one step

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hs`: at each state the orders are equal or differ by an exchange of two adjacent members

The result is the reordering of models at all states. -/
theorem isModelReordering_adjacent (h : M.Law ord) {δ : WaitLaw K → K}
    (hδ : δ WaitLaw.none = 1)
    (hs : ∀ x, ord x = ord' x ∨ ∃ l₁ l₂ e₁ e₂, ord x = l₁ ++ e₁ :: e₂ :: l₂ ∧
      ord' x = l₁ ++ e₂ :: e₁ :: l₂) :
    PlayedForm.IsModelReordering (fun _ => True) (M.game ord, (M.game ord).weight δ)
      (M.game ord', (M.game ord').weight δ) := by
  have hp : ∀ x, (ord x).Perm (ord' x) := by
    intro x
    rcases hs x with hx | ⟨l₁, l₂, e₁, e₂, hx, hx'⟩
    · rw [hx]
    · rw [hx, hx']
      exact (List.Perm.swap e₂ e₁ l₂).append_left l₁
  refine Relation.ReflTransGen.single fun π hπ => ⟨⟨h.rankLaw, fun e _ a ha => hπ e _ a ha⟩,
    ⟨(h.perm hp).rankLaw, fun e _ a ha => hπ e _ a ha⟩, fun _ => True, fun _ _ => trivial, ?_⟩
  intro z _
  rcases hs z.1 with hx | ⟨l₁, l₂, e₁, e₂, hx, hx'⟩
  · exact Or.inl ⟨isSameStepAt hp δ π (by rw [hx]), fun _ _ => trivial⟩
  · have hne : e₁ ≠ e₂ := by
      have hnd := h.nodup z.1
      rw [hx] at hnd
      have := (List.nodup_append.1 hnd).2.1
      rintro rfl
      simp at this
    by_cases hall : (∀ e ∈ l₁, (z.2 e).isSome = true) ∧ z.2 e₁ = none ∧ z.2 e₂ = none
    · obtain ⟨last, hd⟩ := exists_isHiddenSwapAt hp hδ π hne hx hx' hall.1 hall.2.1 hall.2.2
      exact Or.inr ⟨e₁, e₂, _, _, last, hd, fun _ _ _ _ => trivial⟩
    · refine Or.inl ⟨isSameStepAt hp δ π ?_, fun _ _ => trivial⟩
      simp only [next, hx, hx', List.find?_append, List.find?_cons]
      cases h0 : l₁.find? fun e => (z.2 e).isNone with
      | some e => rfl
      | none =>
        have h1 : ∀ e ∈ l₁, (z.2 e).isSome = true := fun e he => by
          have := List.find?_eq_none.1 h0 e he
          cases hz : z.2 e <;> simp_all
        cases h2 : z.2 e₁ with
        | some a => cases z.2 e₂ <;> rfl
        | none =>
          cases h3 : z.2 e₂ with
          | some a => rfl
          | none => exact absurd ⟨h1, h2, h3⟩ hall

/-- **any permutation of the order within one event is a reordering**: the orders agree at every
state but `x₀`, and there the second is a permutation of the first

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `x₀`: the state before the event
* `hx`: the orders agree at the other states
* `hp`: at `x₀` the second order is a permutation of the first

The result is the reordering of models at all states. -/
theorem isModelReordering_event (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    {x₀ : X} (hx : ∀ x, x ≠ x₀ → ord x = ord' x) (hp : (ord x₀).Perm (ord' x₀)) :
    PlayedForm.IsModelReordering (fun _ => True) (M.game ord, (M.game ord).weight δ)
      (M.game ord', (M.game ord').weight δ) := by
  suffices H : ∀ {l l' : List S.E}, l.Perm l' → ∀ (pre : List S.E) (ord ord' : X → List S.E),
      M.Law ord → (∀ x, x ≠ x₀ → ord x = ord' x) → ord x₀ = pre ++ l → ord' x₀ = pre ++ l' →
      PlayedForm.IsModelReordering (fun _ => True) (M.game ord, (M.game ord).weight δ)
        (M.game ord', (M.game ord').weight δ) from H hp [] ord ord' h hx rfl rfl
  intro l l' hll
  induction hll with
  | nil =>
    intro pre ord ord' _ hx h1 h2
    have : ord = ord' := funext fun x => by
      by_cases hxx : x = x₀
      · subst hxx; rw [h1, h2]
      · exact hx x hxx
    subst this
    exact Relation.ReflTransGen.refl
  | cons a _ ih =>
    intro pre ord ord' h hx h1 h2
    exact ih (pre ++ [a]) ord ord' h hx (by simp [h1]) (by simp [h2])
  | swap a b l =>
    intro pre ord ord' h hx h1 h2
    refine isModelReordering_adjacent h hδ fun x => ?_
    by_cases hxx : x = x₀
    · subst hxx; exact Or.inr ⟨pre, l, b, a, h1, h2⟩
    · exact Or.inl (hx x hxx)
  | @trans l₁ l₂ l₃ hab _ ih₁ ih₂ =>
    intro pre ord ord' h hx h1 h2
    classical
    have e2 : Function.update ord x₀ (pre ++ l₂) x₀ = pre ++ l₂ := Function.update_self ..
    have e3 : ∀ x, x ≠ x₀ → ord x = Function.update ord x₀ (pre ++ l₂) x :=
      fun x hxx => (Function.update_of_ne hxx _ _).symm
    have hL : M.Law (Function.update ord x₀ (pre ++ l₂)) := h.perm fun x => by
      by_cases hxx : x = x₀
      · subst hxx; rw [h1, e2]; exact hab.append_left pre
      · rw [← e3 x hxx]
    exact (ih₁ pre ord _ h e3 h1 e2).trans
      (ih₂ pre _ ord' hL (fun x hxx => (e3 x hxx).symm.trans (hx x hxx)) e2 h2)

/-- **any permutations of the orders within finitely many events are a reordering**

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `hfin`: they differ at finitely many states (for example because there are finitely many)

The result is the reordering of models at all states. -/
theorem isModelReordering (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) (hfin : {x | ord x ≠ ord' x}.Finite) :
    PlayedForm.IsModelReordering (fun _ => True) (M.game ord, (M.game ord).weight δ)
      (M.game ord', (M.game ord').weight δ) := by
  classical
  suffices H : ∀ (T : Finset X) (ord : X → List S.E), M.Law ord → (∀ x, (ord x).Perm (ord' x)) →
      (∀ x, x ∉ T → ord x = ord' x) →
      PlayedForm.IsModelReordering (fun _ => True) (M.game ord, (M.game ord).weight δ)
        (M.game ord', (M.game ord').weight δ) from
    H hfin.toFinset ord h hp fun x hx => by simpa using hx
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro ord _ _ hT
    have : ord = ord' := funext fun x => hT x (Finset.notMem_empty x)
    subst this
    exact Relation.ReflTransGen.refl
  | insert x₀ T _ ih =>
    intro ord h hp hT
    have e2 : Function.update ord x₀ (ord' x₀) x₀ = ord' x₀ := Function.update_self ..
    have e3 : ∀ x, x ≠ x₀ → ord x = Function.update ord x₀ (ord' x₀) x :=
      fun x hxx => (Function.update_of_ne hxx _ _).symm
    have hp₁ : ∀ x, (ord x).Perm (Function.update ord x₀ (ord' x₀) x) := fun x => by
      by_cases hxx : x = x₀
      · subst hxx; rw [e2]; exact hp x
      · rw [← e3 x hxx]
    refine (isModelReordering_event h hδ e3 (by rw [e2]; exact hp x₀)).trans
      (ih _ (h.perm hp₁) (fun x => (hp₁ x).symm.trans (hp x)) fun x hx => ?_)
    by_cases hxx : x = x₀
    · subst hxx; exact e2
    · rw [← e3 x hxx]
      exact hT x (by simp [hxx, hx])

/-- **the linear metrics that read the model at its waypoints only do not depend on the order in
which the hidden moves of simultaneous events are written down**, whatever profile is played.  The
orders may differ at infinitely many states, where `IsReordering`, a finite chain, need not hold:
the proof changes the order of the event at `z` and goes on by induction on the rank.

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values, a module over `K`
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `π`, `hπ`: a profile that charges only actions of the menus
* `r`, `k`, `cont`: the contribution and the factor of a waypoint, the value at terminal states
* `z`: the state

The result is that the two values at `z` agree. -/
theorem waypointValue_eq {V : Type} [AddCommMonoid V] [Module K V] (h : M.Law ord)
    {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1) (hp : ∀ x, (ord x).Perm (ord' x))
    {π : Profile S K} (hπ : π.OnMenu) (r : X × (S.E → Option R) → V)
    (k : X × (S.E → Option R) → K) (cont : X × (S.E → Option R) → V)
    (z : X × (S.E → Option R)) :
    (M.game ord).waypointValue ((M.game ord).weight δ) ((M.game ord).lift π) r k cont z
      = (M.game ord').waypointValue ((M.game ord').weight δ) ((M.game ord').lift π) r k cont z := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, (M.game ord).rank z = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing ord z with
  | _ N ih =>
    obtain ⟨o, ho⟩ : ∃ o, o = Function.update ord z.1 (ord' z.1) := ⟨_, rfl⟩
    have e2 : o z.1 = ord' z.1 := by rw [ho]; exact Function.update_self ..
    have e3 : ∀ x, x ≠ z.1 → ord x = o x := fun x hx => by
      rw [ho]; exact (Function.update_of_ne hx _ _).symm
    have hp₁ : ∀ x, (ord x).Perm (o x) := fun x => by
      by_cases hx : x = z.1
      · rw [hx, e2]; exact hp z.1
      · rw [← e3 x hx]
    have hp₂ : ∀ x, (o x).Perm (ord' x) := fun x => (hp₁ x).symm.trans (hp x)
    have h₂ := h.perm hp₁
    have hσ : ((M.game o).lift π).OnMenu (M.game o) := fun e _ a ha => hπ e _ a ha
    have hσ' : ((M.game ord').lift π).OnMenu (M.game ord') := fun e _ a ha => hπ e _ a ha
    have hs := isSameStepAt (M := M) hp₂ δ π (z := z) (by rw [e2])
    have hr : (M.game o).rank z = N := by
      rw [← hN]
      simp only [game, (hp₁ z.1).countP_eq]
    refine (((isModelReordering_event h hδ e3 (hp₁ z.1)).isReordering hπ).waypointValue_eq r k cont
      (x := z) trivial).trans ?_
    change (M.game o).waypointValue ((M.game o).weight δ) ((M.game o).lift π) r k cont z = _
    rw [(M.game o).waypointValue_eq h₂.rankLaw _ _ hσ,
      (M.game ord').waypointValue_eq (h.perm hp).rankLaw _ _ hσ', hs.term]
    congr 1
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← hs.law]
    apply Meas.expect_congr
    intro m hm
    have hmove := (M.game o).moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    have hlt := h₂.rankLaw m hmove.2.1
    rw [hmove.1, hr] at hlt
    rw [hs.wp m hm, ih _ hlt h₂ hp₂ _ rfl]

/-- **the next-waypoint kernel, the composed kernel of a simultaneous event, does not depend on the
order in which its hidden moves are written down**, whatever profile is played

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `π`, `hπ`: a profile that charges only actions of the menus
* `z`: the state

The result is that the next-waypoint kernels at `z` agree. -/
theorem nextWaypointAt_eq (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) {π : Profile S K} (hπ : π.OnMenu)
    (z : X × (S.E → Option R)) :
    (M.game ord).nextWaypointAt ((M.game ord).weight δ) ((M.game ord).lift π) z
      = (M.game ord').nextWaypointAt ((M.game ord').weight δ) ((M.game ord').lift π) z := by
  rw [EventGameForm.nextWaypointAt_eq_waypointValue, EventGameForm.nextWaypointAt_eq_waypointValue]
  exact waypointValue_eq (V := Meas K (X × (S.E → Option R))) h hδ hp hπ _ _ _ z

/-- **the waypoint chain does not depend on the order in which the hidden moves of simultaneous
events are written down**, whatever profile is played

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `π`, `hπ`: a profile that charges only actions of the menus
* `n`: the number of waypoints
* `z`: the start state

The result is that the laws of the `n`-th waypoint from `z` agree. -/
theorem waypointChain_eq (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) {π : Profile S K} (hπ : π.OnMenu) (n : ℕ)
    (z : X × (S.E → Option R)) :
    (M.game ord).waypointChain ((M.game ord).weight δ) ((M.game ord).lift π) n z
      = (M.game ord').waypointChain ((M.game ord').weight δ) ((M.game ord').lift π) n z :=
  EventGameForm.waypointChain_congr (W := fun _ => True) (fun _ _ _ _ => trivial)
    (fun y _ => nextWaypointAt_eq h hδ hp hπ y) n trivial

/-- **the joint law of the first `n` waypoints does not depend on the order in which the hidden
moves of simultaneous events are written down**, whatever profile is played

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `π`, `hπ`: a profile that charges only actions of the menus
* `n`: the number of waypoints
* `z`: the start state

The result is that the joint laws of the first `n` waypoints from `z` agree. -/
theorem waypointPath_eq (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) {π : Profile S K} (hπ : π.OnMenu) (n : ℕ)
    (z : X × (S.E → Option R)) :
    (M.game ord).waypointPath ((M.game ord).weight δ) ((M.game ord).lift π) n z
      = (M.game ord').waypointPath ((M.game ord').weight δ) ((M.game ord').lift π) n z :=
  EventGameForm.waypointPath_congr (W := fun _ => True) (fun _ _ _ _ => trivial)
    (fun y _ => nextWaypointAt_eq h hδ hp hπ y) n trivial

/-- **GAC does not depend on the order in which the hidden moves of simultaneous events are written
down**, whatever profile is played

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `π`, `hπ`: a profile that charges only actions of the menus
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `z`: the state

The result is that the goal-attainment capabilities at `z` agree. -/
theorem gac_eq (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) {π : Profile S K} (hπ : π.OnMenu)
    (g : X × (S.E → Option R) → Bool) (cont : X × (S.E → Option R) → K)
    (z : X × (S.E → Option R)) :
    (M.game ord).gac ((M.game ord).weight δ) ((M.game ord).lift π) g cont z
      = (M.game ord').gac ((M.game ord').weight δ) ((M.game ord').lift π) g cont z := by
  unfold EventGameForm.gac
  rw [EventGameForm.gacBelow_eq_waypointValue, EventGameForm.gacBelow_eq_waypointValue,
    waypointValue_eq h hδ hp hπ]

end Main

end GroupEvents

end SafeAgents
