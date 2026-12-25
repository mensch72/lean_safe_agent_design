import Trial.Models.ReorderMetrics

/-!
# Trial: every order of a simultaneous event is a reordering (plan task 4.4)

`PlayedForm.IsReordering` is a closure of swaps between models on the same states.  This file shows
that it contains what the plan means by reordering the hidden sub-moves within an event, for any
number of sub-moves: in the models of `GroupEvents.game`, whose events are simultaneous moves of a
group written one after the other, any permutation of the order in which the group of one event
moves is a reordering, whatever profile is played (`GroupEvents.isModelReordering`).

The states are pairs of a state between events and the record of the actions already taken in the
current event, so the middle states of every order are states of one and the same model.  The movers
see the state between events only.
-/

namespace SafeAgents

/-- **a model whose events are simultaneous moves of a group**, without the order in which the
members of a group are written down.  Each member of the group moves once in the event and sees
only the state before the event; the event ends when all have moved.

* `S`: the signature
* `X`: the states between events
* `K`: the scalars

The result is a type of records. -/
structure GroupEvents (S : GameSig) (X K : Type) where
  /-- what each mover sees at a state between events -/
  info : S.M → X → S.B
  /-- the landing law of an event from the state before it, given the actions taken -/
  land : X → (S.E → Option S.A) → FinDist K X
  /-- the law of the waiting time of an event, given the actions taken and the state after it -/
  hold : X → (S.E → Option S.A) → X → WaitLaw K
  /-- the rank of a state between events -/
  rank : X → ℕ

namespace GroupEvents

variable {S : GameSig} {X K : Type}

/-- the member of the group that moves next: the first one in the order with no action recorded

* `S`: the signature
* `l`: the order of the group
* `f`: the actions recorded so far

The result is an event type, or `none` if all have moved. -/
def next (l : List S.E) (f : S.E → Option S.A) : Option S.E := l.find? fun e => (f e).isNone

/-- the whole group has moved

* `S`: the signature
* `l`: the order of the group
* `f`: the actions recorded so far

The result is a Boolean. -/
def done (l : List S.E) (f : S.E → Option S.A) : Bool := l.all fun e => (f e).isSome

/-- **the model in which the group of the event at `x` moves in the order `ord x`**: one hidden
sub-move for each member, which records its action, and the last one lands by the law of the event,
as a waypoint, with an empty record.  A state with an empty group is terminal.  Only the last
sub-move takes time.

* `S`, `X`, `K`: the signature, the states between events and the scalars
* `[Semiring K]`: the scalars form a semiring
* `M`: the model without the orders
* `ord`: the order in which the group of the event at each state moves

The result is an event game form on the pairs of a state between events and a record. -/
def game [Semiring K] (M : GroupEvents S X K) (ord : X → List S.E) :
    EventGameForm S (X × (S.E → Option S.A)) K where
  info i z := M.info i z.1
  pre z := (next (ord z.1) z.2).elim FinDist.zero fun e => FinDist.pure (e, z)
  land e z a := if done (ord z.1) (Function.update z.2 e (some a)) then
      (M.land z.1 (Function.update z.2 e (some a))).map fun x' => (x', fun _ => none)
    else FinDist.pure (z.1, Function.update z.2 e (some a))
  hold m := if done (ord m.y.1) (Function.update m.y.2 m.e (some m.a)) then
      M.hold m.y.1 (Function.update m.y.2 m.e (some m.a)) m.dst.1 else WaitLaw.none
  wp e z := (ord z.1).all fun e' => decide (e' = e) || (z.2 e').isSome
  rank z := M.rank z.1 + (ord z.1).countP fun e => (z.2 e).isNone

/-- the laws of the orders: no member is listed twice, and an event lowers the rank by at least the
size of the next group, which leaves room for its sub-moves

* `S`, `X`, `K`: the signature, the states between events and the scalars
* `[Zero K]`: the weight 0
* `M`: the model without the orders
* `ord`: the order in which the group of the event at each state moves

The result is the proposition that both clauses below hold. -/
structure Law [Zero K] (M : GroupEvents S X K) (ord : X → List S.E) : Prop where
  /-- no member is listed twice -/
  nodup : ∀ x, (ord x).Nodup
  /-- an event lowers the rank by at least the size of the next group -/
  rank : ∀ x f x', (M.land x f).Charges x' → M.rank x' + (ord x').length ≤ M.rank x

private theorem all_perm {α : Type} {l l' : List α} (h : l.Perm l') (p : α → Bool) :
    l.all p = l'.all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun a => by rw [h.mem_iff]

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

* `S`, `X`, `K`: the signature, the states between events and the scalars
* `[Zero K]`: the weight 0
* `M`: the model without the orders
* `ord`, `ord'`: two orders
* `h`: the laws for the first
* `hp`: at every state the second is a permutation of the first

The result is the laws for the second. -/
theorem Law.perm [Zero K] {M : GroupEvents S X K} {ord ord' : X → List S.E} (h : M.Law ord)
    (hp : ∀ x, (ord x).Perm (ord' x)) : M.Law ord' where
  nodup x := (hp x).nodup_iff.1 (h.nodup x)
  rank x f x' hx := (hp x').length_eq ▸ h.rank x f x' hx

/-- every move of the model lowers the rank

* `S`, `X`, `K`: the signature, the states between events and the scalars
* `[Semiring K]`: the scalars form a semiring
* `M`: the model without the orders
* `ord`: the orders
* `h`: the laws of the orders

The result is the rank law of `M.game ord`. -/
theorem Law.rankLaw [Semiring K] {M : GroupEvents S X K} {ord : X → List S.E} (h : M.Law ord) :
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

variable [CommSemiring K] {M : GroupEvents S X K} {ord ord' : X → List S.E}

private theorem isSome_update {f : S.E → Option S.A} {e : S.E} (a : S.A) (e' : S.E) :
    (Function.update f e (some a) e').isSome = (decide (e' = e) || (f e').isSome) := by
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

/-- where the same member moves next, the two models take the same step

* `S`, `X`, `K`: the signature, the states between events and the scalars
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
    {z : X × (S.E → Option S.A)} (hn : next (ord z.1) z.2 = next (ord' z.1) z.2) :
    EventGameForm.IsSameStepAt (M.game ord) (M.game ord') ((M.game ord).lift π)
      ((M.game ord').lift π) ((M.game ord).weight δ) ((M.game ord').weight δ) z := by
  have hd : ∀ x f, done (ord x) f = done (ord' x) f := fun x f => all_perm (hp x) _
  refine .of_data (by simp only [game, hn]) (fun _ _ _ => rfl) (fun e y a _ => ?_)
    (fun e y _ => all_perm (hp y.1) _) (fun e y a x' _ => ?_)
  · simp only [game, hd]
  · simp only [EventGameForm.weight, game, hd]

/-- what a model does at a state where the group has moved up to two adjacent members: the first of
them moves, hidden, then the second, whatever the first has done

* `S`, `X`, `K`: the signature, the states between events and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`: the orders
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `z`: the state
* `l₁`, `l₂`, `e₁`, `e₂`, `hne`, `hl`: the order at `z.1` is `l₁`, `e₁`, `e₂`, `l₂`, with `e₁ ≠ e₂`
* `h₁`, `he₁`, `he₂`: all of `l₁` have moved, `e₁` and `e₂` have not

The result is the conjunction of the draw, the landing, the flag and the weight of the first
sub-move, and of the draw and the flag of the second. -/
theorem game_pair {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1) {z : X × (S.E → Option S.A)}
    {l₁ l₂ : List S.E} {e₁ e₂ : S.E} (hne : e₁ ≠ e₂) (hl : ord z.1 = l₁ ++ e₁ :: e₂ :: l₂)
    (h₁ : ∀ e ∈ l₁, (z.2 e).isSome = true) (he₁ : z.2 e₁ = none) (he₂ : z.2 e₂ = none) :
    (M.game ord).pre z = FinDist.pure (e₁, z) ∧
    (∀ a, (M.game ord).land e₁ z a = FinDist.pure (z.1, Function.update z.2 e₁ (some a))) ∧
    (M.game ord).wp e₁ z = false ∧
    (∀ a x', (M.game ord).weight δ ⟨z, e₁, z, a, x'⟩ = 1) ∧
    (∀ a, (M.game ord).pre (z.1, Function.update z.2 e₁ (some a))
      = FinDist.pure (e₂, (z.1, Function.update z.2 e₁ (some a)))) ∧
    (∀ a, (M.game ord).wp e₂ (z.1, Function.update z.2 e₁ (some a))
      = (ord z.1).all fun e => decide (e = e₁) || decide (e = e₂) || (z.2 e).isSome) := by
  have hmem : e₂ ∈ ord z.1 := by simp [hl]
  have hd : ∀ a, done (ord z.1) (Function.update z.2 e₁ (some a)) = false := by
    intro a
    refine List.all_eq_false.2 ⟨e₂, hmem, ?_⟩
    simp [Function.update_of_ne hne.symm, he₂]
  have hn : next (ord z.1) z.2 = some e₁ := by
    have : l₁.find? (fun e => (z.2 e).isNone) = none :=
      List.find?_eq_none.2 fun e he => by simp [Option.isSome_iff_ne_none.1 (h₁ e he)]
    simp [next, hl, this, he₁]
  have hn₂ : ∀ a, next (ord z.1) (Function.update z.2 e₁ (some a)) = some e₂ := by
    intro a
    have : l₁.find? (fun e => (Function.update z.2 e₁ (some a) e).isNone) = none := by
      refine List.find?_eq_none.2 fun e he => ?_
      have := isSome_update (f := z.2) (e := e₁) a e
      rw [h₁ e he, Bool.or_true] at this
      simp [Option.isSome_iff_ne_none.1 this]
    simp [next, hl, this, Function.update_of_ne hne.symm, he₂]
  refine ⟨by simp [game, hn], fun a => by simp [game, hd], ?_, fun a x' => ?_,
    fun a => by simp [game, hn₂], fun a => ?_⟩
  · refine List.all_eq_false.2 ⟨e₂, hmem, ?_⟩
    simp [he₂, hne.symm]
  · simp [EventGameForm.weight, game, hd, hδ]
  · simp only [game, isSome_update]
    congr 1
    funext e
    cases decide (e = e₁) <;> cases decide (e = e₂) <;> rfl

/-- **exchanging two adjacent members of the group is a swap** at the states where the group has
moved up to these two, whatever profile is played

* `S`, `X`, `K`: the signature, the states between events and the scalars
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

The result is data of a swap for which the swap relation holds at `z`. -/
theorem exists_isSwapAt (hp : ∀ x, (ord x).Perm (ord' x)) {δ : WaitLaw K → K}
    (hδ : δ WaitLaw.none = 1) (π : Profile S K) {z : X × (S.E → Option S.A)}
    {l₁ l₂ : List S.E} {e₁ e₂ : S.E} (hne : e₁ ≠ e₂) (hl : ord z.1 = l₁ ++ e₁ :: e₂ :: l₂)
    (hl' : ord' z.1 = l₁ ++ e₂ :: e₁ :: l₂) (h₁ : ∀ e ∈ l₁, (z.2 e).isSome = true)
    (he₁ : z.2 e₁ = none) (he₂ : z.2 e₂ = none) :
    ∃ d, EventGameForm.IsSwapAt (M.game ord) (M.game ord') ((M.game ord).lift π)
      ((M.game ord').lift π) ((M.game ord).weight δ) ((M.game ord').weight δ) z d := by
  have hd : ∀ x f, done (ord x) f = done (ord' x) f := fun x f => all_perm (hp x) _
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := game_pair (M := M) hδ hne hl h₁ he₁ he₂
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := game_pair (M := M) hδ hne.symm hl' h₁ he₂ he₁
  refine ⟨⟨e₁, e₂, fun a => (z.1, Function.update z.2 e₁ (some a)),
    fun a => (z.1, Function.update z.2 e₂ (some a)),
    fun a₁ a₂ => (M.game ord).land e₂ (z.1, Function.update z.2 e₁ (some a₁)) a₂,
    (ord z.1).all fun e => decide (e = e₁) || decide (e = e₂) || (z.2 e).isSome⟩,
    p1, p2, p3, p5, fun _ _ => rfl, p6, q1, q2, q3, q5, fun a₁ a₂ => ?_, fun a₂ => ?_,
    fun _ => rfl, fun _ => rfl, fun a₁ a₂ x' => ?_⟩
  · simp only [game, ← hd, Function.update_comm hne]
  · rw [q6, all_perm (hp z.1).symm]
    congr 1
    funext e
    cases decide (e = e₁) <;> cases decide (e = e₂) <;> rfl
  · rw [p4, q4, one_mul, one_mul]
    simp only [EventGameForm.weight, game, ← hd, Function.update_comm hne]

end Swap

/-! ### Every permutation of the order of a group -/

section Main

variable [CommSemiring K] {M : GroupEvents S X K} {ord ord' : X → List S.E}

/-- orders that differ at each state by at most one exchange of two adjacent members give a
reordering of models in one step

* `S`, `X`, `K`: the signature, the states between events and the scalars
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
    · obtain ⟨d, hd⟩ := exists_isSwapAt hp hδ π hne hx hx' hall.1 hall.2.1 hall.2.2
      exact Or.inr ⟨d, hd, fun _ _ _ _ _ _ => trivial⟩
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

* `S`, `X`, `K`: the signature, the states between events and the scalars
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

* `S`, `X`, `K`: the signature, the states between events and the scalars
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

/-- **the waypoint chain does not depend on the order in which the hidden moves of a simultaneous
event are written down**, whatever profile is played

* `S`, `X`, `K`: the signature, the states between events and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `hfin`: they differ at finitely many states
* `π`, `hπ`: a profile that charges only actions of the menus
* `n`: the number of waypoints
* `z`: the start state

The result is that the laws of the `n`-th waypoint from `z` agree. -/
theorem waypointChain_eq (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) (hfin : {x | ord x ≠ ord' x}.Finite) {π : Profile S K}
    (hπ : π.OnMenu) (n : ℕ) (z : X × (S.E → Option S.A)) :
    (M.game ord).waypointChain ((M.game ord).weight δ) ((M.game ord).lift π) n z
      = (M.game ord').waypointChain ((M.game ord').weight δ) ((M.game ord').lift π) n z :=
  ((isModelReordering h hδ hp hfin).isReordering hπ).waypointChain_eq n trivial

/-- **GAC does not depend on the order in which the hidden moves of a simultaneous event are
written down**, whatever profile is played

* `S`, `X`, `K`: the signature, the states between events and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `hfin`: they differ at finitely many states
* `π`, `hπ`: a profile that charges only actions of the menus
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `z`: the state

The result is that the goal-attainment capabilities at `z` agree. -/
theorem gac_eq (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) (hfin : {x | ord x ≠ ord' x}.Finite) {π : Profile S K}
    (hπ : π.OnMenu) (g : X × (S.E → Option S.A) → Bool) (cont : X × (S.E → Option S.A) → K)
    (z : X × (S.E → Option S.A)) :
    (M.game ord).gac ((M.game ord).weight δ) ((M.game ord).lift π) g cont z
      = (M.game ord').gac ((M.game ord').weight δ) ((M.game ord').lift π) g cont z :=
  ((isModelReordering h hδ hp hfin).isReordering hπ).gac_eq g cont trivial

end Main

end GroupEvents

end SafeAgents
