import SafeAgents.Power.EmbeddingProduct

/-!
# The embedding theorem, point (b): what the other players do in a round of the embedded model

Plan task 3.1 (Phase B), point (b), the second half of `PaperSetting` at the level of the form.
In the general layer "the players other than `h` do not react to the aim of `h`" speaks of the law
of their part of an event (`EventGameForm.othersLaw`), for every profile of the players that are
not believed.  This file computes that law for one round of the image.

* `RoundForm.embPS_eventStart`: in the image an event starts only at the starts of the rounds and
  at states without a move.
* `RoundForm.embPS_eventLaw_others`: the law of what the players other than `h` do in a round, for
  every profile, written with the joint law of the humans' joint action.
* `RoundForm.embPS_othersLaw_congr`: it depends on the joint law only through the actions of the
  humans other than `h`.

The model-level theorems are in `SafeAgents/Power/EmbeddingPaperSetting.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace RoundForm

variable {n : ℕ} {St Ar Ah K V : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Where an event starts in the image**: no event starts at a state inside a round, unless no
move is possible there.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Semiring K]`, `[Nontrivial K]`: the arithmetic of the weights, with `1 ≠ 0`
* `F`: the form
* `s`, `ar`, `as`: the state inside the round (implicit)
* `h`: an event starts there

The result is that the state is terminal in the image. -/
theorem embPS_eventStart [Semiring K] [Nontrivial K] (F : RoundForm n St Ar Ah K) {s : St}
    {ar : Ar} {as : List Ah} (h : F.toGame.EventStart (RoundState.mid s ar as)) :
    F.toGame.isTerminal (RoundState.mid s ar as) = true := by
  by_cases hv : F.validMid s ar as = true
  · exfalso
    obtain ⟨hs, har, hok⟩ := (F.domQB_validMid_iff s ar as).1 hv
    rcases List.eq_nil_or_concat' as with rfl | ⟨l, a, rfl⟩
    · have h1 := h ⟨.round s, RoundMover.robot, .round s, RoundAct.r ar, .mid s ar []⟩
        ⟨⟨1, by simp [toGame, hs, FinDist.pure], one_ne_zero⟩, List.mem_map.2 ⟨ar, har, rfl⟩,
          ⟨1, by simp [toGame, FinDist.pure], one_ne_zero⟩⟩ rfl
      simp [toGame] at h1
    · have hl : l.length < n := by
        have := hok.1
        rw [List.length_append, List.length_singleton] at this
        omega
      have ha : a ∈ F.humanMenu ⟨l.length, hl⟩ s := hok.2 ⟨l.length, hl⟩ a (by simp)
      have hok' : F.OkPrefix s l := ⟨hl.le, fun k b hb => hok.2 k b (by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb)⟩
      have hv' : F.validMid s ar l = true := (F.domQB_validMid_iff s ar l).2 ⟨hs, har, hok'⟩
      have h1 := h ⟨.mid s ar l, RoundMover.human ⟨l.length, hl⟩, .mid s ar l, RoundAct.h a,
          .mid s ar (l ++ [a])⟩
        ⟨⟨1, by simp [toGame, hv', hl, FinDist.pure], one_ne_zero⟩,
          List.mem_map.2 ⟨a, ha, rfl⟩, ⟨1, by simp [toGame, FinDist.pure], one_ne_zero⟩⟩ rfl
      simp [toGame] at h1
  · simp [EventGameForm.isTerminal, toGame, hv, FinDist.zero]

/-- **What the humans other than `h` do in a round** (a device of the proof): the pairs of the
mover and its action, for the entries of the joint action other than number `h`.

* `n`, `Ar`, `Ah`: the number of humans and the actions (implicit)
* `h`: the human left out
* `as`: the actions of the humans, in their order

The result is a list of pairs of a mover and an action. -/
def embPS_others {n : ℕ} {Ar Ah : Type} (h : Fin n) (as : List Ah) :
    List (RoundMover n × RoundAct Ar Ah) :=
  (as.mapIdx fun k a => if k = h.val then none else
    some ((if hk : k < n then RoundMover.human ⟨k, hk⟩ else RoundMover.chance),
      RoundAct.h a)).filterMap id

/-- One more sub-move: it is added to the list of the others unless it is that of `h`.

* `n`, `Ar`, `Ah`: the number of humans and the actions (implicit)
* `h`: the human left out
* `as`: the sub-moves so far
* `a`: the next sub-move
* `hl`: it is that of a human

The result is that equation. -/
theorem embPS_others_append {n : ℕ} {Ar Ah : Type} (h : Fin n) (as : List Ah) (a : Ah)
    (hl : as.length < n) :
    embPS_others (Ar := Ar) h (as ++ [a]) = embPS_others h as ++
      (if as.length = h.val then [] else
        [(RoundMover.human ⟨as.length, hl⟩, RoundAct.h a)]) := by
  unfold embPS_others
  rw [List.mapIdx_concat, List.filterMap_append]
  by_cases hk : as.length = h.val
  · simp [hk]
  · simp [hk, hl]

/-- What the others do is read from the joint action with the entry of `h` removed.

* `n`, `Ar`, `Ah`: the number of humans and the actions (implicit)
* `h`: the human left out
* `as`, `as'`: two joint actions (implicit)
* `hl`, `hl'`: each has one entry per human
* `he`: they agree when the entry of `h` is removed

The result is that the two lists of the others are equal. -/
theorem embPS_others_congr {n : ℕ} {Ar Ah : Type} (h : Fin n) {as as' : List Ah}
    (hl : as.length = n) (hl' : as'.length = n) (he : as.eraseIdx h.val = as'.eraseIdx h.val) :
    embPS_others (Ar := Ar) h as = embPS_others h as' := by
  unfold embPS_others
  congr 1
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
  by_cases hk : k = h.val
  · have h1 : k < as.length := by have := h.isLt; omega
    have h2 : k < as'.length := by have := h.isLt; omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp [hk]
  · have e : ∀ l : List Ah, l[k]? = (l.eraseIdx h.val)[if k < h.val then k else k - 1]? := by
      intro l
      by_cases hlt : k < h.val
      · simp only [hlt, ↓reduceIte]
        rw [List.getElem?_eraseIdx_of_lt hlt]
      · simp only [hlt, ↓reduceIte]
        rw [List.getElem?_eraseIdx_of_ge (by omega), show k - 1 + 1 = k by omega]
    rw [e as, he, ← e as']

/-- The mean of a function of what the others do is read from the law of the joint action with the
entry of `h` removed.

* `n`, `Ar`, `Ah`, `K`, `V`: the number of humans, the actions, the scalars and the values
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the mean
* `h`: the human left out
* `d`, `d'`: two joint laws (implicit)
* `hd`, `hd'`: each charges only lists with one entry per human
* `he`: the laws agree when the entry of `h` is removed (`dropHuman`), up to denotation
* `Θ`: the function of what the others do

The result is the equation of the two means. -/
theorem embPS_expect_others {n : ℕ} {Ar Ah K V : Type} [Semiring K] [AddCommMonoid V]
    [Module K V] (h : Fin n) {d d' : FinDist K (List Ah)}
    (hd : ∀ as, d.Charges as → as.length = n) (hd' : ∀ as, d'.Charges as → as.length = n)
    (he : (dropHuman h d).toFinsupp = (dropHuman h d').toFinsupp)
    (Θ : List (RoundMover n × RoundAct Ar Ah) → V) :
    (d.expect fun as => Θ (embPS_others h as)) = d'.expect fun as => Θ (embPS_others h as) := by
  classical
  let g : List Ah → V := fun l =>
    if hx : ∃ as : List Ah, as.length = n ∧ as.eraseIdx h.val = l then
      Θ (embPS_others h hx.choose) else 0
  have e : ∀ d : FinDist K (List Ah), (∀ as, d.Charges as → as.length = n) →
      (d.expect fun as => Θ (embPS_others h as)) = (dropHuman h d).expect g := by
    intro d hd
    rw [dropHuman, FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have hl := hd p.1 ⟨p.2, hp, hp0⟩
    have hx : ∃ as : List Ah, as.length = n ∧ as.eraseIdx h.val = p.1.eraseIdx h.val :=
      ⟨p.1, hl, rfl⟩
    simp only [g, hx, ↓reduceDIte]
    rw [embPS_others_congr h hl hx.choose_spec.1 hx.choose_spec.2.symm]
  rw [e d hd, e d' hd', ← FinDist.expect_toFinsupp, he, FinDist.expect_toFinsupp]

/-- **The law of one event, one move unfolded.**

* `S`, `X`, `D`, `K`, `V`: the signature, the states, the laws of waiting times, the scalars and
  the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the mean
* `G`: the event game form
* `σ`: the state policy
* `k`: the bound of the number of the later moves
* `x`: the state
* `f`: the integrand on the moves of the event

The result is `E_event f = E_m (f [m] if m ends the event, else E_event' f (m :: ·))`. -/
theorem embPS_eventLaw_succ {S : GameSig} {X D K V : Type} [Semiring K] [AddCommMonoid V]
    [Module K V] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (k : ℕ) (x : X)
    (f : List (Move S X) → V) :
    (G.eventLaw σ (k + 1) x).expect f = (G.moveLawAt (fun _ => 1) σ x).expect fun m =>
      if G.wp m.e m.y = true then f [m] else
        (G.eventLaw σ k m.dst).expect fun ms => f (m :: ms) := by
  simp only [EventGameForm.eventLaw, FinDist.expect_bind, EventGameForm.moveLawAt,
    FinDist.expect_reweight, one_smul]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  split_ifs
  · rw [FinDist.expect_pure]
  · rw [FinDist.expect_map]

section Event

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [dK : DecidableEq K]
  [AddCommMonoid V] [Module K V]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The robot's move of a round, for any profile: an action off the menu leads to a state without
a move, and an action of another kind has no landing.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`: the number of humans, the states, the actions, the scalars and
  the values (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[DecidableEq K]`: the scalars
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `F`: the form
* `π`: the profile, of which the robot's and chance's parts are read
* `ν`: the joint law of the humans' joint action at each state
* `s`: the state in which the round begins (implicit)
* `hs`: it is not terminal
* `k`: the bound of the number of the later moves
* `f`: the integrand on the moves of the event

The result is the mean over the robot's action of the mean over the rest of the event. -/
theorem embPS_eventLaw_robot (F : RoundForm n St Ar Ah K) (π : Profile F.sig K)
    (ν : St → FinDist K (List Ah)) {s : St} (hs : F.terminal s = false) (k : ℕ)
    (f : List (Move F.sig (RoundState St Ar Ah)) → V) :
    (F.toGame.eventLaw (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π
        (F.toInfoPolicy ν)) (k + 1) (RoundState.round s)).expect f
      = (π RoundMover.robot (s, none)).expect fun a => match a with
        | .r ar => (F.toGame.eventLaw (F.toGame.closeWith
            (fun i => decide (i = RoundMover.robot)) π (F.toInfoPolicy ν)) k
              (RoundState.mid s ar [])).expect fun ms =>
                f (⟨.round s, RoundMover.robot, .round s, RoundAct.r ar, .mid s ar []⟩ :: ms)
        | _ => 0 := by
  rw [embPS_eventLaw_succ, EventGameForm.domQB_expect_moveLawAt]
  have hpre : F.toGame.pre (RoundState.round s)
      = FinDist.pure (RoundMover.robot, RoundState.round s) := by simp [toGame, hs]
  have hσ : F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π (F.toInfoPolicy ν)
      RoundMover.robot (RoundState.round s) = π RoundMover.robot (s, none) := by
    simp [EventGameForm.closeWith, believed, EventGameForm.infoAt, toGame, RoundState.info,
      RoundState.base]
  rw [hpre, FinDist.expect_pure]
  simp only
  rw [hσ]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rcases p with ⟨a, w⟩
  cases a <;> simp [toGame]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The sub-move of a human, for any profile: by the conditional law of the joint law.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`, `F`, `π`, `ν`: as in `embPS_eventLaw_robot`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[DecidableEq K]`,
  `[AddCommMonoid V]`, `[Module K V]`: as there
* `s`, `ar`, `as`: the state inside the round (implicit)
* `hv`: it is valid
* `hl`: not every human has moved
* `k`: the bound of the number of the later moves
* `f`: the integrand on the moves of the event

The result is the mean over the sub-move of the mean over the rest of the event. -/
theorem embPS_eventLaw_human (F : RoundForm n St Ar Ah K) (π : Profile F.sig K)
    (ν : St → FinDist K (List Ah)) {s : St} {ar : Ar} {as : List Ah}
    (hv : F.validMid s ar as = true) (hl : as.length < n) (k : ℕ)
    (f : List (Move F.sig (RoundState St Ar Ah)) → V) :
    (F.toGame.eventLaw (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π
        (F.toInfoPolicy ν)) (k + 1) (RoundState.mid s ar as)).expect f
      = (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s)).expect fun a =>
          (F.toGame.eventLaw (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π
            (F.toInfoPolicy ν)) k (RoundState.mid s ar (as ++ [a]))).expect fun ms =>
              f (⟨.mid s ar as, RoundMover.human ⟨as.length, hl⟩, .mid s ar as, RoundAct.h a,
                .mid s ar (as ++ [a])⟩ :: ms) := by
  have hσ : ∀ φ : Move F.sig (RoundState St Ar Ah) → V,
      (F.toGame.moveLawAt (fun _ => 1) (F.toGame.closeWith
        (fun i => decide (i = RoundMover.robot)) π (F.toInfoPolicy ν))
        (RoundState.mid s ar as)).expect φ
      = (F.toGame.moveLawAt (fun _ => 1) (F.toGame.closeWith
        (fun i => decide (i = RoundMover.robot))
        (F.toProfile (fun _ => FinDist.zero) fun _ _ => FinDist.zero) (F.toInfoPolicy ν))
        (RoundState.mid s ar as)).expect φ := fun φ => by
    rw [EventGameForm.domQB_expect_moveLawAt, EventGameForm.domQB_expect_moveLawAt]
    have hpre : F.toGame.pre (RoundState.mid s ar as)
        = FinDist.pure (RoundMover.human ⟨as.length, hl⟩, RoundState.mid s ar as) := by
      simp [toGame, hv, hl]
    rw [hpre, FinDist.expect_pure, FinDist.expect_pure]
    simp [EventGameForm.closeWith, believed]
  rw [embPS_eventLaw_succ, hσ, F.domQB_moveLawAt_human _ rfl _ _ _ ν hv hl]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  simp [toGame]

omit [IsStrictOrderedRing K] in
/-- The landing of chance, for any profile: the event ends, and what the mover chance does is its
one action.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`, `F`, `π`, `ν`: as in `embPS_eventLaw_robot`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[DecidableEq K]`,
  `[AddCommMonoid V]`, `[Module K V]`: as there
* `[LinearOrder K]`: the order of the scalars, in which `ht` is stated
* `s`, `ar`, `as`: the state inside the round (implicit)
* `hv`: it is valid
* `hl`: every human has moved
* `ht`: the transition kernel is a probability there
* `k`: the bound of the number of the later moves
* `f`: the integrand on the moves of the event
* `c`: its value, which does not depend on the landing state
* `hf`: that is so

The result is the mean over chance's action of `c` at its one action. -/
theorem embPS_eventLaw_chance (F : RoundForm n St Ar Ah K) (π : Profile F.sig K)
    (ν : St → FinDist K (List Ah)) {s : St} {ar : Ar} {as : List Ah}
    (hv : F.validMid s ar as = true) (hl : as.length = n) (ht : (F.trans s ar as).IsProb) (k : ℕ)
    (f : List (Move F.sig (RoundState St Ar Ah)) → V) (c : V)
    (hf : ∀ s', f [⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩] = c) :
    (F.toGame.eventLaw (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π
        (F.toInfoPolicy ν)) (k + 1) (RoundState.mid s ar as)).expect f
      = (π RoundMover.chance (s, none)).expect fun a => match a with
        | .go => c
        | _ => 0 := by
  rw [embPS_eventLaw_succ, EventGameForm.domQB_expect_moveLawAt]
  have hl' : ¬ as.length < n := by omega
  have hpre : F.toGame.pre (RoundState.mid s ar as)
      = FinDist.pure (RoundMover.chance, RoundState.mid s ar as) := by simp [toGame, hv, hl']
  have hσ : F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π (F.toInfoPolicy ν)
      RoundMover.chance (RoundState.mid s ar as) = π RoundMover.chance (s, none) := by
    simp [EventGameForm.closeWith, believed, EventGameForm.infoAt, toGame, RoundState.info,
      RoundState.base]
  rw [hpre, FinDist.expect_pure]
  simp only
  rw [hσ]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rcases p with ⟨a, w⟩
  cases a with
  | r a => simp [toGame]
  | h a => simp [toGame]
  | go =>
    have h1 := FinDist.domQB_expect_const (F.trans s ar as) c
    rw [ht.2, one_smul] at h1
    simp only [toGame, FinDist.expect_map, decide_true, ↓reduceIte, one_smul, hf]
    exact h1

/-- **The law of what the players other than `h` do in a round, written with the joint law of the
humans**: for every profile `π` (its robot's and chance's parts are read), the robot's action `a_r`
is drawn; if it is on the menu, the humans' joint action `a` is drawn from `ν(s)`, independently of
`a_r`; the others' part of the event is `a_r`, the entries of `a` other than number `h`, and
chance's action.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`: the number of humans, the states, the actions, the scalars and
  the values (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `F`: the form
* `hF`: the laws of the Round domain
* `π`: the profile, not necessarily a policy
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `s`: the state in which the round begins (implicit)
* `hs`: it is not terminal
* `hν`: `ν s` is a probability and charges only joint actions of the menus
* `h`: the human left out
* `k`: a bound of the number of moves beyond those of one round
* `φ`: the function of what the others do

The result is that equation of means. -/
theorem embPS_eventLaw_others (F : RoundForm n St Ar Ah K) (hF : F.WF) (π : Profile F.sig K)
    {ν : St → FinDist K (List Ah)} {s : St} (hs : F.terminal s = false)
    (hν : (ν s).IsProb ∧ ∀ as, (ν s).Charges as → F.JointAction s as) (h : Fin n) (k : ℕ)
    (φ : List (RoundMover n × RoundAct Ar Ah) → V) :
    ((F.toGame.eventLaw (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π
        (F.toInfoPolicy ν)) (k + n + 1 + 1) (RoundState.round s)).expect fun ms =>
          φ (othersPart (S := F.sig) (RoundMover.human h) ms))
      = (π RoundMover.robot (s, none)).expect fun a => match a with
        | .r ar => if ar ∈ F.robotMenu s then (ν s).expect fun as =>
            (π RoundMover.chance (s, none)).expect fun a' => match a' with
              | .go => φ ((RoundMover.robot, RoundAct.r ar) :: embPS_others h as
                  ++ [(RoundMover.chance, RoundAct.go)])
              | _ => 0
            else 0
        | _ => 0 := by
  obtain rfl : dK = fun a b => LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  rw [F.embPS_eventLaw_robot π ν hs]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rcases p with ⟨a, w⟩
  cases a with
  | h a => rfl
  | go => rfl
  | r ar =>
    simp only
    split_ifs with har
    · have key := F.domQB_chain_start (V := V) hF ν hs hν
        (fun x => match x with
          | .round _ => 0
          | .mid s' ar' as' => (F.toGame.eventLaw (F.toGame.closeWith
              (fun i => decide (i = RoundMover.robot)) π (F.toInfoPolicy ν))
              (k + (n - as'.length) + 1) (RoundState.mid s' ar' as')).expect fun ms =>
                φ ((RoundMover.robot, RoundAct.r ar') :: embPS_others h as'
                  ++ othersPart (S := F.sig) (RoundMover.human h) ms))
        (fun ar' as' => (π RoundMover.chance (s, none)).expect fun a' => match a' with
          | .go => φ ((RoundMover.robot, RoundAct.r ar') :: embPS_others h as'
              ++ [(RoundMover.chance, RoundAct.go)])
          | _ => 0)
        (fun ar' as' hl hv => ?_) (fun ar' as' hv hl => ?_) har
      · refine Eq.trans ?_ key
        simp [othersPart, embPS_others, sig]
      · have hk : k + (n - as'.length) + 1 = (k + (n - (as'.length + 1)) + 1) + 1 := by omega
        simp only [hk]
        rw [F.embPS_eventLaw_human π ν hv hl]
        refine FinDist.expect_congr _ _ _ fun q _ _ => ?_
        simp only [List.length_append, List.length_singleton]
        refine FinDist.expect_congr _ _ _ fun r _ _ => ?_
        rw [embPS_others_append h as' q.1 hl]
        by_cases hh : as'.length = h.val
        · simp [othersPart, sig, hh]
        · have hne : (⟨as'.length, hl⟩ : Fin n) ≠ h := fun e => hh (congrArg Fin.val e)
          simp [othersPart, sig, hh, hne]
      · obtain ⟨-, har', hok⟩ := (F.domQB_validMid_iff s ar' as').1 hv
        have h0 : k + (n - as'.length) + 1 = k + 1 := by omega
        simp only [h0]
        refine F.embPS_eventLaw_chance π ν hv hl
          (hF.trans_prob s hs ar' har' as' ⟨hl, hok⟩) k _ _ fun s' => ?_
        simp [othersPart, sig]
    · have hv : F.validMid s ar [] = false := by
        rw [Bool.eq_false_iff]
        exact fun hv => har ((F.domQB_validMid_iff s ar []).1 hv).2.1
      rw [embPS_eventLaw_succ, F.domQB_moveLawAt_invalid _ rfl _ _ hv]

/-- **The law of what the players other than `h` do in a round depends on the joint law of the
humans only through the others' actions**: two joint laws that agree when the entry of `h` is
removed give the same law, for every profile.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the actions and the scalars
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `F`: the form
* `hF`: the laws of the Round domain
* `π`: the profile, not necessarily a policy
* `ν`, `ν'`: two joint laws of the humans' joint action at each state (implicit)
* `s`: the state in which the round begins (implicit)
* `hs`: it is not terminal
* `hν`, `hν'`: at `s` each is a probability and charges only joint actions of the menus
* `h`: the human left out
* `he`: at `s` the two laws agree when the entry of `h` is removed, up to denotation

The result is the equation of the two laws `othersLaw`, up to denotation. -/
theorem embPS_othersLaw_congr (F : RoundForm n St Ar Ah K) (hF : F.WF) (π : Profile F.sig K)
    {ν ν' : St → FinDist K (List Ah)} {s : St} (hs : F.terminal s = false)
    (hν : (ν s).IsProb ∧ ∀ as, (ν s).Charges as → F.JointAction s as)
    (hν' : (ν' s).IsProb ∧ ∀ as, (ν' s).Charges as → F.JointAction s as) (h : Fin n)
    (he : (dropHuman h (ν s)).toFinsupp = (dropHuman h (ν' s)).toFinsupp) :
    (F.toGame.othersLaw (RoundMover.human h) (F.toGame.closeWith
        (fun i => decide (i = RoundMover.robot)) π (F.toInfoPolicy ν))
        (RoundState.round s)).toFinsupp
      = (F.toGame.othersLaw (RoundMover.human h) (F.toGame.closeWith
        (fun i => decide (i = RoundMover.robot)) π (F.toInfoPolicy ν'))
        (RoundState.round s)).toFinsupp := by
  classical
  have key : ∀ φ : List (RoundMover n × RoundAct Ar Ah) → K,
      ((F.toGame.eventLaw (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π
        (F.toInfoPolicy ν)) ((n + 2) * F.rank s + n + 1 + 1) (RoundState.round s)).expect
          fun ms => φ (othersPart (S := F.sig) (RoundMover.human h) ms))
      = (F.toGame.eventLaw (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) π
        (F.toInfoPolicy ν')) ((n + 2) * F.rank s + n + 1 + 1) (RoundState.round s)).expect
          fun ms => φ (othersPart (S := F.sig) (RoundMover.human h) ms) := fun φ => by
    rw [F.embPS_eventLaw_others hF π hs hν h, F.embPS_eventLaw_others hF π hs hν' h]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    rcases p with ⟨a, w⟩
    cases a with
    | h a => rfl
    | go => rfl
    | r ar =>
      simp only
      split_ifs with har
      · exact embPS_expect_others h (fun as ha => (hν.2 as ha).1) (fun as ha => (hν'.2 as ha).1)
          he fun l => (π RoundMover.chance (s, none)).expect fun a' => match a' with
            | .go => φ ((RoundMover.robot, RoundAct.r ar) :: l
                ++ [(RoundMover.chance, RoundAct.go)])
            | _ => 0
      · rfl
  ext l
  rw [FinDist.embPS_toFinsupp_apply, FinDist.embPS_toFinsupp_apply, EventGameForm.othersLaw,
    EventGameForm.othersLaw, FinDist.expect_map, FinDist.expect_map]
  exact key fun x => if x = l then 1 else 0

end Event

end RoundForm

end SafeAgents
