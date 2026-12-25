import Trial.Steer.EventCap

/-!
# Trial: goals read event by event and goals read move by move (ruling 52; task 4.5)

Ruling 52 states that on forms with one robot move per event the two definitions of a trajectory
prevention goal agree, when each cell of single actions is read as the cell of the behaviours that
consist of one move with an action in the cell.  Proved here, with one hypothesis more:

* `oneRobotMovePerEvent_iff`: `OneRobotMovePerEvent` says that the robot's behaviour in every
  completed event is one move.
* `eventCapOpt_eq_prevCapOpt`, `eventCap_eq_prevCap`: the agreement of the optimal capabilities and
  of the capabilities under a family of policies, for well-formed forms in which no event is cut in
  the middle (`WaypointBeforeEnd`).  `eventCap_eq_prevCap_const` is the case of one state policy.

Without `WaypointBeforeEnd` the claim is false, and without `OneRobotMovePerEvent` the two
definitions differ: `Trial/Steer/EventEx.lean`.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type}

/-! ### Histories and their events -/

section Histories

/-- a beginning of a history is a history.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `t`: the rest of the history
* `h`: the beginning of the history
* `x`: the start state

The result: if `h ++ t` is a history from `x`, so is `h`. -/
theorem eventHistory_prefix [Zero K] (G : EventGameForm S X K D) (t : List (Move S X)) :
    ∀ (h : List (Move S X)) (x : X), G.IsHistory x (h ++ t) → G.IsHistory x h
  | [], _, _ => trivial
  | _ :: h, _, hh => ⟨hh.1, hh.2.1, eventHistory_prefix G t h _ hh.2.2⟩

/-- the events of a history that begins with the rest of the event in progress.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `G`: the game form
* `m`: the waypoint move that ends the event in progress
* `hw`: the hypothesis that `m` is a waypoint move
* `t`: the moves after `m`
* `ev`: the other moves of the rest of the event
* `cur`: the moves made so far in the event in progress

The unnamed hypothesis says that no move of `ev` is a waypoint move.  The result: the first event is
`cur ++ ev ++ [m]`, the others are the events of `t`. -/
theorem eventsFrom_append_event (G : EventGameForm S X K D) {m : Move S X}
    (hw : G.wp m.e m.y = true) (t : List (Move S X)) : ∀ (ev cur : List (Move S X)),
    (∀ m' ∈ ev, G.wp m'.e m'.y = false) →
      eventsFrom G cur (ev ++ m :: t) = (cur ++ ev ++ [m]) :: eventsFrom G [] t
  | [], cur, _ => by simp [eventsFrom, hw]
  | m' :: ev, cur, h => by
      have h1 := h m' List.mem_cons_self
      rw [List.cons_append, eventsFrom, h1]
      simp only [Bool.false_eq_true, ite_false]
      rw [eventsFrom_append_event G hw t ev (cur ++ [m']) fun a ha =>
        h a (List.mem_cons_of_mem _ ha)]
      simp

/-- the events of a history that is cut after a waypoint move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `G`: the game form
* `l`: the waypoint move after which the history is cut
* `hw`: the hypothesis that `l` is a waypoint move
* `t`: the moves after `l`
* `h₁`: the moves before `l`
* `cur`: the moves made so far in the event in progress

The result: the events of `h₁ ++ [l]`, followed by those of `t`. -/
theorem eventsFrom_append_waypoint (G : EventGameForm S X K D) {l : Move S X}
    (hw : G.wp l.e l.y = true) (t : List (Move S X)) : ∀ (h₁ cur : List (Move S X)),
    eventsFrom G cur (h₁ ++ l :: t) = eventsFrom G cur (h₁ ++ [l]) ++ eventsFrom G [] t
  | [], cur => by simp [eventsFrom, hw]
  | m :: h₁, cur => by
      rw [List.cons_append, List.cons_append, eventsFrom, eventsFrom]
      cases G.wp m.e m.y with
      | true =>
        simp only [ite_true, List.cons_append]
        rw [eventsFrom_append_waypoint G hw t h₁ []]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact eventsFrom_append_waypoint G hw t h₁ (cur ++ [m])

/-- where a completed event lies in the history.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `G`: the game form
* `h`: the moves that follow
* `cur`: the moves made so far in the event in progress

The unnamed hypothesis says that no move of `cur` is a waypoint move.  The result: each event `ev`
of the list is a run of moves of `cur ++ h` that ends with a waypoint move, has no earlier one, and
starts at the beginning or after a waypoint move. -/
theorem mem_eventsFrom (G : EventGameForm S X K D) : ∀ (h cur : List (Move S X)),
    (∀ m ∈ cur, G.wp m.e m.y = false) → ∀ ev ∈ eventsFrom G cur h, ∃ h₁ e₁ m h₂,
      cur ++ h = h₁ ++ e₁ ++ [m] ++ h₂ ∧ ev = e₁ ++ [m] ∧
        (∀ l ∈ h₁.getLast?, G.wp l.e l.y = true) ∧ (∀ m' ∈ e₁, G.wp m'.e m'.y = false) ∧
          G.wp m.e m.y = true
  | [], _, _, ev, hev => by simp [eventsFrom] at hev
  | m :: h, cur, hcur, ev, hev => by
      rw [eventsFrom] at hev
      cases hw : G.wp m.e m.y with
      | true =>
        simp only [hw, ite_true, List.mem_cons] at hev
        rcases hev with rfl | hev
        · exact ⟨[], cur, m, h, by simp, rfl, by simp, hcur, hw⟩
        · obtain ⟨h₁, e₁, m', h₂, h1, h2, h3, h4, h5⟩ := mem_eventsFrom G h [] (by simp) ev hev
          refine ⟨cur ++ [m] ++ h₁, e₁, m', h₂, ?_, h2, fun l hl => ?_, h4, h5⟩
          · rw [List.nil_append] at h1
            simp [h1]
          · cases h₁ with
            | nil =>
              simp only [List.append_nil, List.getLast?_append, List.getLast?_singleton,
                Option.some_or, Option.mem_def, Option.some.injEq] at hl
              rw [← hl]
              exact hw
            | cons a h₁ =>
              refine h3 l ?_
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a h₁)] at hl
              exact hl
      | false =>
        simp only [hw, Bool.false_eq_true, ite_false] at hev
        obtain ⟨h₁, e₁, m', h₂, h1, h2⟩ := mem_eventsFrom G h (cur ++ [m])
          (fun a ha => by
            rcases List.mem_append.1 ha with ha | ha
            · exact hcur a ha
            · rw [List.mem_singleton.1 ha]; exact hw) ev hev
        exact ⟨h₁, e₁, m', h₂, by rw [← h1]; simp, h2⟩

/-- **`OneRobotMovePerEvent` in terms of behaviours**: along every history the robot's behaviour in
every completed event is one move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `r`: the robot
* `x₀`: the start state of the histories

The result is the equivalence of the two conditions. -/
theorem oneRobotMovePerEvent_iff [Zero K] (G : EventGameForm S X K D) (r : S.M) (x₀ : X) :
    OneRobotMovePerEvent G r x₀ ↔ ∀ h, G.IsHistory x₀ h →
      ∀ ev ∈ completedEvents G h, (robotPart r ev).length = 1 := by
  have hcount : ∀ l : List (Move S X), l.countP (fun m' => decide (S.owner m'.e = r))
      = (robotPart r l).length := fun l => by
    rw [List.countP_eq_length_filter, robotPart, List.length_map]
  constructor
  · intro hone h hh ev hev
    obtain ⟨h₁, e₁, m, h₂, h1, rfl, h3, h4, h5⟩ := mem_eventsFrom G h [] (by simp) ev hev
    rw [List.nil_append] at h1
    subst h1
    rw [← hcount]
    exact hone h₁ e₁ m (eventHistory_prefix G h₂ _ x₀ hh) h3 h4 h5
  · intro hall h₁ ev m hh h3 h4 h5
    rw [hcount]
    refine hall _ hh _ ?_
    rw [completedEvents, List.append_assoc]
    rcases List.eq_nil_or_concat h₁ with rfl | ⟨h₀, l, rfl⟩
    · rw [List.nil_append, eventsFrom_append_event G h5 [] ev [] h4]
      simp
    · have hl := h3 l (by simp)
      rw [List.concat_eq_append, List.append_assoc, List.singleton_append,
        eventsFrom_append_waypoint G hl _ h₀ [], eventsFrom_append_event G h5 [] ev [] h4]
      simp

/-- the robot's behaviour is one move in the event in progress, taken as a whole, and in each later
event, along every history from `x`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `r`: the robot
* `x`: the state
* `cur`: the moves made so far in the event in progress

The result is a proposition; at `cur = []` it is `OneRobotMovePerEvent G r x`. -/
def OneAhead [Zero K] (G : EventGameForm S X K D) (r : S.M) (x : X) (cur : List (Move S X)) :
    Prop :=
  ∀ h, G.IsHistory x h → ∀ ev ∈ eventsFrom G cur h, (robotPart r ev).length = 1

/-- `OneAhead` across a waypoint move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `r`: the robot
* `x`: the state
* `cur`: the moves made so far in the event in progress
* `h`: the hypothesis `OneAhead G r x cur`
* `m`: the move
* `hm`, `hs`, `hw`: the hypotheses that `m` is a move from `x` and a waypoint move

The result: the event that `m` ends has one robot move, and `OneAhead` holds at the landing state
with no moves made so far. -/
theorem OneAhead.waypoint [Zero K] {G : EventGameForm S X K D} {r : S.M} {x : X}
    {cur : List (Move S X)} (h : OneAhead G r x cur) {m : Move S X} (hm : G.IsMove m)
    (hs : m.src = x) (hw : G.wp m.e m.y = true) :
    (robotPart r (cur ++ [m])).length = 1 ∧ OneAhead G r m.dst [] := by
  constructor
  · refine h [m] ⟨hs, hm, trivial⟩ _ ?_
    simp [eventsFrom, hw]
  · intro h' hh ev hev
    refine h (m :: h') ⟨hs, hm, hh⟩ ev ?_
    rw [eventsFrom, hw]
    exact List.mem_cons_of_mem _ hev

/-- `OneAhead` across a move inside an event.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `r`: the robot
* `x`: the state
* `cur`: the moves made so far in the event in progress
* `h`: the hypothesis `OneAhead G r x cur`
* `m`: the move
* `hm`, `hs`, `hw`: the hypotheses that `m` is a move from `x` and not a waypoint move

The result: `OneAhead` holds at the landing state with `m` added to the moves made so far. -/
theorem OneAhead.inside [Zero K] {G : EventGameForm S X K D} {r : S.M} {x : X}
    {cur : List (Move S X)} (h : OneAhead G r x cur) {m : Move S X} (hm : G.IsMove m)
    (hs : m.src = x) (hw : G.wp m.e m.y = false) : OneAhead G r m.dst (cur ++ [m]) := by
  intro h' hh ev hev
  refine h (m :: h') ⟨hs, hm, hh⟩ ev ?_
  rw [eventsFrom, hw]
  exact hev

end Histories

section Agree

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

/-- from a state that is not terminal the event in progress can be completed, if no event is cut in
the middle.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `hend`: the hypothesis that every move into a terminal state is a waypoint move
* `σ`: a state policy
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `n`: a bound of the rank
* `x`: the state

The result: if `x` is not terminal, there is a history from `x` whose last move is its only waypoint
move. -/
theorem exists_event_end (G : EventGameForm S X K D) (hG : G.WF) (hend : G.WaypointBeforeEnd)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) :
    ∀ n x, G.rank x ≤ n → G.isTerminal x = false → ∃ ev m, G.IsHistory x (ev ++ [m]) ∧
      (∀ m' ∈ ev, G.wp m'.e m'.y = false) ∧ G.wp m.e m.y = true := by
  intro n
  induction n with
  | zero =>
    intro x hx ht
    obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ ht
    have := hG.rank_lt m hm
    rw [hs] at this
    omega
  | succ n ih =>
    intro x hx ht
    obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ ht
    have hr := hG.rank_lt m hm
    rw [hs] at hr
    cases hw : G.wp m.e m.y with
    | true => exact ⟨[], m, ⟨hs, hm, trivial⟩, by simp, hw⟩
    | false =>
      have ht' : G.isTerminal m.dst = false := by
        cases ht' : G.isTerminal m.dst with
        | false => rfl
        | true => rw [hend m hm ht'] at hw; exact absurd hw (by simp)
      obtain ⟨ev, m', h1, h2, h3⟩ := ih m.dst (by omega) ht'
      refine ⟨m :: ev, m', ⟨hs, hm, h1⟩, fun a ha => ?_, h3⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hw
      · exact h2 a ha

/-- **the state of the automaton of single moves that corresponds to a state of the automaton of
events**, on forms with one robot move per event: the flag says whether the event in progress is
counted, and the next cell is done once the robot has made its move in a counted event.

* `S`: the signature of the game form
* `C`: the cells
* `q`: the state of the automaton of events

The result is a state of the automaton `prevNext`. -/
def toPrevState (q : EventState S C) : PrevState C :=
  match q.1 with
  | none => (true, q.2)
  | some [] => (false, q.2)
  | some (_ :: _) => (false, q.2.tail)

variable [DecidableEq C]

/-- the agreement of the two automata at every state, by induction on the rank.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `hend`: the hypothesis that every move into a terminal state is a waypoint move
* `r`: the robot
* `cellOf`: the cell of each single action
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one move lies in the cell of its action
* `τ`: the family of state policies, indexed by the states of the automaton of single moves
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `who`: the optimising movers
* `x`: the state
* `cur`: the moves made so far in the event in progress
* `hone`: the hypothesis that the robot moves once in this event and in each later one

The result: the values at `x` agree in an event that is not counted; in a counted event before the
robot's move; and after it, when the automaton of events still remembers the move, the value is 0 if
the behaviour lies in the next cell, and otherwise that of the other automaton with this cell
done. -/
theorem autoOpt_event_eq_prev (G : EventGameForm S X K D) (hG : G.WF)
    (hend : G.WaypointBeforeEnd) (r : S.M) (cellOf : S.A → C) (cellE : EventBehaviour S → C)
    (hcell : ∀ e a, S.owner e = r → cellE [(e, a)] = cellOf a)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (who : S.M → Bool)
    (x : X) (cur : List (Move S X)) (hone : OneAhead G r x cur) :
    (∀ g, (autoOpt G (fun q => τ (toPrevState q)) (eventNext G r cellE) eventAcc who).value 0 x
        (none, g) = (autoOpt G τ (prevNext G r cellOf) prevAcc who).value 0 x (true, g)) ∧
    (robotPart r cur = [] → ∀ g,
      (autoOpt G (fun q => τ (toPrevState q)) (eventNext G r cellE) eventAcc who).value 0 x
        (some [], g) = (autoOpt G τ (prevNext G r cellOf) prevAcc who).value 0 x (false, g)) ∧
    (robotPart r cur ≠ [] → G.isTerminal x = false → ∀ c g,
      (autoOpt G (fun q => τ (toPrevState q)) (eventNext G r cellE) eventAcc who).value 0 x
        (some (robotPart r cur), c :: g) = if cellE (robotPart r cur) = c then 0
          else (autoOpt G τ (prevNext G r cellOf) prevAcc who).value 0 x (false, g)) := by
  obtain ⟨V, hV⟩ : ∃ V, V = (autoOpt G (fun q => τ (toPrevState q)) (eventNext G r cellE) eventAcc
    who).value 0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (autoOpt G τ (prevNext G r cellOf) prevAcc who).value 0 := ⟨_, rfl⟩
  have hV1 : ∀ x b, V x (b, []) = 1 := fun x b => by
    rw [hV, autoOpt_value_eq G hG (fun q => τ (toPrevState q)) (fun q => (hτ _).onMenu)]; rfl
  have hW1 : ∀ x b, W x (b, []) = 1 := fun x b => by
    rw [hW, autoOpt_value_eq G hG τ (fun q => (hτ q).onMenu)]; rfl
  have hVeq : ∀ x b c g, V x (b, c :: g) = moveOpt G who (τ (toPrevState (b, c :: g))) x
      fun m => (eventNext G r cellE (b, c :: g) m).elim 0 (V m.dst) := fun x b c g => by
    rw [hV, autoOpt_value_eq G hG (fun q => τ (toPrevState q)) (fun q => (hτ _).onMenu)]; rfl
  have hWeq : ∀ x b c g, W x (b, c :: g) = moveOpt G who (τ (b, c :: g)) x
      fun m => (prevNext G r cellOf (b, c :: g) m).elim 0 (W m.dst) := fun x b c g => by
    rw [hW, autoOpt_value_eq G hG τ (fun q => (hτ q).onMenu)]; rfl
  rw [← hV, ← hW]
  -- not terminal inside an event
  have hin : ∀ m, G.IsMove m → G.wp m.e m.y = false → G.isTerminal m.dst = false := by
    intro m hm hw
    cases ht' : G.isTerminal m.dst with
    | false => rfl
    | true => rw [hend m hm ht'] at hw; exact absurd hw (by simp)
  induction hn : G.rank x using Nat.strong_induction_on generalizing x cur with
  | _ n ih =>
  subst hn
  have hlt : ∀ m, G.IsMove m → m.src = x → G.rank m.dst < G.rank x := fun m hm hs => by
    have := hG.rank_lt m hm
    rwa [hs] at this
  refine ⟨fun g => ?_, fun hcur g => ?_, fun hcur hx c g => ?_⟩
  · -- the event in progress is not counted
    cases g with
    | nil => rw [hW1, hV1]
    | cons c g =>
      rw [hVeq, hWeq]
      refine moveOpt_congr G who (hτ (true, c :: g)).onMenu (fun _ _ _ => rfl) fun m hm hs => ?_
      have h2 : prevNext G r cellOf (true, c :: g) m
          = some (if G.wp m.e m.y then false else true, c :: g) := by simp [prevNext]
      rw [h2]
      cases hw : G.wp m.e m.y with
      | true =>
        have h3 : eventNext G r cellE (none, c :: g) m = some (some [], c :: g) := by
          simp [eventNext, hw]
        rw [h3]
        exact (ih _ (hlt m hm hs) m.dst [] (hone.waypoint hm hs hw).2 rfl).2.1 rfl (c :: g)
      | false =>
        have h3 : eventNext G r cellE (none, c :: g) m = some (none, c :: g) := by
          simp [eventNext, hw]
        rw [h3]
        exact (ih _ (hlt m hm hs) m.dst _ (hone.inside hm hs hw) rfl).1 (c :: g)
  · -- a counted event before the robot's move
    cases g with
    | nil => rw [hW1, hV1]
    | cons c g =>
      rw [hVeq, hWeq]
      refine moveOpt_congr G who (hτ (false, c :: g)).onMenu (fun _ _ _ => rfl) fun m hm hs => ?_
      by_cases ho : S.owner m.e = r
      · have h2 : prevNext G r cellOf (false, c :: g) m
            = if cellOf m.a = c then none else some (false, g) := by simp [prevNext, ho]
        rw [h2]
        cases hw : G.wp m.e m.y with
        | true =>
          have h3 : eventNext G r cellE (some [], c :: g) m
              = if cellOf m.a = c then none else some (some [], g) := by
            simp [eventNext, hw, robotPart_own ho, hcell _ _ ho]
          rw [h3]
          split_ifs with hc
          · rfl
          · exact (ih _ (hlt m hm hs) m.dst [] (hone.waypoint hm hs hw).2 rfl).2.1 rfl g
        | false =>
          have hb : robotPart r (cur ++ [m]) = [(m.e, m.a)] := by
            rw [robotPart_append, hcur, robotPart_own ho]; rfl
          have h3 : eventNext G r cellE (some [], c :: g) m
              = some (some (robotPart r (cur ++ [m])), c :: g) := by
            simp [eventNext, hw, robotPart_append, hcur]
          rw [h3]
          refine ((ih _ (hlt m hm hs) m.dst _ (hone.inside hm hs hw) rfl).2.2 (by rw [hb]; simp)
            (hin m hm hw) c g).trans ?_
          rw [hb, hcell _ _ ho]
          split_ifs <;> rfl
      · have hr : robotPart r [m] = [] := robotPart_other ho
        have h2 : prevNext G r cellOf (false, c :: g) m = some (false, c :: g) := by
          simp [prevNext, ho]
        rw [h2]
        cases hw : G.wp m.e m.y with
        | true =>
          have := (hone.waypoint hm hs hw).1
          rw [robotPart_append, hcur, hr] at this
          simp at this
        | false =>
          have h3 : eventNext G r cellE (some [], c :: g) m = some (some [], c :: g) := by
            simp [eventNext, hw, hr]
          rw [h3]
          exact (ih _ (hlt m hm hs) m.dst _ (hone.inside hm hs hw) rfl).2.1
            (by rw [robotPart_append, hcur, hr]; rfl) (c :: g)
  · -- a counted event after the robot's move
    have hno : ∀ m, G.IsMove m → m.src = x → S.owner m.e ≠ r := by
      intro m hm hs ho
      have hlen : 2 ≤ (robotPart r (cur ++ [m])).length := by
        rw [robotPart_append, robotPart_own ho, List.length_append]
        have := List.length_pos_iff.2 hcur
        simp only [List.length_singleton]
        omega
      cases hw : G.wp m.e m.y with
      | true =>
        have := (hone.waypoint hm hs hw).1
        omega
      | false =>
        obtain ⟨ev, m', h1, h2, h3⟩ := exists_event_end G hG hend (hτ (true, [])) _ m.dst le_rfl
          (hin m hm hw)
        have := hone.inside hm hs hw _ h1 (cur ++ [m] ++ ev ++ [m'])
          (by rw [eventsFrom_append_event G h3 [] ev _ h2]; exact List.mem_cons_self)
        rw [List.append_assoc (cur ++ [m]), robotPart_append, List.length_append] at this
        omega
    have hb : toPrevState (some (robotPart r cur), c :: g) = (false, g) := by
      cases hcr : robotPart r cur with
      | nil => exact absurd hcr hcur
      | cons p l => rfl
    have hstep : ∀ m, G.IsMove m → m.src = x →
        (eventNext G r cellE (some (robotPart r cur), c :: g) m).elim 0 (V m.dst)
          = if cellE (robotPart r cur) = c then 0 else W m.dst (false, g) := by
      intro m hm hs
      have hr : robotPart r [m] = [] := robotPart_other (hno m hm hs)
      cases hw : G.wp m.e m.y with
      | true =>
        have h3 : eventNext G r cellE (some (robotPart r cur), c :: g) m
            = if cellE (robotPart r cur) = c then none else some (some [], g) := by
          simp [eventNext, hw, hr]
        rw [h3]
        split_ifs with hc
        · rfl
        · exact (ih _ (hlt m hm hs) m.dst [] (hone.waypoint hm hs hw).2 rfl).2.1 rfl g
      | false =>
        have hc' : robotPart r (cur ++ [m]) = robotPart r cur := by
          rw [robotPart_append, hr, List.append_nil]
        have h3 : eventNext G r cellE (some (robotPart r cur), c :: g) m
            = some (some (robotPart r (cur ++ [m])), c :: g) := by
          simp [eventNext, hw, hr, hc']
        rw [h3]
        refine ((ih _ (hlt m hm hs) m.dst _ (hone.inside hm hs hw) rfl).2.2 (by rwa [hc'])
          (hin m hm hw) c g).trans ?_
        rw [hc']
    rw [hVeq, hb, moveOpt_congr G who (hτ _).onMenu (fun _ _ _ => rfl) hstep]
    split_ifs with hc
    · exact moveOpt_zero G who _ x
    · cases g with
      | nil =>
        simp only [hW1]
        exact moveOpt_const G hG who (hτ _) hx 1
      | cons d g =>
        rw [hWeq x false d g]
        refine moveOpt_congr G who (hτ (false, d :: g)).onMenu (fun _ _ _ => rfl) fun m hm hs => ?_
        have h2 : prevNext G r cellOf (false, d :: g) m = some (false, d :: g) := by
          simp [prevNext, hno m hm hs]
        rw [h2]
        rfl

/-- **Agreement of the optima** (ruling 52): on a well-formed form with one
robot move per event, in which no event is cut in the middle, the optimal capability of a goal read
event by event is that of the goal read move by move, if each cell of single actions is read as the
cell of the behaviours of one move with an action in it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `hend`: the hypothesis that every move into a terminal state is a waypoint move
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each single action
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one move lies in the cell of its action
* `τ`: the family of state policies of the other movers, as `prevCapOpt` takes it
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `x₀`: the state
* `hone`: the hypothesis that every event of a history from `x₀` has one robot move
* `g`: the goal

The result is the equation of `eventCapOpt` with `prevCapOpt`, where the policies are read through
`toPrevState`. -/
theorem eventCapOpt_eq_prevCapOpt (G : EventGameForm S X K D) (hG : G.WF)
    (hend : G.WaypointBeforeEnd) (h r : S.M) (cellOf : S.A → C) (cellE : EventBehaviour S → C)
    (hcell : ∀ e a, S.owner e = r → cellE [(e, a)] = cellOf a)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G) {x₀ : X}
    (hone : OneRobotMovePerEvent G r x₀) (g : List C) :
    eventCapOpt G h r cellE (fun q => τ (toPrevState q)) g x₀ = prevCapOpt G h r cellOf τ g x₀ :=
  (autoOpt_event_eq_prev G hG hend r cellOf cellE hcell τ hτ _ x₀ []
    ((oneRobotMovePerEvent_iff G r x₀).1 hone)).1 g

/-- **Agreement under given policies** (ruling 52): as
`eventCapOpt_eq_prevCapOpt`, for the capabilities under a family of policies.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `hend`: the hypothesis that every move into a terminal state is a waypoint move
* `r`: the robot
* `cellOf`: the cell of each single action
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one move lies in the cell of its action
* `τ`: the family of state policies, as `prevCap` takes it
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `x₀`: the state
* `hone`: the hypothesis that every event of a history from `x₀` has one robot move
* `g`: the goal

The result is the equation of `eventCap` with `prevCap`, where the policies are read through
`toPrevState`. -/
theorem eventCap_eq_prevCap (G : EventGameForm S X K D) (hG : G.WF) (hend : G.WaypointBeforeEnd)
    (r : S.M) (cellOf : S.A → C) (cellE : EventBehaviour S → C)
    (hcell : ∀ e a, S.owner e = r → cellE [(e, a)] = cellOf a)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G) {x₀ : X}
    (hone : OneRobotMovePerEvent G r x₀) (g : List C) :
    eventCap G r cellE (fun q => τ (toPrevState q)) g x₀ = prevCap G r cellOf τ g x₀ := by
  have h := (autoOpt_event_eq_prev G hG hend r cellOf cellE hcell τ hτ (fun _ => false) x₀ []
    ((oneRobotMovePerEvent_iff G r x₀).1 hone)).1 g
  rwa [autoOpt_false, autoOpt_false] at h

/-- the agreement under one state policy, the same at every automaton state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `hend`: the hypothesis that every move into a terminal state is a waypoint move
* `r`: the robot
* `cellOf`: the cell of each single action
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one move lies in the cell of its action
* `σ`: the state policy
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `x₀`: the state
* `hone`: the hypothesis that every event of a history from `x₀` has one robot move
* `g`: the goal

The result is the equation of the two capabilities under `σ`. -/
theorem eventCap_eq_prevCap_const (G : EventGameForm S X K D) (hG : G.WF)
    (hend : G.WaypointBeforeEnd) (r : S.M) (cellOf : S.A → C) (cellE : EventBehaviour S → C)
    (hcell : ∀ e a, S.owner e = r → cellE [(e, a)] = cellOf a) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) {x₀ : X} (hone : OneRobotMovePerEvent G r x₀) (g : List C) :
    eventCap G r cellE (fun _ => σ) g x₀ = prevCap G r cellOf (fun _ => σ) g x₀ :=
  eventCap_eq_prevCap G hG hend r cellOf cellE hcell (fun _ => σ) (fun _ => hσ) hone g

end Agree

end Steerability

end SafeAgents
