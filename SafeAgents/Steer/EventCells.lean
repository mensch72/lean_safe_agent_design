import SafeAgents.Steer.Sequential

/-!
# Trajectory prevention goals event by event, the definitions (ruling 52; task 4.5)

`DECISIONS.md`, ruling 52 (question C31): step j of a trajectory prevention goal (c¹, …, cᵏ) is the
j-th event, delimited by the waypoints that trajectory goals use; its cells partition the robot's
whole behaviour within one event, the list of its moves in that event, possibly empty; the goal is
met if the behaviour in event j lies outside cʲ for each j.  `SafeAgents/Steer/Sequential.lean`
counts the robot's single moves instead (`prevNext`); it stays beside this file, and
`Trial/Steer/EventAgree.lean` says when the two agree.

* **The behaviour in an event**: `EventBehaviour`, `robotPart` (the mirror of the library's
  `othersPart`).  A partition of the behaviours is a map `cellOf` to the cells, as in question D18.
* **The goal without an automaton**: `completedEvents` cuts a history at its waypoint moves, and
  `EventGoalMet` is the condition above, read off the events.
* **The automaton**: `EventState`, `eventNext`, `eventAcc`.  It remembers the robot's moves of the
  event in progress and consumes one cell at the waypoint move that ends the event.
* **The two agree** (`autoAccepts_eventNext`): the automaton accepts exactly the histories along
  which the goal is met.

Choice, as in `prevCap` and in the steerability note ("counted from the next state"): the event
that is in progress at the start state is not counted, so step 1 is the event after it.  The start
state `(some [], g)` of the automaton counts it instead.  The recursions, the equations with the
path law and Proposition 3 of the steerability note are stated for both.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type}

/-! ### The robot's behaviour in an event -/

/-- **The behaviour of one player in an event** (ruling 52): the list of its moves in the event, in
order, each as the pair of its event type and its action; the empty list if it does not move.  This
is how the library's `othersPart` records the moves of the other players.  A partition that reads
the actions only, as in question D18, is a map of `b.map Prod.snd`.

* `S`: the signature of the game form

The result is the type `List (S.E × S.A)`. -/
abbrev EventBehaviour (S : GameSig) : Type := List (S.E × S.A)

/-- **What the robot does in a list of moves**: the pairs (event type, action) of the moves whose
event type the robot owns, in order.

* `S`, `X`: the signature and the states of the game form
* `r`: the robot
* `ms`: the list of moves, usually those of one event

The result is the robot's behaviour in `ms`. -/
def robotPart (r : S.M) (ms : List (Move S X)) : EventBehaviour S :=
  (ms.filter fun m => decide (S.owner m.e = r)).map fun m => (m.e, m.a)

/-- the behaviour in two consecutive lists of moves.

* `S`, `X`: the signature and the states of the game form
* `r`: the robot
* `l`, `l'`: the two lists of moves

The result: the behaviour in `l ++ l'` is the behaviour in `l` followed by that in `l'`. -/
theorem robotPart_append (r : S.M) (l l' : List (Move S X)) :
    robotPart r (l ++ l') = robotPart r l ++ robotPart r l' := by
  simp [robotPart]

/-- the behaviour in one move of the robot.

* `S`, `X`: the signature and the states of the game form
* `r`: the robot
* `m`: the move
* `h`: the hypothesis that the robot owns the event type of `m`

The result: the behaviour is the one pair (event type, action) of `m`. -/
theorem robotPart_own {r : S.M} {m : Move S X} (h : S.owner m.e = r) :
    robotPart r [m] = [(m.e, m.a)] := by
  simp [robotPart, h]

/-- the behaviour in one move of another player.

* `S`, `X`: the signature and the states of the game form
* `r`: the robot
* `m`: the move
* `h`: the hypothesis that the robot does not own the event type of `m`

The result: the behaviour is empty. -/
theorem robotPart_other {r : S.M} {m : Move S X} (h : S.owner m.e ≠ r) :
    robotPart r [m] = [] := by
  simp [robotPart, h]

/-! ### The goal, read off a history -/

/-- the completed events of a history, given the moves already made in the event in progress.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `G`: the game form, which gives the waypoint flags

The two unnamed arguments are the moves already made in the event in progress and the moves that
follow.  The result is the list of the events, each a list of moves that ends with a waypoint move
and has no earlier one; moves after the last waypoint move are dropped. -/
def eventsFrom (G : EventGameForm S X K D) :
    List (Move S X) → List (Move S X) → List (List (Move S X))
  | _, [] => []
  | cur, m :: h =>
      if G.wp m.e m.y then (cur ++ [m]) :: eventsFrom G [] h else eventsFrom G (cur ++ [m]) h

/-- **The completed events of a history**: the history cut after each of its waypoint moves, the
landing states of which are the waypoints that trajectory goals use.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `G`: the game form, which gives the waypoint flags
* `h`: the history

The result is the list of the events of `h`; an event that `h` does not complete is dropped. -/
def completedEvents (G : EventGameForm S X K D) (h : List (Move S X)) : List (List (Move S X)) :=
  eventsFrom G [] h

/-- **A trajectory prevention goal is met along a history** (ruling 52): for each step j of the
goal (c¹, …, cᵏ), the j-th event after the one in progress at the start is completed along the
history, and the robot's behaviour in it lies outside cʲ.  Events are numbered from 0 here, so that
event 0 is the one in progress at the start.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`: the cells of behaviours
* `G`: the game form, which gives the waypoint flags
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `g`: the goal, the list of the cells to be avoided event by event
* `h`: the history

The result is the proposition above.  It stays true when the history goes on. -/
def EventGoalMet (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (g : List C) (h : List (Move S X)) : Prop :=
  ∀ j (hj : j < g.length), ∃ ev, (completedEvents G h)[j + 1]? = some ev ∧
    cellOf (robotPart r ev) ≠ g[j]

section Automaton

variable [DecidableEq C]

/-- the test of a goal on a list of events, one cell per event.

* `S`, `X`: the signature and the states of the game form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event

The two unnamed arguments are the cells to be avoided and the events.  The result is `true` iff
there is an event for each cell and the behaviour in it lies outside the cell. -/
def metAlong (r : S.M) (cellOf : EventBehaviour S → C) :
    List C → List (List (Move S X)) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: g, ev :: evs => !decide (cellOf (robotPart r ev) = c) && metAlong r cellOf g evs

/-- the meaning of the test `metAlong`.

* `S`, `X`: the signature and the states of the game form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `g`: the goal
* `evs`: the list of events

The result: the test holds iff for each step `j` of `g` there is an event `j` in `evs`, with a
behaviour outside the cell `g[j]`. -/
theorem metAlong_iff (r : S.M) (cellOf : EventBehaviour S → C) :
    ∀ (g : List C) (evs : List (List (Move S X))), metAlong r cellOf g evs = true ↔
      ∀ j (hj : j < g.length), ∃ ev, evs[j]? = some ev ∧ cellOf (robotPart r ev) ≠ g[j]
  | [], _ => by simp [metAlong]
  | c :: g, [] => by
      refine ⟨fun h => by simp [metAlong] at h, fun h => ?_⟩
      obtain ⟨ev, h1, -⟩ := h 0 (by simp)
      simp at h1
  | c :: g, ev :: evs => by
      simp only [metAlong, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        metAlong_iff r cellOf g evs]
      constructor
      · rintro ⟨h0, h⟩ j hj
        cases j with
        | zero => exact ⟨ev, by simp, by simpa using h0⟩
        | succ j =>
          obtain ⟨ev', h1, h2⟩ := h j (by simpa using hj)
          exact ⟨ev', by simpa using h1, by simpa using h2⟩
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · obtain ⟨ev', h1, h2⟩ := h 0 (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1
          simpa using h2
        · obtain ⟨ev', h1, h2⟩ := h (j + 1) (by simpa using hj)
          exact ⟨ev', by simpa using h1, by simpa using h2⟩

/-- the goal is met along a history iff the test holds on its events after the first.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `g`: the goal
* `h`: the history

The result is the equivalence of the test `metAlong` with `EventGoalMet`. -/
theorem metAlong_tail_iff (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (g : List C) (h : List (Move S X)) :
    metAlong r cellOf g (completedEvents G h).tail = true ↔ EventGoalMet G r cellOf g h := by
  simp only [metAlong_iff, EventGoalMet, List.getElem?_tail]

/-- whether a goal is met along a history is decidable, by the test `metAlong`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `g`: the goal
* `h`: the history

The result is the decision procedure. -/
instance (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C) (g : List C)
    (h : List (Move S X)) : Decidable (EventGoalMet G r cellOf g h) :=
  decidable_of_iff _ (metAlong_tail_iff G r cellOf g h)

/-! ### The automaton that reads a whole event before it consumes a cell -/

/-- **The states of the automaton** (ruling 52): the robot's moves so far in the event in progress,
or `none` if this event is not counted, and the cells still to be avoided.

* `S`: the signature of the game form
* `C`: the cells of behaviours

The result is the type `Option (EventBehaviour S) × List C`. -/
abbrev EventState (S : GameSig) (C : Type) : Type := Option (EventBehaviour S) × List C

omit [DecidableEq C] in
/-- **The accepting states of the automaton**: no cell remains.

* `S`: the signature of the game form
* `C`: the cells of behaviours
* `q`: the automaton state

The result is `true` iff `q.2 = []`. -/
def eventAcc (q : EventState S C) : Bool := q.2.isEmpty

/-- **The transition of the automaton** (ruling 52).  In a counted event a move of the robot is
added to the behaviour so far; the waypoint move that ends the event (the robot's or another
player's) compares the cell of the whole behaviour with the next cell: the goal is lost if they are
equal, otherwise this cell is done and the next event starts with the empty behaviour.  In an event
that is not counted nothing is read except the waypoint move that ends it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form, which gives the waypoint flags
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `q`: the automaton state before the move
* `m`: the move

The result is the automaton state after `m`, or `none` if `m` loses the goal. -/
def eventNext (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (q : EventState S C) (m : Move S X) : Option (EventState S C) :=
  match q.1 with
  | none => some (if G.wp m.e m.y then some [] else none, q.2)
  | some b =>
    if G.wp m.e m.y then
      match q.2 with
      | [] => some (some [], [])
      | c :: cs => if cellOf (b ++ robotPart r [m]) = c then none else some (some [], cs)
    else some (some (b ++ robotPart r [m]), q.2)

/-- the transition reads the draw, the action and the landing of a move, not the state before the
draw.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `q`: the automaton state
* `x`, `x'`: two states before the draw
* `e`, `y`, `a`, `z`: the event type, the pre-event state, the action and the landing state

The result is the equation of the two next automaton states. -/
theorem eventNext_src (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (q : EventState S C) (x x' : X) (e : S.E) (y : X) (a : S.A) (z : X) :
    eventNext G r cellOf q ⟨x, e, y, a, z⟩ = eventNext G r cellOf q ⟨x', e, y, a, z⟩ := by
  have h : robotPart r [(⟨x, e, y, a, z⟩ : Move S X)] = robotPart r [⟨x', e, y, a, z⟩] := by
    by_cases he : S.owner e = r
    · rw [robotPart_own (m := ⟨x, e, y, a, z⟩) he, robotPart_own (m := ⟨x', e, y, a, z⟩) he]
    · rw [robotPart_other (m := ⟨x, e, y, a, z⟩) he, robotPart_other (m := ⟨x', e, y, a, z⟩) he]
  simp only [eventNext, h]

/-- the automaton in a counted event: it accepts iff the test holds on the events, the first of
which is the event in progress.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `h`: the moves that follow
* `cur`: the moves made so far in the event in progress
* `g`: the goal

The result is the equation of the acceptance with the test `metAlong`. -/
theorem autoAccepts_counted (G : EventGameForm S X K D) (r : S.M)
    (cellOf : EventBehaviour S → C) : ∀ (h cur : List (Move S X)) (g : List C),
    autoAccepts (eventNext G r cellOf) eventAcc (some (robotPart r cur), g) h
      = metAlong r cellOf g (eventsFrom G cur h)
  | [], _, [] => rfl
  | [], _, _ :: _ => rfl
  | m :: h, cur, [] => by simp [autoAccepts, eventAcc, metAlong]
  | m :: h, cur, c :: g => by
      have h0 : eventAcc (some (robotPart r cur), c :: g) = false := rfl
      rw [autoAccepts, h0, Bool.false_or, eventsFrom, eventNext]
      by_cases hw : G.wp m.e m.y = true
      · simp only [hw, ite_true, metAlong, ← robotPart_append]
        by_cases hc : cellOf (robotPart r (cur ++ [m])) = c
        · simp [hc]
        · simp only [hc, ite_false, Option.elim, decide_false, Bool.not_false, Bool.true_and]
          exact autoAccepts_counted G r cellOf h [] g
      · simp only [hw, Bool.false_eq_true, ite_false, Option.elim, ← robotPart_append]
        exact autoAccepts_counted G r cellOf h (cur ++ [m]) (c :: g)

/-- the automaton in an event that is not counted: it accepts iff the test holds on the events after
the event in progress.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `h`: the moves that follow
* `cur`: the moves made so far in the event in progress
* `g`: the goal

The result is the equation of the acceptance with the test `metAlong`. -/
theorem autoAccepts_uncounted (G : EventGameForm S X K D) (r : S.M)
    (cellOf : EventBehaviour S → C) : ∀ (h cur : List (Move S X)) (g : List C),
    autoAccepts (eventNext G r cellOf) eventAcc (none, g) h
      = metAlong r cellOf g (eventsFrom G cur h).tail
  | [], _, [] => rfl
  | [], _, _ :: _ => rfl
  | m :: h, cur, [] => by simp [autoAccepts, eventAcc, metAlong]
  | m :: h, cur, c :: g => by
      have h0 : eventAcc ((none, c :: g) : EventState S C) = false := rfl
      rw [autoAccepts, h0, Bool.false_or, eventsFrom, eventNext]
      by_cases hw : G.wp m.e m.y = true
      · simp only [hw, ite_true, Option.elim, List.tail_cons]
        exact autoAccepts_counted G r cellOf h [] (c :: g)
      · simp only [hw, Bool.false_eq_true, ite_false, Option.elim]
        exact autoAccepts_uncounted G r cellOf h (cur ++ [m]) (c :: g)

/-- **The automaton computes the goal**: started in `(none, g)`, it accepts exactly the histories
along which the goal `g` is met.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `g`: the goal
* `h`: the history

The result is the equation of the acceptance with the truth value of `EventGoalMet`. -/
theorem autoAccepts_eventNext (G : EventGameForm S X K D) (r : S.M)
    (cellOf : EventBehaviour S → C) (g : List C) (h : List (Move S X)) :
    autoAccepts (eventNext G r cellOf) eventAcc (none, g) h
      = decide (EventGoalMet G r cellOf g h) := by
  rw [autoAccepts_uncounted G r cellOf h [] g, Bool.eq_iff_iff, decide_eq_true_iff]
  exact metAlong_tail_iff G r cellOf g h

end Automaton

end Steerability

end SafeAgents
