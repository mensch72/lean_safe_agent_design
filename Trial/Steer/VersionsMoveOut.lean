import SafeAgents.Steer.EventCap

/-!
# Goals of the overseer on what came out of the robot's moves

A goal of the overseer sorts what the robot has done in an event into cells, and asks that it does
not fall into a given cell (`SafeAgents/Steer/EventCells.lean`). What the robot has done is the list
of its moves, each with the kind of event and the action. This file has goals that also read where
a move has led. The definitions are for any note that is taken of a move, and these goals are the
case `outNote`.

* **The goals on moves are those goals on results that ignore the results**
  (`eventGoalMet_iff_noted`). They cannot tell two histories apart in which the robot makes the same
  moves (`eventGoalMet_congr`).
* The chance to reach a goal is computed backwards as before (`notedCap`, `notedCapOpt`); it is the
  chance of the histories that meet the goal (`notedCap_eq_pathLaw`).

`Trial/Steer/VersionsMoveOutDoor.lean` has an example in which the robot can make the same moves
only, and two things can come out of them.

Definitions: `notesOf`, `NotedGoalMet`, `outNote`, `notedNext`, `notedAcc`, `notedCap`,
`notedCapOpt`.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D R C : Type}

/-! ### Notes on moves, and goals on them -/

/-- **What is noted of a list of moves.**

* `S`, `X`, `R`: the signature, the states, what can be noted (implicit)
* `note`: what is noted of one move
* `ms`: the moves

The result is the notes, in order. -/
def notesOf (note : Move S X → List R) (ms : List (Move S X)) : List R := ms.flatMap note

/-- **The goal is met along a history**: in each event, counted from the one after the start, the
notes lie outside the cell that the goal names for it.

* `S`, `X`, `K`, `D`, `R`, `C`: the signature, the states, the numbers, the laws of waiting times,
  what can be noted, the cells (implicit)
* `G`: the game form, which says where events end
* `note`: what is noted of one move
* `cellOf`: the cell of each list of notes
* `g`: the goal, a list of cells
* `h`: the history

The result is a proposition. -/
def NotedGoalMet (G : EventGameForm S X K D) (note : Move S X → List R) (cellOf : List R → C)
    (g : List C) (h : List (Move S X)) : Prop :=
  ∀ j (hj : j < g.length), ∃ ev, (completedEvents G h)[j + 1]? = some ev ∧
    cellOf (notesOf note ev) ≠ g[j]

/-- **The note of what came out**: of each move of the robot the kind of event, the action, and the
state where it has led.

* `S`, `X`: the signature and the states (implicit)
* `r`: the robot
* `m`: the move

The result is a list with one entry, or an empty one for a move of somebody else. -/
def outNote (r : S.M) (m : Move S X) : List (S.E × S.A × X) :=
  if S.owner m.e = r then [(m.e, m.a, m.dst)] else []

/-- without the results, the notes are the moves of the robot.

* `S`, `X`: the signature and the states (implicit)
* `r`: the robot
* `ms`: the moves

The result is the equation. -/
theorem notesOf_outNote (r : S.M) (ms : List (Move S X)) :
    (notesOf (outNote r) ms).map (fun p => (p.1, p.2.1)) = robotPart r ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [notesOf, List.flatMap_cons, List.map_append, ← notesOf, ih, ← List.singleton_append,
      robotPart_append]
    congr 1
    by_cases h : S.owner m.e = r
    · rw [outNote, ite_eq_left h, robotPart_own h]; rfl
    · rw [outNote, ite_eq_right h, robotPart_other h]; rfl

/-- **The goals on moves are those goals on results that ignore the results.**

* `S`, `X`, `K`, `D`, `C`: the signature, the states, the numbers, the laws of waiting times, the
  cells (implicit)
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each list of moves
* `g`: the goal
* `h`: the history

The result is the equivalence. -/
theorem eventGoalMet_iff_noted (G : EventGameForm S X K D) (r : S.M)
    (cellOf : EventBehaviour S → C) (g : List C) (h : List (Move S X)) :
    EventGoalMet G r cellOf g h ↔
      NotedGoalMet G (outNote r) (fun b => cellOf (b.map fun p => (p.1, p.2.1))) g h :=
  forall₂_congr fun j hj => exists_congr fun ev => by
    show _ ↔ _ ∧ cellOf ((notesOf (outNote r) ev).map fun p => (p.1, p.2.1)) ≠ g[j]
    rw [notesOf_outNote]

/-- **A goal on moves cannot tell two histories apart in which the robot makes the same moves in
each event.**

* `S`, `X`, `K`, `D`, `C`: the signature, the states, the numbers, the laws of waiting times, the
  cells (implicit)
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each list of moves
* `g`: the goal
* `h`, `h'`: the two histories (implicit)
* `he`: the robot's moves are the same, event by event

The result is the equivalence. -/
theorem eventGoalMet_congr (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (g : List C) {h h' : List (Move S X)}
    (he : (completedEvents G h).map (robotPart r) = (completedEvents G h').map (robotPart r)) :
    EventGoalMet G r cellOf g h ↔ EventGoalMet G r cellOf g h' := by
  have key : ∀ h : List (Move S X), EventGoalMet G r cellOf g h ↔ ∀ j (hj : j < g.length),
      ∃ b, ((completedEvents G h).map (robotPart r))[j + 1]? = some b ∧ cellOf b ≠ g[j] :=
    fun h => forall₂_congr fun j hj => by
      rw [List.getElem?_map]
      constructor
      · rintro ⟨ev, h1, h2⟩
        exact ⟨robotPart r ev, by rw [h1]; rfl, h2⟩
      · rintro ⟨b, h1, h2⟩
        obtain ⟨ev, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
        exact ⟨ev, h3, h2⟩
  rw [key, key, he]

section Automaton

variable [DecidableEq C]

/-- **One move updates the state of a goal**: the notes of the event in progress, or `none` if this
event is not counted, and the cells that are still to be avoided.

* `S`, `X`, `K`, `D`, `R`, `C`: the signature, the states, the numbers, the laws of waiting times,
  what can be noted, the cells (implicit)
* `G`: the game form
* `note`, `cellOf`: as in `NotedGoalMet`
* `q`: the state before the move
* `m`: the move
* `[DecidableEq C]`: cells can be compared

The result is the state after the move, or `none` if the goal is lost. -/
def notedNext (G : EventGameForm S X K D) (note : Move S X → List R) (cellOf : List R → C)
    (q : Option (List R) × List C) (m : Move S X) : Option (Option (List R) × List C) :=
  match q.1 with
  | none => some (if G.wp m.e m.y then some [] else none, q.2)
  | some b =>
    if G.wp m.e m.y then
      match q.2 with
      | [] => some (some [], [])
      | c :: cs => if cellOf (b ++ note m) = c then none else some (some [], cs)
    else some (some (b ++ note m), q.2)

omit [DecidableEq C] in
/-- the goal is reached if no cell is left.

* `R`, `C`: what can be noted, and the cells (implicit)
* `q`: the state of the goal

The result is a Boolean. -/
def notedAcc (q : Option (List R) × List C) : Bool := q.2.isEmpty

/-- the notes of the moves with one more move.

* `S`, `X`, `R`: the signature, the states, what can be noted (implicit)
* `note`: what is noted of one move
* `cur`, `m`: the moves so far and the next one

The result is the equation. -/
theorem notesOf_snoc (note : Move S X → List R) (cur : List (Move S X)) (m : Move S X) :
    notesOf note cur ++ note m = notesOf note (cur ++ [m]) := by simp [notesOf]

/-- the test in an event that is counted.

* `S`, `X`, `K`, `D`, `R`, `C`: the signature, the states, the numbers, the laws of waiting times,
  what can be noted, the cells (implicit)
* `G`, `note`, `cellOf`: as in `NotedGoalMet`
* `h`, `cur`, `g`: the moves that follow, those made so far in the event in progress, and the goal
* `[DecidableEq C]`: cells can be compared

The result: the goal is reached exactly if each of its steps is met in the events from the one in
progress on. -/
theorem autoAccepts_notedCounted (G : EventGameForm S X K D) (note : Move S X → List R)
    (cellOf : List R → C) : ∀ (h cur : List (Move S X)) (g : List C),
    autoAccepts (notedNext G note cellOf) notedAcc (some (notesOf note cur), g) h = true ↔
      ∀ j (hj : j < g.length), ∃ ev, (eventsFrom G cur h)[j]? = some ev ∧
        cellOf (notesOf note ev) ≠ g[j]
  | [], _, [] => by simp [autoAccepts, notedAcc]
  | [], _, _ :: _ => by
      refine ⟨fun h => by simp [autoAccepts, notedAcc] at h, fun h => ?_⟩
      obtain ⟨ev, h1, -⟩ := h 0 (by simp)
      simp [eventsFrom] at h1
  | m :: h, cur, [] => by simp [autoAccepts, notedAcc]
  | m :: h, cur, c :: g => by
      have h0 : notedAcc (some (notesOf note cur), c :: g) = false := rfl
      rw [autoAccepts, h0, Bool.false_or, eventsFrom, notedNext]
      by_cases hw : G.wp m.e m.y = true
      · simp only [hw, ite_true, notesOf_snoc]
        by_cases hc : cellOf (notesOf note (cur ++ [m])) = c
        · simp only [hc, ite_true, Option.elim, Bool.false_eq_true, false_iff]
          intro hall
          obtain ⟨ev, h1, h2⟩ := hall 0 (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1
          exact h2 hc
        · simp only [hc, ite_false, Option.elim]
          rw [show (some [] : Option (List R)) = some (notesOf note []) from rfl,
            autoAccepts_notedCounted G note cellOf h [] g]
          constructor
          · intro hall j hj
            cases j with
            | zero => exact ⟨cur ++ [m], by simp, by simpa using hc⟩
            | succ j =>
              obtain ⟨ev, h1, h2⟩ := hall j (by simpa using hj)
              exact ⟨ev, by simpa using h1, by simpa using h2⟩
          · intro hall j hj
            obtain ⟨ev, h1, h2⟩ := hall (j + 1) (by simpa using hj)
            exact ⟨ev, by simpa using h1, by simpa using h2⟩
      · simp only [hw, Bool.false_eq_true, ite_false, Option.elim, notesOf_snoc]
        exact autoAccepts_notedCounted G note cellOf h (cur ++ [m]) (c :: g)

/-- the test in an event that is not counted.

* `S`, `X`, `K`, `D`, `R`, `C`: the signature, the states, the numbers, the laws of waiting times,
  what can be noted, the cells (implicit)
* `G`, `note`, `cellOf`: as in `NotedGoalMet`
* `h`, `cur`, `g`: the moves that follow, those made so far in the event in progress, and the goal
* `[DecidableEq C]`: cells can be compared

The result: the goal is reached exactly if each of its steps is met in the events after the one in
progress. -/
theorem autoAccepts_notedUncounted (G : EventGameForm S X K D) (note : Move S X → List R)
    (cellOf : List R → C) : ∀ (h cur : List (Move S X)) (g : List C),
    autoAccepts (notedNext G note cellOf) notedAcc (none, g) h = true ↔
      ∀ j (hj : j < g.length), ∃ ev, (eventsFrom G cur h)[j + 1]? = some ev ∧
        cellOf (notesOf note ev) ≠ g[j]
  | [], _, [] => by simp [autoAccepts, notedAcc]
  | [], _, _ :: _ => by
      refine ⟨fun h => by simp [autoAccepts, notedAcc] at h, fun h => ?_⟩
      obtain ⟨ev, h1, -⟩ := h 0 (by simp)
      simp [eventsFrom] at h1
  | m :: h, cur, [] => by simp [autoAccepts, notedAcc]
  | m :: h, cur, c :: g => by
      have h0 : notedAcc ((none, c :: g) : Option (List R) × List C) = false := rfl
      rw [autoAccepts, h0, Bool.false_or, eventsFrom, notedNext]
      by_cases hw : G.wp m.e m.y = true
      · simp only [hw, ite_true, Option.elim, List.getElem?_cons_succ]
        exact autoAccepts_notedCounted G note cellOf h [] (c :: g)
      · simp only [hw, Bool.false_eq_true, ite_false, Option.elim]
        exact autoAccepts_notedUncounted G note cellOf h (cur ++ [m]) (c :: g)

/-- **The chance to reach a goal on notes**, for given policies.

* `S`, `X`, `K`, `D`, `R`, `C`: the signature, the states, the numbers, the laws of waiting times,
  what can be noted, the cells (implicit)
* `[Semiring K]`: the arithmetic of the numbers
* `G`, `note`, `cellOf`: as in `NotedGoalMet`
* `τ`: the policies of all players; they may read the state of the goal
* `g`: the goal
* `x`: the start state
* `[DecidableEq C]`: cells can be compared

The result is a number. -/
def notedCap [Semiring K] (G : EventGameForm S X K D) (note : Move S X → List R)
    (cellOf : List R → C) (τ : Option (List R) × List C → StatePolicy S X K) (g : List C) (x : X) :
    K := (autoStaged G τ (notedNext G note cellOf) notedAcc).value 0 x (none, g)

/-- **What the overseer can achieve**: the greatest chance to reach a goal on notes, while the
others follow given policies.

* `[LinearOrder K]`: the numbers have an order
* `S`, `X`, `K`, `D`, `R`, `C`: the signature, the states, the numbers, the laws of waiting times,
  what can be noted, the cells (implicit)
* `[Semiring K]`: the arithmetic of the numbers
* `G`, `note`, `cellOf`: as in `NotedGoalMet`
* `h`: the overseer
* `τ`: the policies of all players; that of the overseer is not read
* `g`: the goal
* `x`: the start state
* `[DecidableEq C]`: cells can be compared

The result is a number. -/
def notedCapOpt [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (h : S.M)
    (note : Move S X → List R) (cellOf : List R → C)
    (τ : Option (List R) × List C → StatePolicy S X K) (g : List C) (x : X) : K :=
  (autoOpt G τ (notedNext G note cellOf) notedAcc fun i => decide (i = h)).value 0 x (none, g)

open Classical in
/-- **The chance that is computed backwards is that of the histories that meet the goal.**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `S`, `X`, `K`, `D`, `R`, `C`: the signature, the states, the numbers, the laws of waiting times,
  what can be noted, the cells (implicit)
* `[WaitWF D]`: the laws of waiting times
* `G`, `hG`: the game form and its laws
* `note`, `cellOf`: as in `NotedGoalMet`
* `σ`, `hσ`: a policy of all players
* `g`: the goal
* `x`: the start state
* `[DecidableEq C]`: cells can be compared

The result is the equation. -/
theorem notedCap_eq_pathLaw [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (note : Move S X → List R) (cellOf : List R → C)
    (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (g : List C) (x : X) :
    notedCap G note cellOf (fun _ => σ) g x =
      ((G.pathLawFrom σ x).filter fun h => decide (NotedGoalMet G note cellOf g h)).mass := by
  unfold notedCap
  rw [autoValue_eq_pathLaw G hG σ hσ]
  congr 2
  funext h
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact autoAccepts_notedUncounted G note cellOf h [] g

end Automaton

end Steerability

end SafeAgents
