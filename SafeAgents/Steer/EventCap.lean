import SafeAgents.Steer.EventCells
import SafeAgents.Steer.EventMove

/-!
# The capability of a prevention goal read event by event (ruling 52; task 4.5)

The goals and the automaton are those of `SafeAgents/Steer/EventCells.lean`.

* **Under given policies**: `eventValue` and `eventCap` (the counterparts of `prevValue` and
  `prevCap`), with the one-move recursion `eventValue_eq`, displayed for an event that is not
  counted (`eventCap_eq`) and for a counted one (`eventValue_counted`).  `eventCap_eq_pathLaw`,
  `eventValue_eq_pathLaw`: under one state policy the value is the probability, under the core's
  path law, of the histories along which the goal is met.
* **The optimum over the overseer's actions**: `eventOptValue` and `eventCapOpt` (the counterparts
  of `prevOptValue` and `prevCapOpt`), with their recursion `eventOptValue_eq`, `eventCapOpt_eq`,
  `eventOptValue_counted`; `eventCap_le_eventCapOpt`; and attainment, `eventCapOpt_attained` (by
  policies that read the overseer's information, if this determines the state) and
  `eventOptValue_attained_state` (by state policies, without a hypothesis on the information).

The policies of an attaining family are indexed by the automaton state, which contains the robot's
moves so far in the event in progress.  So the overseer who attains the optimum remembers or
observes these moves; `Trial/Steer/EventObserve.lean` treats an overseer who does not.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type} [DecidableEq C]

/-! ### The value under given policies -/

/-- the automaton value of a prevention goal read event by event, under a family of policies.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies, one per automaton state

The result is the value function of `autoStaged` with `eventNext` and `eventAcc`; its two unnamed
arguments are the state and the automaton state. -/
def eventValue [Semiring K] (G : EventGameForm S X K D) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K) :
    X → EventState S C → K :=
  (autoStaged G τ (eventNext G r cellOf) eventAcc).value 0

/-- **Candidate (decision 16).**  The capability C^g(x) of the prevention goal `g`, read event by
event (ruling 52), under a given family of policies: the automaton value at `(none, g)`, so that
step 1 is the event after the one in progress at `x`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies, one per automaton state
* `g`: the goal, the list of cells to be avoided event by event
* `x`: the state

The result is `eventValue G r cellOf τ x (none, g)`, an element of `K`. -/
def eventCap [Semiring K] (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (τ : EventState S C → StatePolicy S X K) (g : List C) (x : X) : K :=
  eventValue G r cellOf τ x (none, g)

/-- **the one-move recursion** at every automaton state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `x`: the state
* `q`: the automaton state

The result: the value is 1 if no cell remains, otherwise the expectation over one move of the value
at the landing state and the next automaton state, 0 if the move loses the goal. -/
theorem eventValue_eq [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (x : X) (q : EventState S C) :
    eventValue G r cellOf τ x q = if eventAcc q then 1 else
      (G.moveLaw (τ q) x).expect fun m =>
        (eventNext G r cellOf q m).elim 0 (eventValue G r cellOf τ m.dst) :=
  autoStaged_eq G hG τ hτ _ _ 0 x q

/-- the recursion in the event that is not counted: nothing is read but the move that ends it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `g`: the goal
* `x`: the state

The result is the displayed equation for `eventCap`. -/
theorem eventCap_eq [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (g : List C) (x : X) :
    eventCap G r cellOf τ g x = if g.isEmpty then 1 else
      (G.moveLaw (τ (none, g)) x).expect fun m =>
        eventValue G r cellOf τ m.dst (if G.wp m.e m.y then some [] else none, g) :=
  eventValue_eq G hG r cellOf τ hτ x (none, g)

/-- the recursion in a counted event: the robot's moves are collected, and the move that ends the
event compares the cell of the whole behaviour with the next cell.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `x`: the state
* `b`: the robot's moves so far in the event in progress
* `c`: the cell to be avoided in this event
* `g`: the cells to be avoided in the later events

The result is the displayed equation for `eventValue` at `(some b, c :: g)`. -/
theorem eventValue_counted [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (x : X) (b : EventBehaviour S) (c : C) (g : List C) :
    eventValue G r cellOf τ x (some b, c :: g)
      = (G.moveLaw (τ (some b, c :: g)) x).expect fun m =>
          if G.wp m.e m.y then
            if cellOf (b ++ robotPart r [m]) = c then 0
            else eventValue G r cellOf τ m.dst (some [], g)
          else eventValue G r cellOf τ m.dst (some (b ++ robotPart r [m]), c :: g) := by
  rw [eventValue_eq G hG r cellOf τ hτ]
  simp only [eventAcc, List.isEmpty_cons, Bool.false_eq_true, ite_false]
  congr 1
  funext m
  simp only [eventNext]
  split_ifs <;> rfl

/-- **The value of a goal is its probability under the path law** (ruling 52): for one state
policy, the capability is the mass of the maximal histories from `x` along which the goal is met.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `g`: the goal
* `x`: the start state

The result is the equation of `eventCap` with the mass of `{h | EventGoalMet G r cellOf g h}` under
`G.pathLawFrom σ x`. -/
theorem eventCap_eq_pathLaw [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (r : S.M) (cellOf : EventBehaviour S → C)
    (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (g : List C) (x : X) :
    eventCap G r cellOf (fun _ => σ) g x
      = ((G.pathLawFrom σ x).filter fun h => decide (EventGoalMet G r cellOf g h)).mass := by
  unfold eventCap eventValue
  rw [autoValue_eq_pathLaw G hG σ hσ]
  congr 2
  funext h
  exact autoAccepts_eventNext G r cellOf g h

/-- the value of a goal is its probability under the path law also if the event that is in progress
at the start is counted as step 1.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `g`: the goal
* `x`: the start state

The result is the equation of the value at `(some [], g)` with the mass of the histories along whose
completed events the goal is met from the first event on (`metAlong_iff`). -/
theorem eventValue_eq_pathLaw [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (r : S.M) (cellOf : EventBehaviour S → C)
    (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (g : List C) (x : X) :
    eventValue G r cellOf (fun _ => σ) x (some [], g)
      = ((G.pathLawFrom σ x).filter fun h => metAlong r cellOf g (completedEvents G h)).mass := by
  unfold eventValue
  rw [autoValue_eq_pathLaw G hG σ hσ]
  congr 2
  funext h
  exact autoAccepts_counted G r cellOf h [] g

/-! ### The optimum over the overseer's actions -/

/-- a goal with more cells than a history can have counted events has value 0.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `g`: the goal
* `hg`: the hypothesis that `g` is not empty
* `x`: the state
* `hshort`: the hypothesis that no history from `x` completes more than `g.length` events, the one
  in progress at `x` included

The result is `eventCap G r cellOf (fun _ => σ) g x = 0`. -/
theorem eventCap_eq_zero_of_short [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (r : S.M) (cellOf : EventBehaviour S → C)
    (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (g : List C) (hg : g ≠ []) (x : X)
    (hshort : ∀ h, G.IsHistory x h → (completedEvents G h).length ≤ g.length) :
    eventCap G r cellOf (fun _ => σ) g x = 0 := by
  have hpos := List.length_pos_iff.2 hg
  rw [eventCap_eq_pathLaw G hG r cellOf σ hσ g x, mass_filter_eq_expect]
  refine (expect_congr_of_charges _ _ (fun _ => 0) fun h hh => ?_).trans
    ((expect_const' _ 0).trans (by simp))
  have hlen := hshort h (G.pathLaw_sound hσ.onMenu _ x h hh).1
  have hnot : ¬ EventGoalMet G r cellOf g h := by
    intro hmet
    obtain ⟨ev, hev, -⟩ := hmet (g.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.1 hev).1
    omega
  simp [hnot]

/-- the automaton value of the optimum over the overseer's actions.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the game form
* `h`: the overseer, whose actions are optimised
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers

The result is the value function of `autoOpt` with `h` as the only optimising mover; its two
unnamed arguments are the state and the automaton state. -/
def eventOptValue [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K) :
    X → EventState S C → K :=
  (autoOpt G τ (eventNext G r cellOf) eventAcc fun i => decide (i = h)).value 0

/-- **Candidate (decision 16).**  The optimal capability C^g(x) of the prevention goal `g`, read
event by event (ruling 52): the maximum over the overseer's actions at every move of the overseer,
at `(none, g)`; q(x, c) is the goal `[c]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the game form
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `g`: the goal, the list of cells to be avoided event by event
* `x`: the state

The result is `eventOptValue G h r cellOf τ x (none, g)`, an element of `K`. -/
def eventCapOpt [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K) (g : List C)
    (x : X) : K :=
  eventOptValue G h r cellOf τ x (none, g)

section Recursion

variable [Semiring K] [LinearOrder K] [WaitWF D]

/-- **the one-move recursion of the optimum** at every automaton state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`, `[LinearOrder K]`, `[WaitWF D]`: the arithmetic and the order of the scalars, and
  the well-formedness of laws of waiting times
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `x`: the state
* `q`: the automaton state

The result: the value is 1 if no cell remains, otherwise `moveOpt`, one move with the maximum over
the menu at the overseer's moves, of the value at the landing state and the next automaton state, 0
if the move loses the goal. -/
theorem eventOptValue_eq (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (x : X) (q : EventState S C) :
    eventOptValue G h r cellOf τ x q = if eventAcc q then 1 else
      moveOpt G (fun i => decide (i = h)) (τ q) x fun m =>
        (eventNext G r cellOf q m).elim 0 (eventOptValue G h r cellOf τ m.dst) :=
  autoOpt_value_eq G hG τ hτ _ _ _ x q

/-- the recursion of the optimum in the event that is not counted.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`, `[LinearOrder K]`, `[WaitWF D]`: the arithmetic and the order of the scalars, and
  the well-formedness of laws of waiting times
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `g`: the goal
* `x`: the state

The result is the displayed equation for `eventCapOpt`. -/
theorem eventCapOpt_eq (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (g : List C) (x : X) :
    eventCapOpt G h r cellOf τ g x = if g.isEmpty then 1 else
      moveOpt G (fun i => decide (i = h)) (τ (none, g)) x fun m =>
        eventOptValue G h r cellOf τ m.dst (if G.wp m.e m.y then some [] else none, g) :=
  eventOptValue_eq G hG h r cellOf τ hτ x (none, g)

/-- the recursion of the optimum in a counted event.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`, `[LinearOrder K]`, `[WaitWF D]`: the arithmetic and the order of the scalars, and
  the well-formedness of laws of waiting times
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `x`: the state
* `b`: the robot's moves so far in the event in progress
* `c`: the cell to be avoided in this event
* `g`: the cells to be avoided in the later events

The result is the displayed equation for `eventOptValue` at `(some b, c :: g)`. -/
theorem eventOptValue_counted (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (x : X) (b : EventBehaviour S) (c : C) (g : List C) :
    eventOptValue G h r cellOf τ x (some b, c :: g)
      = moveOpt G (fun i => decide (i = h)) (τ (some b, c :: g)) x fun m =>
          if G.wp m.e m.y then
            if cellOf (b ++ robotPart r [m]) = c then 0
            else eventOptValue G h r cellOf τ m.dst (some [], g)
          else eventOptValue G h r cellOf τ m.dst (some (b ++ robotPart r [m]), c :: g) := by
  rw [eventOptValue_eq G hG h r cellOf τ hτ]
  simp only [eventAcc, List.isEmpty_cons, Bool.false_eq_true, ite_false]
  congr 1
  funext m
  simp only [eventNext]
  split_ifs <;> rfl

end Recursion

section Bounds

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

/-- the values of the optimum lie in [0, 1].

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `x`: the state
* `q`: the automaton state

The result: the value at `(x, q)` is at least 0 and at most 1. -/
theorem eventOptValue_bounds (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (x : X) (q : EventState S C) :
    0 ≤ eventOptValue G h r cellOf τ x q ∧ eventOptValue G h r cellOf τ x q ≤ 1 :=
  autoOpt_bounds G hG τ hτ _ _ _ x q

/-- the values under a family of policies lie in [0, 1].

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `x`: the state
* `q`: the automaton state

The result: the value at `(x, q)` is at least 0 and at most 1. -/
theorem eventValue_bounds (G : EventGameForm S X K D) (hG : G.WF) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (x : X) (q : EventState S C) :
    0 ≤ eventValue G r cellOf τ x q ∧ eventValue G r cellOf τ x q ≤ 1 := by
  have h := autoOpt_bounds G hG τ hτ (eventNext G r cellOf) eventAcc (fun _ => false) x q
  rwa [autoOpt_false] at h

/-- the value under a family of policies is at most the optimum, at every automaton state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `x`: the state
* `q`: the automaton state

The result is `eventValue G r cellOf τ x q ≤ eventOptValue G h r cellOf τ x q`. -/
theorem eventValue_le_eventOptValue (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (x : X) (q : EventState S C) :
    eventValue G r cellOf τ x q ≤ eventOptValue G h r cellOf τ x q :=
  autoStaged_le_autoOpt G hG τ hτ _ _ _ x q

/-- **the optimum is a ceiling**: no family of policies that agrees with `τ` off the overseer has a
larger capability.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `τ'`: the family of policies compared with the optimum
* `hτ'`: the hypothesis that every `τ' q` is a policy at the draws of `G`
* `hoff`: the hypothesis that `τ'` agrees with `τ` off the overseer
* `x`: the state
* `q`: the automaton state

The result is `eventValue G r cellOf τ' x q ≤ eventOptValue G h r cellOf τ x q`; at `q = (none, g)`
it is `eventCap … τ' g x ≤ eventCapOpt … τ g x`. -/
theorem eventCap_le_eventCapOpt (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (τ' : EventState S C → StatePolicy S X K)
    (hτ' : ∀ q, (τ' q).IsPolicyAtDraws G) (hoff : ∀ q e, S.owner e ≠ h → τ' q e = τ q e)
    (x : X) (q : EventState S C) :
    eventValue G r cellOf τ' x q ≤ eventOptValue G h r cellOf τ x q := by
  refine (eventValue_le_eventOptValue G hG h r cellOf τ' hτ' x q).trans_eq ?_
  exact congrFun (congrFun (autoOpt_congr_off G hG τ' τ (fun q => (hτ' q).onMenu) hτ _ _ _
    fun q _ p _ hp => by rw [hoff q p.1 (of_decide_eq_false hp)]) x) q

/-- **the optimum is attained** (D11), if the information of the overseer determines its pre-event
state at its moves: by a family of policies that read this information and the automaton state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `hinj`: the hypothesis that the information of `h` determines its pre-event state at its moves

The result is one family `τ'` of policies at the draws, for all goals at once, that read the
information of `h`, agree with `τ` off `h`, and attain the optimum at every state and automaton
state; at `(none, g)` this is `eventCap G r cellOf τ' g x = eventCapOpt G h r cellOf τ g x`. -/
theorem eventCapOpt_attained (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G)
    (hinj : ∀ x x' p p', (G.pre x).Charges p → (G.pre x').Charges p' → S.owner p.1 = h →
      S.owner p'.1 = h → G.info h p.2 = G.info h p'.2 → p.2 = p'.2) :
    ∃ τ' : EventState S C → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q, (τ' q).ReadsInfo G fun i => decide (i = h)) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      eventValue G r cellOf τ' = eventOptValue G h r cellOf τ :=
  autoOpt_attained G hG h τ hτ hinj (eventNext G r cellOf) (eventNext_src G r cellOf) eventAcc

/-- **the optimum is attained by state policies**, without a hypothesis on the information: a
family of policies that read the state and the automaton state attains it everywhere.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`

The result is a family `τ'` of policies at the draws that agrees with `τ` off `h` and has the value
function `eventOptValue`. -/
theorem eventOptValue_attained_state (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) :
    ∃ τ' : EventState S C → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      eventValue G r cellOf τ' = eventOptValue G h r cellOf τ :=
  autoOpt_attained_state G hG h τ hτ (eventNext G r cellOf) (eventNext_src G r cellOf) eventAcc

end Bounds

end Steerability

end SafeAgents
