import Trial.Steer.EventAgree

/-!
# Trial: exact examples of goals read event by event (ruling 52; task 4.5)

All examples are scripts: the overseer and the robot move in a fixed order, each move is `true` or
`false`, and the state is the number of moves made together with the overseer's last action.

* **Two robot moves in one event** (`twoMoves`): with two fair and independent moves in the counted
  event, the behaviour `true, true` is avoided with probability 3/4 (`twoMoves_value`); the
  automaton remembers the first move until the event ends (`twoMoves_memory`).
* **The two definitions differ without `OneRobotMovePerEvent`**: the goal of two cells `true, true`
  has the capability 1/4 when each robot move counts as a step, and 0 when each event does, for
  every partition of the behaviours (`differ_twoMoves`); an event in which the robot does not move
  counts as a step only in the reading by events (`differ_noMove`).
* **The agreement needs `WaypointBeforeEnd`**: `AgreeAllForms` states it for all well-formed forms
  with one robot move per event, as ruling 52 does; `not_agreeAllForms` refutes it with a form that
  ends in the middle of an event.  The repaired statement is `eventCap_eq_prevCap`.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm LayeredModel

namespace EventEx

/-! ### Scripts -/

/-- the signature of the examples: the movers and event types are the overseer and the robot, an
information state is a state of the form, and each move is `true` or `false`.  It has no
parameters. -/
@[reducible] def sig : GameSig where
  M := StepMover
  E := StepMover
  B := ℕ × Bool
  A := Bool
  kind := fun _ => .player
  owner := fun e => e
  menu := fun _ _ => [false, true]

/-- the form of a script: the moves follow each other in the listed order; the state counts the
moves made and remembers the overseer's last action.

* `script`: for each move, who makes it and whether it ends an event

The result is an event game form over `sig` with scalars ℚ. -/
def form (script : List (StepMover × Bool)) : EventGameForm sig (ℕ × Bool) ℚ where
  info := fun _ x => x
  pre := fun x => match script[x.1]? with
    | some p => FinDist.pure (p.1, x)
    | none => FinDist.zero
  land := fun e x a => FinDist.pure (x.1 + 1, match e with
    | .overseer => a
    | .robot => x.2)
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ x => match script[x.1]? with
    | some p => p.2
    | none => true
  rank := fun x => script.length - x.1

/-- the draw at a state of a script.

* `script`: the script
* `x`: the state
* `p`: the draw
* `h`: the hypothesis that `p` is charged at `x`

The result: the script has a move at `x`, and `p` is this mover's draw at the state itself. -/
theorem form_charges {script : List (StepMover × Bool)} {x : ℕ × Bool} {p : StepMover × (ℕ × Bool)}
    (h : ((form script).pre x).Charges p) : ∃ w, script[x.1]? = some w ∧ p = (w.1, x) := by
  simp only [form] at h
  cases hs : script[x.1]? with
  | some w => rw [hs] at h; exact ⟨w, rfl, FinDist.Charges.of_pure h⟩
  | none =>
    rw [hs] at h
    obtain ⟨w, hw, -⟩ := h
    simp [FinDist.zero] at hw

/-- the form of every script is well-formed.

* `script`: the script

The result is the well-formedness. -/
theorem form_wf (script : List (StepMover × Bool)) : (form script).WF where
  pre_nonneg := fun x => by
    simp only [form]
    cases script[x.1]? with
    | some w => exact (FinDist.isProb_pure _).1
    | none => intro p hp; simp [FinDist.zero] at hp
  pre_mass := fun x => by
    simp only [form, EventGameForm.isTerminal]
    cases script[x.1]? with
    | some w => exact Or.inr (FinDist.mass_pure _)
    | none => exact Or.inl rfl
  menu_ok := fun _ _ _ => by
    show ([false, true] : List Bool) ≠ [] ∧ ([false, true] : List Bool).Nodup
    decide
  chance_forced := fun _ _ _ h => by cases h
  land_prob := fun _ _ _ _ _ => FinDist.isProb_pure _
  rank_lt := fun m hm => by
    obtain ⟨w, hw, hp⟩ := form_charges hm.1
    have hy : m.y = m.src := congrArg Prod.snd hp
    have hd := FinDist.Charges.of_pure hm.2.2
    have hlt := (List.getElem?_eq_some_iff.1 hw).1
    simp only [form, hd, hy]
    omega
  hold_wf := fun _ _ => WaitLaw.fixed_wf zero_le_one

/-- a family of laws of actions is a policy at the draws of every script.

* `script`: the script
* `σ`: the state policy
* `h`: the hypothesis that all its laws are probabilities

The result is the policy condition. -/
theorem policy_form (script : List (StepMover × Bool)) (σ : StatePolicy sig (ℕ × Bool) ℚ)
    (h : ∀ e x, (σ e x).IsProb) : σ.IsPolicyAtDraws (form script) where
  onMenu := fun _ _ a _ => by
    show a ∈ ([false, true] : List Bool)
    cases a <;> decide
  prob := fun _ p _ _ => h p.1 p.2

/-- all moves are fair and independent.  It has no parameters. -/
def coin : StatePolicy sig (ℕ × Bool) ℚ := fun _ _ => ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- all moves are `false`.  It has no parameters. -/
def still : StatePolicy sig (ℕ × Bool) ℚ := fun _ _ => FinDist.pure false

/-- `coin` is a policy at the draws of every script.

* `script`: the script

The result is the policy condition. -/
theorem coin_policy (script : List (StepMover × Bool)) : coin.IsPolicyAtDraws (form script) :=
  policy_form script coin fun _ _ => by
    constructor
    · intro p hp
      simp only [coin, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num
    · simp only [coin, FinDist.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num

/-! ### Two robot moves in one event -/

/-- the script with two robot moves in the counted event: the robot's first move ends the event in
progress, the two others make up the next one.  It has no parameters. -/
def twoMoves : EventGameForm sig (ℕ × Bool) ℚ :=
  form [(.robot, true), (.robot, false), (.robot, true)]

/-- a partition of the behaviours into two cells: the behaviours that consist of two moves `true`,
and all others.

* `b`: the behaviour

The result is `true` for the first cell and `false` for the second. -/
def bothTrue (b : EventBehaviour sig) : Bool := decide (b.map Prod.snd = [true, true])

/-- **the automaton remembers the moves of the event in progress**: after the first of the two moves
no cell is consumed, although the event is counted; the second move ends the event and completes the
behaviour, which is then compared with the cell.  It has no parameters. -/
theorem twoMoves_memory :
    eventNext twoMoves .robot bothTrue (some [], [true])
        ⟨(1, false), .robot, (1, false), true, (2, false)⟩ = some (some [(.robot, true)], [true]) ∧
      eventNext twoMoves .robot bothTrue (some [(.robot, true)], [true])
        ⟨(2, false), .robot, (2, false), true, (3, false)⟩ = none ∧
      eventNext twoMoves .robot bothTrue (some [(.robot, true)], [true])
        ⟨(2, false), .robot, (2, false), false, (3, false)⟩ = some (some [], []) := by
  decide +kernel

/-- **the exact values**: with fair and independent moves the robot avoids two moves `true` in one
event with probability 3/4, and avoids every other behaviour with probability 1/4.  It has no
parameters. -/
theorem twoMoves_value :
    eventCap twoMoves .robot bothTrue (fun _ => coin) [true] (0, false) = 3 / 4 ∧
      eventCap twoMoves .robot bothTrue (fun _ => coin) [false] (0, false) = 1 / 4 := by
  decide +kernel

/-! ### The two definitions differ without one robot move per event -/

/-- every history of `twoMoves` completes at most two events.

* `h`: the moves
* `hh`: the hypothesis that they are a history from the start

The result is the bound. -/
theorem twoMoves_events (h : List (Move sig (ℕ × Bool))) (hh : twoMoves.IsHistory (0, false) h) :
    (completedEvents twoMoves h).length ≤ 2 := by
  have hmem : h ∈ twoMoves.histories 3 (0, false) := (twoMoves.mem_histories 3 _ h).2
    ⟨hh, twoMoves.isHistory_length_le (form_wf _).rank_lt h _ hh⟩
  revert h
  have : ∀ h ∈ twoMoves.histories 3 (0, false), (completedEvents twoMoves h).length ≤ 2 := by
    decide +kernel
  exact fun h _ hmem => this h hmem

/-- **the two definitions differ when the robot moves twice in an event**:
the goal "not `true`, then not `true`" has the capability 1/4 when each robot move counts as a step;
when each event does, it has the capability 0 for every partition of the behaviours, since only one
event is counted.  It has no parameters; the leading ∀ of the second part binds the cells `C`, which
are compared, the cell map `cellE` and a goal `g` of at least two cells. -/
theorem differ_twoMoves :
    prevCap twoMoves .robot id (fun _ => coin) [true, true] (0, false) = 1 / 4 ∧
      ∀ {C : Type} [DecidableEq C] (cellE : EventBehaviour sig → C) (g : List C), 2 ≤ g.length →
        eventCap twoMoves .robot cellE (fun _ => coin) g (0, false) = 0 := by
  refine ⟨by decide +kernel, fun cellE g hg => ?_⟩
  refine eventCap_eq_zero_of_short twoMoves (form_wf _) _ cellE coin (coin_policy _) g ?_ _
    fun h hh => (twoMoves_events h hh).trans hg
  rintro rfl
  simp at hg

/-- the script with an event in which the robot does not move: the robot's move ends the event in
progress, and the overseer's move makes up the next one.  It has no parameters. -/
def noMove : EventGameForm sig (ℕ × Bool) ℚ := form [(.robot, true), (.overseer, true)]

/-- the cell of a behaviour that consists of one move is the action, all others share one cell.

* `b`: the behaviour

The result is the cell, an action or `none`. -/
def oneCell (b : EventBehaviour sig) : Option Bool :=
  match b with
  | [p] => some p.2
  | _ => none

/-- **the two definitions differ when the robot does not move in an event**:
the goal "not `true`" is met by the empty behaviour, but the reading by moves waits for a robot move
that never comes.  It has no parameters. -/
theorem differ_noMove :
    eventCap noMove .robot oneCell (fun _ => coin) [some true] (0, false) = 1 ∧
      prevCap noMove .robot some (fun _ => coin) [some true] (0, false) = 0 := by
  decide +kernel

/-! ### Without `WaypointBeforeEnd` the agreement fails -/

/-- **the agreement of ruling 52 as stated**, for all well-formed forms with one robot move per
event: the capability of a goal read event by event is that of the goal read move by move.  It has
no parameters; the leading ∀ binds the signature `S`, the states `X`, the cells `C` (compared), the
form `G`, the robot `r`, the two cell maps, the state policy `σ`, the state `x₀` and the goal `g`.
It is false: `not_agreeAllForms`. -/
def AgreeAllForms : Prop :=
  ∀ (S : GameSig) (X C : Type) [DecidableEq C] (G : EventGameForm S X ℚ), G.WF → ∀ (r : S.M)
    (cellOf : S.A → C) (cellE : EventBehaviour S → C),
    (∀ e a, S.owner e = r → cellE [(e, a)] = cellOf a) → ∀ σ : StatePolicy S X ℚ,
      σ.IsPolicyAtDraws G → ∀ x₀, OneRobotMovePerEvent G r x₀ → ∀ g : List C,
        eventCap G r cellE (fun _ => σ) g x₀ = prevCap G r cellOf (fun _ => σ) g x₀

/-- the script that ends in the middle of an event: the robot's first move ends the event in
progress, and the form ends after its second move, which is not a waypoint move.  It has no
parameters. -/
def cut : EventGameForm sig (ℕ × Bool) ℚ := form [(.robot, true), (.robot, false)]

/-- every completed event of `cut` has one robot move.  It has no parameters. -/
theorem cut_oneRobotMove : OneRobotMovePerEvent cut .robot (0, false) := by
  rw [oneRobotMovePerEvent_iff]
  intro h hh
  have hmem : h ∈ cut.histories 2 (0, false) := (cut.mem_histories 2 _ h).2
    ⟨hh, cut.isHistory_length_le (form_wf _).rank_lt h _ hh⟩
  have : ∀ h ∈ cut.histories 2 (0, false), ∀ ev ∈ completedEvents cut h,
      (robotPart (S := sig) StepMover.robot ev).length = 1 := by
    decide +kernel
  exact this h hmem

/-- the values on `cut`: the robot always plays `false`, so the reading by moves gives the goal "not
`true`" the capability 1; the event is never completed, so the reading by events gives 0.  It has no
parameters. -/
theorem cut_value :
    prevCap cut .robot some (fun _ => still) [some true] (0, false) = 1 ∧
      eventCap cut .robot oneCell (fun _ => still) [some true] (0, false) = 0 := by
  decide +kernel

/-- **the agreement of ruling 52 fails if a form may end in the middle of an event.**  It has no
parameters.  The repaired statement, with `WaypointBeforeEnd`, is `eventCap_eq_prevCap`. -/
theorem not_agreeAllForms : ¬ AgreeAllForms := by
  intro h
  have := h sig (ℕ × Bool) (Option Bool) cut (form_wf _) .robot some oneCell (fun _ _ _ => rfl)
    still (policy_form _ _ fun _ _ => FinDist.isProb_pure _) (0, false) cut_oneRobotMove [some true]
  rw [cut_value.1, cut_value.2] at this
  exact zero_ne_one this

end EventEx

end Steerability

end SafeAgents
