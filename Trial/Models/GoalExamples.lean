import SafeAgents.Power.Axioms.GoalLanding

/-!
# Trial: a goal about goals, and the special goal types (plan task 3.5)

A human `h` may persuade another human `h′`.  The state holds the actual goal of `h′` (decision 6):
`stay` before and after a failed attempt, `leave` once convinced.  The goal of `h` "reach a state
in which `h′` has adopted `leave`" is a goal about goals (plan Sections 4.5 and 5.5); it is an
ordinary reach goal whose target reads the goal component, and nothing new is needed.

* Its capability, under the policy "speak", is 1/2 (`gac_adopted`).
* In the trajectory goal set whose cells read the goal component (Ψ the counting measure,
  `p₀ = 2`), the one-cell goal `[leave]` has the volume 1/2 (`volume_leave`): Ψ gives weights to
  goals about goals like to any other (plan Section 5.5).  The landing bound holds there
  (`world_landingBound`), so its capability is at most its volume (`seqCap_leave_le`, from
  `WorldModel.seqCap_le_volume`); here it equals it (`seqCap_leave`).
* The special goal types of plan Section 5.5 for the goals of `h′` (`stay` attained at `start` and
  `unconvinced`, `leave` at `convinced`): with the actual goal above both goals are held on all
  their states (`heldOnAll_stay`, `heldOnAll_leave`); if `h′` wanted to leave from the start
  (`actual'`), `stay` is held and content on some of its states but not on all
  (`not_heldOnAll_stay'`, `heldOnSome_stay'`, `not_contentOnAll_stay'`, `contentOnSome_stay'`).

Specification: `notes/goals.md`, Sections 4 and 5.  Everything is proved.
-/

namespace SafeAgents.GoalExample

open SafeAgents

/-- **The goal labels of `h′`**, fixed before the states (decision 10).  The result is a type with
two labels. -/
inductive Aim
  /-- to stay -/
  | stay
  /-- to leave -/
  | leave
  deriving DecidableEq, Repr

/-- **The movers**: the persuader `h` and the persuaded `h′`.  The result is a type with two
elements. -/
inductive Mv
  /-- the persuader `h` -/
  | h
  /-- the persuaded `h′`, who makes no move -/
  | h'
  deriving DecidableEq, Repr

/-- **The event types**: one, the attempt of `h`.  The result is a type with one element. -/
inductive Ev
  /-- the attempt of `h` at `start` -/
  | talk
  deriving DecidableEq, Repr

/-- **The states**; each holds the actual goal of `h′` (`actual`).  The result is a type with three
elements. -/
inductive St
  /-- before the attempt; `h′` wants to stay -/
  | start
  /-- `h′` is convinced and wants to leave; terminal -/
  | convinced
  /-- `h′` is not convinced and wants to stay; terminal -/
  | unconvinced
  deriving DecidableEq, Repr

/-- **The actions** of `h`.  The result is a type with two elements. -/
inductive Ac
  /-- try to persuade -/
  | speak
  /-- keep quiet -/
  | quiet
  deriving DecidableEq, Repr

/-- The list of all event types (`Enum`).  The result is the instance `Enum Ev`. -/
instance : Enum Ev := ⟨[.talk], fun e => by cases e; decide, by decide⟩

/-- The list of all states (`Enum`).  The result is the instance `Enum St`. -/
instance : Enum St :=
  ⟨[.start, .convinced, .unconvinced], fun x => by cases x <;> decide, by decide⟩

/-- The signature: both movers are players, `h` owns the one event type, the menu is
`[speak, quiet]`, information states are states.  It has no parameters; the result is a game
signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun _ => .player
  owner := fun _ => .h
  menu := fun _ _ => [.speak, .quiet]

/-- The game form over `ℚ`: at `start` the attempt of `h`; "speak" convinces `h′` with
probability 1/2, "quiet" never; every move is a waypoint move of duration 1.  It has no
parameters; the result is an event game form over `sig` with states `St`. -/
def game : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .start => ⟨[((.talk, .start), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .talk, .start, .speak => ⟨[(.convinced, 1 / 2), (.unconvinced, 1 / 2)]⟩
    | .talk, .start, .quiet => ⟨[(.unconvinced, 1)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .start => 1
    | _ => 0

/-- **The actual goal of `h′`** at each state, read from the state (decision 6).  It has no
parameters; the result is a map from the states to the labels of `h′`. -/
def actual : St → Aim
  | .convinced => .leave
  | _ => .stay

/-- **The goal of `h` about the goal of `h′`**: reach a state in which `h′` has adopted `g`, as the
indicator of its target set `{x : g_{h′}(x) = g}`.

* `g`: the goal of `h′` that `h` wants `h′` to adopt

The result is the indicator of the target set. -/
def adopted (g : Aim) : St → Bool := fun x => decide (actual x = g)

/-- The profile in which `h` speaks.  It has no parameters; the result is a profile over `ℚ`. -/
def prof : Profile sig ℚ := fun _ _ => FinDist.pure .speak

/-- The states, successors after their predecessors.  It has no parameters. -/
def states : List St := [.start, .convinced, .unconvinced]

/-- The game form satisfies its laws, checked by the Boolean checker `wfB` in the kernel.  It has
no parameters; the result is `game.WF`. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- The profile is a policy, checked by the Boolean checker.  It has no parameters; the result is
`prof.IsPolicy`. -/
theorem prof_isPolicy : prof.IsPolicy := (Profile.isPolicyB_iff prof).1 (by decide +kernel)

/-- The check of the table evaluator on `states`.  It has no parameters; the result is that
`closedB` passes. -/
theorem game_closed : game.closedB states = true := by decide +kernel

/-- **The capability of the goal about goals** under the policy "speak", with the weight 1 of
every move and the boundary value 0: 1/2.  It has no parameters; the result is that equation. -/
theorem gac_adopted :
    game.gac (fun _ => 1) (game.lift prof) (adopted .leave) (fun _ => 0) .start = 1 / 2 := by
  rw [game.gac_eq_table _ (game.lift prof) (fun e _ => prof_isPolicy.onMenu e _) _ _ states
    game_closed .start (by decide)]
  decide +kernel

/-! ### The goal about goals in a trajectory goal set -/

/-- The world model: the game form with the counting measure Ψ on the states.  It has no
parameters; the result is a world model over `sig` with states `St`. -/
def world : WorldModel sig St ℚ :=
  { game with importance := ⟨[(.start, 1), (.convinced, 1), (.unconvinced, 1)]⟩ }

/-- The laws of the world model.  It has no parameters; the result is `world.WF`. -/
theorem world_wf : world.WF :=
  ⟨game_wf, fun q hq => by simp [world] at hq; rcases hq with h | h | h <;> simp [h]⟩

/-- The trajectory goal set whose cells read the goal component of `h′`, with `p₀ = 2`.  It has
no parameters; the result is a goal set of lists of labels of `h′`. -/
def traj : GoalSet (List Aim) Aim St ℚ := GoalSet.trajectory world adopted 2

/-- **The volume of the goal about goals** `[leave]` is `Ψ({convinced})/2 = 1/2`.  It has no
parameters; the result is that equation. -/
theorem volume_leave : traj.volume [.leave] = 1 / 2 := by
  simp [traj, GoalSet.trajectory, world, FinDist.filter, FinDist.mass, adopted, actual]

/-- **The landing bound** holds for the cells of `traj`: "speak" lands in `leave` with 1/2 and in
`stay` with 1/2, "quiet" in `stay` with 1, against the weights 1/2 and 1.  It has no parameters;
the result is `world.LandingBound adopted 2`. -/
theorem world_landingBound : world.LandingBound adopted 2 := by
  intro x p hp _ a ha c
  cases x with
  | convinced => obtain ⟨_, h, _⟩ := hp; simp [world, game] at h
  | unconvinced => obtain ⟨_, h, _⟩ := hp; simp [world, game] at h
  | start =>
    obtain ⟨_, h, _⟩ := hp
    simp only [world, game, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, -⟩ := h
    have ha' : a = .speak ∨ a = .quiet := by simpa [world, game, EventGameForm.menuAt] using ha
    rcases ha' with rfl | rfl <;> cases c <;>
      norm_num [world, game, FinDist.filter, FinDist.mass, adopted, actual]

/-- **Capability at most volume** for the goal about goals, from the general theorem
`WorldModel.seqCap_le_volume`: the capability of `[leave]` under "speak" is at most 1/2.  It has
no parameters; the result is that inequality. -/
theorem seqCap_leave_le :
    game.seqCap (fun _ => 1) (([Aim.leave].map fun _ => game.lift prof).zip
      ([Aim.leave].map adopted)) (fun _ _ => 0) .start ≤ 1 / 2 := by
  rw [← volume_leave]
  refine world.seqCap_le_volume world_wf adopted (by norm_num) world_landingBound
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) _ [.leave]
    (fun _ _ => ⟨fun e _ => prof_isPolicy.onMenu e _, fun _ p _ hne => prof_isPolicy.prob p.1 _
      hne⟩) _ (fun x j => ?_) .start
  exact (GoalSet.trajectory_wf world adopted (p₀ := 2) (by norm_num)).volume_pos _
    (fun c _ => by cases c <;> simp [world, FinDist.filter, FinDist.mass, adopted, actual])
    |>.le

/-- The pairs of a state and the number of cells passed, for the table evaluator.  It has no
parameters. -/
def seqStates : List (St × ℕ) := states.flatMap fun x => (List.range 2).map fun i => (x, i)

/-- **The bound is attained**: the capability of `[leave]` under "speak" is 1/2, its volume.  It
has no parameters; the result is that equation. -/
theorem seqCap_leave :
    game.seqCap (fun _ => 1) (([Aim.leave].map fun _ => game.lift prof).zip
      ([Aim.leave].map adopted)) (fun _ _ => 0) .start = 1 / 2 := by
  rw [game.seqCap_eq_table _ _ _ seqStates (by decide +kernel) .start (by decide)]
  decide +kernel

/-! ### The special goal types of plan Section 5.5 -/

/-- **The goals of `h′`**: `stay`, attained at `start` and `unconvinced`, and `leave`, attained at
`convinced`, listed with the volume 1.  It has no parameters; the result is a goal set whose
labels are its aims. -/
def goalsH' : GoalSet Aim Aim St ℚ :=
  GoalSet.listed [.stay, .leave]
    (fun g x =>
      match g with
      | .stay => decide (x ≠ St.convinced)
      | .leave => decide (x = St.convinced))
    fun _ => 1

/-- Another actual goal of `h′`: it wants to leave from the start, and stays only once the attempt
has failed.  It has no parameters; the result is a map from the states to the labels of `h′`. -/
def actual' : St → Aim
  | .unconvinced => .stay
  | _ => .leave

/-- With the actual goal `actual`, `stay` is held on all its states.  It has no parameters; the
result is that proposition. -/
theorem heldOnAll_stay : goalsH'.HeldOnAll actual .stay := by
  intro x hx
  cases x <;> simp_all [goalsH', GoalSet.listed, Meaning.Mem, actual]

/-- With the actual goal `actual`, `leave` is held on all its states.  It has no parameters; the
result is that proposition. -/
theorem heldOnAll_leave : goalsH'.HeldOnAll actual .leave := by
  intro x hx
  cases x <;> simp_all [goalsH', GoalSet.listed, Meaning.Mem, actual]

/-- With `actual'`, `stay` is not held on all its states: at `start` the actual goal is `leave`.
It has no parameters; the result is that proposition. -/
theorem not_heldOnAll_stay' : ¬ goalsH'.HeldOnAll actual' .stay := fun h =>
  absurd (h .start (by simp [goalsH', GoalSet.listed, Meaning.Mem])) (by simp [actual'])

/-- With `actual'`, `stay` is held on some of its states (`unconvinced`).  It has no parameters;
the result is that proposition. -/
theorem heldOnSome_stay' : goalsH'.HeldOnSome actual' .stay :=
  ⟨.unconvinced, by simp [goalsH', GoalSet.listed, Meaning.Mem], rfl⟩

/-- With `actual'`, `stay` is not content on all its states: `start` lies in `stay` but not in
`leave`, the actual goal there.  It has no parameters; the result is that proposition. -/
theorem not_contentOnAll_stay' : ¬ goalsH'.ContentOnAll actual' .stay := fun h =>
  absurd (h .start (by simp [goalsH', GoalSet.listed, Meaning.Mem]))
    (by simp [goalsH', GoalSet.listed, Meaning.Mem, actual'])

/-- With `actual'`, `stay` is content on some of its states (`unconvinced`).  It has no
parameters; the result is that proposition. -/
theorem contentOnSome_stay' : goalsH'.ContentOnSome actual' .stay :=
  ⟨.unconvinced, by simp [goalsH', GoalSet.listed, Meaning.Mem],
    by simp [goalsH', GoalSet.listed, Meaning.Mem, actual']⟩

end SafeAgents.GoalExample
