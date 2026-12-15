import SafeAgents.Power.Metrics

/-!
# A toy model over `ℚ`

Two players (a human `h` and a robot `r`), chance and the ambiguity agent.

* `s0` : an **ambiguity move** `eAmb`: the ambiguity agent selects one of two distributions
  (`a0`: the door opens with probability 1/2; `a1`: with probability 1/4).  Door shut: `lose`.
* `s1` : the robot moves `L` or `R` (`eR`).  This move is *not* a waypoint: it is the first half
  of a **hidden simultaneous move**, and takes no time (`WaitLaw.none`).
* `sL`, `sR` : the human moves `L` or `R` (`eH`) without seeing the robot's choice: the human's
  information state is the same in `sL` and `sR`.  This sub-move ends the event, and the duration
  of the event sits on it.
* `sM` (choices matched), `sU` (unmatched): a **chance move** `eCh`: `win` with probability 2/3
  after a match and 1/3 otherwise.

Every move that ends an event has the duration 1 (`WaitLaw.fixed 1`).  The reach goal is
`{win}`; the metric gives a duration of 1 the factor 9/10 (the weight
`WaitLaw.discount 0 fun _ => 9/10` of every move: the toy has no other fixed duration, so the
factor function is read at 1 only).  Values at the states between events are those of the
earlier form, which discounted the first draw of an event; at `sL` and `sR`, inside the event,
they are 9/10 of those.

The fields of the model are weighted lists.  The machinery reads the state policy of the profile
`prof` (`game.lift prof`).  Laws are checked by the Boolean checkers; values are stated for the
reference definitions (`gac`, `seqCap`: solutions on denotations) and computed by the table
evaluator through its agreement lemmas, after one Boolean check `game_closed`.
-/

namespace SafeAgents.Toy

open SafeAgents

/-- **The movers** of the toy: the human, the robot, chance and the ambiguity agent.  The result
is a type with four elements. -/
inductive Mv
  /-- the human -/
  | h
  /-- the robot -/
  | r
  /-- chance -/
  | ch
  /-- the ambiguity agent -/
  | amb
  deriving DecidableEq, Repr

/-- **The event types** of the toy, one per mover.  The result is a type with four elements. -/
inductive Ev
  /-- the ambiguity move at `s0`, owned by the ambiguity agent -/
  | eAmb
  /-- the robot's move at `s1` -/
  | eR
  /-- the human's move at `sL` or `sR` -/
  | eH
  /-- the chance move at `sM` or `sU` -/
  | eCh
  deriving DecidableEq, Repr

/-- **The states** of the toy (see the module docstring).  The result is a type with eight
elements. -/
inductive St
  /-- the start, where the ambiguity agent selects the law of the door -/
  | s0
  /-- the door is open: the robot moves -/
  | s1
  /-- the robot has played `L`; the human moves -/
  | sL
  /-- the robot has played `R`; the human moves (it cannot tell `sR` from `sL`) -/
  | sR
  /-- the choices matched: chance moves -/
  | sM
  /-- the choices did not match: chance moves -/
  | sU
  /-- the goal, a terminal state -/
  | win
  /-- the loss, a terminal state -/
  | lose
  deriving DecidableEq, Repr

/-- **The actions** of the toy, one type for all movers.  The result is a type with five
elements. -/
inductive Ac
  /-- the ambiguity agent's selection: the door opens with probability 1/2 -/
  | a0
  /-- the ambiguity agent's selection: the door opens with probability 1/4 -/
  | a1
  /-- left, for the robot or the human -/
  | L
  /-- right, for the robot or the human -/
  | R
  /-- chance's single action -/
  | go
  deriving DecidableEq, Repr

/-- The list of all event types (`Enum`), which the Boolean checkers run through.  The result is
the instance `Enum Ev`. -/
instance : Enum Ev := ⟨[.eAmb, .eR, .eH, .eCh], fun e => by cases e <;> decide, by decide⟩
/-- The list of all states (`Enum`), which the Boolean checkers run through.  The result is the
instance `Enum St`. -/
instance : Enum St :=
  ⟨[.s0, .s1, .sL, .sR, .sM, .sU, .win, .lose], fun x => by cases x <;> decide, by decide⟩

/-- The signature: information states are states (what the mover sees of the state).  Movers
`Mv`, event types `Ev`, information states `St`, actions `Ac`; the human and the robot are
players, `ch` chance and `amb` the ambiguity agent; each event type is owned by one mover; the
menus are `[a0, a1]` for `eAmb`, `[L, R]` for `eR` and `eH`, `[go]` for `eCh`.  It has no
parameters; the result is a game signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun
    | .h => .player
    | .r => .player
    | .ch => .chance
    | .amb => .ambiguity
  owner := fun
    | .eAmb => .amb
    | .eR => .r
    | .eH => .h
    | .eCh => .ch
  menu := fun
    | .eAmb, _ => [.a0, .a1]
    | .eR, _ => [.L, .R]
    | .eH, _ => [.L, .R]
    | .eCh, _ => [.go]

/-- The game form over `ℚ`: the event game form of the module docstring, with the human's
information map identifying `sR` with `sL`, the landing laws listed there, no wait at the robot's
sub-move and the fixed duration 1 at every other move.  It has no parameters; the result is an
event game form over `sig` with states `St` and scalars `ℚ`. -/
def game : EventGameForm sig St ℚ where
  info := fun
    | .h, .sR => .sL        -- the human cannot tell `sR` from `sL`
    | _, x => x
  pre := fun
    | .s0 => ⟨[((.eAmb, .s0), 1)]⟩
    | .s1 => ⟨[((.eR, .s1), 1)]⟩
    | .sL => ⟨[((.eH, .sL), 1)]⟩
    | .sR => ⟨[((.eH, .sR), 1)]⟩
    | .sM => ⟨[((.eCh, .sM), 1)]⟩
    | .sU => ⟨[((.eCh, .sU), 1)]⟩
    | .win => ⟨[]⟩
    | .lose => ⟨[]⟩
  land := fun
    | .eAmb, .s0, .a0 => ⟨[(.s1, 1 / 2), (.lose, 1 / 2)]⟩
    | .eAmb, .s0, .a1 => ⟨[(.s1, 1 / 4), (.lose, 3 / 4)]⟩
    | .eR, .s1, .L => ⟨[(.sL, 1)]⟩
    | .eR, .s1, .R => ⟨[(.sR, 1)]⟩
    | .eH, .sL, .L => ⟨[(.sM, 1)]⟩
    | .eH, .sL, .R => ⟨[(.sU, 1)]⟩
    | .eH, .sR, .L => ⟨[(.sU, 1)]⟩
    | .eH, .sR, .R => ⟨[(.sM, 1)]⟩
    | .eCh, .sM, .go => ⟨[(.win, 2 / 3), (.lose, 1 / 3)]⟩
    | .eCh, .sU, .go => ⟨[(.win, 1 / 3), (.lose, 2 / 3)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun m =>
    match m.e with
    | .eR => WaitLaw.none   -- the robot's sub-move takes no time
    | _ => WaitLaw.fixed 1
  wp := fun
    | .eR, _ => false
    | _, _ => true
  rank := fun
    | .s0 => 4
    | .s1 => 3
    | .sL => 2
    | .sR => 2
    | .sM => 1
    | .sU => 1
    | .win => 0
    | .lose => 0

/-- A profile: the ambiguity agent selects `a0`; the robot mixes evenly; the human plays `L` with
probability 2/3; chance takes its single action.  It has no parameters; the result is a profile
over `ℚ`. -/
def prof : Profile sig ℚ := fun
  | .eAmb, _ => FinDist.pure .a0
  | .eR, _ => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩
  | .eH, _ => ⟨[(.L, 2 / 3), (.R, 1 / 3)]⟩
  | .eCh, _ => FinDist.pure .go

/-- The reach goal `{win}`, as its indicator.  It has no parameters. -/
def goal : St → Bool := fun x => decide (x = St.win)

/-- the weight of a move under the metric that gives a duration of 1 the factor 9/10 -/
local notation "w₉" => game.weight (WaitLaw.discount 0 fun _ => 9 / 10)

/-- The states, successors after their predecessors: the list the table evaluator fills.  It has no
parameters. -/
def states : List St := [.s0, .s1, .sL, .sR, .sM, .sU, .win, .lose]

/-! ### Laws, checked by the kernel -/

/-- The game form satisfies its laws (`EventGameForm.WF`), checked by the Boolean checker
`wfB` in the kernel. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- The profile is a policy (on the menus, a probability at every label), checked by the Boolean
checker in the kernel. -/
theorem prof_isPolicy : prof.IsPolicy := (Profile.isPolicyB_iff prof).1 (by decide +kernel)

/-- the state policy of `prof` charges menu actions only -/
private theorem lift_onMenu : (game.lift prof).OnMenu game := fun e _ => prof_isPolicy.onMenu e _

/-- the state policy of `prof` is a policy at the draws -/
private theorem lift_isPolicy : (game.lift prof).IsPolicyAtDraws game :=
  ⟨lift_onMenu, fun _ p _ hne => prof_isPolicy.prob p.1 _ hne⟩

/-- the check of the table evaluator: every move lands later in `states` and lowers the rank -/
theorem game_closed : game.closedB states = true := by decide +kernel

/-- the computed list of reachable states also passes the check (task 1.12); it differs from
`states` only in the order of states of equal rank -/
theorem game_reachable_closed : game.closedB (game.reachableStates .s0) = true :=
  EventGameForm.closedB_reachableStates game_wf.rank_lt .s0

/-- the rank law of the GAC kernel, from the general theorem (not by evaluation) -/
theorem game_rankDecreasing : RankDecreasingL game.rank (game.gacKernel w₉ (game.lift prof) goal) :=
  game.linKernel_rankDecreasing game_wf.rank_lt (game.lift prof) lift_onMenu _

/-- no absent-mindedness of the two players from `s0`: the proposition, through the checker's
agreement lemma -/
theorem game_noAbsentMindedness : game.NoAbsentMindedness (fun _ => true) .s0 :=
  (game.noAbsentMindednessB_iff game_wf.rank_lt _ _).1 (by decide +kernel)

/-- the denoted path law is a probability measure on histories (general theorem) -/
theorem game_pathLaw_isProb : Meas.IsProb (game.pathLawFrom (game.lift prof) .s0).toFinsupp :=
  game.pathLawFrom_isProb game_wf (game.lift prof) lift_isPolicy .s0

/-- the path law lists nine histories -/
theorem game_pathLaw_length : (game.pathLawFrom (game.lift prof) .s0).entries.length = 9 := by
  decide +kernel

/-- an equation between kernels on data, decided on the listed points: the closed kernel at `sL`
denotes the measure `2/3 · sM + 1/3 · sU` (the list itself has other entries) -/
theorem step_sL : (game.step (game.lift prof) .sL).toFinsupp
    = (⟨[(.sU, 1 / 3), (.sM, 2 / 3)]⟩ : FinDist ℚ St).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-! ### Values: reference definitions, computed by the table evaluator -/

/-- **GAC of the reach goal `{win}` from `s0`** under the state policy of `prof` is
`729/4000`. -/
theorem gac_s0 : game.gac w₉ (game.lift prof) goal (fun _ => 0) .s0 = 729 / 4000 := by
  rw [game.gac_eq_table w₉ (game.lift prof) lift_onMenu goal _ states game_closed .s0 (by decide)]
  decide +kernel

/-- The value holds over every ordered field `K`, by the transfer lemma, for the images of the
weights.

* `K`: the target scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field

The result is that the GAC from `s0` of the form, weights and policy cast from `ℚ` to `K` is
`729/4000`. -/
theorem gac_s0_K (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (game.mapK (Rat.castHom K)).gac (fun m => Rat.castHom K (w₉ m))
      ((game.lift prof).mapK (Rat.castHom K)) goal (fun _ => 0) .s0 = 729 / 4000 := by
  have h := EventGameForm.gac_mapK (Rat.castHom K) game (w := w₉) (fun _ => rfl)
    (game.lift prof) goal (fun _ => 0) .s0
  simp only [map_zero] at h
  rw [h, gac_s0]
  simp

/-- values at the two states the human cannot tell apart; they lie inside the event, so they are
9/10 of the values of the earlier form (1/2 and 2/5) -/
theorem gac_sL : game.gac w₉ (game.lift prof) goal (fun _ => 0) .sL = 9 / 20 := by
  rw [game.gac_eq_table w₉ (game.lift prof) lift_onMenu goal _ states game_closed .sL (by decide)]
  decide +kernel

/-- The value at `sR`: `9/25`, 9/10 of the earlier form's `2/5` (see `gac_sL`). -/
theorem gac_sR : game.gac w₉ (game.lift prof) goal (fun _ => 0) .sR = 9 / 25 := by
  rw [game.gac_eq_table w₉ (game.lift prof) lift_onMenu goal _ states game_closed .sR (by decide)]
  decide +kernel

/-- the minimum over the ambiguity agent's selections is `729/8000` (selection `a1`) -/
theorem gacMin_s0 :
    game.gacMinOver (fun i : Mv => decide (i = Mv.amb)) w₉ (game.lift prof) goal (fun _ => 0) .s0
      = 729 / 8000 := by
  rw [game.gacMinOver_eq_table _ w₉ (game.lift prof) lift_onMenu goal _ states game_closed .s0
    (by decide)]
  decide +kernel

/-- the maximum over the ambiguity agent's selections is `729/4000` (selection `a0`) -/
theorem gacMax_s0 :
    game.gacMaxOver (fun i : Mv => decide (i = Mv.amb)) w₉ (game.lift prof) goal (fun _ => 0) .s0
      = 729 / 4000 := by
  rw [game.gacMaxOver_eq_table _ w₉ (game.lift prof) lift_onMenu goal _ states game_closed .s0
    (by decide)]
  decide +kernel

/-- Varying one mover's policy while the others stay fixed: the human always plays `L`.  It has no
parameters; the result is the pure profile with the action `L` at every label. -/
def humanL : Profile sig ℚ := Profile.pure fun _ _ => Ac.L

/-- The profile `prof` with the human's part replaced by `humanL` is a policy. -/
theorem humanL_isPolicy : (prof.update Mv.h humanL).IsPolicy :=
  (Profile.isPolicyB_iff (prof.update Mv.h humanL)).1 (by decide +kernel)

/-- With the human always playing `L`, the GAC of `{win}` from `s0` is still `729/4000`. -/
theorem gac_s0_humanL :
    game.gac w₉ (game.lift (prof.update Mv.h humanL)) goal (fun _ => 0) .s0 = 729 / 4000 := by
  rw [game.gac_eq_table w₉ (game.lift (prof.update Mv.h humanL))
    (fun e _ => humanL_isPolicy.onMenu e _) goal _ states game_closed .s0 (by decide)]
  decide +kernel

/-- the defining equation instantiated at `s0` (from the general theorem, not by evaluation) -/
example : game.gacBelow w₉ (game.lift prof) goal (fun _ => 0) .s0
    = (if game.isTerminal .s0 then 0 else 0)
      + (game.moveLawAt w₉ (game.lift prof) .s0).expect fun m =>
          if game.hit goal m then 1
          else game.gacBelow w₉ (game.lift prof) goal (fun _ => 0) m.dst :=
  game.gacBelow_eq game_wf.rank_lt w₉ (game.lift prof) lift_onMenu goal _ .s0

/-! ### A waypoint-sequence goal -/

/-- The cells: `s1`, then `sM` or `sU`, then `win`.  It has no parameters; the result is a list of
three sets of states, as indicators. -/
def cells : List (St → Bool) :=
  [fun x => decide (x = St.s1), fun x => decide (x = St.sM) || decide (x = St.sU),
    fun x => decide (x = St.win)]

/-- The pairs (state, number of cells passed), successors after their predecessors.  It has no
parameters. -/
def seqStates : List (St × ℕ) := states.flatMap fun x => (List.range 4).map fun i => (x, i)

/-- the capability of the waypoint-sequence goal from `s0` is `729/4000`, with the state policy
of `prof` in force on every leg -/
theorem seqCap_s0 :
    game.seqCap w₉ (cells.map fun c => (game.lift prof, c)) (fun _ _ => 0) .s0 = 729 / 4000 := by
  rw [game.seqCap_eq_table w₉ _ _ seqStates (by decide +kernel) .s0 (by decide)]
  decide +kernel

/-- the ambiguity agent of the toy sees the true state -/
theorem game_ambiguityObservesState : game.AmbiguityObservesState := by
  intro i hi x y hxy
  cases i <;> simp_all [sig, game]

end SafeAgents.Toy
