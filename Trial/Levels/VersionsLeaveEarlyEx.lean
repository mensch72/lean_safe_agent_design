import Trial.Levels.VersionsLeaveEarly

/-!
# Two doors, seen on the way

A person stands in a hall and walks towards two doors.  On the way they see whether the first door
is clear or blocked, each with chance 1/2.  Behind the first door is a prize of 1 if it is clear and
nothing if it is blocked, behind the second door a prize of 3/4 in any case.  Hall and way are one
cell, so an option runs from the hall to the end.  There are two options, “first door” and “second
door”.

* `HallDoors.follow_values`: the values of both options, at the hall and on the way.
* `HallDoors.better_ok`: on the way it is worth at least as much to go on with “first door” if this
  door is clear, and with “second door” if it is blocked.

What the person gains if they may change the option on the way is in `VersionsLeaveEarlyGain.lean`.
-/

namespace SafeAgents

namespace HallDoors

/-- the states -/
inductive St
  /-- the start -/
  | hall
  /-- on the way, the first door is clear -/
  | clear
  /-- on the way, the first door is blocked -/
  | blocked
  /-- the prize 1 is reached -/
  | first
  /-- the prize 3/4 is reached -/
  | second
  /-- the end without a prize -/
  | nothing
  deriving DecidableEq

/-- the actions -/
inductive Ac
  /-- walk on from the hall -/
  | walk
  /-- go through the first door -/
  | doorA
  /-- go through the second door -/
  | doorB
  deriving DecidableEq

/-- the options -/
inductive Opt
  /-- walk to the first door and go through it -/
  | goA
  /-- walk to the second door and go through it -/
  | goB
  deriving DecidableEq

/-- the list of the states -/
instance : Enum St :=
  ⟨[.hall, .clear, .blocked, .first, .second, .nothing], fun x => by cases x <;> decide, by decide⟩

/-- the signature: one person who sees the state, one kind of event -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := St
  A := Ac
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ b => if b = .hall then [.walk] else [.doorA, .doorB]

/-- the model: from the hall to the way with a clear or a blocked first door, then through a door -/
def game : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .hall => ⟨[(((), .hall), 1)]⟩
    | .clear => ⟨[(((), .clear), 1)]⟩
    | .blocked => ⟨[(((), .blocked), 1)]⟩
    | _ => ⟨[]⟩
  land := fun _ y a => match y, a with
    | .hall, .walk => ⟨[(.clear, 1 / 2), (.blocked, 1 / 2)]⟩
    | .clear, .doorA => ⟨[(.first, 1)]⟩
    | .clear, .doorB => ⟨[(.second, 1)]⟩
    | .blocked, .doorA => ⟨[(.nothing, 1)]⟩
    | .blocked, .doorB => ⟨[(.second, 1)]⟩
    | _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .hall => 2
    | .clear => 1
    | .blocked => 1
    | _ => 0

/-- the prize at each end -/
def prize : St → ℚ := fun
  | .first => 1
  | .second => 3 / 4
  | _ => 0

/-- the coarse state of a state: hall and way are one, each end is one of its own -/
def room : St → St := fun
  | .clear => .hall
  | .blocked => .hall
  | x => x

/-- the ends -/
def isEnd : St → Bool := fun
  | .hall => false
  | .clear => false
  | .blocked => false
  | _ => true

/-- the policy of an option: walk from the hall, then take the door of the option.

* `o`: the option

The result is a state policy. -/
def refine (o : Opt) : StatePolicy sig St ℚ := fun _ y =>
  if y = .hall then FinDist.pure .walk
  else match o with
    | .goA => FinDist.pure .doorA
    | .goB => FinDist.pure .doorB

/-- the options, the cells and the coarse states; the coarse state “hall” stands for the hall -/
def spec : MacroSpec sig St ℚ St St Unit Opt where
  who := ()
  opts := [.goA, .goB]
  refine := refine
  cellOf := room
  term := isEnd
  p := room
  μ := FinDist.pure
  infoC := fun _ _ => ()
  termC := isEnd
  rankC := fun x => if isEnd x then 0 else 1

/-- the model is well formed -/
theorem game_wf : game.WF := by decide +kernel

/-- the coarse model is well formed -/
theorem coarse_wf : (game.macroForm spec).WF := by decide +kernel

/-- The options choose from the menus.

* `o`: the option

The result is `(spec.refine o).OnMenu game`. -/
theorem refine_onMenu (o : Opt) : (spec.refine o).OnMenu game := by
  intro e y a ha
  change (refine o e y).Charges a at ha
  unfold refine at ha
  by_cases hy : y = .hall
  · rw [ite_eq_left hy] at ha
    obtain rfl := ha.of_pure
    simp [EventGameForm.menuAt, EventGameForm.infoAt, game, hy]
  · rw [ite_eq_right hy] at ha
    cases o <;> obtain rfl := ha.of_pure <;>
      simp [EventGameForm.menuAt, EventGameForm.infoAt, game, hy]

/-- The options have no negative weights.

* `o`: the option
* `e`: the kind of event
* `y`: the state

The result says it for the law of the action at `y`. -/
theorem refine_nonNeg (o : Opt) (e : Unit) (y : St) : (spec.refine o e y).NonNeg := by
  change (refine o e y).NonNeg
  unfold refine
  split_ifs
  · exact (FinDist.isProb_pure _).1
  · cases o <;> exact (FinDist.isProb_pure _).1

/-- **The option with which the person goes on**: on the way, the first door if it is clear and the
second one if the first is blocked; elsewhere nothing is changed. -/
def better : St → Opt → Opt := fun
  | .clear, _ => .goA
  | .blocked, _ => .goB
  | _, o => o

/-! ### The values without changes -/

/-- the value of following an option to its end and then the policy over options.

* `law`: the policy over options
* `z`: the state with the running option and its cell -/
noncomputable def follow (law : St → FinDist ℚ Opt) (z : St × (Opt × St)) : ℚ :=
  (game.optionMemory spec law).linValue (fun _ => 1) spec.followOption (fun _ => 0) (fun _ => 1)
    (fun z => prize z.1) z

/-- One move ahead, without changes.

* `law`: the policy over options
* `x`: the state
* `r`: the running option and its cell

The result is the equation of `EventGameForm.updValue_eq` for this example. -/
theorem follow_eq (law : St → FinDist ℚ Opt) (x : St) (r : Opt × St) :
    follow law (x, r) = (if game.isTerminal x then prize x else 0) +
      (game.pre x).expect fun p => (refine r.1 p.1 p.2).expect fun a =>
        (game.land p.1 p.2 a).expect fun x' => (spec.nextOption law r x').expect fun r' =>
          (1 : ℚ) * (0 + 1 * follow law (x', r')) :=
  game.updValue_eq game_wf.rank_lt (fun r _ _ _ x' => spec.nextOption law r x') spec.followOption
    (fun e z a ha => refine_onMenu z.2.1 e z.1 a ha) (fun _ => 1) (fun _ => 0) (fun _ => 1) prize x
    r

/-- An end is worth its prize.

* `law`: the policy over options
* `x`: the state
* `hx`: the hypothesis that `x` is an end
* `r`: the running option and its cell

The result is `follow law (x, r) = prize x`. -/
theorem follow_end (law : St → FinDist ℚ Opt) {x : St} (hx : isEnd x = true) (r : Opt × St) :
    follow law (x, r) = prize x := by
  rw [follow_eq]
  cases x <;> simp [isEnd] at hx <;> simp [game, EventGameForm.isTerminal, FinDist.expect]

/-- The mean under a law that lists one outcome with the weight 1.

* `α`: the outcomes
* `a`: the outcome
* `f`: the function

The result is the equation of the mean with `f a`. -/
theorem expect_one {α : Type} (a : α) (f : α → ℚ) :
    (⟨[(a, 1)]⟩ : FinDist ℚ α).expect f = f a := by
  simp [FinDist.expect]

/-- The mean under a law that lists two outcomes with the weights 1/2.

* `α`: the outcomes
* `a`, `b`: the outcomes
* `f`: the function

The result is the equation of the mean with half of `f a` plus half of `f b`. -/
theorem expect_two {α : Type} (a b : α) (f : α → ℚ) :
    (⟨[(a, 1 / 2), (b, 1 / 2)]⟩ : FinDist ℚ α).expect f = 1 / 2 * f a + 1 / 2 * f b := by
  simp [FinDist.expect]

/-- After a move to an end the option that is chosen there does not matter.

* `law`: the policy over options
* `hlaw`: the hypothesis that it draws one option with total probability 1
* `r`: the running option and its cell
* `x`: the end
* `hx`: the hypothesis that `x` is an end
* `c`: a number

The result: the mean of `c` over the next option is `c`. -/
theorem next_end {law : St → FinDist ℚ Opt} (hlaw : ∀ xc, (law xc).mass = 1) (r : Opt × St)
    {x : St} (hx : isEnd x = true) (c : ℚ) :
    ((spec.nextOption law r x).expect fun _ => c) = c := by
  unfold MacroSpec.nextOption
  rw [ite_eq_right fun h => by simp [runSet, spec, hx] at h, FinDist.expect_map]
  exact optionLaw_expect_const _ _ (hlaw _)

/-- On the way the running option goes on.

* `law`: the policy over options
* `o`: the running option
* `x`: the state on the way
* `h`: the hypothesis that `x` belongs to the cell of the hall and is no end

The result: the next option is `o` for sure. -/
theorem next_way (law : St → FinDist ℚ Opt) (o : Opt) {x : St}
    (h : room x = .hall ∧ isEnd x = false) :
    spec.nextOption law (o, .hall) x = FinDist.pure (o, .hall) := by
  unfold MacroSpec.nextOption
  exact ite_eq_left h

/-- **The values of the two options**, on the way and at the hall.

* `law`: the policy over options
* `hlaw`: the hypothesis that it draws one option with total probability 1

The result: “first door” is worth 1 if this door is clear, 0 if it is blocked and 1/2 at the hall,
“second door” is worth 3/4 everywhere. -/
theorem follow_values {law : St → FinDist ℚ Opt} (hlaw : ∀ xc, (law xc).mass = 1) :
    follow law (.clear, (.goA, .hall)) = 1 ∧ follow law (.blocked, (.goA, .hall)) = 0 ∧
    follow law (.clear, (.goB, .hall)) = 3 / 4 ∧ follow law (.blocked, (.goB, .hall)) = 3 / 4 ∧
    follow law (.hall, (.goA, .hall)) = 1 / 2 ∧ follow law (.hall, (.goB, .hall)) = 3 / 4 := by
  have door : ∀ (x : St) (o : Opt) (a : Ac) (x' : St), game.pre x = ⟨[(((), x), 1)]⟩ →
      refine o () x = FinDist.pure a → game.land () x a = ⟨[(x', 1)]⟩ → isEnd x' = true →
      follow law (x, (o, .hall)) = prize x' := by
    intro x o a x' h1 h2 h3 h4
    rw [follow_eq, h1, expect_one]
    simp only [EventGameForm.isTerminal, h1, h2, FinDist.expect_pure, h3, expect_one,
      follow_end law h4, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul,
      next_end hlaw _ h4]
  have walk : ∀ o, follow law (.hall, (o, .hall))
      = 1 / 2 * follow law (.clear, (o, .hall)) + 1 / 2 * follow law (.blocked, (o, .hall)) := by
    intro o
    have h1 : game.pre .hall = ⟨[(((), .hall), 1)]⟩ := rfl
    have h2 : refine o () .hall = FinDist.pure .walk := by simp [refine]
    have h3 : game.land () .hall .walk = ⟨[(.clear, 1 / 2), (.blocked, 1 / 2)]⟩ := rfl
    rw [follow_eq, h1, expect_one]
    simp only [EventGameForm.isTerminal, h1, h2, FinDist.expect_pure, h3, expect_two,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul,
      next_way law o (x := .clear) ⟨rfl, rfl⟩, next_way law o (x := .blocked) ⟨rfl, rfl⟩]
  have c1 := door .clear .goA .doorA .first rfl (by simp [refine]) rfl rfl
  have c2 := door .blocked .goA .doorA .nothing rfl (by simp [refine]) rfl rfl
  have c3 := door .clear .goB .doorB .second rfl (by simp [refine]) rfl rfl
  have c4 := door .blocked .goB .doorB .second rfl (by simp [refine]) rfl rfl
  refine ⟨c1, c2, c3, c4, ?_, ?_⟩
  · rw [walk, c1, c2]
    norm_num [prize]
  · rw [walk, c3, c4]
    norm_num [prize]

/-- **The changes are for the better**: at each state the option with which the person goes on is
worth at least as much as the one that was running.

* `law`: the policy over options
* `hlaw`: the hypothesis that it draws one option with total probability 1
* `x`: the state
* `o`: the option that was running

The result is the inequality of the two values at `x`. -/
theorem better_ok {law : St → FinDist ℚ Opt} (hlaw : ∀ xc, (law xc).mass = 1) (x : St) (o : Opt) :
    follow law (x, (o, room x)) ≤ follow law (x, (better x o, room x)) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := follow_values hlaw
  cases x
  case clear =>
    cases o
    · exact le_rfl
    · change follow law (.clear, (.goB, .hall)) ≤ follow law (.clear, (.goA, .hall))
      rw [h1, h3]
      norm_num
  case blocked =>
    cases o
    · change follow law (.blocked, (.goA, .hall)) ≤ follow law (.blocked, (.goB, .hall))
      rw [h2, h4]
      norm_num
    · exact le_rfl
  all_goals exact le_rfl

end HallDoors

end SafeAgents
