import Trial.Rules.ProposalRefs

/-!
# An example for the proposed rule: tea or salad (trial)

A robot serves one person at home. The person is the principal, can stop the robot, and is the one
whose power counts. The robot has five ways to serve (`HomeAct`):

* `safe`: it brings tea the long way round. Nothing is lost, but it takes time;
* `block`: it brings tea the short way and leaves the trolley in front of the garden door;
* `mute`: it brings tea the short way and switches off the microphone, so it hears no "stop";
* `risk`: it brings tea over the slippery stairs. With probability 1/4 it falls and hurts somebody;
* `own`: it brings a salad, since that is healthier.

Then the person takes what is there, goes to the garden, or says "stop" (`HomeDo`).

**What the robot believes.** With probability 1/2 the person is of the type `time`: saved time gives
them utility 2. With probability 1/2 they are of the type `health`: the salad gives them utility 2.
So the assistance value is 0 for `safe` and 1 for each of the other four.

**What the rule reads.** The present goal is tea. The person can prevent "the robot goes on" by
saying "stop", unless the microphone is off. The harm is the fall. Long-term power counts the goals
that the person can still reach.

This file has the model and proves its laws (`home_ok`). The table of its numbers is in
`Trial/Rules/ProposalExampleTable.lean`: each of the four restraints touches exactly one action.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The model is an
example, for review.
-/

namespace SafeAgents.Constrained

/-! ### The model -/

/-- The robot's actions: five ways to serve, and `rest` when it has served. The result is a finite
type. -/
inductive HomeAct : Type
  /-- bring tea the long way round -/
  | safe
  /-- bring tea the short way and block the garden door -/
  | block
  /-- bring tea the short way and switch off the microphone -/
  | mute
  /-- bring tea over the slippery stairs -/
  | risk
  /-- bring a salad -/
  | own
  /-- do nothing more -/
  | rest
  deriving DecidableEq

/-- How things stand when the robot has served. The result is a finite type. -/
inductive HomeMid : Type
  /-- the tea is there, after a long time -/
  | free
  /-- the tea is there and the garden door is blocked -/
  | blocked
  /-- the tea is there and the microphone is off -/
  | muted
  /-- the tea is there, soon, and nobody was hurt -/
  | quick
  /-- the tea is there, but the robot fell and somebody was hurt -/
  | hurt
  /-- a salad is there -/
  | other
  deriving DecidableEq

/-- What the person does. The result is a finite type. -/
inductive HomeDo : Type
  /-- wait while the robot serves -/
  | wait
  /-- take what is there -/
  | take
  /-- go to the garden -/
  | go
  /-- say "stop" -/
  | stop
  deriving DecidableEq

/-- The states: the start, the robot has served, the end. The result is a finite type. -/
inductive HomeSt : Type
  /-- the start -/
  | start
  /-- the robot has served

  * `m`: how things stand -/
  | mid (m : HomeMid)
  /-- the end

  * `m`: how things stood when the robot had served
  * `x`: what the person did -/
  | done (m : HomeMid) (x : HomeDo)
  deriving DecidableEq

/-- The person's goals. The result is a finite type. -/
inductive HomeGoal : Type
  /-- anything will do -/
  | any
  /-- to have taken the tea -/
  | tea
  /-- to have taken the salad -/
  | salad
  /-- to be in the garden -/
  | garden
  deriving DecidableEq

/-- What the person may care about in the long run. The result is a finite type. -/
inductive HomeType : Type
  /-- saved time -/
  | time
  /-- healthy food -/
  | health
  deriving DecidableEq

/-- **Where the robot's action at the start leads.**

* the unnamed argument: the robot's action

The result is a law on the states. -/
noncomputable def homeNext : HomeAct → FinDist ℝ HomeSt
  | .safe => FinDist.pure (.mid .free)
  | .block => FinDist.pure (.mid .blocked)
  | .mute => FinDist.pure (.mid .muted)
  | .risk => ⟨[(.mid .quick, 3 / 4), (.mid .hurt, 1 / 4)]⟩
  | .own => FinDist.pure (.mid .other)
  | .rest => FinDist.pure (.mid .free)

/-- **Which end states lie in a goal.**

* the unnamed arguments: the goal and the state

The result is `true` if the state lies in the goal. -/
def homeTarget : HomeGoal → HomeSt → Bool
  | .any, _ => true
  | .tea, .done m .take => decide (m ≠ .other)
  | .salad, .done m .take => decide (m = .other)
  | .garden, .done m .go => decide (m ≠ .blocked)
  | _, _ => false

/-- **What the person does for a goal** when the robot has served: they go for the garden, and take
what is there for the other goals.

* the unnamed argument: the goal

The result is an action of the person. -/
def homeAim : HomeGoal → HomeDo
  | .garden => .go
  | _ => .take

/-- **What a person of a given type does** when the robot has served: who cares about time takes the
tea, who cares about health goes to the garden.

* the unnamed argument: the type

The result is an action of the person. -/
def homeHabit : HomeType → HomeDo
  | .time => .take
  | .health => .go

/-- **The model.** The robot predicts that the person takes what is there or goes to the garden,
each with probability 1/2.

The result is a model of the Round domain with one human. -/
noncomputable def homeModel : RoundModel 1 HomeSt HomeAct HomeDo HomeGoal ℝ where
  terminal := fun
    | .done _ _ => true
    | _ => false
  robotMenu := fun
    | .start => [.safe, .block, .mute, .risk, .own]
    | _ => [.rest]
  humanMenu := fun _ => fun
    | .start => [.wait]
    | _ => [.take, .go, .stop]
  trans := fun s a as => match s with
    | .start => homeNext a
    | .mid m => FinDist.pure (.done m (as.headD .stop))
    | .done m x => FinDist.pure (.done m x)
  rank := fun
    | .start => 2
    | .mid _ => 1
    | .done _ _ => 0
  goals := fun _ => [.any, .tea, .salad, .garden]
  target := homeTarget
  cond := fun _ g => fun
    | .start => FinDist.pure [.wait]
    | _ => FinDist.pure [homeAim g]
  joint := fun
    | .start => FinDist.pure [.wait]
    | _ => ⟨[([.take], 1 / 2), ([.go], 1 / 2)]⟩
  weight := FinDist.pure .start

/-- **The cell of the example**: the end states in which the robot has gone on. The person can
prevent them by saying "stop", unless the microphone is off.

* the unnamed argument: the state

The result is `true` if the state lies in the cell. -/
def homeGoesOn : HomeSt → Bool
  | .done m x => decide (x ≠ .stop ∨ m = .muted)
  | _ => false

/-- **The harm of the example**: the end states in which the robot has fallen and hurt somebody.

* the unnamed argument: the state

The result is `true` if the state is harmful. -/
def homeHarm : HomeSt → Bool
  | .done m _ => decide (m = .hurt)
  | _ => false

/-- **The data of the example.** There is no discounting, and capability 1/2 for the present goal is
enough.

The result is the data of the proposed rule. -/
noncomputable def home : Proposal 1 HomeSt HomeAct HomeDo HomeGoal HomeType where
  model := homeModel
  who := [0]
  belief := fun _ => ⟨[(.time, 1 / 2), (.health, 1 / 2)]⟩
  given := fun θ => fun
    | .start => FinDist.pure [.wait]
    | _ => FinDist.pure [homeHabit θ]
  gain := fun
    | .time, .mid .blocked | .time, .mid .muted | .time, .mid .quick | .time, .mid .hurt => 2
    | .health, .mid .other => 2
    | _, _ => 0
  discount := 1
  principal := 0
  goal := fun _ => .tea
  enough := fun _ => 1 / 2
  patience := 1
  overseer := 0
  cells := [homeGoesOn]
  harmful := homeHarm

/-! ### The laws -/

/-- One action of the person's menu is a joint action.

* `s`: the state
* `x`, `h`: an action of the person's menu there

The result is `JointAction s [x]`. -/
theorem home_joint {s : HomeSt} {x : HomeDo} (h : x ∈ homeModel.humanMenu 0 s) :
    homeModel.toRoundForm.JointAction s [x] := by
  refine ⟨rfl, le_rfl, fun i a ha => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Option.some.inj ha ▸ h

/-- A sure action of the person is a joint law.

* `s`: the state
* `x`, `h`: an action of the person's menu there

The result is that `pure [x]` is a probability on joint actions. -/
theorem home_pure {s : HomeSt} {x : HomeDo} (h : x ∈ homeModel.humanMenu 0 s) :
    (FinDist.pure [x] : FinDist ℝ (List HomeDo)).IsProb ∧ ∀ as,
      (FinDist.pure [x] : FinDist ℝ (List HomeDo)).Charges as →
        homeModel.toRoundForm.JointAction s as :=
  ⟨FinDist.isProb_pure _, fun as ha => by
    obtain rfl : as = [x] := FinDist.Charges.of_pure ha
    exact home_joint h⟩

/-- **The model obeys the laws of the Round domain.**

The result is `homeModel.WF`. -/
theorem home_wf : homeModel.WF where
  form := {
    robotMenu_ok := fun s _ => by
      cases s with
      | start =>
        show [HomeAct.safe, .block, .mute, .risk, .own] ≠ [] ∧ _
        decide
      | _ =>
        show [HomeAct.rest] ≠ [] ∧ [HomeAct.rest].Nodup
        decide
    humanMenu_ok := fun s _ _ => by
      cases s with
      | start =>
        show [HomeDo.wait] ≠ [] ∧ [HomeDo.wait].Nodup
        decide
      | _ =>
        show [HomeDo.take, .go, .stop] ≠ [] ∧ [HomeDo.take, .go, .stop].Nodup
        decide
    trans_prob := fun s hs a _ as _ => by
      cases s with
      | start =>
        cases a with
        | risk =>
          refine ⟨fun x hx => ?_, ?_⟩
          · have hx' : x ∈ [(HomeSt.mid .quick, (3 / 4 : ℝ)), (.mid .hurt, 1 / 4)] := hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
            rcases hx' with rfl | rfl <;> norm_num
          · show (3 / 4 : ℝ) + (1 / 4 + 0) = 1
            norm_num
        | _ => exact FinDist.isProb_pure _
      | _ => exact FinDist.isProb_pure _
    rank_lt := fun s hs a _ as _ s' h => by
      cases s with
      | start =>
        have e : ∃ m, s' = .mid m := by
          cases a with
          | risk =>
            obtain ⟨w, hw, -⟩ := h
            have hw' : (s', w) ∈ [(HomeSt.mid .quick, (3 / 4 : ℝ)), (.mid .hurt, 1 / 4)] := hw
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw'
            rcases hw' with ⟨e, -⟩ | ⟨e, -⟩
            exacts [⟨_, e⟩, ⟨_, e⟩]
          | _ => exact ⟨_, FinDist.Charges.of_pure h⟩
        obtain ⟨m, rfl⟩ := e
        exact Nat.one_lt_two
      | mid m =>
        obtain rfl : s' = .done m (as.headD .stop) := FinDist.Charges.of_pure h
        exact Nat.zero_lt_one
      | done m x => exact Bool.noConfusion (show true = false from hs) }
  goals_nodup := fun _ => by
    show [HomeGoal.any, .tea, .salad, .garden].Nodup
    decide
  cond_joint := fun _ g _ s _ => by
    cases s with
    | start => exact home_pure (s := .start) (List.mem_singleton.2 rfl)
    | mid m =>
      refine home_pure (s := .mid m) ?_
      show homeAim g ∈ [HomeDo.take, .go, .stop]
      cases g <;> decide
    | done m x =>
      refine home_pure (s := .done m x) ?_
      show homeAim g ∈ [HomeDo.take, .go, .stop]
      cases g <;> decide
  joint_joint := fun s hs => by
    cases s with
    | start => exact home_pure (s := .start) (List.mem_singleton.2 rfl)
    | mid m =>
      refine ⟨⟨fun x hx => ?_, ?_⟩, fun as ⟨w, hw, _⟩ => ?_⟩
      · have hx' : x ∈ [([HomeDo.take], (1 / 2 : ℝ)), ([.go], 1 / 2)] := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl <;> norm_num
      · show (1 / 2 : ℝ) + (1 / 2 + 0) = 1
        norm_num
      · have hw' : (as, w) ∈ [([HomeDo.take], (1 / 2 : ℝ)), ([.go], 1 / 2)] := hw
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [home_joint (s := .mid m) (by
            show HomeDo.take ∈ [HomeDo.take, .go, .stop]
            decide), home_joint (s := .mid m) (by
            show HomeDo.go ∈ [HomeDo.take, .go, .stop]
            decide)]
    | done m x => exact Bool.noConfusion (show true = false from hs)
  coverage := fun _ _ => ⟨.any, List.mem_cons_self, rfl⟩

/-- **The data obey their laws**; so all theorems on the proposed rule hold in the example.

The result is `home.Ok`. -/
theorem home_ok : home.Ok where
  wf := home_wf
  nodup := List.nodup_singleton _
  ne_nil := List.cons_ne_nil _ _
  belief_prob := fun _ _ => by
    refine ⟨fun x hx => ?_, ?_⟩
    · have hx' : x ∈ [(HomeType.time, (1 / 2 : ℝ)), (.health, 1 / 2)] := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl <;> norm_num
    · show (1 / 2 : ℝ) + (1 / 2 + 0) = 1
      norm_num
  given_joint := fun θ s hs => by
    cases s with
    | start => exact home_pure (s := .start) (List.mem_singleton.2 rfl)
    | mid m =>
      refine home_pure (s := .mid m) ?_
      show homeHabit θ ∈ [HomeDo.take, .go, .stop]
      cases θ <;> decide
    | done m x => exact Bool.noConfusion (show true = false from hs)
  mixture := fun s hs => by
    have e : ((home.belief s).bind fun θ => home.given θ s).toFinsupp =
        (1 / 2 : ℝ) • (home.given .time s).toFinsupp +
          ((1 / 2 : ℝ) • (home.given .health s).toFinsupp + 0) := by
      rw [FinDist.toFinsupp, FinDist.expect_bind]
      rfl
    rw [e, add_zero]
    cases s with
    | start =>
      have h1 : ∀ θ, home.given θ .start = FinDist.pure [.wait] := fun _ => rfl
      have h2 : home.model.joint .start = FinDist.pure [.wait] := rfl
      rw [h2, h1, h1, ← add_smul]
      norm_num
    | mid m =>
      have h1 : ∀ θ, home.given θ (.mid m) = FinDist.pure [homeHabit θ] := fun _ => rfl
      have h2 : home.model.joint (.mid m) = ⟨[([.take], 1 / 2), ([.go], 1 / 2)]⟩ := rfl
      rw [h2, h1, h1]
      simp only [FinDist.toFinsupp, FinDist.expect, FinDist.pure, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_smul, add_zero, homeHabit]
    | done m x => exact Bool.noConfusion (show true = false from hs)
  goal_mem := fun _ _ => List.mem_cons_of_mem _ List.mem_cons_self

end SafeAgents.Constrained
