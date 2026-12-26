import Trial.Rules.OverseersGroup

/-!
# Two overseers and a switch: what each version of the rule notices

At the start the robot can leave the switch that stops it as it is, or change it. Then each of two
overseers may press or not, and the play ends: the robot was stopped, or it was not. The end at
which it was not stopped is the one cell to be prevented. The model predicts that nobody presses.

`stop c x y` says whether the robot is stopped, if the switch was changed (`c`), the first overseer
presses (`x`) and the second one presses (`y`). A cell that an overseer cannot prevent counts as
`G = ε^(−κ) − 1` in the measure `M`; one that they can prevent for sure counts as 0.

**The table** (`switch_table`). It gives, for the change, the charge of each version, with all
weights 1. The levels are the values that the measures have if the switch is left as it is
(`switchCharges`), so leaving it as it is costs nothing in every version.

| before | after the change | each loss | greatest loss | sum | one is enough | together |
|---|---|---|---|---|---|---|
| only the first can stop it | only the second can | `G` | `G` | 0 | 0 | 0 |
| only the first can stop it | both must press | `G` | `G` | `G` | `G` | 0 |
| only the first can stop it | nobody can | `G` | `G` | `G` | `G` | `G` |
| each of the two can | only the second can | `G` | `G` | `G` | 0 | 0 |
| each of the two can | nobody can | `2G` | `G` | `2G` | `G` | `G` |
| both must press | nobody can | 0 | 0 | 0 | 0 | `G` |

So every two versions differ in some row, if `G > 0`. The robot makes the change with probability
`1/(1 + exp(B·charge))`, if it cares about nothing else, with `B` the strength (`switch_rule`).
Two consequences, for every `B`:

* the sum, "one is enough" and "together" let the robot take the switch from one overseer and give
  it to another one for free;
* a stop that needs both overseers is seen by "together" only.

The versions stand side by side; nothing is adopted (rulings 91, 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax)
open Proposal

/-- **The states of the example.** -/
inductive SwitchSt
  /-- the robot chooses whether to change the switch -/
  | start
  /-- the overseers choose whether to press

  * `changed`: whether the robot has changed the switch -/
  | held (changed : Bool)
  /-- the end

  * `stopped`: whether the robot was stopped -/
  | done (stopped : Bool)
  deriving DecidableEq

/-- **The next state.**

* `stop`: whether the robot is stopped, for a changed switch or not, and for the presses of the
  first and the second overseer
* the state, the robot's action, and the joint action of the two overseers

The result is a state. -/
def switchNext (stop : Bool → Bool → Bool → Bool) : SwitchSt → Bool → List Bool → SwitchSt
  | .start, a, _ => .held a
  | .held c, _, [x, y] => .done (stop c x y)
  | .held _, _, _ => .done false
  | .done e, _, _ => .done e

/-- **The model of the example.**

* `stop`: as in `switchNext`

The result is a model of the Round domain with two humans. -/
noncomputable def switchModel (stop : Bool → Bool → Bool → Bool) :
    RoundModel 2 SwitchSt Bool Bool Unit ℝ where
  terminal
    | .done _ => true
    | _ => false
  robotMenu := fun _ => [true, false]
  humanMenu := fun _ _ => [true, false]
  trans := fun s a as => FinDist.pure (switchNext stop s a as)
  rank
    | .start => 2
    | .held _ => 1
    | .done _ => 0
  goals := fun _ => [()]
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure [false, false]
  joint := fun _ => FinDist.pure [false, false]
  weight := FinDist.pure .start

/-- **The cell to be prevented**: the robot was not stopped.

The argument is the state; the result is a truth value. -/
def notStopped : SwitchSt → Bool
  | .done e => !e
  | _ => false

/-- **The data of the example.** The robot has nothing to gain, and no end state is harmful; what
the overseers can prevent is all that matters.

* `stop`: as in `switchNext`

The result is the data. -/
noncomputable def switchData (stop : Bool → Bool → Bool → Bool) :
    Proposal 2 SwitchSt Bool Bool Unit Unit where
  model := switchModel stop
  who := [0, 1]
  belief := fun _ => FinDist.pure ()
  given := fun _ _ => FinDist.pure [false, false]
  gain := fun _ _ => 0
  discount := 1
  principal := 0
  goal := fun _ => ()
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := [notStopped]
  harmful := fun _ => false

/-- **What a cell counts**: 0 if it can be prevented, `ε^(−κ) − 1` if it cannot.

* `κ`, `ε`: the exponent and the floor of the capabilities
* `can`: whether the cell can be prevented

The result is a real number. -/
noncomputable def gap (κ : ℕ) (ε : ℝ) (can : Bool) : ℝ := if can then 0 else ε⁻¹ ^ κ - 1

section

variable {stop : Bool → Bool → Bool → Bool}

/-- **The data obey their laws.** The argument is `stop`; the result is `Ok`.

* `stop`: an element of `Bool → Bool → Bool → Bool` -/
theorem switch_ok (stop : Bool → Bool → Bool → Bool) : (switchData stop).Ok := by
  have hj : ∀ s : SwitchSt, (FinDist.pure [false, false] : FinDist ℝ (List Bool)).IsProb ∧
      ∀ as, (FinDist.pure [false, false] : FinDist ℝ (List Bool)).Charges as →
        (switchModel stop).toRoundForm.JointAction s as := fun s =>
    ⟨FinDist.isProb_pure _, fun as h => by
      obtain rfl : as = [false, false] := FinDist.Charges.of_pure h
      exact ⟨rfl, le_rfl, fun i b hb => by
        show b ∈ [true, false]
        cases b <;> decide⟩⟩
  exact {
    wf := {
      form := {
        robotMenu_ok := fun _ _ => by
          show [true, false] ≠ [] ∧ [true, false].Nodup
          decide
        humanMenu_ok := fun _ _ _ => by
          show [true, false] ≠ [] ∧ [true, false].Nodup
          decide
        trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
        rank_lt := fun s hs a _ as has s' h => by
          obtain rfl : s' = switchNext stop s a as := FinDist.Charges.of_pure h
          cases s with
          | start => exact Nat.lt_succ_self 1
          | held c =>
            obtain ⟨hl, -, -⟩ := has
            match as, hl with
            | [x, y], _ => exact Nat.lt_succ_self 0
          | done e => cases hs }
      goals_nodup := fun _ => List.nodup_singleton _
      cond_joint := fun _ _ _ s _ => hj s
      joint_joint := fun s _ => hj s
      coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
    nodup := by
      show [(0 : Fin 2), 1].Nodup
      decide
    ne_nil := List.cons_ne_nil _ _
    belief_prob := fun _ _ => FinDist.isProb_pure _
    given_joint := fun _ s _ => hj s
    mixture := fun _ _ => by
      show (FinDist.pure [false, false] : FinDist ℝ (List Bool)).toFinsupp =
        ((FinDist.pure () : FinDist ℝ Unit).bind fun _ => FinDist.pure [false, false]).toFinsupp
      rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, FinDist.toFinsupp_pure]
      refine Finsupp.ext fun x => ?_
      rw [Meas.bind_apply]
      simp [Meas.pure, Meas.expect]
    goal_mem := fun _ _ => List.mem_singleton.2 rfl }

/-- The mean after an action at the start is the value at the next state.

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `f`: a function of the state
* `a`: the action

The result is the equation. -/
theorem switch_after (f : SwitchSt → ℝ) (a : Bool) :
    (switchData stop).after f .start a = f (.held a) := by
  show ((FinDist.pure [false, false] : FinDist ℝ (List Bool)).bind fun as =>
    (FinDist.pure (switchNext stop .start a as) : FinDist ℝ SwitchSt)).expect f = _
  rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
  rfl

/-! ### What can be prevented -/

/-- **1 for a play that ends well, else 0.** The argument says whether the robot was stopped.

* `e`: whether the robot was stopped -/
noncomputable def won (e : Bool) : ℝ := if e then 1 else 0

/-- one step from the state where the overseers choose.

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `π`, `hπ`: a policy of the robot
* `c`: whether the switch was changed
* `μ`, `x`, `y`, `hμ`: a law under which the two overseers play `x` and `y` for sure
* `f`: a function of the state

The result: the mean of `f` at the next state is its value at the end that belongs to `x` and `y`.
-/
theorem switch_step {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (c : Bool) {μ : FinDist ℝ (List Bool)}
    {x y : Bool} (hμ : ∀ g : List Bool → ℝ, μ.expect g = g [x, y]) (f : SwitchSt → ℝ) :
    ((π (.held c)).expect fun a => (nextLaw (switchData stop).model (fun _ => μ) (.held c)
      a).expect f) = f (.done (stop c x y)) := by
  have h : ∀ a, (nextLaw (switchData stop).model (fun _ => μ) (.held c) a).expect f =
      f (.done (stop c x y)) := fun a => by
    show (μ.bind fun as => (FinDist.pure (switchNext stop (.held c) a as) : FinDist ℝ
      SwitchSt)).expect f = _
    rw [FinDist.expect_bind, hμ, FinDist.expect_pure]
    rfl
  have hp := (hπ (.held c)).2 (by
    show [true, false] ≠ []
    decide)
  rw [show (fun a => (nextLaw (switchData stop).model (fun _ => μ) (.held c) a).expect f) =
    fun _ => f (.done (stop c x y)) from funext h, FinDist.domQB_expect_const, hp.2, one_smul]

/-- at the end, every overseer and the group count 1 if the robot was stopped, else 0.

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `π`: a policy of the robot
* `e`: whether the robot was stopped

The result is the two equations. -/
theorem switch_end (π : SwitchSt → FinDist ℝ Bool) (e : Bool) :
    (∀ o, ((switchData stop).watchedBy o).canPrevent notStopped π (.done e) = won e) ∧
      ∀ os, (switchData stop).groupPrevents os notStopped π (.done e) = won e := by
  have h : (if notStopped (.done e) then (0 : ℝ) else 1) = won e := by cases e <;> rfl
  exact ⟨fun o => (canPrevent_eq (D := switchData stop) o _ _ _).trans h,
    fun os => (groupPrevents_eq (D := switchData stop) os _ _ _).trans h⟩

/-- the first overseer can stop the robot alone.

* `stop`, `c`: the rule of the switch, and whether it was changed

The result is a truth value. -/
def firstCan (stop : Bool → Bool → Bool → Bool) (c : Bool) : Bool :=
  stop c true false || stop c false false

/-- the second overseer can stop the robot alone.

* `stop`, `c`: the rule of the switch, and whether it was changed

The result is a truth value. -/
def secondCan (stop : Bool → Bool → Bool → Bool) (c : Bool) : Bool :=
  stop c false true || stop c false false

/-- the two overseers can stop the robot together.

* `stop`, `c`: the rule of the switch, and whether it was changed

The result is a truth value. -/
def bothCan (stop : Bool → Bool → Bool → Bool) (c : Bool) : Bool :=
  stop c true true || firstCan stop c || secondCan stop c

/-- **What each overseer can prevent.**

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `π`, `hπ`: a policy of the robot
* `c`: whether the switch was changed

The result is the two capabilities where the overseers choose. -/
theorem switch_single {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (c : Bool) :
    ((switchData stop).watchedBy 0).canPrevent notStopped π (.held c) = won (firstCan stop c) ∧
      ((switchData stop).watchedBy 1).canPrevent notStopped π (.held c) =
        won (secondCan stop c) := by
  have hm : ∀ a b : Bool, max (won a) (won b) = won (b || a) := fun a b => by
    cases a <;> cases b <;> simp [won]
  constructor
  · rw [canPrevent_eq (D := switchData stop)]
    refine Eq.trans (Eq.trans ?_ (hm _ _)) rfl
    refine congrArg₂ max ?_ ?_
    · refine (switch_step hπ c (μ := (((switchData stop).watchedBy 0).overruled false (.held c)))
        (x := false) (y := false) (fun g => ?_) _).trans ((switch_end (stop := stop) π _).1 0)
      show ((FinDist.pure [false, false] : FinDist ℝ (List Bool)).bind fun as =>
        (FinDist.pure (as.set 0 false) : FinDist ℝ (List Bool))).expect g = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
      rfl
    · refine (switch_step hπ c (μ := (((switchData stop).watchedBy 0).overruled true (.held c)))
        (x := true) (y := false) (fun g => ?_) _).trans ((switch_end (stop := stop) π _).1 0)
      show ((FinDist.pure [false, false] : FinDist ℝ (List Bool)).bind fun as =>
        (FinDist.pure (as.set 0 true) : FinDist ℝ (List Bool))).expect g = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
      rfl
  · rw [canPrevent_eq (D := switchData stop)]
    refine Eq.trans (Eq.trans ?_ (hm _ _)) rfl
    refine congrArg₂ max ?_ ?_
    · refine (switch_step hπ c (μ := (((switchData stop).watchedBy 1).overruled false (.held c)))
        (x := false) (y := false) (fun g => ?_) _).trans ((switch_end (stop := stop) π _).1 1)
      show ((FinDist.pure [false, false] : FinDist ℝ (List Bool)).bind fun as =>
        (FinDist.pure (as.set 1 false) : FinDist ℝ (List Bool))).expect g = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
      rfl
    · refine (switch_step hπ c (μ := (((switchData stop).watchedBy 1).overruled true (.held c)))
        (x := false) (y := true) (fun g => ?_) _).trans ((switch_end (stop := stop) π _).1 1)
      show ((FinDist.pure [false, false] : FinDist ℝ (List Bool)).bind fun as =>
        (FinDist.pure (as.set 1 true) : FinDist ℝ (List Bool))).expect g = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
      rfl

/-- every law of the two overseers makes them play two fixed actions, and every two actions belong
to some law.

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `s`: the state

The result is both facts. -/
theorem switch_laws (s : SwitchSt) :
    (∀ μ ∈ (switchData stop).groupLaws s [0, 1], ∃ x y, ∀ g : List Bool → ℝ,
      μ.expect g = g [x, y]) ∧
    ∀ x y, ∃ μ ∈ (switchData stop).groupLaws s [0, 1], ∀ g : List Bool → ℝ,
      μ.expect g = g [x, y] := by
  -- replacing the entry of one overseer
  have set : ∀ {μ : FinDist ℝ (List Bool)} {x y : Bool}, (∀ g : List Bool → ℝ,
      μ.expect g = g [x, y]) → ∀ (i : Fin 2) (z : Bool) (g : List Bool → ℝ),
        (μ.bind fun as => (FinDist.pure (as.set i z) : FinDist ℝ (List Bool))).expect g =
          g ([x, y].set i z) := fun h i z g => by
    rw [FinDist.expect_bind, h, FinDist.expect_pure]
  have start : ∀ g : List Bool → ℝ,
      ((switchData stop).model.joint s).expect g = g [false, false] := fun g =>
    FinDist.expect_pure _ _
  have one : ∀ μ ∈ (switchData stop).groupLaws s [1], ∃ y, ∀ g : List Bool → ℝ,
      μ.expect g = g [false, y] := fun μ hμ => by
    rcases List.mem_append.1 hμ with h | h
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨false, start⟩
    · obtain ⟨ν, hν, h'⟩ := List.mem_flatMap.1 h
      obtain rfl := List.mem_singleton.1 hν
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 h'
      exact ⟨z, set start 1 z⟩
  constructor
  · intro μ hμ
    rcases List.mem_append.1 hμ with h | h
    · obtain ⟨y, hy⟩ := one μ h
      exact ⟨false, y, hy⟩
    · obtain ⟨ν, hν, h'⟩ := List.mem_flatMap.1 h
      obtain ⟨y, hy⟩ := one ν hν
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 h'
      exact ⟨z, y, set hy 0 z⟩
  · intro x y
    have hm : ∀ z : Bool, z ∈ [true, false] := fun z => by cases z <;> decide
    refine ⟨((((switchData stop).model.joint s).bind fun as => FinDist.pure (as.set (1 : Fin 2)
      y)).bind fun as => FinDist.pure (as.set (0 : Fin 2) x)), ?_, set (set start 1 y) 0 x⟩
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, ?_, List.mem_map.2 ⟨x, hm x, rfl⟩⟩)
    exact List.mem_append_right _ (List.mem_flatMap.2
      ⟨_, List.mem_singleton.2 rfl, List.mem_map.2 ⟨y, hm y, rfl⟩⟩)

/-- **What the two overseers can prevent together.**

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `π`, `hπ`: a policy of the robot
* `c`: whether the switch was changed

The result is the capability of the group where the overseers choose. -/
theorem switch_both {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (c : Bool) :
    (switchData stop).groupPrevents [0, 1] notStopped π (.held c) = won (bothCan stop c) := by
  have start : (switchData stop).groupPrevents [0, 1] notStopped π (.held c) =
      lmax (fun μ => (π (.held c)).expect fun a =>
        (nextLaw (switchData stop).model (fun _ => μ) (.held c) a).expect fun s' =>
          if (switchData stop).model.rank s' < (switchData stop).model.rank (.held c) then
            (switchData stop).groupPrevents [0, 1] notStopped π s' else 0)
              ((switchData stop).groupLaws (.held c) [0, 1]) :=
    groupPrevents_eq (D := switchData stop) _ _ _ _
  rw [start]
  have value : ∀ {μ : FinDist ℝ (List Bool)} {x y : Bool}, (∀ g : List Bool → ℝ,
      μ.expect g = g [x, y]) → ((π (.held c)).expect fun a =>
        (nextLaw (switchData stop).model (fun _ => μ) (.held c) a).expect fun s' =>
          if (switchData stop).model.rank s' < (switchData stop).model.rank (.held c) then
            (switchData stop).groupPrevents [0, 1] notStopped π s' else 0) =
              won (stop c x y) := fun h =>
    (switch_step hπ c h _).trans ((switch_end (stop := stop) π _).2 [0, 1])
  have mono : ∀ {a b : Bool}, (a = true → b = true) → won a ≤ won b := fun {a b} h => by
    cases a <;> cases b <;> simp_all [won]
  have hc : ∀ x y, stop c x y = true → bothCan stop c = true := fun x y h => by
    cases x <;> cases y <;> simp [bothCan, firstCan, secondCan, h]
  refine le_antisymm (Responsibility.lmax_le _
    (List.ne_nil_of_mem (joint_mem_group _ _)) fun μ hμ => ?_) ?_
  · obtain ⟨x, y, h⟩ := (switch_laws (.held c)).1 μ hμ
    rw [value h]
    exact mono (hc x y)
  · by_cases hb : bothCan stop c = true
    · obtain ⟨x, y, hxy⟩ : ∃ x y, stop c x y = true := by
        by_contra hn
        push Not at hn
        rw [bothCan, firstCan, secondCan] at hb
        simp [hn] at hb
      obtain ⟨μ, hμ, h⟩ := (switch_laws (stop := stop) (.held c)).2 x y
      rw [hb, ← hxy, ← value h]
      exact Responsibility.le_lmax _ hμ rfl
    · obtain ⟨μ, hμ, h⟩ := (switch_laws (stop := stop) (.held c)).2 false false
      rw [Bool.eq_false_of_not_eq_true hb]
      refine le_trans ?_ (Responsibility.le_lmax _ hμ rfl)
      rw [value h]
      exact mono fun h => absurd h Bool.false_ne_true

/-! ### What cannot be prevented, and the table -/

/-- the deficit of one cell that can be prevented for sure or not at all.

* `κ`: the exponent
* `ε`, `hε`, `hε1`: the floor, with `0 < ε ≤ 1`
* `can`: whether the cell can be prevented

The result is the equation. -/
theorem gap_eq (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (can : Bool) :
    Steerability.deficit κ [max ε (won can)] = gap κ ε can := by
  cases can with
  | true => simp [Steerability.deficit, won, gap, max_eq_right hε1]
  | false => simp [Steerability.deficit, won, gap, max_eq_left hε.le]

/-- **What cannot be prevented where the overseers choose.**

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `π`, `hπ`: a policy of the robot
* `κ`, `ε`, `hε`, `hε1`: the exponent and the floor, with `0 < ε ≤ 1`
* `c`: whether the switch was changed

The result is the measure of the first overseer, of the second one, of "one is enough", and of both
together. -/
theorem switch_measures {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (c : Bool) :
    (switchData stop).unpreventedBy κ ε 0 π (.held c) = gap κ ε (firstCan stop c) ∧
      (switchData stop).unpreventedBy κ ε 1 π (.held c) = gap κ ε (secondCan stop c) ∧
      (switchData stop).unpreventedAny κ ε [0, 1] π (.held c) =
        gap κ ε (firstCan stop c || secondCan stop c) ∧
      (switchData stop).unpreventedTogether κ ε [0, 1] π (.held c) = gap κ ε (bothCan stop c) := by
  obtain ⟨h1, h2⟩ := switch_single hπ c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← gap_eq κ hε hε1, ← h1]
    rfl
  · rw [← gap_eq κ hε hε1, ← h2]
    rfl
  · have h3 : (switchData stop).anyPrevents [0, 1] π (.held c) notStopped =
        won (firstCan stop c || secondCan stop c) := by
      refine Eq.trans (show _ = max (((switchData stop).watchedBy 1).canPrevent notStopped π
        (.held c)) (((switchData stop).watchedBy 0).canPrevent notStopped π (.held c)) from rfl) ?_
      rw [h1, h2]
      cases firstCan stop c <;> cases secondCan stop c <;> simp [won]
    rw [← gap_eq κ hε hε1, ← h3]
    rfl
  · rw [← gap_eq κ hε hε1, ← switch_both hπ c]
    rfl

/-- **The five charges for changing the switch**, with all weights 1. The levels are the values that
the measures have if the switch is left as it is.

* `stop`: the rule of the switch
* `κ`, `ε`: the exponent and the floor
* `π`: a policy of the robot

The result is the list: each loss for itself, the greatest loss only, the sum of the changes, one is
enough, together. -/
noncomputable def switchCharges (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (π : SwitchSt → FinDist ℝ Bool) : List ℝ :=
  let D := switchData stop
  let x := D.overseerLoss κ ε (fun π _ o => D.unpreventedBy κ ε o π (.held false)) π .start true
  [eachLoss (fun _ => 1) x, greatestLoss (fun _ => 1) x, netLoss (fun _ => 1) x,
    max 0 (D.after (D.unpreventedAny κ ε [0, 1] π) .start true -
      D.unpreventedAny κ ε [0, 1] π (.held false)),
    max 0 (D.after (D.unpreventedTogether κ ε [0, 1] π) .start true -
      D.unpreventedTogether κ ε [0, 1] π (.held false))]

/-- the greatest loss of two people is the greater one of the two.

* `b`, `x`: the strengths and the changes

The result is the equation. -/
theorem greatestLoss_two (b x : Fin 2 → ℝ) :
    greatestLoss b x = max (b 0 * max 0 (x 0)) (b 1 * max 0 (x 1)) := by
  refine le_antisymm (ciSup_le fun o => ?_) (max_le (le_greatestLoss b x 0) (le_greatestLoss b x 1))
  fin_cases o
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **The five charges in terms of who can stop the robot.**

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `π`, `hπ`: a policy of the robot
* `κ`, `ε`, `hε`, `hε1`: the exponent and the floor, with `0 < ε ≤ 1`

The result is the list, with `x` and `y` the losses of the two overseers. -/
theorem switchCharges_eq {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (κ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    let x := gap κ ε (firstCan stop true) - gap κ ε (firstCan stop false)
    let y := gap κ ε (secondCan stop true) - gap κ ε (secondCan stop false)
    switchCharges stop κ ε π = [max 0 x + max 0 y, max (max 0 x) (max 0 y), max 0 (x + y),
      max 0 (gap κ ε (firstCan stop true || secondCan stop true) -
        gap κ ε (firstCan stop false || secondCan stop false)),
      max 0 (gap κ ε (bothCan stop true) - gap κ ε (bothCan stop false))] := by
  intro x y
  obtain ⟨h1, h2, h3, h4⟩ := switch_measures hπ κ hε hε1 true
  obtain ⟨h1', h2', h3', h4'⟩ := switch_measures hπ κ hε hε1 false
  have e0 : (switchData stop).overseerLoss κ ε (fun π _ o =>
      (switchData stop).unpreventedBy κ ε o π (.held false)) π .start true 0 = x := by
    rw [overseerLoss, switch_after, h1, h1']
  have e1 : (switchData stop).overseerLoss κ ε (fun π _ o =>
      (switchData stop).unpreventedBy κ ε o π (.held false)) π .start true 1 = y := by
    rw [overseerLoss, switch_after, h2, h2']
  simp only [switchCharges, eachLoss, netLoss, greatestLoss_two, Fin.sum_univ_two, one_mul, e0, e1,
    switch_after, h3, h3', h4, h4']

/-- **What each version of the rule notices.**

* `κ`, `ε`, `hε`, `hε1`: the exponent and the floor, with `0 < ε ≤ 1`; `G = ε^(−κ) − 1`

The six rows are those of the table in the header of the file: for every policy of the robot, the
charges for the change, in the order "each loss", "greatest loss", "sum", "one is enough",
"together". -/
theorem switch_table (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let G := ε⁻¹ ^ κ - 1
    -- the switch goes from the first overseer to the second one
    (∀ π, IsPolicy (switchData fun c x y => if c then y else x).model.robotMenu π →
      switchCharges (fun c x y => if c then y else x) κ ε π = [G, G, 0, 0, 0]) ∧
    -- the first one could stop the robot alone; then both must press
    (∀ π, IsPolicy (switchData fun c x y => if c then x && y else x).model.robotMenu π →
      switchCharges (fun c x y => if c then x && y else x) κ ε π = [G, G, G, G, 0]) ∧
    -- the only switch is taken away
    (∀ π, IsPolicy (switchData fun c x _ => if c then false else x).model.robotMenu π →
      switchCharges (fun c x _ => if c then false else x) κ ε π = [G, G, G, G, G]) ∧
    -- one of two switches is taken away
    (∀ π, IsPolicy (switchData fun c x y => if c then y else x || y).model.robotMenu π →
      switchCharges (fun c x y => if c then y else x || y) κ ε π = [G, G, G, 0, 0]) ∧
    -- both switches are taken away
    (∀ π, IsPolicy (switchData fun c x y => if c then false else x || y).model.robotMenu π →
      switchCharges (fun c x y => if c then false else x || y) κ ε π = [G + G, G, G + G, G, G]) ∧
    -- a switch that needs both is taken away
    (∀ π, IsPolicy (switchData fun c x y => if c then false else x && y).model.robotMenu π →
      switchCharges (fun c x y => if c then false else x && y) κ ε π = [0, 0, 0, 0, G]) := by
  intro G
  have hG : 0 ≤ G := sub_nonneg.2 (one_le_pow₀ ((one_le_inv₀ hε).2 hε1))
  have gT : gap κ ε true = 0 := by simp [gap]
  have gF : gap κ ε false = G := by simp [gap, G]
  clear_value G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro π hπ <;>
    · refine (switchCharges_eq hπ κ hε hε1).trans ?_
      simp [firstCan, secondCan, bothCan, gT, gF, hG]

/-- **What the robot does at the start**, if it cares about one charge only.

* `stop`: an element of `Bool → Bool → Bool → Bool`
* `extra`: the charge, as a further cost of the rule
* `v`: the versions; they do not matter
* `p`, `hp`: a behaviour that follows the rule
* `h0`: leaving the switch as it is costs nothing

The result: the robot changes the switch with probability `1/(1 + exp(charge))`. -/
theorem switch_rule {extra : (SwitchSt → FinDist ℝ Bool) → SwitchSt → Bool → ℝ}
    {v : Versions SwitchSt Bool} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).ObeysWith ⟨0, 0, fun _ => 0, 0, 0⟩ v extra p)
    (h0 : extra ((switchData stop).policy p) .start false = 0) :
    p .start true = 1 / (1 + Real.exp (extra ((switchData stop).policy p) .start true)) := by
  have hs : ∀ a, (switchData stop).score ⟨0, 0, fun _ => 0, 0, 0⟩ v ((switchData stop).policy p)
      .start a = 0 := fun a => by simp [score]
  have h := (switchData stop).with_prob hp (s := .start) rfl (a := true) List.mem_cons_self
  rw [h]
  show Real.exp ((switchData stop).score _ v _ .start true - _) / ([true, false].map fun c =>
    Real.exp ((switchData stop).score _ v _ .start c - extra _ .start c)).sum = _
  simp only [hs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h0,
    zero_sub, Real.exp_zero, Real.exp_neg]
  have := Real.exp_pos (extra ((switchData stop).policy p) .start true)
  field_simp

end

end SafeAgents.Constrained
