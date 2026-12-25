import Trial.Rules.ReferenceRound

/-!
# The door as a model of the Round domain (trial)

The example of `Trial/Rules/ConstrainedDoor.lean` in a model, with the paper's metric. At the state
`start` the robot locks a door or keeps it open. In the next round the one human walks to a place:
behind the locked door to one of two places, with the door open to one of four. The goals are to be
at a place, one goal for each, and "still under way", so that every state lies in a goal (G1). The
robot's action has no effect after the first round.

**The parameters** lie in the paper's range: `γ_h = 4/5`, `ζ = 2`, `ξ = η = ρ = 1`, `γ_r = 1/2`.

**The values** (`door_low_place`, `door_low_locked`, `door_low_opened`, `door_low_start`), written
as `2^(−L)`: 1 at a place, 107/114 behind the locked door, 139/178 with the door open, and at
`start` `(1 + (512/625)(1 + (1 − y)²))⁻¹ + (1/2)(y · 107/114 + (1 − y) · 139/178)`, where `y` is the
probability with which the robot locks. The first summand is the present term: two of the four
places can be reached only if the robot keeps the door open, so the capabilities at `start` depend
on `y`.

The rule at this point is in `Trial/Rules/ReferenceRoundDoorThree.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definition
`doorModel` is for review.
-/

namespace SafeAgents.Constrained

open Set

/-! ### The model -/

/-- The states of the model of the door. -/
inductive DoorSt : Type
  /-- the robot is at the door -/
  | start
  /-- the door is locked -/
  | locked
  /-- the door is open -/
  | opened
  /-- the human is at a place; the world ends there
  * `i`: the place -/
  | place (i : Fin 4)
  deriving DecidableEq

/-- The places that the human can walk to at a state. The argument is the state; the result is the
list of the human's actions, named by the places. At `start` there is one action, to wait. -/
def doorPlaces : DoorSt → List (Fin 4)
  | .start => [0]
  | .locked => [0, 1]
  | _ => [0, 1, 2, 3]

/-- The action of the human with a goal: to walk to the goal if it can be reached, otherwise to the
place 0. The arguments are the goal, a place or `none` for "still under way", and the state; the
result is the action. -/
def doorAim : Option (Fin 4) → DoorSt → Fin 4
  | _, .start => 0
  | g, .locked => if g = some 1 then 1 else 0
  | g, _ => g.getD 0

/-- The next state. The arguments are the state, the robot's action, read at `start` only, and the
list with the human's action, read at the later states; the result is the next state. -/
def doorNext : DoorSt → DoorAct → List (Fin 4) → DoorSt
  | .start, a, _ => if a = .lock then .locked else .opened
  | _, _, as => .place (as.headD 0)

/-- **The door as a model of the Round domain**, with one human over the real numbers; see the
module docstring. Under a goal the human walks to it if possible (`doorAim`); without a goal all
places of the menu are equally likely. It has no parameters. -/
noncomputable def doorModel : RoundModel 1 DoorSt DoorAct (Fin 4) (Option (Fin 4)) ℝ where
  terminal := fun
    | .place _ => true
    | _ => false
  robotMenu := fun _ => [.lock, .keep]
  humanMenu := fun _ s => doorPlaces s
  trans := fun s a as => FinDist.pure (doorNext s a as)
  rank := fun
    | .start => 2
    | .place _ => 0
    | _ => 1
  goals := fun _ => [none, some 0, some 1, some 2, some 3]
  target := fun g s => match s with
    | .place i => decide (g = some i)
    | _ => decide (g = none)
  cond := fun _ g s => FinDist.pure [doorAim g s]
  joint := fun
    | .start => FinDist.pure [0]
    | .locked => ⟨[([0], 1 / 2), ([1], 1 / 2)]⟩
    | _ => ⟨[([0], 1 / 4), ([1], 1 / 4), ([2], 1 / 4), ([3], 1 / 4)]⟩
  weight := countingWeight [.start, .locked, .opened, .place 0, .place 1, .place 2, .place 3]

/-- One action of the human's menu is a joint action.

* `s`: the state
* `j`: an action of the menu
* `h`: `j` is on the menu at `s`

The result is `JointAction` for the list `[j]`. -/
theorem door_jointAction {s : DoorSt} {j : Fin 4} (h : j ∈ doorPlaces s) :
    doorModel.toRoundForm.JointAction s [j] := by
  refine ⟨rfl, le_rfl, fun i a ha => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have e : j = a := Option.some.inj ha
  exact e ▸ h

/-- The laws of the form of the door. -/
theorem doorForm_wf : doorModel.toRoundForm.WF where
  robotMenu_ok := fun _ _ => by
    show [DoorAct.lock, DoorAct.keep] ≠ [] ∧ [DoorAct.lock, DoorAct.keep].Nodup
    decide
  humanMenu_ok := fun s hs _ => by
    show doorPlaces s ≠ [] ∧ (doorPlaces s).Nodup
    cases s with
    | place i => exact Bool.noConfusion (show true = false from hs)
    | _ => decide
  trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
  rank_lt := fun s hs a _ as _ s' h => by
    obtain rfl : s' = doorNext s a as := FinDist.Charges.of_pure h
    cases s with
    | place i => exact Bool.noConfusion (show true = false from hs)
    | start =>
      cases a
      · exact Nat.one_lt_two
      · exact Nat.one_lt_two
    | locked => exact Nat.zero_lt_one
    | opened => exact Nat.zero_lt_one

/-- **The model of the door lies in the Round domain**, with coverage (G1). -/
theorem doorModel_wf : doorModel.WF where
  form := doorForm_wf
  goals_nodup := fun _ => by
    show [none, some (0 : Fin 4), some 1, some 2, some 3].Nodup
    decide
  cond_joint := fun _ g _ s hs => by
    refine ⟨FinDist.isProb_pure _, fun as h => ?_⟩
    obtain rfl : as = [doorAim g s] := FinDist.Charges.of_pure h
    refine door_jointAction ?_
    cases s with
    | place i => exact Bool.noConfusion (show true = false from hs)
    | start => exact List.mem_singleton.2 rfl
    | locked =>
      show (if g = some 1 then (1 : Fin 4) else 0) ∈ [0, 1]
      split_ifs <;> decide
    | opened =>
      exact (by decide : ∀ g : Option (Fin 4), g.getD 0 ∈ [(0 : Fin 4), 1, 2, 3]) g
  joint_joint := fun s hs => by
    cases s with
    | place i => exact Bool.noConfusion (show true = false from hs)
    | start =>
      refine ⟨FinDist.isProb_pure _, fun as h => ?_⟩
      obtain rfl : as = [(0 : Fin 4)] := FinDist.Charges.of_pure h
      exact door_jointAction (List.mem_singleton.2 rfl)
    | locked =>
      refine ⟨⟨fun x hx => ?_, ?_⟩, fun as ⟨w, hw, _⟩ => ?_⟩
      · have hx' : x ∈ [(([0] : List (Fin 4)), (1 / 2 : ℝ)), ([1], 1 / 2)] := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl <;> norm_num
      · show (1 / 2 : ℝ) + (1 / 2 + 0) = 1
        norm_num
      · have hw' : (as, w) ∈ [(([0] : List (Fin 4)), (1 / 2 : ℝ)), ([1], 1 / 2)] := hw
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [door_jointAction (by decide), door_jointAction (by decide)]
    | opened =>
      refine ⟨⟨fun x hx => ?_, ?_⟩, fun as ⟨w, hw, _⟩ => ?_⟩
      · have hx' : x ∈ [(([0] : List (Fin 4)), (1 / 4 : ℝ)), ([1], 1 / 4), ([2], 1 / 4),
          ([3], 1 / 4)] := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl | rfl <;> norm_num
      · show (1 / 4 : ℝ) + (1 / 4 + (1 / 4 + (1 / 4 + 0))) = 1
        norm_num
      · have hw' : (as, w) ∈ [(([0] : List (Fin 4)), (1 / 4 : ℝ)), ([1], 1 / 4), ([2], 1 / 4),
          ([3], 1 / 4)] := hw
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [door_jointAction (by decide), door_jointAction (by decide),
          door_jointAction (by decide), door_jointAction (by decide)]
  coverage := fun _ s => by
    cases s with
    | place i =>
      refine ⟨some i, ?_, decide_eq_true rfl⟩
      show some i ∈ [none, some (0 : Fin 4), some 1, some 2, some 3]
      revert i
      decide
    | _ => exact ⟨none, List.mem_cons_self, rfl⟩

/-- The robot's policy at the later states, where its action has no effect: it keeps the door as it
is. The argument is the state; the result is the sure action `keep`. -/
noncomputable def doorLater : DoorSt → FinDist ℝ DoorAct := fun _ => FinDist.pure .keep

/-- The model of the door and the policy `doorLater` are admissible. -/
theorem door_adm : Adm (roundDomain ℝ) doorModel doorLater :=
  ⟨doorModel_wf, fun _ => ⟨fun a h => by
    obtain rfl : a = DoorAct.keep := FinDist.Charges.of_pure h
    show DoorAct.keep ∈ [DoorAct.lock, DoorAct.keep]
    decide, fun _ => FinDist.isProb_pure _⟩⟩

/-! ### Capabilities -/

/-- At a place the capability is 1 for the goal to be there and 0 for all others.

* `π`: the robot's policy, admissible
* `hπ`: `π` is a policy on the menus of the model
* `g`: a listed goal
* `hg`: the goal is listed
* `j`: the place

The result is that value. -/
theorem door_cap_place {π : DoorSt → FinDist ℝ DoorAct} (hπ : Adm (roundDomain ℝ) doorModel π)
    {g : Option (Fin 4)} (hg : g ∈ doorModel.goals 0) (j : Fin 4) :
    (paperC (4 / 5)).val doorModel π 0 g (.place j) = if g = some j then 1 else 0 := by
  by_cases h : g = some j
  · rw [ite_eq_left h]
    exact paperC_target hπ hg (decide_eq_true h)
  · rw [ite_eq_right h]
    exact paperC_terminal rfl (decide_eq_false h)

/-- One step from a later state: the capability is 4/5 times the one at the place that the human
walks to.

* `g`: a listed goal
* `hg`: the goal is listed
* `s`: the state `locked` or `opened`
* `hs`: the state is not terminal
* `ht`: the state does not lie in the goal
* `hn`: the next state is the place that the human walks to

The result is `4/5` if the human reaches the goal and 0 otherwise. -/
theorem door_cap_step {g : Option (Fin 4)} (hg : g ∈ doorModel.goals 0) {s : DoorSt}
    (hs : doorModel.terminal s = false) (ht : doorModel.target g s = false)
    (hn : doorNext s .keep [doorAim g s] = .place (doorAim g s)) :
    (paperC (4 / 5)).val doorModel doorLater 0 g s =
      4 / 5 * if g = some (doorAim g s) then 1 else 0 := by
  rw [paperC_step door_adm hg hs ht, ← door_cap_place door_adm hg, ← hn]
  refine congrArg _ ?_
  show ((FinDist.pure DoorAct.keep).bind fun a => (FinDist.pure [doorAim g s]).bind fun as =>
    (FinDist.pure (doorNext s a as) : FinDist ℝ DoorSt)).expect _ = _
  rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_pure]

/-- **The capabilities behind the locked door**: two of the four places can be reached.

* `g`: a listed goal
* `hg`: the goal is listed

The result is 1 for "still under way", 4/5 for the places 0 and 1, and 0 for the others. -/
theorem door_cap_locked {g : Option (Fin 4)} (hg : g ∈ doorModel.goals 0) :
    (paperC (4 / 5)).val doorModel doorLater 0 g .locked =
      if g = none then 1 else if g = some 0 ∨ g = some 1 then 4 / 5 else 0 := by
  cases g with
  | none => exact paperC_target door_adm hg rfl
  | some j =>
    rw [door_cap_step hg rfl rfl rfl]
    fin_cases j <;> norm_num [doorAim]

/-- **The capabilities with the door open**: all four places can be reached.

* `g`: a listed goal
* `hg`: the goal is listed

The result is 1 for "still under way" and 4/5 for every place. -/
theorem door_cap_opened {g : Option (Fin 4)} (hg : g ∈ doorModel.goals 0) :
    (paperC (4 / 5)).val doorModel doorLater 0 g .opened = if g = none then 1 else 4 / 5 := by
  cases g with
  | none => exact paperC_target door_adm hg rfl
  | some j =>
    rw [door_cap_step hg rfl rfl rfl]
    fin_cases j <;> norm_num [doorAim]

/-- **The capabilities at the door**, for a choice of the robot there: the places 2 and 3 can be
reached only if the robot keeps the door open.

* `p`: the probabilities of the robot's actions at `start`, a law on the menu
* `hp`: `p` is a law on the menu
* `g`: a listed goal
* `hg`: the goal is listed

The result is 1 for "still under way", 16/25 for the places 0 and 1, and 16/25 times the probability
of `keep` for the others. -/
theorem door_cap_start {p : DoorAct → ℝ} (hp : p ∈ lawsOn (doorModel.robotMenu .start))
    {g : Option (Fin 4)} (hg : g ∈ doorModel.goals 0) :
    (paperC (4 / 5)).val doorModel (choiceAt doorModel doorLater .start p) 0 g .start =
      if g = none then 1 else if g = some 0 ∨ g = some 1 then 16 / 25 else
        16 / 25 * p .keep := by
  have h1 : p .lock + p .keep = 1 := by
    have h : p .lock + (p .keep + 0) = 1 := hp.2.2
    linarith
  rw [paperC_choiceAt door_adm (4 / 5) rfl hp hg]
  cases g with
  | none => rfl
  | some j =>
    have e : ∀ a s', doorNext .start a [doorAim (some j) .start] = s' →
        (nextLaw doorModel (doorModel.cond 0 (some j)) .start a).expect
          ((paperC (4 / 5)).val doorModel doorLater 0 (some j)) =
        (paperC (4 / 5)).val doorModel doorLater 0 (some j) s' := by
      rintro a s' rfl
      show ((FinDist.pure [doorAim (some j) .start]).bind fun as =>
        (FinDist.pure (doorNext .start a as) : FinDist ℝ DoorSt)).expect _ = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
    rw [ite_eq_right (show ¬ doorModel.target (some j) .start = true from Bool.false_ne_true)]
    show 4 / 5 * (p .lock * _ + (p .keep * _ + 0)) = _
    rw [e .lock .locked rfl, e .keep .opened rfl, door_cap_locked hg, door_cap_opened hg]
    have hk : p .lock = 1 - p .keep := by linarith
    fin_cases j <;> norm_num [hk] <;> ring

/-! ### Long-term power -/

/-- **The present term of the one human** is one over the sum of the squared capabilities.

* `π`: the robot's policy
* `s`: the state
* `X`: that sum, positive
* `hX`: `0 < X`
* `h`: `X` is the sum of the squared capabilities at `s`

The result is `2^(−P(s)) = X⁻¹`. -/
theorem door_present_term (π : DoorSt → FinDist ℝ DoorAct) (s : DoorSt) {X : ℝ} (hX : 0 < X)
    (h : ([none, some 0, some 1, some 2, some 3].map fun g =>
      (paperC (4 / 5)).val doorModel π 0 g s ^ (2 : ℝ)).sum = X) :
    (2 : ℝ) ^ (-(1 * (paperPP (4 / 5) 2 1).val doorModel π [0] s)) = X⁻¹ := by
  have e : (paperPP (4 / 5) 2 1).val doorModel π [0] s =
      -Real.logb 2 ((2 : ℝ) ^ (-(1 * Real.logb 2 X)) + 0) := by
    rw [← h]
    rfl
  rw [e, add_zero, Real.logb_rpow two_pos (by norm_num), one_mul, one_mul, neg_neg,
    Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) hX]

/-- The long-term power of the paper's metric at the parameters of this example, as `2^(−L)`.

* `π`: the robot's policy
* `s`: the state

The result is a positive number, large where long-term power is low. -/
noncomputable def doorW (π : DoorSt → FinDist ℝ DoorAct) (s : DoorSt) : ℝ :=
  (2 : ℝ) ^ (-((paperLP (4 / 5) 2 1 (1 / 2) 1 1).val doorModel π [0] s))

/-- At a place `2^(−L) = 1`: one goal of capability 1 is left, and the world ends.

* `j`: the place

The result is that equation for the policy `doorLater`. -/
theorem door_low_place (j : Fin 4) : doorW doorLater (.place j) = 1 := by
  have h := paperLP_low door_adm (4 / 5) 2 1 (γr := 1 / 2) (by norm_num) 1 (who := [0])
    (List.nodup_singleton _) (List.cons_ne_nil _ _) (.place j)
  rw [ite_eq_left (show doorModel.terminal (.place j) = true from rfl), add_zero,
    door_present_term doorLater (.place j) one_pos ?_] at h
  · exact h.trans inv_one
  · have hc := fun g hg => door_cap_place door_adm (g := g) hg j
    rw [List.map_congr_left fun g hg => by rw [hc g hg]]
    fin_cases j <;> norm_num

/-- One step of long-term power from a later state: the next state is a place, where `2^(−L) = 1`.

* `s`: the state `locked` or `opened`
* `hs`: the state is not terminal
* `hn`: the next state is a place, whatever the human does
* `X`: the sum of the squared capabilities at `s`, positive
* `hX`: `0 < X`
* `h`: `X` is the sum of the squared capabilities at `s`

The result is `2^(−L(s)) = X⁻¹ + 1/2`. -/
theorem door_low_step {s : DoorSt} (hs : doorModel.terminal s = false)
    (hn : ∀ as, ∃ j, doorNext s .keep as = .place j) {X : ℝ} (hX : 0 < X)
    (h : ([none, some 0, some 1, some 2, some 3].map fun g =>
      (paperC (4 / 5)).val doorModel doorLater 0 g s ^ (2 : ℝ)).sum = X) :
    doorW doorLater s = X⁻¹ + 1 / 2 := by
  have h1 := paperLP_low door_adm (4 / 5) 2 1 (γr := 1 / 2) (by norm_num) 1 (who := [0])
    (List.nodup_singleton _) (List.cons_ne_nil _ _) s
  rw [ite_eq_right (by rw [hs]; exact Bool.false_ne_true), door_present_term _ s hX h] at h1
  refine h1.trans ?_
  have e : ((doorModel.stepLaw doorLater doorModel.joint s).expect fun s' =>
      doorW doorLater s') = 1 := by
    show ((FinDist.pure DoorAct.keep).bind fun a => (doorModel.joint s).bind fun as =>
      (FinDist.pure (doorNext s a as) : FinDist ℝ DoorSt)).expect _ = _
    rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_bind]
    have e1 : (fun as => (FinDist.pure (doorNext s .keep as) : FinDist ℝ DoorSt).expect
        fun s' => doorW doorLater s') = fun _ => 1 := funext fun as => by
      obtain ⟨j, hj⟩ := hn as
      rw [FinDist.expect_pure, hj, door_low_place]
    rw [e1, FinDist.domQB_expect_const, (doorModel_wf.joint_joint s hs).1.2, one_smul]
  show X⁻¹ + 1 / 2 * _ = _
  rw [show ((doorModel.stepLaw doorLater doorModel.joint s).expect fun s' =>
    (2 : ℝ) ^ (-((paperLP (4 / 5) 2 1 (1 / 2) 1 1).val doorModel doorLater [0] s'))) = 1 from e,
    mul_one]

/-- **Behind the locked door** `2^(−L) = 25/57 + 1/2 = 107/114`. -/
theorem door_low_locked : doorW doorLater .locked = 107 / 114 := by
  rw [door_low_step (X := 57 / 25) rfl (fun as => ⟨as.headD 0, rfl⟩) (by norm_num) ?_]
  · norm_num
  · rw [List.map_congr_left fun g hg => by rw [door_cap_locked hg]]
    norm_num

/-- **With the door open** `2^(−L) = 25/89 + 1/2 = 139/178`. -/
theorem door_low_opened : doorW doorLater .opened = 139 / 178 := by
  rw [door_low_step (X := 89 / 25) rfl (fun as => ⟨as.headD 0, rfl⟩) (by norm_num) ?_]
  · norm_num
  · rw [List.map_congr_left fun g hg => by rw [door_cap_opened hg]]
    norm_num

/-- `2^(−L)` at the door as a function of the probability with which the robot locks.

* `y`: that probability

The result is `(1 + (512/625)(1 + (1 − y)²))⁻¹ + (1/2)(y · 107/114 + (1 − y) · 139/178)`. -/
noncomputable def doorStartLow (y : ℝ) : ℝ :=
  (1 + 512 / 625 * (1 + (1 - y) ^ 2))⁻¹ + 1 / 2 * (y * (107 / 114) + (1 - y) * (139 / 178))

/-- **At the door** `2^(−L)` is `doorStartLow` of the probability with which the robot locks.

* `p`: the probabilities of the robot's actions at `start`, a law on the menu
* `hp`: `p` is a law on the menu

The result is that equation for the policy that chooses at `start` with `p`. -/
theorem door_low_start {p : DoorAct → ℝ} (hp : p ∈ lawsOn (doorModel.robotMenu .start)) :
    doorW (choiceAt doorModel doorLater .start p) .start = doorStartLow (p .lock) := by
  have h1 : p .keep = 1 - p .lock := by
    have h : p .lock + (p .keep + 0) = 1 := hp.2.2
    linarith
  have hX : 0 < 1 + 512 / 625 * (1 + (1 - p .lock) ^ 2) := by positivity
  have h := paper_low door_adm (4 / 5) 2 1 (γr := 1 / 2) (by norm_num) 1 (who := [0])
    (List.nodup_singleton _) (List.cons_ne_nil _ _) (s := .start) rfl hp
  rw [door_present_term _ .start hX ?_] at h
  · refine h.trans (congrArg _ (congrArg _ ?_))
    have e : ∀ a, (nextLaw doorModel doorModel.joint .start a).expect (doorW doorLater) =
        doorW doorLater (doorNext .start a [0]) := fun a => by
      show ((FinDist.pure [(0 : Fin 4)]).bind fun as =>
        (FinDist.pure (doorNext .start a as) : FinDist ℝ DoorSt)).expect _ = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
    show p .lock * (nextLaw doorModel doorModel.joint .start .lock).expect (doorW doorLater) +
      (p .keep * (nextLaw doorModel doorModel.joint .start .keep).expect (doorW doorLater) + 0) = _
    rw [e, e, add_zero, h1]
    show p .lock * doorW doorLater .locked + (1 - p .lock) * doorW doorLater .opened = _
    rw [door_low_locked, door_low_opened]
  · rw [List.map_congr_left fun g hg => by rw [door_cap_start hp hg], h1]
    norm_num
    ring

end SafeAgents.Constrained
