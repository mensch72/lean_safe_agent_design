import Trial.Rules.VersionsHiddenCharge

/-!
# A corridor: with hidden lots the robot can promise 1/2, without them nothing

The robot and a person meet in a corridor. Each passes on one of two sides, and they bump into each
other if both take the same side. The harm is the bump.

* Without hidden lots the robot can promise nothing: the least chance of harm that it can guarantee
  is 1 (`corridor_worst`). It is so if the person sees which side the robot takes, and also if the
  robot takes one side for sure.
* If the robot draws lots and the person does not see the draw, it can promise 1/2
  (`corridor_hidden`).
* Each of the two actions alone is then charged with 1/2 (`corridor_rise`), while a fair draw is
  charged with 0 (`corridor_fair`).
* **`corridor_no_charge`**: here no charge that is fixed for each action does both: bound the chance
  of harm for every policy, and leave some lots without a charge. So with hidden lots a charge that
  does both belongs to the lots, not to the single action.

Definitions: `Meet`, `corridor`, `corridorCould`, `sideLaw`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax lmin_eq_iff lmax_eq_iff)

/-- **The states of the corridor**: before the two meet, after they have passed each other, and
after a bump. -/
inductive Meet
  /-- they have not met yet -/
  | ahead
  /-- they have passed each other -/
  | passed
  /-- they have bumped into each other -/
  | bumped
  deriving DecidableEq

/-- **The corridor**: the robot and one person take one of two sides at the same time. If both take
the same side, they bump into each other. Nothing else is asked of the robot.

The result is the data of the proposed rule for this play. -/
noncomputable def corridor : Proposal 1 Meet Bool Bool Unit Unit where
  model := {
    terminal := fun s => decide (s ≠ .ahead)
    robotMenu := fun _ => [true, false]
    humanMenu := fun _ _ => [true, false]
    trans := fun _ a as => FinDist.pure (if as = [a] then .bumped else .passed)
    rank := fun s => if s = .ahead then 1 else 0
    goals := fun _ => [()]
    target := fun _ _ => true
    cond := fun _ _ _ => FinDist.pure [true]
    joint := fun _ => FinDist.pure [true]
    weight := FinDist.pure .ahead }
  who := [0]
  belief := fun _ => FinDist.pure ()
  given := fun _ _ => FinDist.pure [true]
  gain := fun _ _ => 0
  discount := 1
  principal := 0
  goal := fun _ => ()
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := []
  harmful := fun s => decide (s = .bumped)

/-- What the person may do: take either side.

* the state is not read

The result is the list of the two joint actions. -/
def corridorCould (_ : Meet) : List (List Bool) := [[true], [false]]

/-- One side is a joint action.

* `s`: the state
* `x`: the side

The result is `JointAction`. -/
theorem corridor_joint (s : Meet) (x : Bool) :
    corridor.model.toRoundForm.JointAction s [x] :=
  ⟨rfl, le_rfl, fun _ a _ => by
    show a ∈ [true, false]
    cases a <;> decide⟩

/-- The law that takes one side for sure is a law on the joint actions.

* `s`: the state

The result is a conjunction. -/
theorem corridor_law (s : Meet) : (FinDist.pure [true] : FinDist ℝ (List Bool)).IsProb ∧
    ∀ as, (FinDist.pure [true] : FinDist ℝ (List Bool)).Charges as →
      corridor.model.toRoundForm.JointAction s as :=
  ⟨FinDist.isProb_pure _, fun as h => by
    obtain rfl : as = [true] := FinDist.Charges.of_pure h
    exact corridor_joint s true⟩

/-- **The data obey their laws.** -/
theorem corridor_ok : corridor.Ok where
  wf := {
    form := {
      robotMenu_ok := fun _ _ => by
        show [true, false] ≠ [] ∧ [true, false].Nodup
        decide
      humanMenu_ok := fun _ _ _ => by
        show [true, false] ≠ [] ∧ [true, false].Nodup
        decide
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs a _ as _ s' h => by
        obtain rfl : s' = if as = [a] then .bumped else .passed := FinDist.Charges.of_pure h
        obtain rfl : s = .ahead := by simpa [corridor] using hs
        show (if (if as = [a] then Meet.bumped else .passed) = .ahead then 1 else 0) < 1
        split_ifs <;> simp_all }
    goals_nodup := fun _ => List.nodup_singleton _
    cond_joint := fun _ _ _ s _ => corridor_law s
    joint_joint := fun s _ => corridor_law s
    coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
  nodup := List.nodup_singleton _
  ne_nil := List.cons_ne_nil _ _
  belief_prob := fun _ _ => FinDist.isProb_pure _
  given_joint := fun _ s _ => corridor_law s
  mixture := fun _ _ => by
    show (FinDist.pure [true] : FinDist ℝ (List Bool)).toFinsupp =
      ((FinDist.pure () : FinDist ℝ Unit).bind fun _ => FinDist.pure [true]).toFinsupp
    simp [FinDist.pure, FinDist.bind]
  goal_mem := fun _ _ => List.mem_singleton.2 rfl

/-- What the person may do obeys its laws. -/
theorem corridor_may : corridor.May corridorCould where
  ne_nil := fun _ _ => List.cons_ne_nil _ _
  joint := fun s _ as has => by
    rcases List.mem_cons.1 has with rfl | h
    · exact corridor_joint s true
    · obtain rfl := List.mem_singleton.1 h
      exact corridor_joint s false

/-- The mean after the two choices, for a number that is 1 after a bump and 0 after passing.

* `f`, `h1`, `h0`: the number, as a function of the state, with these two values
* `a`, `x`: the sides that the robot and the person take

The result is 1 if the sides are the same, else 0. -/
theorem corridor_mean {f : Meet → ℝ} (h1 : f .bumped = 1) (h0 : f .passed = 0) (a x : Bool) :
    (corridor.model.trans .ahead a [x]).expect f = if x = a then 1 else 0 := by
  show (FinDist.pure (if [x] = [a] then Meet.bumped else .passed) : FinDist ℝ Meet).expect f = _
  rw [FinDist.expect_pure]
  by_cases h : x = a
  · subst h
    simp [h1]
  · simp [h, h0]

/-- What the person may do is one side.

* `as`, `h`: an entry of the list (the first implicit)

The result is the side. -/
theorem corridor_one {as : List Bool} (h : as ∈ corridorCould .ahead) : ∃ x, as = [x] := by
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨_, rfl⟩
  · exact ⟨_, List.mem_singleton.1 h⟩

/-- At worst a bump follows each action.

* `f`, `h1`, `h0`: a number that is 1 after a bump and 0 after passing (the first implicit)
* `a`: the robot's side

The result is an equation. -/
theorem corridor_afterWorst {f : Meet → ℝ} (h1 : f .bumped = 1) (h0 : f .passed = 0) (a : Bool) :
    corridor.afterWorst corridorCould f .ahead a = 1 := by
  refine (lmax_eq_iff _ (List.cons_ne_nil _ _)).2 ⟨fun as has => ?_, [a], ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := corridor_one has
    rw [corridor_mean h1 h0]
    split_ifs <;> norm_num
  · show [a] ∈ [[true], [false]]
    cases a <;> decide
  · rw [corridor_mean h1 h0]
    exact ite_eq_left rfl

/-- **Without hidden lots the robot can promise nothing**: the least chance of harm that it can
guarantee is 1. -/
theorem corridor_worst : corridor.worstHarm corridorCould .ahead = 1 := by
  rw [Proposal.worstHarm_step corridor_ok corridor_may rfl]
  have h1 : corridor.worstHarm corridorCould .bumped = 1 := Proposal.worstHarm_end _ rfl
  have h0 : corridor.worstHarm corridorCould .passed = 0 := Proposal.worstHarm_end _ rfl
  have h := corridor_afterWorst h1 h0
  exact (lmin_eq_iff _ (List.cons_ne_nil _ _)).2 ⟨fun a _ => (h a).ge, true, List.mem_cons_self,
    h true⟩

/-! ### With hidden lots -/

/-- The fair law on the two sides is a law on the menu. -/
theorem fair_mem : (fun _ : Bool => (1 / 2 : ℝ)) ∈ lawsOn [true, false] :=
  ⟨fun _ => by positivity, fun a ha => absurd (by cases a <;> decide) ha, by norm_num⟩

/-- **The person takes each side with the probability 1/2.**

* the argument: a list of actions

The result is 1/2 for the two joint actions, else 0. -/
noncomputable def sideLaw (as : List Bool) : ℝ := if as ∈ [[true], [false]] then 1 / 2 else 0

/-- This is a law on what the person may do. -/
theorem sideLaw_mem : sideLaw ∈ lawsOn [[true], [false]] := by
  refine ⟨fun as => ?_, fun as has => ite_eq_right has, ?_⟩
  · unfold sideLaw
    split_ifs <;> positivity
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sideLaw]
    norm_num

/-- **With hidden lots the robot can promise 1/2.** -/
theorem corridor_hidden : corridor.hiddenHarm corridorCould .ahead = 1 / 2 := by
  rw [Proposal.hiddenHarm_step corridor_ok corridor_may rfl]
  have h1 : corridor.hiddenHarm corridorCould .bumped = 1 := Proposal.hiddenHarm_end _ rfl
  have h0 : corridor.hiddenHarm corridorCould .passed = 0 := Proposal.hiddenHarm_end _ rfl
  refine lotsValue_unique (List.cons_ne_nil _ _) fair_mem sideLaw_mem (fun as has => ?_)
    fun a _ => ?_
  · obtain ⟨x, rfl⟩ := corridor_one has
    rw [Steerability.expect_ofFn]
    simp only [corridor_mean h1 h0]
    cases x <;> norm_num
  · rw [Steerability.expect_ofFn]
    simp only [List.map_cons, List.map_nil, corridor_mean h1 h0, sideLaw]
    cases a <;> norm_num

/-- **Each action alone is charged with 1/2.**

* `π`: the policy, not read
* `a`: the action

The result is an equation. -/
theorem corridor_rise (π : Meet → FinDist ℝ Bool) (a : Bool) :
    corridor.hiddenRise corridorCould π .ahead a = 1 / 2 := by
  rw [Proposal.hiddenRise, corridor_hidden, corridor_afterWorst (Proposal.hiddenHarm_end _ rfl)
    (Proposal.hiddenHarm_end _ rfl)]
  norm_num

/-- **A fair draw is not charged.** -/
theorem corridor_fair :
    corridor.lotCharge corridorCould (fun _ => FinDist.ofFn [true, false] fun _ => 1 / 2) .ahead =
      0 := by
  have h1 : corridor.hiddenHarm corridorCould .bumped = 1 := Proposal.hiddenHarm_end _ rfl
  have h0 : corridor.hiddenHarm corridorCould .passed = 0 := Proposal.hiddenHarm_end _ rfl
  have h : ∀ x, ((FinDist.ofFn [true, false] fun _ => (1 / 2 : ℝ)).expect fun a =>
      (corridor.model.trans .ahead a [x]).expect (corridor.hiddenHarm corridorCould)) = 1 / 2 :=
    fun x => by
      rw [Steerability.expect_ofFn]
      simp only [corridor_mean h1 h0]
      cases x <;> norm_num
  rw [Proposal.lotCharge, corridor_hidden, sub_eq_zero]
  refine (lmax_eq_iff _ (List.cons_ne_nil _ _)).2 ⟨fun as has => ?_, [true], List.mem_cons_self,
    h true⟩
  obtain ⟨x, rfl⟩ := corridor_one has
  exact (h x).le

/-- **No charge that is fixed for each action does what the charge for the lots does.** If a charge
bounds the chance of harm for every policy and for everything that the person may do unseen, then
its mean is at least 1/2 for every policy, also for the fair draw that keeps the promise.

* `c`: the charge, for a state and an action
* `h`: whatever the robot and the person do, the chance of harm is at most the least one that can be
  promised plus the mean sum of the charges
* `π`, `hπ`: a policy (the first implicit)

The result is an inequality. -/
theorem corridor_no_charge (c : Meet → Bool → ℝ)
    (h : ∀ π, IsPolicy corridor.model.robotMenu π → ∀ ν : People Meet Bool Bool,
      corridor.Within corridorCould ν → Proposal.Unseen ν → corridor.harmIf ν π 1 [] .ahead ≤
        corridor.hiddenHarm corridorCould .ahead + corridor.sumIf c ν π 1 [] .ahead)
    {π : Meet → FinDist ℝ Bool} (hπ : IsPolicy corridor.model.robotMenu π) :
    1 / 2 ≤ (π .ahead).expect (c .ahead) := by
  have mem : ∀ a : Bool, a ∈ [true, false] := fun a => by cases a <;> decide
  refine le_expect_of_charged ((hπ .ahead).2 (List.cons_ne_nil _ _)) fun a _ => ?_
  have h2 := h (fun _ => FinDist.pure a) (fun _ => ⟨fun b _ => mem b, fun _ =>
    FinDist.isProb_pure _⟩) (fun _ _ _ => FinDist.pure [a]) (fun _ _ _ _ _ =>
      ⟨FinDist.isProb_pure _, fun as has => by
        obtain rfl : as = [a] := FinDist.Charges.of_pure has
        show [a] ∈ [[true], [false]]
        cases a <;> decide⟩) (fun _ _ _ _ => rfl)
  have e1 : corridor.harmIf (fun _ _ _ => FinDist.pure [a]) (fun _ => FinDist.pure a) 1 []
      .ahead = 1 := by
    show (FinDist.pure a : FinDist ℝ Bool).expect (fun a' => (FinDist.pure [a] :
      FinDist ℝ (List Bool)).expect fun as => (corridor.model.trans .ahead a' as).expect
        (corridor.harmIf (fun _ _ _ => FinDist.pure [a]) (fun _ => FinDist.pure a) 0
          [(.ahead, a')])) = 1
    rw [FinDist.expect_pure, FinDist.expect_pure]
    exact (corridor_mean (f := corridor.harmIf (fun _ _ _ => FinDist.pure [a])
      (fun _ => FinDist.pure a) 0 [(.ahead, a)]) rfl rfl a a).trans (ite_eq_left rfl)
  have e2 : corridor.sumIf c (fun _ _ _ => FinDist.pure [a]) (fun _ => FinDist.pure a) 1 []
      .ahead = c .ahead a := by
    show (FinDist.pure a : FinDist ℝ Bool).expect (fun a' => c .ahead a' + (FinDist.pure [a] :
      FinDist ℝ (List Bool)).expect fun as => (corridor.model.trans .ahead a' as).expect
        fun _ => (0 : ℝ)) = c .ahead a
    rw [FinDist.expect_pure, FinDist.expect_pure]
    show c .ahead a + (FinDist.pure _ : FinDist ℝ Meet).expect (fun _ => (0 : ℝ)) = c .ahead a
    rw [FinDist.expect_pure, add_zero]
  rw [e1, e2, corridor_hidden] at h2
  linarith

end SafeAgents.Constrained
