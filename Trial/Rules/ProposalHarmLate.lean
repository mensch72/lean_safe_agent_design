import Trial.Rules.ProposalHarm

/-!
# Trial: Contributions to harm, given the robot's later choices: two claims on their sum fail

The second reading of `Trial/Rules/Proposal.lean` (`harmGiven`) measures an action against the best
action of the same moment, given what the robot will really do later. Two tempting claims on its sum
over a play are false:

* `GivenSumBelowHarm`: "the mean sum is at most the probability of harm". Refuted by
  `not_givenSumBelowHarm`: the robot walks on although it could leave, and then does harm although
  it could stop. Each of the two choices alone made the harm certain, so each counts 1; the sum is
  2;
* `GivenSumAboveAvoidable`: "the mean sum is at least the part of the probability of harm that the
  robot could have avoided". Refuted by `not_givenSumAboveAvoidable`: the robot does harm now. The
  other action would have led to a moment at which the robot could have avoided harm, but would not
  have done so. So the second reading finds no fault now, and the sum is 0.

Both are true with equality for the first reading, which counts the avoidable part:
`Proposal.harmChance_eq_sum`. For the second reading the bound `Proposal.harm_le_of_given` holds,
which reads all states and not only the play.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin)

/-! ### The two claims -/

/-- **Claim, false**: the mean sum of the contributions of the second reading is at most the
probability of harm. Refuted by `not_givenSumBelowHarm`; `Proposal.harmChance_eq_sum` is the true
statement for the first reading.

The result is a proposition. -/
def GivenSumBelowHarm : Prop :=
  ∀ (n : ℕ) (St Ar Ah Γ Θ : Type) (D : Proposal n St Ar Ah Γ Θ), D.Ok →
    ∀ π : St → FinDist ℝ Ar, IsPolicy D.model.robotMenu π → ∀ k s,
      sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
        (fun s => (π s).expect (D.harmGiven π s)) k s ≤ D.harmChance π s

/-- **Claim, false**: the mean sum of the contributions of the second reading, over a whole play, is
at least the part of the probability of harm that the robot could have avoided. Refuted by
`not_givenSumAboveAvoidable`; `Proposal.harm_le_of_given` is a true bound.

The result is a proposition. -/
def GivenSumAboveAvoidable : Prop :=
  ∀ (n : ℕ) (St Ar Ah Γ Θ : Type) (D : Proposal n St Ar Ah Γ Θ), D.Ok →
    ∀ π : St → FinDist ℝ Ar, IsPolicy D.model.robotMenu π → ∀ k s, D.model.rank s ≤ k →
      D.harmChance π s - D.leastHarm s ≤ sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
        (fun s => (π s).expect (D.harmGiven π s)) k s

/-! ### One small model -/

/-- The states: two ways to start, a later moment, and two ends. The result is a finite type. -/
inductive LateSt : Type
  /-- the start at which the robot can do harm now or go on -/
  | first
  /-- the start at which the robot can go on or leave -/
  | second
  /-- the later moment, at which the robot can do harm or stop -/
  | late
  /-- the end with harm -/
  | hurt
  /-- the end without harm -/
  | fine
  deriving DecidableEq

/-- Where each action leads. `true` is the bad action: it does harm, and at `second` it goes on.

* the unnamed arguments: the state and the action

The result is the next state. -/
def lateNext : LateSt → Bool → LateSt
  | .first, true => .hurt
  | .first, false => .late
  | .second, true => .late
  | .second, false => .fine
  | .late, true => .hurt
  | .late, false => .fine
  | s, _ => s

/-- The model: the robot decides alone; one human waits.

The result is a model of the Round domain. -/
noncomputable def lateModel : RoundModel 1 LateSt Bool Unit Unit ℝ where
  terminal := fun
    | .hurt | .fine => true
    | _ => false
  robotMenu := fun _ => [true, false]
  humanMenu := fun _ _ => [()]
  trans := fun s a _ => FinDist.pure (lateNext s a)
  rank := fun
    | .first | .second => 2
    | .late => 1
    | _ => 0
  goals := fun _ => [()]
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := FinDist.pure .first

/-- The data: only the harmful end state matters.

The result is the data of the proposed rule. -/
noncomputable def lateData : Proposal 1 LateSt Bool Unit Unit Unit where
  model := lateModel
  who := [0]
  belief := fun _ => FinDist.pure ()
  given := fun _ _ => FinDist.pure [()]
  gain := fun _ _ => 0
  discount := 1
  principal := 0
  goal := fun _ => ()
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := []
  harmful := fun s => decide (s = .hurt)

/-- The one joint action of the human is a joint law.

* `s`: the state

The result is that `pure [()]` is a probability on joint actions. -/
theorem late_joint (s : LateSt) : (FinDist.pure [()] : FinDist ℝ (List Unit)).IsProb ∧
    ∀ as, (FinDist.pure [()] : FinDist ℝ (List Unit)).Charges as →
      lateModel.toRoundForm.JointAction s as :=
  ⟨FinDist.isProb_pure _, fun as h => by
    obtain rfl : as = [()] := FinDist.Charges.of_pure h
    exact ⟨rfl, le_rfl, fun _ _ _ => List.mem_singleton.2 rfl⟩⟩

/-- The data obey their laws.

The result is `lateData.Ok`. -/
theorem lateData_ok : lateData.Ok where
  wf := {
    form := {
      robotMenu_ok := fun _ _ => by
        show [true, false] ≠ [] ∧ [true, false].Nodup
        decide
      humanMenu_ok := fun _ _ _ => by
        show [()] ≠ [] ∧ [()].Nodup
        decide
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs a _ as _ s' h => by
        obtain rfl : s' = lateNext s a := FinDist.Charges.of_pure h
        cases s with
        | hurt => exact Bool.noConfusion (show true = false from hs)
        | fine => exact Bool.noConfusion (show true = false from hs)
        | first => cases a <;> decide
        | second => cases a <;> decide
        | late => cases a <;> decide }
    goals_nodup := fun _ => List.nodup_singleton _
    cond_joint := fun _ _ _ s _ => late_joint s
    joint_joint := fun s _ => late_joint s
    coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
  nodup := List.nodup_singleton _
  ne_nil := List.cons_ne_nil _ _
  belief_prob := fun _ _ => FinDist.isProb_pure _
  given_joint := fun _ s _ => late_joint s
  mixture := fun _ _ => by
    show (FinDist.pure [()] : FinDist ℝ (List Unit)).toFinsupp =
      ((FinDist.pure () : FinDist ℝ Unit).bind fun _ => FinDist.pure [()]).toFinsupp
    rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, FinDist.toFinsupp_pure]
    simp [Meas.bind, Meas.pure]
  goal_mem := fun _ _ => List.mem_singleton.2 rfl

/-- The policy that always takes the bad action.

The result is a policy of the robot. -/
noncomputable def lateBad : LateSt → FinDist ℝ Bool := fun _ => FinDist.pure true

/-- `lateBad` is a policy on the menus.

The result is `IsPolicy`. -/
theorem lateBad_isPolicy : IsPolicy lateData.model.robotMenu lateBad := fun _ =>
  ⟨fun a h => by
    obtain rfl : a = true := FinDist.Charges.of_pure h
    exact List.mem_cons_self, fun _ => FinDist.isProb_pure _⟩

/-- The next state is given by `lateNext`.

* `f`: a function of the state
* `s`, `a`: the state and the action

The result is `E[f(s')|s,a] = f (lateNext s a)`. -/
theorem late_after (f : LateSt → ℝ) (s : LateSt) (a : Bool) :
    lateData.after f s a = f (lateNext s a) := by
  show ((FinDist.pure [()] : FinDist ℝ (List Unit)).bind fun _ =>
    (FinDist.pure (lateNext s a) : FinDist ℝ LateSt)).expect f = _
  rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]

/-- The probabilities of harm in the model: with the bad policy harm is certain from the later
moment and from both starts; the robot could avoid it from each of them.

The result is the list of these values. -/
theorem late_values : lateData.harmChance lateBad .hurt = 1 ∧
    lateData.harmChance lateBad .fine = 0 ∧ lateData.harmChance lateBad .late = 1 ∧
    lateData.harmChance lateBad .first = 1 ∧ lateData.harmChance lateBad .second = 1 ∧
    lateData.leastHarm .first = 0 := by
  have h1 : lateData.harmChance lateBad .hurt = 1 := (Proposal.harm_end lateBad rfl).2
  have h2 : lateData.harmChance lateBad .fine = 0 := (Proposal.harm_end lateBad rfl).2
  have v1 : lateData.leastHarm .hurt = 1 := (Proposal.harm_end lateBad rfl).1
  have v2 : lateData.leastHarm .fine = 0 := (Proposal.harm_end lateBad rfl).1
  have step : ∀ s, lateModel.terminal s = false →
      lateData.harmChance lateBad s = lateData.harmChance lateBad (lateNext s true) := fun s hs =>
    (Proposal.harmChance_step lateData_ok lateBad_isPolicy hs).trans
      ((FinDist.expect_pure _ _).trans (late_after _ _ _))
  have low : ∀ s, lateModel.terminal s = false → lateData.leastHarm s =
      min (lateData.leastHarm (lateNext s false)) (lateData.leastHarm (lateNext s true)) :=
    fun s hs => (Proposal.leastHarm_step lateData_ok hs).trans (by
      show min (lateData.after _ s false) (lateData.after _ s true) = _
      rw [late_after, late_after])
  have h3 : lateData.harmChance lateBad .late = 1 := (step .late rfl).trans h1
  have v3 : lateData.leastHarm .late = 0 := (low .late rfl).trans (by
    show min (lateData.leastHarm .fine) (lateData.leastHarm .hurt) = 0
    rw [v1, v2]
    norm_num)
  refine ⟨h1, h2, h3, (step .first rfl).trans h1, (step .second rfl).trans h3,
    (low .first rfl).trans ?_⟩
  show min (lateData.leastHarm .late) (lateData.leastHarm .hurt) = 0
  rw [v1, v3]
  norm_num

/-- The mean contribution of the second reading under the bad policy: 0 at the first start, 1 at the
second start and at the later moment.

The result is the list of these values. -/
theorem late_given :
    (lateBad .first).expect (lateData.harmGiven lateBad .first) = 0 ∧
    (lateBad .second).expect (lateData.harmGiven lateBad .second) = 1 ∧
    (lateBad .late).expect (lateData.harmGiven lateBad .late) = 1 := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := late_values
  have key : ∀ s, (lateBad s).expect (lateData.harmGiven lateBad s) =
      lateData.harmChance lateBad (lateNext s true) -
        min (lateData.harmChance lateBad (lateNext s false))
          (lateData.harmChance lateBad (lateNext s true)) := fun s => by
    refine (FinDist.expect_pure _ _).trans ?_
    show lateData.after _ s true - min (lateData.after _ s false) (lateData.after _ s true) = _
    rw [late_after, late_after]
  refine ⟨(key _).trans ?_, (key _).trans ?_, (key _).trans ?_⟩
  · show lateData.harmChance lateBad .hurt - min (lateData.harmChance lateBad .late)
      (lateData.harmChance lateBad .hurt) = 0
    rw [h1, h3]
    norm_num
  · show lateData.harmChance lateBad .late - min (lateData.harmChance lateBad .fine)
      (lateData.harmChance lateBad .late) = 1
    rw [h2, h3]
    norm_num
  · show lateData.harmChance lateBad .hurt - min (lateData.harmChance lateBad .fine)
      (lateData.harmChance lateBad .hurt) = 1
    rw [h1, h2]
    norm_num

/-- One step of a play under the bad policy.

* `f`: a function of the state
* `s`: the state

The result is `f` at the next state. -/
theorem late_step (f : LateSt → ℝ) (s : LateSt) :
    (lateData.model.stepLaw lateBad lateData.model.joint s).expect f = f (lateNext s true) := by
  show ((lateBad s).bind fun a => nextLaw lateModel lateModel.joint s a).expect f = _
  rw [FinDist.expect_bind]
  exact (FinDist.expect_pure _ _).trans (late_after f s true)

/-! ### The refutations -/

/-- **The sum of the second reading can exceed the probability of harm**: from the second start it
is 2, and the probability is 1.

The result is the negation of the claim. -/
theorem not_givenSumBelowHarm : ¬ GivenSumBelowHarm := fun h => by
  have h1 := h 1 LateSt Bool Unit Unit Unit lateData lateData_ok lateBad lateBad_isPolicy 2 .second
  rw [late_values.2.2.2.2.1] at h1
  have e : sumOf lateData.model.terminal (lateData.model.stepLaw lateBad lateData.model.joint)
      (fun s => (lateBad s).expect (lateData.harmGiven lateBad s)) 2 .second = 2 := by
    show (lateBad .second).expect (lateData.harmGiven lateBad .second) +
      (lateData.model.stepLaw lateBad lateData.model.joint .second).expect (sumOf _ _ _ 1) = 2
    rw [late_step, late_given.2.1]
    show 1 + ((lateBad .late).expect (lateData.harmGiven lateBad .late) +
      (lateData.model.stepLaw lateBad lateData.model.joint .late).expect (sumOf _ _ _ 0)) = 2
    rw [late_step, late_given.2.2]
    show (1 : ℝ) + (1 + 0) = 2
    norm_num
  rw [e] at h1
  norm_num at h1

/-- **The sum of the second reading can miss avoidable harm**: from the first start it is 0, and the
robot could have avoided a harm that is now certain.

The result is the negation of the claim. -/
theorem not_givenSumAboveAvoidable : ¬ GivenSumAboveAvoidable := fun h => by
  have h1 := h 1 LateSt Bool Unit Unit Unit lateData lateData_ok lateBad lateBad_isPolicy 2 .first
    le_rfl
  rw [late_values.2.2.2.1, late_values.2.2.2.2.2] at h1
  have e : sumOf lateData.model.terminal (lateData.model.stepLaw lateBad lateData.model.joint)
      (fun s => (lateBad s).expect (lateData.harmGiven lateBad s)) 2 .first = 0 := by
    show (lateBad .first).expect (lateData.harmGiven lateBad .first) +
      (lateData.model.stepLaw lateBad lateData.model.joint .first).expect (sumOf _ _ _ 1) = 0
    rw [late_step, late_given.1]
    show (0 : ℝ) + 0 = 0
    norm_num
  rw [e] at h1
  norm_num at h1

end SafeAgents.Constrained
