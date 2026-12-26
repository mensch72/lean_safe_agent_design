import Trial.Mind.VersionsCostTime

/-!
# The two counts can order two policies differently

An agent makes two moves.  After its first one it can come to the second one early, at time 1, or
late, at time 3.  What it perceives at the first move is the same both times; at the second one it
perceives something that it likes less if it comes late.  So there are two policies, `early` and
`late`.

* Counted by own moves, the predicted cost is 3 ln 2 for the early and 4 ln 2 for the late policy.
* Counted by time, with a factor 1/2 for each unit of time, it is 2 ln 2 for the early and
  (11/8) ln 2 for the late policy.

So by the present count the early policy costs less, and by the count by time the late one, which
puts the larger cost off (`counts_differ`).
-/

namespace SafeAgents

namespace Mind

namespace CostTime

namespace PutOff

/-- The states: the start, the second move come to early or late, and the end. -/
inductive St | start | early | late | done
  deriving DecidableEq

/-- One agent with two actions, "early" (`false`) and "late" (`true`). -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind _ := .player
  owner _ := ()
  menu _ _ := [false, true]

/-- The time that a state shows. -/
def time : St → ℕ
  | .start => 0
  | .early => 1
  | .late => 3
  | .done => 4

/-- Where an action leads.

* `y`: the state
* `a`: the action

The result is the next state. -/
def go (y : St) (a : Bool) : St :=
  match y, a with
  | .start, false => .early
  | .start, true => .late
  | _, _ => .done

/-- The model: each move takes the time between the two states. -/
noncomputable def world : EventGameForm sig St ℝ where
  info _ _ := ()
  pre
    | .done => FinDist.zero
    | x => FinDist.pure ((), x)
  land _ y a := FinDist.pure (go y a)
  hold m := WaitLaw.fixed ((time m.dst - time m.src : ℕ) : ℝ)
  wp _ _ := true
  rank
    | .start => 2
    | .early => 1
    | .late => 1
    | .done => 0

/-- What the agent perceives at a move: 0 at the first one, 1 at the second one if it is early, and
2 if it is late. -/
def see : Sensor sig St (Fin 3) := fun _ y _ _ =>
  match y with
  | .start => 0
  | .early => 1
  | _ => 2

/-- What the agent prefers to perceive: weights 1/2, 1/4 and 1/8. -/
noncomputable def pref : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 8]

/-- The policy that always takes one action.

* `a`: the action

The result is the policy; "early" for `false`, "late" for `true`. -/
noncomputable def rule (a : Bool) : StatePolicy sig St ℝ := fun _ _ => FinDist.pure a

/-- The first own move is at the start.

* `a`: the action of the policy

The result is the law of the first own move. -/
theorem draw_zero (a : Bool) :
    ownDrawLaw world (rule a) () 3 .start 0 = FinDist.pure ((), St.start) := by
  simp [ownDrawLaw, ownDrawList, EventGameForm.moveLaw, world, rule, FinDist.bind, FinDist.pure,
    FinDist.map, sig]

/-- The second own move is where the first one led.

* `a`: the action of the policy

The result is the law of the second own move. -/
theorem draw_one (a : Bool) :
    ownDrawLaw world (rule a) () 3 .start 1 = FinDist.pure ((), go .start a) := by
  change (ownDrawLaw world (rule a) () 3 .start 0).bind _ = _
  rw [draw_zero]
  cases a <;> simp [ownDrawList, EventGameForm.moveLaw, world, rule, FinDist.bind, FinDist.pure,
    FinDist.map, sig, go]

/-- The predicted cost of a move that is made for sure in one state.

* `a`: the action of the policy
* `y`: the state

The result is minus the logarithm of the weight of what is perceived there. -/
theorem predicted_pure (a : Bool) (y : St) :
    predicted world (rule a) see Real.log pref (FinDist.pure ((), y))
      = -Real.log (pref (see () y a (go y a))) := by
  have h1 : ownObs world see () y a = FinDist.pure (see () y a (go y a)) := by
    simp [ownObs, world, FinDist.map, FinDist.pure]
  have h2 : ∀ ω : Fin 3, (FinDist.pure ω : FinDist ℝ (Fin 3)).toFinsupp = Finsupp.single ω 1 :=
    fun ω => FinDist.expect_pure _ _
  have h3 : ((FinDist.pure ((), y) : FinDist ℝ (Unit × St)).bind fun p => (rule a p.1 p.2).bind
      fun a => ownObs world see p.1 p.2 a).toFinsupp = Finsupp.single (see () y a (go y a)) 1 := by
    rw [FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp, FinDist.expect_pure,
      rule, FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp,
      FinDist.expect_pure, h1, h2]
  rw [predicted, h3, FinDist.expect_pure, rule, FinDist.expect_pure, h1, h2, riskWith, entWith,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

/-- The own moves at a time.

* `a`: the action of the policy
* `t`: the time

The result is the list: the first move at time 0, and the second one at the time when it is made. -/
theorem drawsAt_eq (a : Bool) (t : ℕ) : drawsAt world (rule a) () 3 .start 2 time t
    = ⟨(if 0 = t then [(((), St.start), (1 : ℝ))] else [])
      ++ if time (go .start a) = t then [(((), go .start a), 1)] else []⟩ := by
  simp only [drawsAt, show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_nil,
    draw_zero, draw_one, List.append_nil, FinDist.filter, FinDist.pure]
  have h : ∀ y, List.filter (fun q : (Unit × St) × ℝ => decide (time q.1.2 = t)) [(((), y), 1)]
      = if time y = t then [(((), y), 1)] else [] := fun y => by
    by_cases h : time y = t <;> simp [h]
  exact congrArg FinDist.mk (congrArg₂ (· ++ ·) (h .start) (h (go .start a)))

/-- No move costs nothing.

* `a`: the action of the policy

The result is 0. -/
theorem predicted_nil (a : Bool) : predicted world (rule a) see Real.log pref ⟨[]⟩ = 0 := by
  simp [predicted, FinDist.bind, FinDist.toFinsupp, FinDist.expect, riskWith]

/-- Logarithms of the weights 1/2, 1/4 and 1/8. -/
theorem logs : Real.log (1 / 2) = -Real.log 2 ∧ Real.log (1 / 4) = -(2 * Real.log 2) ∧
    Real.log (1 / 8) = -(3 * Real.log 2) := by
  refine ⟨by rw [one_div, Real.log_inv], ?_, ?_⟩
  · rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  · rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num

/-- **Counted by own moves**, the predicted cost is 3 ln 2 for the early and 4 ln 2 for the late
policy. -/
theorem by_moves :
    classicalEFE world (rule false) see () Real.log pref 3 .start 2 = 3 * Real.log 2 ∧
      classicalEFE world (rule true) see () Real.log pref 3 .start 2 = 4 * Real.log 2 := by
  obtain ⟨h2, h4, h8⟩ := logs
  constructor <;>
  · rw [classicalEFE_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, draw_zero, draw_one,
      predicted_pure, predicted_pure]
    simp only [see, go, pref, Matrix.cons_val, h2, h4, h8]
    ring

/-- **Counted by time**, with a factor 1/2 for each unit of time, the predicted cost is 2 ln 2 for
the early and (11/8) ln 2 for the late policy. -/
theorem by_time :
    timeEFE world (rule false) see () Real.log pref 3 .start 2 time (1 / 2) 4 = 2 * Real.log 2 ∧
      timeEFE world (rule true) see () Real.log pref 3 .start 2 time (1 / 2) 4
        = 11 / 8 * Real.log 2 := by
  obtain ⟨h2, h4, h8⟩ := logs
  have h : ∀ (a : Bool) (t : ℕ) (d : FinDist ℝ (Unit × St)),
      (⟨(if 0 = t then [(((), St.start), (1 : ℝ))] else [])
        ++ if time (go .start a) = t then [(((), go .start a), 1)] else []⟩ : FinDist ℝ (Unit × St))
        = d → drawsAt world (rule a) () 3 .start 2 time t = d :=
    fun a t d hd => (drawsAt_eq a t).trans hd
  constructor
  · rw [timeEFE, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h false 0 (FinDist.pure ((), .start)) rfl,
      h false 1 (FinDist.pure ((), .early)) rfl, h false 2 ⟨[]⟩ rfl, h false 3 ⟨[]⟩ rfl,
      predicted_pure, predicted_pure, predicted_nil]
    simp only [see, pref, Matrix.cons_val, h2, h4]
    ring
  · rw [timeEFE, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h true 0 (FinDist.pure ((), .start)) rfl, h true 1 ⟨[]⟩ rfl,
      h true 2 ⟨[]⟩ rfl, h true 3 (FinDist.pure ((), .late)) rfl,
      predicted_pure, predicted_pure, predicted_nil]
    simp only [see, pref, Matrix.cons_val, h2, h8]
    ring

/-- **The two counts order the two policies differently**: counted by own moves the early policy
costs less, counted by time the late one does. -/
theorem counts_differ :
    classicalEFE world (rule false) see () Real.log pref 3 .start 2
        < classicalEFE world (rule true) see () Real.log pref 3 .start 2 ∧
      timeEFE world (rule true) see () Real.log pref 3 .start 2 time (1 / 2) 4
        < timeEFE world (rule false) see () Real.log pref 3 .start 2 time (1 / 2) 4 := by
  have h : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [by_moves.1, by_moves.2, by_time.1, by_time.2]
  constructor <;> linarith

end PutOff

end CostTime

end Mind

end SafeAgents
