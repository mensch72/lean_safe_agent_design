import Trial.Rules.RefAxiomsDecline
import Trial.Rules.ReferenceIdle

/-!
# Trial: Example model: the robot leaves 1, 3 or 4 places open, with the paper's metric

A model of the Round domain in which the robot chooses once among three actions with three
different levels of long-term power; it is used in `Trial/Rules/RefAxiomsGateStays.lean`. The robot
sets a gate: 1, 3 or 4 places stay open. Then the one human walks to one of the open places, and
the world ends there. The goals of the human are the four places and "still under way".

The metric is the paper's one with `γ_h = 4/5`, `ζ = ξ = 2`, `γ_r = 1/2`, `η = ρ = 1` (`gateLP`).

* `gateModel_wf`: the model lies in the Round domain;
* `gate_cap_room`, `gate_cap_start`: the capabilities;
* `gateV_room`, **`gateV_start`**: `2^(−L)` behind the gate, and at the start as a function of the
  probabilities of the three actions.

**Status**: proved with the standard axioms only; no `sorry`. New definitions, an example:
`GateSt`, `gateOpen`, `gateReach`, `gateNext`, `gateModel`, `gateLater`, `gateLP`, `gateV`,
`gateSum`, `gateStart`.
-/

namespace SafeAgents.Constrained

/-! ### The model -/

/-- The states of the model of the gate. -/
inductive GateSt : Type
  /-- the robot sets the gate -/
  | start
  /-- behind the gate
  * `a`: its position, the robot's action -/
  | room (a : Fin 3)
  /-- the human is at a place; the world ends there
  * `i`: the place -/
  | place (i : Fin 4)
  deriving DecidableEq

/-- The last open place in each position of the gate: 1, 3 or 4 places are open. The argument is
the position; the result is the number of the last open place. -/
def gateOpen : Fin 3 → Fin 4 := ![0, 2, 3]

/-- The place that the human reaches.

* `a`: the position of the gate
* `i`: the place that the human walks to

The result is this place if it is open, and otherwise the place 0. -/
def gateReach (a : Fin 3) (i : Fin 4) : Fin 4 := if i ≤ gateOpen a then i else 0

/-- The next state. The arguments are the state, the robot's action, read at the start only, and
the list with the human's action, read behind the gate; the result is the next state. -/
def gateNext : GateSt → Fin 3 → List (Fin 4) → GateSt
  | .start, a, _ => .room a
  | .room b, _, as => .place (gateReach b (as.headD 0))
  | .place i, _, _ => .place i

/-- **The gate as a model of the Round domain**, with one human over the real numbers; see the
module docstring. Under a goal the human walks to it. Without a goal the human walks to the place
0; since the long-term power is the same at all places, the metric does not read this. It has no
parameters; the result is the model. -/
noncomputable def gateModel : RoundModel 1 GateSt (Fin 3) (Fin 4) (Option (Fin 4)) ℝ where
  terminal := fun
    | .place _ => true
    | _ => false
  robotMenu := fun _ => [0, 1, 2]
  humanMenu := fun _ _ => [0, 1, 2, 3]
  trans := fun s a as => FinDist.pure (gateNext s a as)
  rank := fun
    | .start => 2
    | .place _ => 0
    | _ => 1
  goals := fun _ => [none, some 0, some 1, some 2, some 3]
  target := fun g s => match s with
    | .place i => decide (g = some i)
    | _ => decide (g = none)
  cond := fun _ g _ => FinDist.pure [g.getD 0]
  joint := fun _ => FinDist.pure [0]
  weight := countingWeight [.start, .room 0, .room 1, .room 2, .place 0, .place 1, .place 2,
    .place 3]

/-- Every walk is a joint action.

* `s`, `j`: the state and the place

The result is `JointAction` for the list `[j]`. -/
theorem gate_jointAction (s : GateSt) (j : Fin 4) :
    gateModel.toRoundForm.JointAction s [j] := by
  refine ⟨rfl, le_rfl, fun i a ha => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (by decide : ∀ a : Fin 4, a ∈ [(0 : Fin 4), 1, 2, 3]) a

/-- The laws of the form of the gate. The result is `RoundForm.WF`. -/
theorem gateForm_wf : gateModel.toRoundForm.WF where
  robotMenu_ok := fun _ _ => by
    show [(0 : Fin 3), 1, 2] ≠ [] ∧ [(0 : Fin 3), 1, 2].Nodup
    decide
  humanMenu_ok := fun _ _ _ => by
    show [(0 : Fin 4), 1, 2, 3] ≠ [] ∧ [(0 : Fin 4), 1, 2, 3].Nodup
    decide
  trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
  rank_lt := fun s hs a _ as _ s' h => by
    obtain rfl : s' = gateNext s a as := FinDist.Charges.of_pure h
    cases s with
    | place i => exact Bool.noConfusion (show true = false from hs)
    | start => exact Nat.one_lt_two
    | room b => exact Nat.zero_lt_one

/-- **The model of the gate lies in the Round domain**, with coverage (G1). The result is the
laws of the model. -/
theorem gateModel_wf : gateModel.WF where
  form := gateForm_wf
  goals_nodup := fun _ => by
    show [none, some (0 : Fin 4), some 1, some 2, some 3].Nodup
    decide
  cond_joint := fun _ g _ s _ => by
    refine ⟨FinDist.isProb_pure _, fun as h => ?_⟩
    obtain rfl : as = [g.getD 0] := FinDist.Charges.of_pure h
    exact gate_jointAction s _
  joint_joint := fun s _ => by
    refine ⟨FinDist.isProb_pure _, fun as h => ?_⟩
    obtain rfl : as = [(0 : Fin 4)] := FinDist.Charges.of_pure h
    exact gate_jointAction s _
  coverage := fun _ s => by
    cases s with
    | place i =>
      refine ⟨some i, ?_, decide_eq_true rfl⟩
      show some i ∈ [none, some (0 : Fin 4), some 1, some 2, some 3]
      revert i
      decide
    | _ => exact ⟨none, List.mem_cons_self, rfl⟩

/-- The robot's policy at the later states, where its action has no effect. The argument is the
state; the result is a sure action. -/
noncomputable def gateLater : GateSt → FinDist ℝ (Fin 3) := fun _ => FinDist.pure 0

/-- That policy is admissible with the model. The result is `Adm`. -/
theorem gate_adm : Adm (roundDomain ℝ) gateModel gateLater :=
  ⟨gateModel_wf, fun _ => ⟨fun a h => by
    obtain rfl : a = 0 := FinDist.Charges.of_pure h
    exact List.mem_cons_self, fun _ => FinDist.isProb_pure _⟩⟩

/-! ### Capabilities -/

/-- At a place the capability is 1 for the goal to be there and 0 for all others.

* `g`, `hg`: a listed goal (implicit)
* `j`: the place

The result is that value. -/
theorem gate_cap_place {g : Option (Fin 4)} (hg : g ∈ gateModel.goals 0) (j : Fin 4) :
    (paperC (4 / 5)).val gateModel gateLater 0 g (.place j) = if g = some j then 1 else 0 := by
  by_cases h : g = some j
  · rw [ite_eq_left h]
    exact paperC_target gate_adm hg (decide_eq_true h)
  · rw [ite_eq_right h]
    exact paperC_terminal rfl (decide_eq_false h)

/-- **The capabilities behind the gate**: 4/5 for the open places and 0 for the closed ones.

* `g`, `hg`: a listed goal (implicit)
* `b`: the position of the gate

The result is that value, and 1 for "still under way". -/
theorem gate_cap_room {g : Option (Fin 4)} (hg : g ∈ gateModel.goals 0) (b : Fin 3) :
    (paperC (4 / 5)).val gateModel gateLater 0 g (.room b) =
      if g = none then 1 else if g.getD 0 ≤ gateOpen b then 4 / 5 else 0 := by
  cases g with
  | none => exact paperC_target gate_adm hg rfl
  | some j =>
    have h := paperC_step gate_adm (γ := 4 / 5) hg (s := .room b) rfl rfl
    rw [h]
    have e : ((FinDist.pure (0 : Fin 3)).bind fun a => (FinDist.pure [j]).bind fun as =>
        (FinDist.pure (gateNext (.room b) a as) : FinDist ℝ GateSt)).expect
          ((paperC (4 / 5)).val gateModel gateLater 0 (some j)) =
        if some j = some (gateReach b j) then 1 else 0 := by
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
        FinDist.expect_pure]
      exact gate_cap_place hg _
    refine (congrArg (fun z => 4 / 5 * z) e).trans ?_
    fin_cases b <;> fin_cases j <;> simp [gateReach, gateOpen]

/-- **The capabilities at the start**, for a choice of the robot there.

* `p`, `hp`: the probabilities of the robot's actions (implicit), a law on the menu
* `g`, `hg`: a listed goal (implicit)

The result is 1 for "still under way", and for a place 16/25 times the probability that the gate
leaves it open. -/
theorem gate_cap_start {p : Fin 3 → ℝ} (hp : p ∈ lawsOn (gateModel.robotMenu .start))
    {g : Option (Fin 4)} (hg : g ∈ gateModel.goals 0) :
    (paperC (4 / 5)).val gateModel (choiceAt gateModel gateLater .start p) 0 g .start =
      if g = none then 1 else if g = some 0 then 16 / 25 else
        if g = some 3 then 16 / 25 * p 2 else 16 / 25 * (p 1 + p 2) := by
  have hs : p 0 + (p 1 + (p 2 + 0)) = 1 := hp.2.2
  rw [paperC_choiceAt gate_adm (4 / 5) rfl hp hg]
  cases g with
  | none => rfl
  | some j =>
    have e : ∀ a, (nextLaw gateModel (gateModel.cond 0 (some j)) .start a).expect
          ((paperC (4 / 5)).val gateModel gateLater 0 (some j)) =
        (paperC (4 / 5)).val gateModel gateLater 0 (some j) (.room a) := by
      intro a
      show ((FinDist.pure [j]).bind fun as =>
        (FinDist.pure (gateNext .start a as) : FinDist ℝ GateSt)).expect _ = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
      rfl
    rw [ite_eq_right (show ¬ gateModel.target (some j) .start = true from Bool.false_ne_true)]
    show 4 / 5 * (p 0 * _ + (p 1 * _ + (p 2 * _ + 0))) = _
    rw [e, e, e, gate_cap_room hg, gate_cap_room hg, gate_cap_room hg]
    have h0 : p 0 = 1 - p 1 - p 2 := by linarith
    fin_cases j <;> norm_num [gateOpen, h0] <;> ring

/-! ### Long-term power -/

/-- The paper's metric with `γ_h = 4/5`, `ζ = ξ = 2`, `γ_r = 1/2` and `η = ρ = 1`. It has no
parameters; the result is a metric of long-term power. -/
noncomputable abbrev gateLP : RoundLPObject ℝ := paperLP (4 / 5) 2 2 (1 / 2) 1 1

/-- This metric fits decision points. The result is `LPFits gateLP`. -/
theorem gateLP_fits : LPFits gateLP := paperLP_fits (by norm_num) (by norm_num) 2 (by norm_num) 1

/-- The present term of the one human is one over the square of the sum of the squared
capabilities.

* `π`, `s`: the robot's policy and the state
* `X`, `hX`: that sum (implicit), positive
* `h`: `X` is the sum of the squared capabilities at `s`

The result is `2^(−P(s)) = (X²)⁻¹`. -/
theorem gate_present_term (π : GateSt → FinDist ℝ (Fin 3)) (s : GateSt) {X : ℝ} (hX : 0 < X)
    (h : ([none, some 0, some 1, some 2, some 3].map fun g =>
      (paperC (4 / 5)).val gateModel π 0 g s ^ (2 : ℝ)).sum = X) :
    (2 : ℝ) ^ (-(1 * (paperPP (4 / 5) 2 2).val gateModel π [0] s)) = (X ^ 2)⁻¹ := by
  have e : (paperPP (4 / 5) 2 2).val gateModel π [0] s =
      -Real.logb 2 ((2 : ℝ) ^ (-(2 * Real.logb 2 X)) + 0) := by
    rw [← h]
    rfl
  rw [e, add_zero, Real.logb_rpow two_pos (by norm_num), one_mul, neg_neg,
    Real.rpow_neg two_pos.le, mul_comm, Real.rpow_mul two_pos.le,
    Real.rpow_logb two_pos (by norm_num) hX, Real.rpow_two]

/-- The long-term power of this metric, as `2^(−L)`.

* `π`, `s`: the robot's policy and the state

The result is a positive number, large where long-term power is low. -/
noncomputable def gateV (π : GateSt → FinDist ℝ (Fin 3)) (s : GateSt) : ℝ :=
  (2 : ℝ) ^ (-(gateLP.val gateModel π [0] s))

/-- Long-term power read from its `2^(−L)`.

* `π`, `s`: the policy and the state

The result is `L = −log₂ (gateV π s)`. -/
theorem gateV_log (π : GateSt → FinDist ℝ (Fin 3)) (s : GateSt) :
    gateLP.val gateModel π [0] s = -Real.logb 2 (gateV π s) := by
  rw [gateV, Real.logb_rpow two_pos (by norm_num), neg_neg]

/-- At a place `2^(−L) = 1`.

* `j`: the place

The result is that equation for the policy `gateLater`. -/
theorem gateV_place (j : Fin 4) : gateV gateLater (.place j) = 1 := by
  have h := paperLP_low gate_adm (4 / 5) 2 2 (γr := 1 / 2) (by norm_num) 1 (who := [0])
    (List.nodup_singleton _) (List.cons_ne_nil _ _) (.place j)
  rw [ite_eq_left (show gateModel.terminal (.place j) = true from rfl), add_zero,
    gate_present_term gateLater (.place j) one_pos ?_] at h
  · exact h.trans (by norm_num)
  · have hc := fun g hg => gate_cap_place (g := g) hg j
    rw [List.map_congr_left fun g hg => by rw [hc g hg]]
    fin_cases j <;> norm_num

/-- `2^(−L)` behind the gate: `(25/41)² + 1/2`, `(25/73)² + 1/2` or `(25/89)² + 1/2`. The argument
is the position of the gate; the result is that number. -/
noncomputable def gateSum : Fin 3 → ℝ :=
  ![625 / 1681 + 1 / 2, 625 / 5329 + 1 / 2, 625 / 7921 + 1 / 2]

/-- **Behind the gate** `2^(−L)` is `gateSum`.

* `b`: the position of the gate

The result is that equation for the policy `gateLater`. -/
theorem gateV_room (b : Fin 3) : gateV gateLater (.room b) = gateSum b := by
  have key : ∀ X : ℝ, 0 < X → ([none, some 0, some 1, some 2, some 3].map fun g =>
      (paperC (4 / 5)).val gateModel gateLater 0 g (.room b) ^ (2 : ℝ)).sum = X →
      gateV gateLater (.room b) = (X ^ 2)⁻¹ + 1 / 2 := by
    intro X hX h
    have h1 := paperLP_low gate_adm (4 / 5) 2 2 (γr := 1 / 2) (by norm_num) 1 (who := [0])
      (List.nodup_singleton _) (List.cons_ne_nil _ _) (.room b)
    rw [ite_eq_right (show ¬ gateModel.terminal (.room b) = true from Bool.false_ne_true),
      gate_present_term _ _ hX h] at h1
    refine h1.trans ?_
    have e : ((gateModel.stepLaw gateLater gateModel.joint (.room b)).expect fun s' =>
        (2 : ℝ) ^ (-(gateLP.val gateModel gateLater [0] s'))) = 1 := by
      show ((FinDist.pure (0 : Fin 3)).bind fun a => (FinDist.pure [(0 : Fin 4)]).bind fun as =>
        (FinDist.pure (gateNext (.room b) a as) : FinDist ℝ GateSt)).expect _ = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
        FinDist.expect_pure]
      exact gateV_place _
    exact congrArg (fun z => (X ^ 2)⁻¹ + z) ((congrArg (fun z => 1 / 2 * z) e).trans (mul_one _))
  have hc : ([none, some 0, some 1, some 2, some 3].map fun g =>
      (paperC (4 / 5)).val gateModel gateLater 0 g (.room b) ^ (2 : ℝ)) =
      [none, some 0, some 1, some 2, some 3].map fun g : Option (Fin 4) =>
        (if g = none then (1 : ℝ) else if g.getD 0 ≤ gateOpen b then 4 / 5 else 0) ^ (2 : ℝ) :=
    List.map_congr_left fun g hg => by rw [gate_cap_room hg]
  rw [hc] at key
  fin_cases b
  · rw [key (41 / 25) (by norm_num) (by norm_num [gateOpen])]
    norm_num [gateSum]
  · rw [key (73 / 25) (by norm_num) (by norm_num [gateOpen])]
    norm_num [gateSum]
  · rw [key (89 / 25) (by norm_num) (by norm_num [gateOpen])]
    norm_num [gateSum]

/-- `2^(−L)` at the start as a function of the probabilities of the robot's three actions.

* `p`: these probabilities

The result is the present term plus half the mean of the three later numbers. -/
noncomputable def gateStart (p : Fin 3 → ℝ) : ℝ :=
  ((1 + 256 / 625 * (1 + 2 * (p 1 + p 2) ^ 2 + p 2 ^ 2)) ^ 2)⁻¹ +
    1 / 2 * (p 0 * gateSum 0 + p 1 * gateSum 1 + p 2 * gateSum 2)

/-- **At the start** `2^(−L)` is `gateStart` of the probabilities of the robot's actions.

* `p`, `hp`: these probabilities (implicit), a law on the menu

The result is that equation for the policy that chooses at the start with `p`. -/
theorem gateV_start {p : Fin 3 → ℝ} (hp : p ∈ lawsOn (gateModel.robotMenu .start)) :
    gateV (choiceAt gateModel gateLater .start p) .start = gateStart p := by
  have hX : 0 < 1 + 256 / 625 * (1 + 2 * (p 1 + p 2) ^ 2 + p 2 ^ 2) := by positivity
  have h := paper_low gate_adm (4 / 5) 2 2 (γr := 1 / 2) (by norm_num) 1 (who := [0])
    (List.nodup_singleton _) (List.cons_ne_nil _ _) (s := .start) rfl hp
  rw [gate_present_term _ .start hX ?_] at h
  · refine h.trans (congrArg _ (congrArg _ ?_))
    have e : ∀ a, (nextLaw gateModel gateModel.joint .start a).expect (gateV gateLater) =
        gateSum a := fun a => by
      show ((FinDist.pure [(0 : Fin 4)]).bind fun as =>
        (FinDist.pure (gateNext .start a as) : FinDist ℝ GateSt)).expect _ = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
      exact gateV_room a
    show p 0 * (nextLaw gateModel gateModel.joint .start 0).expect (gateV gateLater) +
      (p 1 * (nextLaw gateModel gateModel.joint .start 1).expect (gateV gateLater) +
        (p 2 * (nextLaw gateModel gateModel.joint .start 2).expect (gateV gateLater) + 0)) = _
    rw [e, e, e]
    ring
  · rw [List.map_congr_left fun g hg => by rw [gate_cap_start hp hg]]
    norm_num
    ring

end SafeAgents.Constrained
