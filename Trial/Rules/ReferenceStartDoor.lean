import Trial.Rules.ConstrainedExclusion
import Trial.Rules.ReferenceIdle
import Trial.Rules.ReferenceRoundDoorThree
import Trial.Rules.ReferenceStartExist

/-!
# The versions in the whole model of the door (trial)

`doorModel` (`Trial/Rules/ReferenceRoundDoor.lean`) is a finite model of the Round domain in which
the robot's action matters at one state only: at the start it locks a door or keeps it open. There
the start version of the reference and the own version are the same equation.

* `door_startRef_iff`: a number `x` belongs to a solution of `startRef` exactly if it solves the own
  equation at the door;
* **`startRef_three`**: so `startRef` has at least three solutions in this model, with locking at 98
  % or more in one and at 2 % or less in another; **`whole_own_three`**: the own version is followed
  by at least three behaviours of the whole model;
* verdicts on `startRef` in whole models: not determined, (K2), by `startRef_three`;
  `startRef_not_K3`: the assistance values at the start move the reference; `startRef_not_K4`: the
  reference is not the long-term power at later states; **`startRef_reads_start`**: the choice at a
  later state changes when only the assistance values at the start change, although the later state
  and everything after it stay the same, (K5).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

/-! ### The situation -/

/-- The paper's metric with the parameters of the example. It has no parameters; the result is a
metric of long-term power. -/
noncomputable abbrev doorLP : RoundLPObject ℝ := paperLP (4 / 5) 2 1 (1 / 2) 1 1

/-- The metric of the example fits decision points. The result is `LPFits doorLP`. -/
theorem doorLP_fits : LPFits doorLP := paperLP_fits (by norm_num) (by norm_num) 1 (by norm_num) 1

/-- The metric of the example is continuous in the policy. The result is `LPCont doorLP`. -/
theorem doorLP_cont : LPCont doorLP := paperLP_cont (by norm_num) (by norm_num) 1 (by norm_num) 1

/-- **The door as a situation of a whole model**, with constant assistance values.

* `q`: the assistance value of each action at each state

The result is the situation; the levels of the states are 0. -/
noncomputable def doorWhole (q : DoorSt → DoorAct → ℝ) :
    Whole 1 DoorSt DoorAct (Fin 4) (Option (Fin 4)) where
  model := doorModel
  who := [0]
  assist := fun _ => q
  level := fun _ => 0

/-- The situation of the door meets its laws.

* `q`: the assistance values

The result is `Whole.Ok`. -/
theorem doorWhole_ok (q : DoorSt → DoorAct → ℝ) : (doorWhole q).Ok :=
  ⟨doorModel_wf, List.nodup_singleton _, List.cons_ne_nil _ _, fun _ _ _ _ => rfl⟩

/-- After the start the robot's action has no effect.

* `s`: a state other than the start
* `hs`: it is not the start

The result is `Idle doorModel s`. -/
theorem door_idle {s : DoorSt} (hs : s ≠ .start) : Idle doorModel s := fun a _ a' _ => by
  cases s with
  | start => exact absurd rfl hs
  | locked => rfl
  | opened => rfl
  | place i => rfl

/-- No state has a rank above that of the start.

* `s`: a state

The result is `¬ rank start < rank s`. -/
theorem door_top (s : DoorSt) : ¬ doorModel.rank .start < doorModel.rank s := by
  cases s <;> simp [doorModel]

/-- The long-term power after the start does not depend on the robot's policy.

* `π`: a policy, admissible with the model
* `hπ`: that hypothesis
* `s`: a state of a lower rank than the start
* `hs`: that hypothesis

The result is the value under the policy `doorLater`. -/
theorem door_later {π : DoorSt → FinDist ℝ DoorAct} (hπ : Adm (roundDomain ℝ) doorModel π)
    {s : DoorSt} (hs : doorModel.rank s < doorModel.rank .start) :
    doorLP.val doorModel π [0] s = doorLP.val doorModel doorLater [0] s :=
  paperLP_agree hπ door_adm _ _ _ (by norm_num) _ (List.nodup_singleton _) (List.cons_ne_nil _ _) s
    fun s' hs' _ => Or.inr (door_idle fun e => by
      subst e
      exact door_top s (hs'.elim id fun e => absurd hs (by rw [← e]; exact lt_irrefl _)))

/-- The choice point at the door in the whole model is the one of the example at one state.

* `q`: the assistance values at each state
* `v`: a level, the same for all states
* `p`: a behaviour
* `hp`: `p` is a behaviour

The result is that the two are the same for a rule. -/
theorem door_point (q : DoorSt → DoorAct → ℝ) (v : ℝ) {p : DoorSt → DoorAct → ℝ}
    (hp : (doorWhole q).Behaviour p) :
    ({ doorRound with assist := q .start, level := v } : ChoicePoint DoorAct).Same
      (((doorWhole q).withLevel fun _ => v).point doorLP p .start) := by
  have hA : Adm (roundDomain ℝ) doorModel ((doorWhole q).policy p) :=
    Whole.policy_adm (W := doorWhole q) doorModel_wf hp
  refine ⟨rfl, fun a ha => ?_, fun _ _ => rfl, fun x hx => ?_, rfl⟩
  · exact FinDist.expect_congr _ _ _ fun y hy hy0 => door_later hA
      (nextLaw_rank_lt doorModel_wf doorModel_wf.joint_joint rfl ha ⟨y.2, hy, hy0⟩)
  · refine paperLP_agree (choiceAt_adm hA .start hx) (choiceAt_adm door_adm .start hx) _ _ _
      (by norm_num) _ (List.nodup_singleton _) (List.cons_ne_nil _ _) _ fun s' _ _ => ?_
    by_cases h : s' = .start
    · subst h
      have e : ∀ π, choiceAt doorModel π .start x .start =
          FinDist.ofFn (doorModel.robotMenu .start) x := fun π => Function.update_self _ _ _
      exact Or.inl ((e _).trans (e _).symm)
    · exact Or.inr (door_idle h)

/-- The choice point of the example with other assistance values and another level meets
`ChoicePoint.Ok`.

* `q`, `v`: the assistance values and the level

The result is `ChoicePoint.Ok`. -/
theorem door_ok (q : DoorAct → ℝ) (v : ℝ) :
    ({ doorRound with assist := q, level := v } : ChoicePoint DoorAct).Ok :=
  ⟨doorRound_ok.ne_nil, doorRound_ok.nodup, doorRound_ok.cont⟩

/-! ### The start version is the own equation at the door -/

/-- In a solution of `startRef` the choice at the door is the law of the family there.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `q`: the assistance values
* `p`, `x`: a solution
* `h`: that hypothesis

The result is that law, at the choice point of the example. -/
theorem door_start_law {P : Par} (hP : P.Ok) {q : DoorSt → DoorAct → ℝ} {p : DoorSt → DoorAct → ℝ}
    {x : ℝ} (h : startRef P doorLP (doorWhole q) .start p x) :
    p .start = P.law { doorRound with assist := q .start } x :=
  (startRef_state h (s := .start) rfl).2.trans (law_same hP.beta_pos (door_point q x h.1.1) x)

/-- **At the door the start version of the reference is the own equation.**

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `q`: the assistance values
* `x`: the reference

The result is the equivalence: `x` belongs to a solution in the whole model exactly if it solves the
own equation at the choice point of the example. -/
theorem door_startRef_iff {P : Par} (hP : P.Ok) (q : DoorSt → DoorAct → ℝ) (x : ℝ) :
    (∃ p, startRef P doorLP (doorWhole q) .start p x) ↔
      own P { doorRound with assist := q .start } x := by
  constructor
  · rintro ⟨p, h⟩
    exact (own_same hP (door_ok (q .start) 0) (door_point q 0 h.1.1) x).1
      (startRef_own_at_start h rfl)
  · intro h
    obtain ⟨-, -, -, -, -, -, h6⟩ := versions_regular (A := DoorAct) hP
    obtain ⟨p, hp⟩ := follows_exists doorLP_fits ((doorWhole_ok q).withLevel fun _ => x) h6
      (stateLevel_meets hP).1
    refine ⟨p, hp, ?_⟩
    have hs := door_point q x hp.1
    obtain ⟨r, hr, e⟩ := hp.2 .start rfl
    obtain rfl : r = x := hr
    have e1 : p .start = P.law { doorRound with assist := q .start, level := r } r :=
      e.trans (law_same hP.beta_pos hs r)
    have hm := law_mem hP.beta_pos (door_ok (q .start) r).ne_nil (door_ok (q .start) r).nodup r
    have e2 := hs.present _ hm
    rw [← e1, Whole.present_self _ _ _ rfl] at e2
    exact e2.trans ((congrArg doorRound.present e1).trans h)

/-- **At least three solutions of the start version** in a finite model of the Round domain with the
paper's metric: the reference at every state is the long-term power at the start, and still the
robot can lock the door with a probability of at least 98 % or of at most 2 %. The result: three
solutions with increasing references; locking has at least 98 % in the first and at most 2 % in the
third. -/
theorem startRef_three : ∃ (p₁ p₂ p₃ : DoorSt → DoorAct → ℝ) (x₁ x₂ x₃ : ℝ), x₁ < x₂ ∧ x₂ < x₃ ∧
    startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p₁ x₁ ∧
    startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p₂ x₂ ∧
    startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p₃ x₃ ∧
    98 / 100 ≤ p₁ .start .lock ∧ p₃ .start .lock ≤ 2 / 100 := by
  obtain ⟨r₁, r₂, r₃, h12, h23, h1, h2, h3, hh, -, hl⟩ := round_three_solutions
  have hP := doorRoundPar_ok
  obtain ⟨p₁, hp₁⟩ := (door_startRef_iff hP (fun _ => doorAssist) r₁).2 h1
  obtain ⟨p₂, hp₂⟩ := (door_startRef_iff hP (fun _ => doorAssist) r₂).2 h2
  obtain ⟨p₃, hp₃⟩ := (door_startRef_iff hP (fun _ => doorAssist) r₃).2 h3
  refine ⟨p₁, p₂, p₃, r₁, r₂, r₃, h12, h23, hp₁, hp₂, hp₃, ?_, ?_⟩
  · rw [door_start_law hP hp₁]
    exact hh
  · rw [door_start_law hP hp₃]
    exact hl

/-- **At least three behaviours of the whole model follow the own version.** The result: three
different behaviours, with locking at 98 % or more in one and at 2 % or less in another. -/
theorem whole_own_three : ∃ p₁ p₂ p₃ : DoorSt → DoorAct → ℝ,
    (∀ p ∈ ({p₁, p₂, p₃} : Set (DoorSt → DoorAct → ℝ)),
      Follows (familyRule own doorRoundPar) doorLP (doorWhole fun _ => doorAssist) p) ∧
    p₁ .start ≠ p₂ .start ∧ p₂ .start ≠ p₃ .start ∧
    98 / 100 ≤ p₁ .start .lock ∧ p₃ .start .lock ≤ 2 / 100 := by
  obtain ⟨r₁, r₂, r₃, h12, h23, h1, h2, h3, hh, -, hl⟩ := round_three_solutions
  have hP := doorRoundPar_ok
  have hW := doorWhole_ok fun _ => doorAssist
  obtain ⟨p, hp⟩ := whole_own_exists doorLP_fits hW hP
  have key : ∀ r, own doorRoundPar doorRound r → Follows (familyRule own doorRoundPar) doorLP
      (doorWhole fun _ => doorAssist)
      (Function.update p .start (doorRoundPar.law doorRound r)) := fun r hr =>
    follows_update_top doorLP_fits hW (versions_regular hP).1 hp rfl (fun s _ => door_top s)
      ⟨(own_same hP doorRound_ok (door_point (fun _ => doorAssist) 0 hp.1) r).2 hr,
        (law_same hP.beta_pos (door_point (fun _ => doorAssist) 0 hp.1) r).symm⟩
  have hne : ∀ r r', own doorRoundPar doorRound r → own doorRoundPar doorRound r' → r < r' →
      doorRoundPar.law doorRound r ≠ doorRoundPar.law doorRound r' := fun r r' h h' hlt e => by
    have h' : doorRound.present (doorRoundPar.law doorRound r') = r' := h'
    rw [← e, show doorRound.present (doorRoundPar.law doorRound r) = r from h] at h'
    exact hlt.ne h'
  refine ⟨Function.update p .start (doorRoundPar.law doorRound r₁),
    Function.update p .start (doorRoundPar.law doorRound r₂),
    Function.update p .start (doorRoundPar.law doorRound r₃), ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simpa only [Function.update_self] using hne r₁ r₂ h1 h2 h12
  · simpa only [Function.update_self] using hne r₂ r₃ h2 h3 h23
  · simpa only [Function.update_self] using hh
  · simpa only [Function.update_self] using hl
  · rintro _ (rfl | rfl | rfl)
    · exact key r₁ h1
    · exact key r₂ h2
    · exact key r₃ h3

end SafeAgents.Constrained
