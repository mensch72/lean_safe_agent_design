import Trial.Examples.PowerRound

/-!
# Trial: the laws of the worked example on the Round domain (Checkpoint 3)

`model_wf`: the model of `Trial/Examples/PowerRound.lean` satisfies `RoundModel.WF` (the laws
of the form, the goal lists without repetition, the believed behaviour as joint laws, and
coverage (G1)); with it `game_wf`, the laws of the image as an event game form, and
`model_inRoundDomain`, the membership of the image in the Round domain (it needs `model_wf`
only).  The finite checks are by case analysis and kernel evaluation (`decide +kernel`); the
joint laws are products, by the library's `prodJoint_isJoint`.  No `sorry`.
-/

namespace SafeAgents.PowerRound

open SafeAgents

/-- a joint action of the two humans is a list of two actions

* `s`: the state
* `as`: the list of actions
* `h`: the hypothesis that `as` is a joint action at `s`

The result is that `as = [a, b]` for some actions `a`, `b`. -/
theorem jointAction_pair {s : St} {as : List Ah} (h : model.toRoundForm.JointAction s as) :
    ∃ a b, as = [a, b] := by
  obtain ⟨hl, -⟩ := h
  match as, hl with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- **The laws of the form** of the example (`RoundForm.WF`): menus, the transition kernel as
a probability at the joint actions, and the rank. -/
theorem form_wf : model.toRoundForm.WF where
  robotMenu_ok := fun _ _ => by
    show [Ar.L, Ar.R] ≠ [] ∧ [Ar.L, Ar.R].Nodup
    decide
  humanMenu_ok := fun _ _ _ => by
    show [Ah.U, Ah.D] ≠ [] ∧ [Ah.U, Ah.D].Nodup
    decide
  trans_prob := fun s hs ar _ as has => by
    obtain ⟨a, b, rfl⟩ := jointAction_pair has
    cases s <;> cases ar <;> cases a <;> cases b
    all_goals first
      | exact absurd hs (by decide)
      | decide +kernel
  rank_lt := fun s hs ar _ as has s' hc => by
    obtain ⟨a, b, rfl⟩ := jointAction_pair has
    revert hc
    cases s <;> cases ar <;> cases a <;> cases b <;> cases s'
    all_goals first
      | exact absurd hs (by decide)
      | decide +kernel

/-- the even mixture is a policy on the menu of every human

* `h`: the human

The result is `IsPolicy (model.humanMenu h) fun _ => unif`. -/
theorem unif_isPolicy (h : Fin 2) : IsPolicy (model.humanMenu h) fun _ => unif :=
  fun _ => ⟨fun a _ => by show a ∈ [Ah.U, Ah.D]; cases a <;> decide,
    fun _ => by show unif.IsProb; decide +kernel⟩

/-- the believed action law of a goal is a policy on the menu of every human

* `h`: the human
* `g`: the goal label

The result is `IsPolicy (model.humanMenu h) fun _ => aim g`. -/
theorem aim_isPolicy (h : Fin 2) (g : Gl) : IsPolicy (model.humanMenu h) fun _ => aim g :=
  fun _ => ⟨fun a _ => by show a ∈ [Ah.U, Ah.D]; cases a <;> decide,
    fun _ => by show (aim g).IsProb; cases g <;> decide +kernel⟩

/-- **The laws of the model** of the worked example (`RoundModel.WF`), with coverage (G1). -/
theorem model_wf : model.WF where
  form := form_wf
  goals_nodup := fun h => by fin_cases h <;> decide
  cond_joint := fun h g _ => model.toRoundForm.prodJoint_isJoint form_wf fun k => by
    by_cases hk : k = h
    · simpa [hk] using aim_isPolicy k g
    · simpa [hk] using unif_isPolicy k
  joint_joint := model.toRoundForm.prodJoint_isJoint form_wf unif_isPolicy
  coverage := fun h s => by fin_cases h <;> cases s <;> decide

/-- **The image of the example is a well-formed event game form** (`toGame_wf`). -/
theorem game_wf : game.WF := model.toRoundForm.toGame_wf form_wf

/-- **The image of the example lies in the Round domain** (`toGame_inRoundDomain`). -/
theorem model_inRoundDomain : InRoundDomain model.toWorld model.toHumanModel :=
  model.toGame_inRoundDomain model_wf

end SafeAgents.PowerRound
