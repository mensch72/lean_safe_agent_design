import Trial.Examples.PowerRoundWF

/-!
# Trial: a worked example with a solved robot policy: the model and its laws (Checkpoint 3)

The example of `Trial/Examples/PowerRound.lean` has two weaknesses: its robot's action never
changes the law of the next state while the humans follow `π⁰_H`, so that the power-law policy
(5) is the even mixture for a trivial reason, and `Trial/Examples/PowerRoundPaper.lean` reads
the paper's equations at `ζ = 1`, whereas the paper assumes `ζ > 1` (`notes/normalisation.md`,
Section 1).  This file changes the transition kernel, and nothing else of the model, and takes
parameters in the paper's range: `ζ = 2`, `ξ = η = ρ = 1`, `β_r = 1`, `γ_h = γ_r = 1/2`.

* **Round 1** (`s0`): if the robot plays `L`, human 0 chooses between `u1` and `d1`; if it plays
  `R`, the next state is `d1`.
* **Round 2.**  At `u1` the robot matters: with `L`, human 1 reaches `u2` for sure (up) or with
  probability 1/2 (down); with `R` the next state is `d2`.  At `d1` human 1 decides alone:
  `u2` (up) or `d2` (down).
* **Round 3**: at `u2` human 0 chooses `tA` or `tB`; from `d2` a chance move: `tB` or `tC`, with
  probability 1/2 each.

**The robot's policy** `πr` is the solution of the paper's equations (1) to (5) by backward
recursion in the rounds: the capabilities at a state read `πr` at that state and later, and the
policy at a state reads the levels at later states only.  `policy_solves` (`PowerPolicy.lean`)
proves that `πr` satisfies equation (5) at every state that is not terminal; that the recursion
has no other solution on the menus is not stated [by hand].

**Reading of the numbers.**  A smaller `2^(−L)` means more long-term power of the humans.  At
`u1` the action `L` has the smaller value (`91/34 < 49/17`), and `πr` gives it the weight 14/27.
At `s0` the action `R` has the smaller value, and `πr` gives it slightly more than 1/2: it leads
to `d1`, where human 1 decides alone, and not to `u1`, where the robot could block human 1.  At
`u2` and `d2` both values are 2, because the goal lists partition the states, so that every
terminal state has `Y = 2`.

This file has the model, the policy and the laws (`model_wf`, `model_inRoundDomain`,
`πr_isPolicy`); the values are in `Trial/Examples/PowerPolicy.lean`.  No `sorry`.
-/

namespace SafeAgents.PowerPolicy

open SafeAgents PowerCount
open SafeAgents.PowerRound (St Ar Ah Gl unif aim allStates)

/-- **The model of the example**: that of `PowerRound.model` (states, menus, goals, believed
behaviour) with another transition kernel (see the module docstring), in which the robot's
action matters at `s0` and at `u1`.  It has no parameters; the result is a model of the Round
domain with two humans over `ℚ`. -/
def model : RoundModel 2 St Ar Ah Gl ℚ :=
  { PowerRound.model with
    trans := fun
      | .s0, .L, [.U, _] => ⟨[(.u1, 1)]⟩
      | .s0, .L, [.D, _] => ⟨[(.d1, 1)]⟩
      | .s0, .R, [_, _] => ⟨[(.d1, 1)]⟩
      | .u1, .L, [_, .U] => ⟨[(.u2, 1)]⟩
      | .u1, .L, [_, .D] => ⟨[(.u2, 1 / 2), (.d2, 1 / 2)]⟩
      | .u1, .R, [_, _] => ⟨[(.d2, 1)]⟩
      | .d1, _, [_, .U] => ⟨[(.u2, 1)]⟩
      | .d1, _, [_, .D] => ⟨[(.d2, 1)]⟩
      | .u2, _, [.U, _] => ⟨[(.tA, 1)]⟩
      | .u2, _, [.D, _] => ⟨[(.tB, 1)]⟩
      | .d2, _, [_, _] => ⟨[(.tB, 1 / 2), (.tC, 1 / 2)]⟩
      | _, _, _ => ⟨[]⟩ }

/-- **The robot's policy**: the solution of equation (5) on this model (`policy_solves`), as a
table.  At a terminal state, where the robot does not act, it is the even mixture.  It has no
parameters; the result is a finite law of the robot's action at each state. -/
def πr : St → FinDist ℚ Ar := fun
  | .s0 => ⟨[(.L, 13979061926496 / 28400091019913), (.R, 14421029093417 / 28400091019913)]⟩
  | .u1 => ⟨[(.L, 14 / 27), (.R, 13 / 27)]⟩
  | _ => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩

/-! ### The laws of the model -/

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
    obtain ⟨a, b, rfl⟩ := PowerRound.jointAction_pair (s := s) has
    cases s <;> cases ar <;> cases a <;> cases b
    all_goals first
      | exact absurd hs (by decide)
      | decide +kernel
  rank_lt := fun s hs ar _ as has s' hc => by
    obtain ⟨a, b, rfl⟩ := PowerRound.jointAction_pair (s := s) has
    revert hc
    cases s <;> cases ar <;> cases a <;> cases b <;> cases s'
    all_goals first
      | exact absurd hs (by decide)
      | decide +kernel

/-- **The laws of the model** (`RoundModel.WF`), with coverage (G1). -/
theorem model_wf : model.WF where
  form := form_wf
  goals_nodup := PowerRound.model_wf.goals_nodup
  cond_joint := fun h g _ => model.toRoundForm.prodJoint_isJoint form_wf fun k => by
    have h1 : IsPolicy (model.humanMenu k) fun _ => aim g := PowerRound.aim_isPolicy k g
    have h2 : IsPolicy (model.humanMenu k) fun _ => unif := PowerRound.unif_isPolicy k
    by_cases hk : k = h
    · simpa [hk] using h1
    · simpa [hk] using h2
  joint_joint := model.toRoundForm.prodJoint_isJoint form_wf PowerRound.unif_isPolicy
  coverage := PowerRound.model_wf.coverage

/-- **The image of the example lies in the Round domain** (`toGame_inRoundDomain`). -/
theorem model_inRoundDomain : InRoundDomain model.toWorld model.toHumanModel :=
  model.toGame_inRoundDomain model_wf

/-- **The robot's policy is a policy**: a probability on the menu at every state.

* `s`: the state

The result is that `πr s` is a probability and charges actions of the menu only. -/
theorem πr_isPolicy (s : St) :
    (πr s).IsProb ∧ ∀ a, (πr s).Charges a → a ∈ model.robotMenu s :=
  ⟨by cases s <;> decide +kernel, fun a _ => by
    show a ∈ [Ar.L, Ar.R]
    cases a <;> decide⟩

end SafeAgents.PowerPolicy
