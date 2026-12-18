import SafeAgents.Models.RoundImage
import SafeAgents.Models.Domains.TickModel
import SafeAgents.Models.Domains.Tick

/-!
# The image of a model of the Tick domain lies in the Tick domain

`TickModel.toWorld_isTick`: the image (`toWorld`, `toHumanModel`) of a well-formed model of the
Tick domain satisfies the clauses of the Tick domain (`IsTick`), with the robot, the humans in
their order, the start states of stage 0, the time `TickModel.time` and the event time
`TickModel.eventTime`.  It rests on the statements of the Round domain on its image
(`SafeAgents/Models/RoundImage.lean`): the image of the form is well-formed, and the interpreted
joint laws are probabilities at the draws.

Moved from `Trial/Power/TickModel.lean` in Phase A (plan task 3.8 (b)), with its name, statement
and documentation comment unchanged; the proof and the helper (prefix `domQB`) are new.
Specification: `notes/tick-domain.md`.
-/

namespace SafeAgents

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The interpreted form of a model of the Tick domain is well-formed** when its form is: the
laws of `RoundForm.toGame` (`RoundForm.toGame_wf`) and the waits, a fixed duration of 0 or 1 at
the landing of chance and no wait elsewhere, which are well-formed laws.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `M`: the model of the Tick domain
* `hF`: the laws of its form (`M.toRoundForm.WF`)

The result is `M.toGame.WF`. -/
theorem domQB_toGame_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M : TickModel n St Ar Ah Γ K) (hF : M.toRoundForm.WF) : M.toGame.WF := by
  have h := M.toRoundForm.toGame_wf hF
  refine ⟨h.pre_nonneg, h.pre_mass, h.menu_ok, h.chance_forced, h.land_prob, h.rank_lt,
    fun m _ => ?_⟩
  simp only [toGame]
  split_ifs
  · exact WaitLaw.fixed_wf zero_le_one
  · exact WaitLaw.fixed_wf le_rfl
  · exact WaitLaw.none_wf

/-- **the image lies in the Tick domain** (statement 3 of the Round domain, for this type): the
witnesses are the robot, the humans in their order, the states of stage 0, the time of the state
at which a round began and the time at which it ends.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the Tick domain (as a type)
* `hM`: the laws of `M` (`M.WF`)

The result is `IsTick` of the image (`M.toWorld`, `M.toHumanModel`), with the robot, the humans
in their order, the start states of stage 0, the time `M.time` and the event time `M.eventTime`. -/
theorem toWorld_isTick [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) :
    IsTick M.toWorld M.toHumanModel RoundMover.robot ((List.finRange n).map RoundMover.human)
      (fun x => x.stage == 0) M.time M.eventTime := by
  have hF := hM.form
  have hwf : M.toRoundModel.toHumanModel.WF M.toRoundForm.toGame GoalSet.toGoalFamily := by
    apply M.toRoundModel.toHumanModel_wf
    · convert M.toRoundForm.probAtDraws_of_isJoint hF hM.joint_joint
    · intro h g hg
      convert M.toRoundForm.probAtDraws_of_isJoint hF (hM.cond_joint h g hg)
  have hwf' : M.toHumanModel.WF M.toWorld.toEventGameForm GoalSet.toGoalFamily :=
    ⟨hwf.own_player, hwf.relevant_nodup, hwf.relevant_believed,
      ⟨hwf.joint_isPolicy.onMenu, hwf.joint_isPolicy.prob⟩,
      fun x h hh g hg a ha => ⟨(hwf.cond_isPolicy x h hh g hg a ha).onMenu,
        (hwf.cond_isPolicy x h hh g hg a ha).prob⟩⟩
  have hstep : ∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
      (M.trans s ar as).Charges s' → M.clock s' = M.clock s + M.durZ s := by
    intro s ar as s' hv hl hc
    obtain ⟨ht, har, hok⟩ := (RoundForm.domQB_validMid_iff _ s ar as).1 hv
    exact hM.clock_step s ht ar har as ⟨hl, hok⟩ s' hc
  have hdur : ∀ s, (0 : ℤ) ≤ M.durZ s := fun s => by unfold durZ; split_ifs <;> norm_num
  refine
    { gameWF := M.domQB_toGame_wf hF
      dataWF := ⟨hwf', fun h hh => ?_⟩
      flat := M.toRoundModel.toHumanModel_unweighted
      unitWeights := M.toRoundModel.toHumanModel_unitWeights
      robot := fun i => by simp [toHumanModel, RoundModel.toHumanModel]
      relevant_eq := fun _ => rfl
      listed := fun h hh => ?_
      reach := fun h hh g hg => ?_
      starts := ⟨fun m hm hwp => ?_, fun m hm hwp => ?_⟩
      time := fun m hm => ?_
      unit := fun m hm hwp => ?_
      sub := fun m hm hwp => M.toGame_hold_sub m hwp
      events := ⟨fun m hm hwp => ?_, fun m hm hwp p hp => ?_, fun x p hp => ?_⟩ }
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨fun g _ => zero_lt_one, fun g t _ _ => rfl, fun g cells _ hc => by
      simp [toHumanModel, RoundModel.toHumanModel, GoalSet.listed] at hc⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨_, _, _, rfl⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨_, rfl⟩
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, hl, -⟩ <;>
      simp_all [toWorld, toGame, RoundForm.toGame, RoundState.stage]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, hl, -⟩ <;>
      simp_all [toWorld, toGame, RoundForm.toGame, RoundState.stage]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hc⟩
    · simp [toWorld, toGame, RoundForm.toGame, time, RoundState.base]
    · simp [toWorld, toGame, RoundForm.toGame, time, RoundState.base]
    · have := hstep s ar as s' hv hl hc
      refine ⟨fun _ => ?_, fun h => by simp [toWorld, toGame, RoundForm.toGame] at h⟩
      show M.toGame.hold _ = _
      rw [M.toGame_hold_waypoint _ rfl]
      simp only [time, RoundState.base, this, durZ]
      by_cases hd : M.dur s <;> simp [hd]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hc⟩
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · have := hstep s ar as s' hv hl hc
      simp only [time, RoundState.base, this]
      unfold durZ
      split_ifs <;> simp
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hc⟩
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · have := hstep s ar as s' hv hl hc
      simp [time, eventTime, RoundState.base, this]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, -, -⟩
    · rcases RoundForm.domQB_pre_charges (x := .mid s ar []) M.toRoundForm hp with
        ⟨s₁, h₁, -, -⟩ | ⟨s₁, ar₁, as₁, h₁, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · cases h₁
      · cases h₁; rfl
      · cases h₁; rfl
    · rcases RoundForm.domQB_pre_charges (x := .mid s ar (as ++ [ah])) M.toRoundForm hp with
        ⟨s₁, h₁, -, -⟩ | ⟨s₁, ar₁, as₁, h₁, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · cases h₁
      · cases h₁; rfl
      · cases h₁; rfl
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
  · rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
      simp [time, eventTime, RoundState.base, hdur]

end TickModel

end SafeAgents
