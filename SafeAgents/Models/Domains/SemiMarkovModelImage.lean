import SafeAgents.Models.RoundImage
import SafeAgents.Models.Domains.SemiMarkovModel
import SafeAgents.Models.Domains.SemiMarkov

/-!
# The image of a model of the SemiMarkov domain lies in the SemiMarkov domain, and is timed

`SemiMarkovModel.toWorld_isSemiMarkov`: the image (`toWorld`, `toHumanModel`) of a well-formed
model of the SemiMarkov domain satisfies the clauses of the SemiMarkov domain (`IsSemiMarkov`),
with the robot, the humans in their order and the start states of stage 0.
`SemiMarkovModel.toWorld_timed`: with a clock (`HasClock`) the form of the image is timed.  Both
rest on the statements of the Round domain on its image (`SafeAgents/Models/RoundImage.lean`).

Moved from `Trial/Power/SemiMarkovModel.lean` in Phase A (plan task 3.8 (b)), with names,
statements and documentation comments unchanged; the proofs and the helper (prefix `domQB`) are
new.  Specification: `notes/semi-markov-domain.md`.
-/

namespace SafeAgents

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The interpreted form of a model of the SemiMarkov domain is well-formed** when the model
is: the laws of `RoundForm.toGame` (`RoundForm.toGame_wf`) and the waits, the law of the wait of
the round at the landing of chance (well-formed by `M.WF`) and no wait elsewhere.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `M`: the model of the SemiMarkov domain
* `hM`: the laws of `M` (`M.WF`)

The result is `M.toGame.WF`. -/
theorem domQB_toGame_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) : M.toGame.WF := by
  have h := M.toRoundForm.toGame_wf hM.form
  refine ⟨h.pre_nonneg, h.pre_mass, h.menu_ok, h.chance_forced, h.land_prob, h.rank_lt,
    fun m _ => ?_⟩
  simp only [toGame]
  split_ifs
  · exact hM.wait_wf _ _
  · exact WaitLaw.none_wf

/-- **the image lies in the SemiMarkov domain**: the witnesses are the robot, the humans in their
order and the states of stage 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the SemiMarkov domain (as a type)
* `hM`: the laws of `M` (`M.WF`)

The result is `IsSemiMarkov` of the image (`M.toWorld`, `M.toHumanModel`), with the robot, the
humans in their order and the start states of stage 0. -/
theorem toWorld_isSemiMarkov [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) :
    IsSemiMarkov M.toWorld M.toHumanModel RoundMover.robot
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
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
  refine
    { gameWF := M.domQB_toGame_wf hM
      dataWF := ⟨hwf', fun h hh => ?_⟩
      flat := M.toRoundModel.toHumanModel_unweighted
      posWeights := fun _ _ _ => by show (0 : K) < 1; exact zero_lt_one
      robot := fun i => by simp [toHumanModel, RoundModel.toHumanModel]
      relevant_eq := fun _ => rfl
      listed := fun h hh => ?_
      reach := fun h hh g hg => ?_
      starts := ⟨fun m hm hwp => ?_, fun m hm hwp => ?_⟩
      sub := fun m hm hwp => M.toGame_hold_sub m hwp }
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

/-- **with a clock the image is timed**: the time of a state is the clock at the state at which
its round began, the event time the clock there plus the duration.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model of the SemiMarkov domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `dur`: the duration of the round from each state
* `clock`: the time at each state
* `hc`: `dur` and `clock` are a clock of `M` (`HasClock`: durations not negative, the clock rises by
  the duration along every round)

The result is `Timed` of the form of the image with the fixed waits `WaitLaw.fixed`, the time
`clock x.base` at a state `x` (`base`: the state at which its round began) and the event time
`clock y.base + dur y.base` at a pre-event state `y`. -/
theorem toWorld_timed [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) {dur clock : St → K}
    (hc : M.HasClock dur clock) :
    M.toWorld.toEventGameForm.Timed WaitLaw.fixed (fun x => clock x.base)
      fun y => clock y.base + dur y.base := by
  have _ := hM
  have hstep : ∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
      (M.trans s ar as).Charges s' → clock s' = clock s + dur s := by
    intro s ar as s' hv hl hch
    obtain ⟨ht, har, hok⟩ := (RoundForm.domQB_validMid_iff _ s ar as).1 hv
    exact hc.clock_step s ht ar har as ⟨hl, hok⟩ s' hch
  refine ⟨fun m hm => ?_, ⟨fun m hm hwp => ?_, fun m hm hwp p hp => ?_, fun x p hp => ?_⟩⟩
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hch⟩
    · simp [toWorld, toGame, RoundForm.toGame, RoundState.base]
    · simp [toWorld, toGame, RoundForm.toGame, RoundState.base]
    · refine ⟨fun _ => ?_, fun h => by simp [toWorld, toGame, RoundForm.toGame] at h⟩
      show M.toGame.hold _ = _
      rw [M.toGame_hold_waypoint _ rfl]
      simp only [RoundState.base, hstep s ar as s' hv hl hch, add_sub_cancel_left]
      exact hc.wait_eq s ar as s'
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hch⟩
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [RoundState.base, hstep s ar as s' hv hl hch]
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
      simp [RoundState.base, hc.dur_nonneg]

end SemiMarkovModel

end SafeAgents
