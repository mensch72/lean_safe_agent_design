import SafeAgents.Power.Axioms.LevelCOpsAdm
import SafeAgents.Power.Axioms.SemiMarkovOps

/-!
# The laws that an admissible situation gives a model of the SemiMarkov domain

The counterpart of the Tick part of `SafeAgents/Power/Axioms/LevelCOpsAdm.lean`: an admissible
situation of a model of the SemiMarkov domain gives the laws of its form, the conditional laws at
the draws and the laws of the waits along the valid rounds
(`SemiMarkovModel.levelCAdm_laws_of_adm`); from these three the image lies in the SemiMarkov
domain (`SemiMarkovModel.levelCAdm_isSemiMarkov_of`, the proof of `toWorld_isSemiMarkov`, which
has them from `M.WF`); the capability with the weight 1 is kept along a simulation
(`SemiMarkovModel.levelCAdm_cap_sim`); and a delay with a well-formed wait keeps admissibility
(`SemiMarkovModel.levelCAdm_delay_adm`).

Names carry the prefix `levelCAdm`.
-/

namespace SafeAgents

namespace SemiMarkovModel

variable {n : ℕ} {St St' Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq St'] [DecidableEq Ar]
  [DecidableEq Ah]

omit [DecidableEq St'] in
/-- **The image lies in the SemiMarkov domain, from the laws it reads**: the laws of the form, the
conditional laws at the draws and the laws of the waits along the valid rounds give
`IsSemiMarkov` of the image (the proof of `toWorld_isSemiMarkov`, which has them from `M.WF`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `hF`: the laws of its form
* `hj`: the conditional laws of the joint law at the draws
* `hc`: those of the law under every listed goal
* `hwait`: the wait of every charged landing of a valid round is a well-formed law

The result is `IsSemiMarkov` of the image with the witnesses of `toWorld_isSemiMarkov`. -/
theorem levelCAdm_isSemiMarkov_of [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) (hF : M.toRoundForm.WF)
    (hj : M.toRoundForm.LevelCAdmDraws M.joint)
    (hc : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.LevelCAdmDraws (M.cond h g))
    (hwait : ∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
      (M.trans s ar as).Charges s' → (M.wait (.mid s ar as) s').WF) :
    IsSemiMarkov M.toWorld M.toHumanModel RoundMover.robot
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  have hwf : M.toRoundModel.toHumanModel.WF M.toRoundForm.toGame GoalSet.toGoalFamily :=
    M.toRoundModel.toHumanModel_wf ((RoundForm.levelCAdm_probAtDraws_iff _ _).2 hj)
      fun h g hg => (RoundForm.levelCAdm_probAtDraws_iff _ _).2 (hc h g hg)
  have hwf' : M.toHumanModel.WF M.toWorld.toEventGameForm GoalSet.toGoalFamily :=
    ⟨hwf.own_player, hwf.relevant_nodup, hwf.relevant_believed,
      ⟨hwf.joint_isPolicy.onMenu, hwf.joint_isPolicy.prob⟩,
      fun x h hh g hg a ha => ⟨(hwf.cond_isPolicy x h hh g hg a ha).onMenu,
        (hwf.cond_isPolicy x h hh g hg a ha).prob⟩⟩
  have hG : M.toGame.WF := by
    have h := M.toRoundForm.toGame_wf hF
    refine ⟨h.pre_nonneg, h.pre_mass, h.menu_ok, h.chance_forced, h.land_prob, h.rank_lt,
      fun m hm => ?_⟩
    rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hch⟩
    · simp only [toGame, reduceCtorEq, ↓reduceIte]
      exact WaitLaw.none_wf
    · simp only [toGame, reduceCtorEq, ↓reduceIte]
      exact WaitLaw.none_wf
    · simp only [toGame, ↓reduceIte]
      exact hwait s ar as s' hv hl hch
  refine
    { gameWF := hG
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

omit [DecidableEq St'] in
/-- **The laws that an admissible situation gives its model**: the laws of the form, the
conditional laws at the draws, the laws of the waits along the valid rounds and a robot's policy
on its menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hA`: the situation of `M` is admissible

The result is the conjunction of the five. -/
theorem levelCAdm_laws_of_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    {M : SemiMarkovModel n St Ar Ah Γ K} {πr : St → FinDist K Ar}
    {πh : Fin n → St → FinDist K Ah} (hA : (M.sit πr πh).Adm) :
    M.toRoundForm.WF ∧ M.toRoundForm.LevelCAdmDraws M.joint ∧
      (∀ h, ∀ g ∈ M.goals h, M.toRoundForm.LevelCAdmDraws (M.cond h g)) ∧
      (∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
        (M.trans s ar as).Charges s' → (M.wait (.mid s ar as) s').WF) ∧
      IsPolicy M.robotMenu πr := by
  have hT := hA.1
  have hW : M.toGame.WF := hT.gameWF
  obtain ⟨hj, hc⟩ := RoundModel.levelCAdm_draws_of_wf M.toRoundModel M.toGame rfl hW hT.dataWF.1
  refine ⟨RoundForm.levelCAdm_wf_of_game M.toRoundForm M.toGame rfl hW, hj, hc,
    fun s ar as s' hv hl hch => ?_, (M.toRoundForm.levelCOps_isPolicy_of_toProfile hA.2.1).1⟩
  have hm := RoundForm.levelCAdm_isMove_chance M.toRoundForm M.toGame rfl hv hl hch
  have := hW.hold_wf _ hm
  rwa [M.toGame_hold_waypoint _ rfl] at this

/-- **The capability with the weight 1 along a simulation**, for models of the SemiMarkov domain
whose forms have their laws.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the two types of states, the
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable
  equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`, `M'`: the two models
* `ψ`: the map of the states
* `hS`: `M'` simulates `M` along `ψ`
* `hF`, `hF'`: the laws of their forms
* `πr`: the robot's policy on `M` (implicit)
* `hr`: it is a policy on the robot's menu
* `πh`: the humans' policies on `M`
* `πr'`: the robot's policy on `M'` (implicit)
* `hr'`: it is a policy on the robot's menu of `M'`
* `πh'`: the humans' policies on `M'`
* `hπ`: `πr' (ψ s) = πr s`
* `h`: the human
* `g`: the goal label
* `s`: the state

The result is the equality of the capabilities (weight 1, continuation 0) at `round (ψ s)` and at
`round s`. -/
theorem levelCAdm_cap_sim [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (M' : SemiMarkovModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (hF : M.toRoundForm.WF)
    (hF' : M'.toRoundForm.WF) {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr)
    (πh : Fin n → St → FinDist K Ah) {πr' : St' → FinDist K Ar}
    (hr' : IsPolicy M'.robotMenu πr') (πh' : Fin n → St' → FinDist K Ah)
    (hπ : ∀ s, πr' (ψ s) = πr s) (h : Fin n) (g : Γ) (s : St) :
    M'.toHumanModel.cap M'.toWorld.toEventGameForm (fun _ => 1)
        (M'.toRoundForm.toProfile πr' πh') (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round (ψ s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (fun _ => 1)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  rw [domQB_cap_eq, domQB_cap_eq]
  exact RoundForm.levelCAdm_gac_sim M.toRoundForm M'.toRoundForm hF hF' _ rfl _ rfl ψ hS.terminal
    hS.robotMenu hS.humanMenu hS.trans (fun s a ha => (hr s).1 a ha) πh
    (fun s a ha => (hr' s).1 a ha) πh' hπ _ _ (hS.cond h g) _ _ (hS.target g) s

omit [DecidableEq St'] in
/-- **A delay does not lead out of the SemiMarkov domain**: if the situation of `M` is admissible
and the law `l` of the new wait is well-formed, the situation of the delay before `s₀`, with the
single actions at the new state, is admissible.  No law of `M` beyond admissibility is asked
(`levelCAdm_laws_of_adm`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `l`: the law of the new wait
* `hl`: `l` is well-formed
* `hM`: the situation of `M` is admissible

The result is that the situation of `M.delay s₀ ar ah l` is admissible. -/
theorem levelCAdm_delay_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K) (hl : l.WF) (hM : (M.sit πr πh).Adm) :
    ((M.delay s₀ ar ah l).sit (RoundModel.delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  obtain ⟨hF, hj, hc, hwait, hr⟩ := levelCAdm_laws_of_adm hM
  have hF' : (M.delay s₀ ar ah l).toRoundForm.WF :=
    RoundForm.levelCAdm_wf_cover M.toRoundForm _ hF fun x => by
      cases x with
      | none =>
        refine Or.inr fun _ => ⟨ar, ah, rfl, fun _ => rfl, FinDist.isProb_pure _, fun s' hs' => ?_⟩
        obtain rfl := FinDist.Charges.of_pure hs'
        simp [delay, RoundModel.delay]
      | some s => exact Or.inl ⟨s, some, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩
  have hcov : ∀ (ν : St → FinDist K (List Ah)) (ν' : Option St → FinDist K (List Ah)),
      (∀ s, ν' (some s) = ν s) → ν' none = FinDist.pure (List.replicate n ah) →
      M.toRoundForm.LevelCAdmDraws ν → (M.delay s₀ ar ah l).toRoundForm.LevelCAdmDraws ν' :=
    fun ν ν' hs h0 h => RoundForm.levelCAdm_draws_cover _ _ ν ν' h fun x => by
      cases x with
      | none => exact Or.inr ⟨ah, fun _ => rfl, h0⟩
      | some s => exact Or.inl ⟨s, rfl, rfl, fun _ => rfl, hs s⟩
  have hwait' : ∀ x a as x', (M.delay s₀ ar ah l).toRoundForm.validMid x a as = true →
      as.length = n → ((M.delay s₀ ar ah l).trans x a as).Charges x' →
      ((M.delay s₀ ar ah l).wait (.mid x a as) x').WF := by
    intro x a as x' hv hlen hch
    cases x with
    | none => exact hl
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hch
      exact hwait s a as s'' hv hlen hs''
  have hr' : IsPolicy (M.delay s₀ ar ah l).robotMenu (RoundModel.delayPolicy πr ar) := by
    intro x
    cases x with
    | none =>
      exact ⟨fun a ha => by rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self ar,
        fun _ => FinDist.isProb_pure _⟩
    | some s => exact hr s
  refine ⟨levelCAdm_isSemiMarkov_of _ hF' (hcov _ _ (fun _ => rfl) rfl hj)
      (fun h g hg => hcov _ _ (fun _ => rfl) rfl (hc h g hg)) hwait',
    M.toRoundModel.levelCOps_delay_isPolicy s₀ ar ah hM.2.1, ?_⟩
  intro i hi x hx
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
  have hsim := fun g s => levelCAdm_cap_sim M (M.delay s₀ ar ah l) some
    (levelCOps_delay_sim M s₀ ar ah l) hF hF' hr πh hr'
    (fun i => RoundModel.delayPolicy (πh i) ah) (fun _ => rfl) h g s
  cases x with
  | mid _ _ _ => simp [SemiMarkovModel.sit, RoundState.stage] at hx
  | round x =>
    cases x with
    | none =>
      obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
        (.round s₀) rfl
      refine ⟨g, hg, ?_⟩
      have e := RoundForm.levelCAdm_gac_single (M.delay s₀ ar ah l).toRoundForm hF'
        (M.delay s₀ ar ah l).toWorld.toEventGameForm rfl (fun s a ha => (hr' s).1 a ha)
        (fun i => RoundModel.delayPolicy (πh i) ah) ((M.delay s₀ ar ah l).cond h g)
        ((M.delay s₀ ar ah l).target g) (x := none) (ar := ar) (ah := ah) rfl rfl rfl
        (fun _ => List.mem_singleton_self _) rfl
      have e1 : (M.delay s₀ ar ah l).toRoundForm.trans none ar (List.replicate n ah)
          = FinDist.pure (some s₀) := rfl
      rw [e1, FinDist.expect_pure] at e
      show 0 < (M.delay s₀ ar ah l).toHumanModel.cap
        (M.delay s₀ ar ah l).toWorld.toEventGameForm (fun _ => 1)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (RoundModel.delayPolicy πr ar)
          fun i => RoundModel.delayPolicy (πh i) ah) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round none)
      exact lt_of_lt_of_eq hpos ((hsim g s₀).symm.trans e.symm)
    | some s =>
      obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
        (.round s) rfl
      refine ⟨g, hg, ?_⟩
      show 0 < (M.delay s₀ ar ah l).toHumanModel.cap
        (M.delay s₀ ar ah l).toWorld.toEventGameForm (fun _ => 1)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (RoundModel.delayPolicy πr ar)
          fun i => RoundModel.delayPolicy (πh i) ah) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round (some s))
      rw [hsim g s]
      exact hpos

end SemiMarkovModel

end SafeAgents
