import SafeAgents.Power.Axioms.LevelCOpsAdmSM

/-!
# Claim: the operations on models of the SemiMarkov domain keep admissibility

The statements `SemiMarkovModel.delay_timedSit_adm` and `SemiMarkovModel.failRisk_timedSit_adm`
of the selection of the level-C form (ruling 101), moved here verbatim when proved, with the
timed situation and the operation they speak of (`SemiMarkovModel.timedSit`,
`SemiMarkovModel.failRisk`).  Neither asks the laws `M.WF` of the model: admissibility gives the
three laws that the image reads (`SemiMarkovModel.levelCAdm_laws_of_adm`).

Names of the helpers carry the prefix `levelCAdm`.
-/

namespace SafeAgents

/-- **a model of the type `SemiMarkovModel` with a clock as a timed situation**: the situation
`SemiMarkovModel.sit` with the time `clock` of the state at which the round began and the event
time `clock + dur` of that state, as `TickModel.sit` has them.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the operations of the scalars, and decidable equality of them
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `M`: the model of the type `SemiMarkovModel`
* `dur`: the duration of the round from each state (as in `SemiMarkovModel.HasClock`)
* `clock`: the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies

The result is a timed situation on the states `RoundState St Ar Ah`. -/
def SemiMarkovModel.timedSit {K : Type} [Field K] [DecidableEq K] {n : ℕ} {St Ar Ah Γ : Type}
    [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] (M : SemiMarkovModel n St Ar Ah Γ K)
    (dur clock : St → K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah) :
    TimedSit K :=
  { M.sit πr πh with
    t := fun x => clock x.base
    τ := fun y => clock y.base + dur y.base }

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **an independent risk `1 − p` of failure before the state `s₀`**: the delay of duration 0
before `s₀` (`SemiMarkovModel.delay` with the wait `WaitLaw.fixed 0`), whose new state leads to
`s₀` with probability `p` and to the state `z` (meant terminal, at the time of `s₀`) with
probability `1 − p`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[Ring K]`: the weights `p` and `1 − p`
* `M`: the model
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state

The result is a model on the states `Option St` (`none` the new state). -/
def failRisk [Ring K] (M : SemiMarkovModel n St Ar Ah Γ K) (s₀ z : St) (p : K) (ar : Ar)
    (ah : Ah) : SemiMarkovModel n (Option St) Ar Ah Γ K :=
  { M.delay s₀ ar ah (WaitLaw.fixed 0) with
    trans := fun x a as =>
      match x with
      | none => ⟨[(some s₀, p), (some z, 1 - p)]⟩
      | some s => (M.trans s a as).map some
    rank := fun
      | none => max (M.rank s₀) (M.rank z) + 1
      | some s => M.rank s }

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **a delay does not lead out of the SemiMarkov domain**: if `M` has the clock `dur`, `clock`
and its timed situation is admissible, so is that of the delay of the fixed duration `d ≥ 0`
before `s₀`, whose new state has the duration `d` and the time of `s₀` less `d`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `dur`, `clock`: the duration of the round from each state and the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay
* `hc`: `M` has the clock `dur`, `clock`
* `hM`: the timed situation of `M` is admissible
* `hd`: `0 ≤ d`

Status [proved, without the laws `M.WF`: admissibility gives the three laws that the image
reads, those of the form, the conditional laws at the draws and the waits along the valid rounds
(`SemiMarkovModel.levelCAdm_laws_of_adm`), and these suffice
(`SemiMarkovModel.levelCAdm_delay_adm`); the image is timed by
`SemiMarkovModel.levelCOps_toWorld_timed`].

The result is that the timed situation of `M.delay s₀ ar ah (WaitLaw.fixed d)` is admissible. -/
theorem delay_timedSit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (dur clock : St → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s₀ : St) (ar : Ar) (ah : Ah) (d : K)
    (hc : M.HasClock dur clock) (hM : (M.timedSit dur clock πr πh).Adm) (hd : 0 ≤ d) :
    ((M.delay s₀ ar ah (WaitLaw.fixed d)).timedSit (fun o => o.elim d dur)
      (fun o => o.elim (clock s₀ - d) clock) (RoundModel.delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  refine ⟨levelCAdm_delay_adm M πr πh s₀ ar ah _ (WaitLaw.fixed_wf hd) hM.1,
    levelCOps_toWorld_timed (M.delay s₀ ar ah (WaitLaw.fixed d)) (dur := fun o => o.elim d dur)
      (clock := fun o => o.elim (clock s₀ - d) clock) (fun o => ?_)
      (fun s a as s' hv hl hch => ?_) (fun s a as s' hv hl hch => ?_)⟩
  · cases o
    exacts [hd, hc.dur_nonneg _]
  · cases s with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hch
      simp
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hch
      obtain ⟨ht, har, hok⟩ := (RoundForm.domQB_validMid_iff _ (some s) a as).1 hv
      exact hc.clock_step s ht a har as ⟨hl, hok⟩ s'' hs''
  · cases s with
    | none => rfl
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hch
      exact hc.wait_eq s a as s''

/-- **A risk of failure does not lead out of the SemiMarkov domain**, with `0 ≤ p ≤ 1` (that `z`
is terminal is not asked): if the situation of `M` is admissible, so is that of
`M.failRisk s₀ z p ar ah`.  For `0 < p` weak coverage at the new state comes from a goal of
`s₀`, for `p = 0` from one of `z`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`, `ah`: the single actions at the new state
* `hM`: the situation of `M` is admissible
* `hp0`: `0 ≤ p`
* `hp1`: `p ≤ 1`

The result is that the situation of `M.failRisk s₀ z p ar ah` is admissible. -/
theorem levelCAdm_failRisk_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) (hM : (M.sit πr πh).Adm) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ((M.failRisk s₀ z p ar ah).sit (RoundModel.delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  obtain ⟨hF, hj, hc, hwait, hr⟩ := levelCAdm_laws_of_adm hM
  have hS : M.toRoundModel.LevelCOpsSim (M.failRisk s₀ z p ar ah).toRoundModel some :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ => rfl⟩
  have hP : (⟨[(some s₀, p), (some z, 1 - p)]⟩ : FinDist K (Option St)).IsProb := by
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [hp0, sub_nonneg.2 hp1]
    · simp [FinDist.mass]
  have hch : ∀ x', (⟨[(some s₀, p), (some z, 1 - p)]⟩ : FinDist K (Option St)).Charges x' →
      x' = some s₀ ∨ x' = some z := by
    rintro x' ⟨w, hw, -⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl rfl, Or.inr rfl]
  have hF' : (M.failRisk s₀ z p ar ah).toRoundForm.WF :=
    RoundForm.levelCAdm_wf_cover M.toRoundForm _ hF fun x => by
      cases x with
      | none =>
        refine Or.inr fun _ => ⟨ar, ah, rfl, fun _ => rfl, hP, fun s' hs' => ?_⟩
        rcases hch s' hs' with rfl | rfl
        · show M.rank s₀ < max (M.rank s₀) (M.rank z) + 1
          omega
        · show M.rank z < max (M.rank s₀) (M.rank z) + 1
          omega
      | some s => exact Or.inl ⟨s, some, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩
  have hcov : ∀ (ν : St → FinDist K (List Ah)) (ν' : Option St → FinDist K (List Ah)),
      (∀ s, ν' (some s) = ν s) → ν' none = FinDist.pure (List.replicate n ah) →
      M.toRoundForm.LevelCAdmDraws ν → (M.failRisk s₀ z p ar ah).toRoundForm.LevelCAdmDraws ν' :=
    fun ν ν' hs h0 h => RoundForm.levelCAdm_draws_cover _ _ ν ν' h fun x => by
      cases x with
      | none => exact Or.inr ⟨ah, fun _ => rfl, h0⟩
      | some s => exact Or.inl ⟨s, rfl, rfl, fun _ => rfl, hs s⟩
  have hwait' : ∀ x a as x', (M.failRisk s₀ z p ar ah).toRoundForm.validMid x a as = true →
      as.length = n → ((M.failRisk s₀ z p ar ah).trans x a as).Charges x' →
      ((M.failRisk s₀ z p ar ah).wait (.mid x a as) x').WF := by
    intro x a as x' hv hl hx'
    cases x with
    | none => exact WaitLaw.fixed_wf le_rfl
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hx'
      exact hwait s a as s'' hv hl hs''
  have hr' : IsPolicy (M.failRisk s₀ z p ar ah).robotMenu (RoundModel.delayPolicy πr ar) := by
    intro x
    cases x with
    | none =>
      exact ⟨fun a ha => by rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self ar,
        fun _ => FinDist.isProb_pure _⟩
    | some s => exact hr s
  have hT' := levelCAdm_isSemiMarkov_of _ hF' (hcov _ _ (fun _ => rfl) rfl hj)
    (fun h g hg => hcov _ _ (fun _ => rfl) rfl (hc h g hg)) hwait'
  have hπ' : ((M.failRisk s₀ z p ar ah).toRoundForm.toProfile (RoundModel.delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).IsPolicy := by
    obtain ⟨-, hh⟩ := M.toRoundForm.levelCOps_isPolicy_of_toProfile hM.2.1
    refine RoundForm.toProfile_isPolicy _ hr' fun h x => ?_
    cases x with
    | none =>
      exact ⟨fun a ha => by rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self ah,
        fun _ => FinDist.isProb_pure _⟩
    | some s => exact hh h s
  refine ⟨hT', hπ', ?_⟩
  intro i hi x hx
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
  have hsim := fun g s => levelCAdm_cap_sim M (M.failRisk s₀ z p ar ah) some hS hF hF' hr πh hr'
    (fun i => RoundModel.delayPolicy (πh i) ah) (fun _ => rfl) h g s
  obtain ⟨C, hC⟩ : ∃ C : Γ → Option St → K, ∀ g y, C g y =
      (M.failRisk s₀ z p ar ah).toHumanModel.cap (M.failRisk s₀ z p ar ah).toWorld.toEventGameForm
        (fun _ => 1) ((M.failRisk s₀ z p ar ah).toRoundForm.toProfile (RoundModel.delayPolicy πr ar)
          fun i => RoundModel.delayPolicy (πh i) ah) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round y) := ⟨_, fun _ _ => rfl⟩
  cases x with
  | mid _ _ _ => simp [SemiMarkovModel.sit, RoundState.stage] at hx
  | round x =>
    cases x with
    | none =>
      have key : ∀ g, C g none = p * C g (some s₀) + (1 - p) * C g (some z) := fun g => by
        rw [hC, hC, hC]
        refine (RoundForm.levelCAdm_gac_single (M.failRisk s₀ z p ar ah).toRoundForm hF'
          (M.failRisk s₀ z p ar ah).toWorld.toEventGameForm rfl (fun s a ha => (hr' s).1 a ha)
          (fun i => RoundModel.delayPolicy (πh i) ah) ((M.failRisk s₀ z p ar ah).cond h g)
          ((M.failRisk s₀ z p ar ah).target g) (x := none) (ar := ar) (ah := ah) rfl rfl rfl
          (fun _ => List.mem_singleton_self _) rfl).trans ?_
        have e1 : (M.failRisk s₀ z p ar ah).toRoundForm.trans none ar (List.replicate n ah)
            = ⟨[(some s₀, p), (some z, 1 - p)]⟩ := rfl
        rw [e1]
        simp only [FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, smul_eq_mul]
        rfl
      have hnn : ∀ g, (M.toHumanModel.goals (RoundMover.human h)).carrier g → ∀ y, 0 ≤ C g y :=
        fun g hg y => by
          rw [hC]
          exact IsSemiMarkov.cap_nonneg hT' hπ' (fun _ _ => ⟨zero_le_one, le_rfl⟩)
            (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩) rfl hg _
      rcases hp0.lt_or_eq with hp | hp
      · obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
          (.round s₀) rfl
        have h1 : 0 < C g (some s₀) :=
          lt_of_lt_of_eq hpos ((hsim g s₀).symm.trans (hC g (some s₀)).symm)
        have h2 : 0 < C g none := lt_of_lt_of_eq (add_pos_of_pos_of_nonneg (mul_pos hp h1)
          (mul_nonneg (sub_nonneg.2 hp1) (hnn g hg (some z)))) (key g).symm
        exact ⟨g, hg, lt_of_lt_of_eq h2 (hC g none)⟩
      · subst hp
        obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
          (.round z) rfl
        have h1 : 0 < C g (some z) :=
          lt_of_lt_of_eq hpos ((hsim g z).symm.trans (hC g (some z)).symm)
        have h2 : 0 < C g none := lt_of_lt_of_eq (by simpa using h1) (key g).symm
        exact ⟨g, hg, lt_of_lt_of_eq h2 (hC g none)⟩
    | some s =>
      obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
        (.round s) rfl
      exact ⟨g, hg, lt_of_lt_of_eq hpos (hsim g s).symm⟩

/-- **a risk of failure does not lead out of the SemiMarkov domain**: if `M` has the clock `dur`,
`clock`, its timed situation is admissible, `z` is terminal at the time of `s₀` and `0 < p ≤ 1`,
the timed situation of `M.failRisk s₀ z p ar ah` is admissible, its new state with the duration 0
and the time of `s₀`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `dur`, `clock`: the duration of the round from each state and the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`, `ah`: the single actions at the new state
* `hc`: `M` has the clock `dur`, `clock`
* `hM`: the timed situation of `M` is admissible
* `hz`: `z` is terminal
* `hzt`: `z` has the time of `s₀`
* `hp`: `0 < p`
* `hp1`: `p ≤ 1`

Status [proved, by `SemiMarkovModel.levelCAdm_failRisk_adm` and
`SemiMarkovModel.levelCOps_toWorld_timed`; neither `hz` nor `0 < p` is needed (only `0 ≤ p`)].

The result is that the timed situation of `M.failRisk s₀ z p ar ah` is admissible. -/
theorem failRisk_timedSit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (dur clock : St → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s₀ z : St) (p : K) (ar : Ar) (ah : Ah)
    (hc : M.HasClock dur clock) (hM : (M.timedSit dur clock πr πh).Adm)
    (hz : M.terminal z = true) (hzt : clock z = clock s₀) (hp : 0 < p) (hp1 : p ≤ 1) :
    ((M.failRisk s₀ z p ar ah).timedSit (fun o => o.elim 0 dur) (fun o => o.elim (clock s₀) clock)
      (RoundModel.delayPolicy πr ar) fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  have _ := hz
  have hch : ∀ x', (⟨[(some s₀, p), (some z, 1 - p)]⟩ : FinDist K (Option St)).Charges x' →
      x' = some s₀ ∨ x' = some z := by
    rintro x' ⟨w, hw, -⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl rfl, Or.inr rfl]
  refine ⟨levelCAdm_failRisk_adm M πr πh s₀ z p ar ah hM.1 hp.le hp1,
    levelCOps_toWorld_timed (M.failRisk s₀ z p ar ah) (dur := fun o => o.elim 0 dur)
      (clock := fun o => o.elim (clock s₀) clock) (fun o => ?_)
      (fun s a as s' hv hl hx => ?_) (fun s a as s' hv hl hx => ?_)⟩
  · cases o
    exacts [le_rfl, hc.dur_nonneg _]
  · cases s with
    | none =>
      rcases hch s' hx with rfl | rfl
      · simp
      · simp [hzt]
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hx
      obtain ⟨ht, har, hok⟩ := (RoundForm.domQB_validMid_iff _ (some s) a as).1 hv
      exact hc.clock_step s ht a har as ⟨hl, hok⟩ s'' hs''
  · cases s with
    | none => rfl
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hx
      exact hc.wait_eq s a as s''

end SemiMarkovModel

end SafeAgents
