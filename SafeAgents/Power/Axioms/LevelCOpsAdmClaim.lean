import SafeAgents.Power.Axioms.LevelCOpsAdm

/-!
# Claim: the operations on models of the Tick domain keep admissibility

The statements `TickModel.delay_sit_adm`, `TickModel.failRisk_sit_adm` and
`TickModel.randWait_sit_adm` of the selection of the level-C form (ruling 101), moved here
verbatim when proved, with the operations they speak of (`TickModel.failRisk`,
`TickModel.shiftCopy`, `TickModel.randWait`, `TickModel.randWaitPolicy`).  None asks the laws
`M.WF` of the model: admissibility gives the three laws that the image reads
(`TickModel.levelCAdm_laws_of_adm`).

Names of the helpers carry the prefix `levelCAdm`.
-/

namespace SafeAgents

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **an independent risk `1 − p` of failure before the state `s₀`**: the delay of duration 0
before `s₀` (`TickModel.delay`), whose new state leads to `s₀` with probability `p` and to the
state `z` (meant terminal, at the time of `s₀`) with probability `1 − p`.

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
def failRisk [Ring K] (M : TickModel n St Ar Ah Γ K) (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) :
    TickModel n (Option St) Ar Ah Γ K :=
  { M.delay s₀ ar ah false with
    trans := fun x a as =>
      match x with
      | none => ⟨[(some s₀, p), (some z, 1 - p)]⟩
      | some s => (M.trans s a as).map some
    rank := fun
      | none => max (M.rank s₀) (M.rank z) + 1
      | some s => M.rank s }

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **a delay does not lead out of the Tick domain**: if the situation of `M` is admissible, so
is that of the delay before `s₀`, with the single actions at the new state.  Status [proved,
without the laws `M.WF`: admissibility gives the three laws that the image reads, those of the
form, the conditional laws at the draws and the clock along the valid rounds
(`TickModel.levelCAdm_laws_of_adm`), and these suffice (`TickModel.levelCAdm_delay_adm`)].

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay (`true` for one unit of time)
* `hM`: the situation of `M` is admissible

The result is that the situation of `M.delay s₀ ar ah d` is admissible. -/
theorem delay_sit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) (hM : (M.sit πr πh).Adm) :
    ((M.delay s₀ ar ah d).sit (delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  exact levelCAdm_delay_adm M πr πh s₀ ar ah d hM

/-- **A risk of failure does not lead out of the Tick domain**, with `0 ≤ p ≤ 1` and the time of
`s₀` at `z` (that `z` is terminal is not asked): if the situation of `M` is admissible, so is that
of `M.failRisk s₀ z p ar ah`.  For `0 < p` weak coverage at the new state comes from a goal of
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
* `hzt`: `z` has the time of `s₀`
* `hp0`: `0 ≤ p`
* `hp1`: `p ≤ 1`

The result is that the situation of `M.failRisk s₀ z p ar ah` is admissible. -/
theorem levelCAdm_failRisk_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) (hM : (M.sit πr πh).Adm)
    (hzt : M.clock z = M.clock s₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((M.failRisk s₀ z p ar ah).sit (delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  obtain ⟨hF, hj, hc, hstep, hr⟩ := levelCAdm_laws_of_adm hM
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
  have hstep' : ∀ x a as x', (M.failRisk s₀ z p ar ah).toRoundForm.validMid x a as = true →
      as.length = n → ((M.failRisk s₀ z p ar ah).trans x a as).Charges x' →
      (M.failRisk s₀ z p ar ah).clock x' =
        (M.failRisk s₀ z p ar ah).clock x + (M.failRisk s₀ z p ar ah).durZ x := by
    intro x a as x' hv hl hx'
    cases x with
    | none =>
      rcases hch x' hx' with rfl | rfl
      · simp [failRisk, delay, durZ]
      · simp [failRisk, delay, durZ, hzt]
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hx'
      exact hstep s a as s'' hv hl hs''
  have hr' : IsPolicy (M.failRisk s₀ z p ar ah).robotMenu (delayPolicy πr ar) := by
    intro x
    cases x with
    | none =>
      exact ⟨fun a ha => by rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self ar,
        fun _ => FinDist.isProb_pure _⟩
    | some s => exact hr s
  have hT' := levelCAdm_isTick_of _ hF' (hcov _ _ (fun _ => rfl) rfl hj)
    (fun h g hg => hcov _ _ (fun _ => rfl) rfl (hc h g hg)) hstep'
  have hπ' : ((M.failRisk s₀ z p ar ah).toRoundForm.toProfile (delayPolicy πr ar)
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
        (fun _ => 1) ((M.failRisk s₀ z p ar ah).toRoundForm.toProfile (delayPolicy πr ar)
          fun i => RoundModel.delayPolicy (πh i) ah) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round y) := ⟨_, fun _ _ => rfl⟩
  cases x with
  | mid _ _ _ => simp [TickModel.sit, RoundState.stage] at hx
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
          exact IsTick.cap_nonneg hT' hπ' (fun _ _ => ⟨zero_le_one, le_rfl⟩)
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

/-- **a risk of failure does not lead out of the Tick domain**: if the situation of `M` is
admissible, `z` is terminal at the time of `s₀` and `0 < p ≤ 1`, the situation of
`M.failRisk s₀ z p ar ah` is admissible.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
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
* `hz`: `z` is terminal
* `hzt`: `z` has the time of `s₀`
* `hp`: `0 < p`
* `hp1`: `p ≤ 1`

Status [proved, by `TickModel.levelCAdm_failRisk_adm`, which needs neither `hz` nor `0 < p`
(only `0 ≤ p`)].

The result is that the situation of `M.failRisk s₀ z p ar ah` is admissible. -/
theorem failRisk_sit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) (hM : (M.sit πr πh).Adm) (hz : M.terminal z = true)
    (hzt : M.clock z = M.clock s₀) (hp : 0 < p) (hp1 : p ≤ 1) :
    ((M.failRisk s₀ z p ar ah).sit (delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  have _ := hz
  exact levelCAdm_failRisk_adm M πr πh s₀ z p ar ah hM hzt hp.le hp1

end TickModel

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **two copies of a model, the second one unit of time later**: the states `(s, false)` keep
the time of `s`, the states `(s, true)` have it plus 1; every law is that of `s`, within each
copy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `M`: the model

The result is a model on the states `St × Bool`. -/
def shiftCopy (M : TickModel n St Ar Ah Γ K) : TickModel n (St × Bool) Ar Ah Γ K where
  terminal := fun x => M.terminal x.1
  robotMenu := fun x => M.robotMenu x.1
  humanMenu := fun h x => M.humanMenu h x.1
  trans := fun x a as => (M.trans x.1 a as).map fun s => (s, x.2)
  rank := fun x => M.rank x.1
  goals := M.goals
  target := fun g x => M.target g x.1
  cond := fun h g x => M.cond h g x.1
  joint := fun x => M.joint x.1
  weight := ⟨(M.weight.entries.map fun e => ((e.1, false), e.2)) ++
    M.weight.entries.map fun e => ((e.1, true), e.2)⟩
  dur := fun x => M.dur x.1
  clock := fun x => M.clock x.1 + if x.2 then 1 else 0

/-- **a wait of a random duration before the state `s₀`** (ruling 104): in `M.shiftCopy`, a delay
of one unit before `(s₀, true)` (`TickModel.delay`), and before it a step of duration 0 to that
delay with probability `q` and to `(s₀, false)` with probability `1 − q` (`TickModel.failRisk`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[Ring K]`: the weights `q` and `1 − q`
* `M`: the model
* `s₀`: the state before which the wait is put
* `q`: the probability of the wait of one unit
* `ar`: the robot's single action at the new states
* `ah`: each human's single action at the new states

The result is a model on the states `Option (Option (St × Bool))`: `none` the step of the
chance, `some none` the delay. -/
def randWait [Ring K] (M : TickModel n St Ar Ah Γ K) (s₀ : St) (q : K) (ar : Ar) (ah : Ah) :
    TickModel n (Option (Option (St × Bool))) Ar Ah Γ K :=
  (M.shiftCopy.delay (s₀, true) ar ah true).failRisk none (some (s₀, false)) q ar ah

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- a player's policy on `M.randWait`: `πr` on both copies and the single action `ar` at the two
new states (for the robot and, entry by entry, for the humans).

* `St`, `K`, `A`: the states, the scalars and the player's actions (implicit)
* `[One K]`: the weight 1 of the point masses
* `πr`: the player's policy on the states of `M`
* `ar`: the player's action at the new states

The result is a policy on `Option (Option (St × Bool))`. -/
def randWaitPolicy {A : Type} [One K] (πr : St → FinDist K A) (ar : A) :
    Option (Option (St × Bool)) → FinDist K A :=
  RoundModel.delayPolicy (RoundModel.delayPolicy (fun x => πr x.1) ar) ar

/-- **The two copies keep admissibility**: if the situation of `M` is admissible, so is that of
`M.shiftCopy` under the policies read on the first component.  Each copy simulates `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `hM`: the situation of `M` is admissible

The result is that the situation of `M.shiftCopy` under `fun x => πr x.1` and
`fun i x => πh i x.1` is admissible. -/
theorem levelCAdm_shiftCopy_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (hM : (M.sit πr πh).Adm) :
    (M.shiftCopy.sit (fun x => πr x.1) fun i x => πh i x.1).Adm := by
  obtain ⟨hF, hj, hc, hstep, hr⟩ := levelCAdm_laws_of_adm hM
  obtain ⟨-, hh⟩ := M.toRoundForm.levelCOps_isPolicy_of_toProfile hM.2.1
  have hS : ∀ b, M.toRoundModel.LevelCOpsSim M.shiftCopy.toRoundModel fun s => (s, b) := fun b =>
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ => rfl⟩
  have hF' : M.shiftCopy.toRoundForm.WF :=
    RoundForm.levelCAdm_wf_cover M.toRoundForm _ hF fun x =>
      Or.inl ⟨x.1, fun s => (s, x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩
  have hcov : ∀ ν : St → FinDist K (List Ah), M.toRoundForm.LevelCAdmDraws ν →
      M.shiftCopy.toRoundForm.LevelCAdmDraws fun x => ν x.1 :=
    fun ν h => RoundForm.levelCAdm_draws_cover _ _ ν _ h fun x =>
      Or.inl ⟨x.1, rfl, rfl, fun _ => rfl, rfl⟩
  have hstep' : ∀ x a as x', M.shiftCopy.toRoundForm.validMid x a as = true →
      as.length = n → (M.shiftCopy.trans x a as).Charges x' →
      M.shiftCopy.clock x' = M.shiftCopy.clock x + M.shiftCopy.durZ x := by
    intro x a as x' hv hl hx'
    obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hx'
    have e := hstep x.1 a as s'' hv hl hs''
    simp only [shiftCopy, durZ] at e ⊢
    rw [e]
    by_cases hd : M.dur x.1 <;> by_cases hb : x.2 <;> simp [hd, hb]
  have hr' : IsPolicy M.shiftCopy.robotMenu fun x => πr x.1 := fun x => hr x.1
  refine ⟨levelCAdm_isTick_of _ hF' (hcov _ hj) (fun h g hg => hcov _ (hc h g hg)) hstep',
    M.shiftCopy.toRoundForm.toProfile_isPolicy hr' fun h x => hh h x.1, ?_⟩
  intro i hi x hx
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
  cases x with
  | mid _ _ _ => simp [TickModel.sit, RoundState.stage] at hx
  | round x =>
    obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
      (.round x.1) rfl
    exact ⟨g, hg, lt_of_lt_of_eq hpos (levelCAdm_cap_sim M M.shiftCopy (fun s => (s, x.2))
      (hS x.2) hF hF' hr πh hr' (fun i x => πh i x.1) (fun _ => rfl) h g x.1).symm⟩

/-- **a wait of a random duration does not lead out of the Tick domain**: if the situation of `M`
is admissible and `0 ≤ q ≤ 1`, so is that of `M.randWait s₀ q ar ah`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the wait is put
* `q`: the probability of the wait of one unit
* `ar`, `ah`: the single actions at the new states
* `hM`: the situation of `M` is admissible
* `hq`: `0 ≤ q`
* `hq1`: `q ≤ 1`

Status [proved: the two copies keep admissibility
(`TickModel.levelCAdm_shiftCopy_adm`), then the delay (`TickModel.levelCAdm_delay_adm`) and the
risk of failure (`TickModel.levelCAdm_failRisk_adm`) do].

The result is that the situation of `M.randWait s₀ q ar ah` is admissible. -/
theorem randWait_sit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (q : K) (ar : Ar) (ah : Ah) (hM : (M.sit πr πh).Adm) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ((M.randWait s₀ q ar ah).sit (randWaitPolicy πr ar)
      fun i => randWaitPolicy (πh i) ah).Adm := by
  have h1 := levelCAdm_shiftCopy_adm M πr πh hM
  have h2 := levelCAdm_delay_adm M.shiftCopy (fun x => πr x.1) (fun i x => πh i x.1) (s₀, true)
    ar ah true h1
  exact levelCAdm_failRisk_adm (M.shiftCopy.delay (s₀, true) ar ah true) _ _ none
    (some (s₀, false)) q ar ah h2 (by simp [delay, shiftCopy]) hq hq1

end TickModel

namespace TickModel

/-! ### Admissibility does not give the laws of the model -/

/-- **Admissibility gives the laws of the model** (false: `TickModel.not_levelCAdmGivesWF`; the
repair is `TickModel.levelCAdm_laws_of_adm`, the three laws that the image reads, which suffice
for the operations above): over the ordered field `K`, every model of the type `TickModel` whose
situation is admissible has its laws `M.WF`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality

The result is a proposition. -/
def LevelCAdmGivesWF (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] : Prop :=
  ∀ (n : ℕ) (St Ar Ah Γ : Type) [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah),
    (M.sit πr πh).Adm → M.WF

/-- **the counter-model of `TickModel.LevelCAdmGivesWF`**: one human and one terminal state, in
the target of the goal label, which the human lists twice.  The image does not see the repetition.

* `K`: the scalars
* `[Field K]`: the weights 0 and 1

The result is a model on the states `Unit`. -/
def levelCAdmCex (K : Type) [Field K] : TickModel 1 Unit Unit Unit Unit K where
  terminal := fun _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun _ _ _ => FinDist.pure ()
  rank := fun _ => 0
  goals := fun _ => [(), ()]
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := FinDist.pure ()
  dur := fun _ => false
  clock := fun _ => 0

/-- **Admissibility does not give the laws of the model** [proved]: the situation of
`TickModel.levelCAdmCex` is admissible (its state is terminal, so the image reads no law, and the
goal is reached at once), but its goal label is listed twice.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality

The result is `¬ TickModel.LevelCAdmGivesWF K`. -/
theorem not_levelCAdmGivesWF (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] : ¬ LevelCAdmGivesWF K := by
  intro hA
  have hp : IsPolicy (fun _ : Unit => [()]) fun _ : Unit => (FinDist.pure () : FinDist K Unit) :=
    fun _ => ⟨fun a _ => by simp, fun _ => FinDist.isProb_pure _⟩
  have hF : (levelCAdmCex K).toRoundForm.WF :=
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ h => (nomatch h)⟩
  have hW := hA 1 Unit Unit Unit Unit (levelCAdmCex K) (fun _ => FinDist.pure ())
    (fun _ _ => FinDist.pure ()) ⟨levelCAdm_isTick_of _ hF (fun _ _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h),
      RoundForm.toProfile_isPolicy _ hp fun _ => hp, fun i hi x hx => ?_⟩
  · have := hW.goals_nodup 0
    simp [levelCAdmCex] at this
  · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
    cases x with
    | mid _ _ _ => simp [TickModel.sit, RoundState.stage] at hx
    | round x =>
      refine ⟨(), List.mem_cons_self .., ?_⟩
      show 0 < (levelCAdmCex K).toHumanModel.cap (levelCAdmCex K).toWorld.toEventGameForm
        (fun _ => 1) ((levelCAdmCex K).toRoundForm.toProfile (fun _ => FinDist.pure ())
          fun _ _ => FinDist.pure ()) (RoundMover.human h) (fun _ _ => 0) () (RoundState.round x)
      rw [domQB_cap_eq]
      unfold EventGameForm.gac
      simp [RoundState.stage, RoundState.base, levelCAdmCex]

end TickModel

end SafeAgents
