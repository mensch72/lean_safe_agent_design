import SafeAgents.Models.Domains.SemiMarkovModel
import SafeAgents.Power.Axioms.Domains
import SafeAgents.Power.Axioms.RoundSim

/-!
# The operations of the SemiMarkov domain keep weak coverage

Adding a human, a delay and the time refinement (inserting copies) on the SemiMarkov domain as a
type (`SemiMarkovModel`): their capabilities and weak coverage, as on the Tick domain
(`SafeAgents/Power/Axioms/TickOps.lean`).  Moved from `Trial/Power/SemiMarkovModel.lean` in
Phase A (plan task 3.8 (b)), with names, statements and documentation comments unchanged; the
proofs and the helpers (prefix `domQB`) are new.  The laws of the round structure of the changed
models are those of their models of the Tick domain with no time (`toTick0`).
-/

namespace SafeAgents

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The capability of a human's goal in the image**: the reach capability of the goal's states at
the starts of rounds, under the policy that closes the image with the robot as the own mover and
the humans' law under the goal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model
* `G`: the event game form evaluated
* `w`: the weight of every move
* `π`: the profile
* `h`: the human
* `g`: the goal label
* `x`: the state

The result is the equation of `HumanModel.cap` with that `EventGameForm.gac`. -/
theorem domQB_cap_eq [Field K] [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (G : EventGameForm M.toRoundForm.sig (RoundState St Ar Ah) K)
    (w : Move M.toRoundForm.sig (RoundState St Ar Ah) → K) (π : Profile M.toRoundForm.sig K)
    (h : Fin n) (g : Γ) (x : RoundState St Ar Ah) :
    M.toHumanModel.cap G w π (RoundMover.human h) (fun _ _ => 0) g x
      = G.gac w (G.closeWith (fun i => decide (i = RoundMover.robot)) π
          (M.toRoundForm.toInfoPolicy (M.cond h g)))
          (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) x := rfl

/-- **The weight of a landing** in the image: the weight of the law of the wait of the round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the scalars
* `M`: the model
* `δ`: the weight of a law of waiting time
* `y`: the state before the landing
* `dst`: the landing

The result is the weight `δ (M.wait y dst.base)`. -/
theorem domQB_weight_chance [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K) (δ : WaitLaw K → K)
    (y dst : RoundState St Ar Ah) :
    M.toWorld.weight δ ⟨y, RoundMover.chance, y, RoundAct.go, dst⟩
      = δ (M.wait y dst.base) := rfl

/-- **The weight of a sub-move** in the image: the weight of no wait.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the scalars
* `M`: the model
* `δ`: the weight of a law of waiting time
* `m`: the move
* `hm`: `m` is not the landing of chance

The result is `δ WaitLaw.none`. -/
theorem domQB_weight_ne [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K) (δ : WaitLaw K → K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (hm : m.e ≠ RoundMover.chance) :
    M.toWorld.weight δ m = δ WaitLaw.none := by
  show δ (if m.e = RoundMover.chance then _ else _) = _
  simp only [hm, ↓reduceIte]

/-- **After a delay the capabilities at the old states are the old ones**, by induction on the rank.

* `k`: a natural number
* `s`: a state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model
* `hM`: the laws of `M`
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `l`: the law of the wait of the new round
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu
* `πh`: the humans' part of the profile of `M` (not read)
* `πh'`: the humans' part of the profile of the delayed model (not read)
* `δ`: the weight of a law of waiting time
* `h`: the human
* `g`: the goal label

The result: for every `k` and every state `s` of rank `k`, the capability at `round (some s)` in
the delayed model is that at `round s` in `M`. -/
theorem domQB_delay_some [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah) (δ : WaitLaw K → K) (h : Fin n) (g : Γ) :
    ∀ k (s : St), M.rank s = k →
    (M.delay s₀ ar ah l).toHumanModel.cap (M.delay s₀ ar ah l).toWorld.toEventGameForm
        ((M.delay s₀ ar ah l).toWorld.weight δ)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
        (RoundMover.human h)
        (fun _ _ => 0) g (RoundState.round (some s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  have hR := RoundForm.domQB_rankLaw M.toRoundForm hM.form M.toWorld.toEventGameForm rfl
  have hR' := RoundForm.domQB_rankLaw (M.delay s₀ ar ah l).toRoundForm
    (TickModel.delay_wf (toTick0_wf hM) s₀ ar ah false).form
    (M.delay s₀ ar ah l).toWorld.toEventGameForm rfl
  have hr0 : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s := fun s a ha => (hr s).1 a ha
  have hr0' : ∀ s a, (TickModel.delayPolicy πr ar s).Charges a →
      a ∈ (M.delay s₀ ar ah l).toRoundForm.robotMenu s := by
    rintro (_ | s) a ha
    · exact List.mem_singleton.2 (FinDist.Charges.of_pure ha)
    · exact hr0 s a ha
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  rw [domQB_cap_eq, domQB_cap_eq]
  unfold EventGameForm.gac
  split_ifs with h1 h2 h2
  · rfl
  · simp only [RoundState.stage, RoundState.base, delay, RoundModel.delay] at h1 h2
    simp_all
  · simp only [RoundState.stage, RoundState.base, delay, RoundModel.delay] at h1 h2
    simp_all
  · exact RoundForm.domQB_gacBelow_sim M.toRoundForm (M.delay s₀ ar ah l).toRoundForm _ rfl _ rfl
      hR hR' _ _ hr0 πh (M.cond h g) hr0' πh' ((M.delay s₀ ar ah l).cond h g) some rfl rfl
      (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) fun ar' as s₁ hv hl hs₁ => by
        obtain ⟨hs, har, hok⟩ := (RoundForm.domQB_validMid_iff _ s ar' as).1 hv
        have hlt := hM.form.rank_lt s hs ar' har as ⟨hl, hok⟩ s₁ hs₁
        have := ih _ (hk ▸ hlt) s₁ rfl
        rwa [domQB_cap_eq, domQB_cap_eq] at this

/-- **Inserting copies: a state that is not refined** has the old capability, if the landings from
it, which are lower, have it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model
* `hM`: the laws of `M`
* `A`: the refined states
* `ar`, `ah`: the single actions at an inserted round
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu
* `πh`: the humans' part of the profile of `M` (not read)
* `πh'`: the humans' part of the profile of the refined model (not read)
* `δ`: the weight of a law of waiting time
* `h`: the human
* `g`: the goal label
* `s`: the state of `M`
* `b`: the copy flag
* `hnr`: `(s, b)` is not refined
* `hnext`: the capability at `round (s₁, false)` is the old one at every state `s₁` of lower rank

The result is that the capability at `round (s, b)` in the refined model is that at `round s`
in `M`. -/
theorem domQB_insertCopy_nr [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (h : Fin n) (g : Γ) (s : St)
    (b : Bool) (hnr : TickModel.refined A (s, b) = false)
    (hnext : ∀ s₁, M.rank s₁ < M.rank s →
      (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
          ((M.insertCopy A ar ah).toWorld.weight δ)
          ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
          (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s₁, false))
        = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
            (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
            (RoundState.round s₁)) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, b))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  have hR := RoundForm.domQB_rankLaw M.toRoundForm hM.form M.toWorld.toEventGameForm rfl
  have hR' := RoundForm.domQB_rankLaw (M.insertCopy A ar ah).toRoundForm
    (TickModel.insertCopy_wf (toTick0_wf hM) A ar ah).form
    (M.insertCopy A ar ah).toWorld.toEventGameForm rfl
  have hr0 : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s := fun s a ha => (hr s).1 a ha
  have hr0' : ∀ x a, (TickModel.insertPolicy A πr ar x).Charges a →
      a ∈ (M.insertCopy A ar ah).toRoundForm.robotMenu x := by
    intro x a ha
    by_cases hx : TickModel.refined A x = true
    · simp only [TickModel.insertPolicy, hx, ↓reduceIte] at ha
      show a ∈ (if TickModel.refined A x then [ar] else M.robotMenu x.1)
      simp only [hx, ↓reduceIte]
      exact List.mem_singleton.2 (FinDist.Charges.of_pure ha)
    · simp only [TickModel.insertPolicy, hx, Bool.false_eq_true, ↓reduceIte] at ha
      show a ∈ (if TickModel.refined A x then [ar] else M.robotMenu x.1)
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact hr0 _ a ha
  rw [domQB_cap_eq, domQB_cap_eq]
  unfold EventGameForm.gac
  split_ifs with h1 h2 h2
  · rfl
  · simp only [RoundState.stage, RoundState.base, insertCopy, TickModel.insertCopy, toTick0]
      at h1 h2
    simp_all
  · simp only [RoundState.stage, RoundState.base, insertCopy, TickModel.insertCopy, toTick0]
      at h1 h2
    simp_all
  · refine RoundForm.domQB_gacBelow_sim M.toRoundForm (M.insertCopy A ar ah).toRoundForm _ rfl
      _ rfl hR hR' _ _ hr0 πh (M.cond h g) hr0' πh' ((M.insertCopy A ar ah).cond h g)
      (fun s₁ => (s₁, false)) ?_ ?_ (fun i => ?_) ?_ ?_ (fun a as => ?_) (fun a => ?_)
      (fun a as i x => ?_) (fun a as s₁ => ?_) fun ar' as s₁ hv hl hs₁ => ?_
    · show (if TickModel.refined A (s, b) then false else M.terminal s) = M.terminal s
      simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    · show (if TickModel.refined A (s, b) then [ar] else M.robotMenu s) = M.robotMenu s
      simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    · show (if TickModel.refined A (s, b) then [ah] else M.humanMenu i s) = M.humanMenu i s
      simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    · show (if TickModel.refined A (s, b) then FinDist.pure ar else πr s) = πr s
      simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    · show (if TickModel.refined A (s, b) then FinDist.pure (List.replicate n ah) else M.cond h g s)
        = M.cond h g s
      simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    · show (if TickModel.refined A (s, b) then FinDist.pure (s, true)
        else (M.trans s a as).map fun s => (s, false)) = _
      simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    · rw [domQB_weight_ne _ _ _ (by simp), domQB_weight_ne _ _ _ (by simp)]
    · rw [domQB_weight_ne _ _ _ (by simp), domQB_weight_ne _ _ _ (by simp)]
    · rw [domQB_weight_chance, domQB_weight_chance]
      show δ (if TickModel.refined A (s, b) then WaitLaw.fixed 0 else M.wait (.mid s a as) s₁) = _
      simp only [hnr, Bool.false_eq_true, ↓reduceIte]
      rfl
    · obtain ⟨hs, har, hok⟩ := (RoundForm.domQB_validMid_iff _ s ar' as).1 hv
      have hlt := hM.form.rank_lt s hs ar' har as ⟨hl, hok⟩ s₁ hs₁
      have := hnext s₁ hlt
      rwa [domQB_cap_eq, domQB_cap_eq] at this

/-- **Inserting copies: a refined state** has the capability of its copy, under a weight with
`δ none = 1` and `δ (fixed 0) = 1`: its inserted round leads to the copy surely.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model
* `hM`: the laws of `M`
* `A`: the refined states
* `ar`, `ah`: the single actions at an inserted round
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu
* `πh'`: the humans' part of the profile of the refined model (not read)
* `δ`: the weight of a law of waiting time
* `hδ`: no wait weighs 1
* `hδ0`: the wait of duration 0 weighs 1
* `h`: the human
* `g`: the goal label
* `s`: the state of `M`
* `hA`: `s` is refined

The result is that the capabilities at `round (s, false)` and at `round (s, true)` in the refined
model are equal. -/
theorem domQB_insertCopy_r [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (hδ0 : δ (WaitLaw.fixed 0) = 1) (h : Fin n) (g : Γ) (s : St) (hA : A s = true) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, false))
      = (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, true)) := by
  have href : TickModel.refined A (s, false) = true := by simp [TickModel.refined, hA]
  have hr0' : ∀ x a, (TickModel.insertPolicy A πr ar x).Charges a →
      a ∈ (M.insertCopy A ar ah).toRoundForm.robotMenu x := by
    intro x a ha
    by_cases hx : TickModel.refined A x = true
    · simp only [TickModel.insertPolicy, hx, ↓reduceIte] at ha
      show a ∈ (if TickModel.refined A x then [ar] else M.robotMenu x.1)
      simp only [hx, ↓reduceIte]
      exact List.mem_singleton.2 (FinDist.Charges.of_pure ha)
    · simp only [TickModel.insertPolicy, hx, Bool.false_eq_true, ↓reduceIte] at ha
      show a ∈ (if TickModel.refined A x then [ar] else M.robotMenu x.1)
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact (hr _).1 a ha
  have hw : ∀ m : Move (M.insertCopy A ar ah).toRoundForm.sig (RoundState (St × Bool) Ar Ah),
      m.e ≠ RoundMover.chance → (M.insertCopy A ar ah).toWorld.weight δ m = 1 := by
    intro m hm
    rw [domQB_weight_ne _ _ _ hm, hδ]
  rw [domQB_cap_eq, domQB_cap_eq]
  have e0 := EventGameForm.gac.eq_1 (M.insertCopy A ar ah).toWorld.toEventGameForm
  rw [e0, e0]
  have htg : (decide ((RoundState.round (s, false) : RoundState (St × Bool) Ar Ah).stage = 0) &&
      (M.insertCopy A ar ah).target g
        (RoundState.round (s, false) : RoundState (St × Bool) Ar Ah).base)
      = (decide ((RoundState.round (s, true) : RoundState (St × Bool) Ar Ah).stage = 0) &&
      (M.insertCopy A ar ah).target g
        (RoundState.round (s, true) : RoundState (St × Bool) Ar Ah).base) := rfl
  rw [htg]
  split_ifs with ht
  · rfl
  have e1 : (M.insertCopy A ar ah).cond h g (s, false) = FinDist.pure (List.replicate n ah) := by
    show (if TickModel.refined A (s, false) then FinDist.pure (List.replicate n ah)
      else M.cond h g s) = _
    simp [href]
  have e2 : ∀ a l, (M.insertCopy A ar ah).toRoundForm.trans (s, false) a l
      = FinDist.pure (s, true) := fun a l => by
    show (if TickModel.refined A (s, false) then FinDist.pure (s, true)
      else (M.trans s a l).map fun s => (s, false)) = _
    simp [href]
  have hj : ((M.insertCopy A ar ah).cond h g (s, false)).IsProb ∧
      ∀ as, ((M.insertCopy A ar ah).cond h g (s, false)).Charges as →
        (M.insertCopy A ar ah).toRoundForm.JointAction (s, false) as := by
    rw [e1]
    exact RoundForm.domQB_joint_pure (M.insertCopy A ar ah).toRoundForm (s, false) ah fun i => by
      show ah ∈ (if TickModel.refined A (s, false) then [ah] else M.humanMenu i s)
      simp [href]
  rw [RoundForm.domQB_gacBelow_round (M.insertCopy A ar ah).toRoundForm
    (TickModel.insertCopy_wf (toTick0_wf hM) A ar ah).form _ rfl _ hw hr0' πh' _ (s := (s, false))
    (by
      show (if TickModel.refined A (s, false) then false else M.terminal s) = false
      simp [href]) hj]
  have e3 : TickModel.insertPolicy A πr ar (s, false) = FinDist.pure ar := by
    simp [TickModel.insertPolicy, href]
  rw [e3, e1, FinDist.expect_pure, FinDist.expect_pure, e2, FinDist.expect_pure,
    domQB_weight_chance]
  show δ (if TickModel.refined A (s, false) then WaitLaw.fixed 0 else _) * _ = _
  simp only [href, ↓reduceIte, hδ0, one_mul]
  rw [e0]
  simp only [ht, Bool.false_eq_true, ↓reduceIte]

/-- **Adding a human keeps the capability of an old human's goal** (weight 1), if the old marginals
are kept, by induction on the rank and the chain rule.

* `k`: a natural number
* `s`: a state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `Γ'`: the goal labels of the new human
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model with `n` humans
* `hM`: the laws of `M`
* `menu`: the new human's menu at each state
* `goals'`: the new human's goal labels
* `target'`: the set of states of each new goal label
* `cond'`: the joint law of the `n + 1` humans while a human has a goal
* `joint'`: the joint law of the `n + 1` humans when no goal is conditioned on
* `hM'wf`: the laws of the model with the new human
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu
* `πh`: the humans' part of the profile of `M` (not read)
* `πh'`: the humans' part of the profile of the model with the new human (not read)
* `h`: the old human
* `g`: the goal label of `h`
* `hg`: `g` is a goal of `h`
* `hmarg`: the old marginal under `g` is kept at every state that is not terminal

The result: for every `k` and every state `s` of rank `k`, the capability of `h` for `inl g` at
`round s` in the model with the new human is that of `h` for `g` in `M`. -/
theorem domQB_addHuman_old {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah))
    (hM'wf : (M.addHuman menu goals' target' cond' joint').WF)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin (n + 1) → St → FinDist K Ah) (h : Fin n) (g : Γ) (hg : g ∈ M.goals h)
    (hmarg : ∀ s, M.terminal s = false →
      ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp) :
    ∀ k (s : St), M.rank s = k →
      (M.addHuman menu goals' target' cond' joint').toHumanModel.cap
          (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm (fun _ => 1)
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          (RoundMover.human h.castSucc) (fun _ _ => 0) (Sum.inl g) (RoundState.round s)
        = M.toHumanModel.cap M.toWorld.toEventGameForm (fun _ => 1)
            (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
            (RoundState.round s) := by
  have hR := RoundForm.domQB_rankLaw M.toRoundForm hM.form M.toWorld.toEventGameForm rfl
  have hR' := RoundForm.domQB_rankLaw (M.addHuman menu goals' target' cond' joint').toRoundForm
    hM'wf.form (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm rfl
  have hr0 : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s := fun s a ha => (hr s).1 a ha
  have hmem : Sum.inl g ∈ (M.addHuman menu goals' target' cond' joint').goals h.castSucc := by
    simp [addHuman, RoundModel.addHuman, hg]
  obtain ⟨V', hV'⟩ : ∃ V' : St → K, ∀ s₁, V' s₁ =
      (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.gac (fun _ => 1)
        ((M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.closeWith
          (fun i => decide (i = RoundMover.robot))
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toInfoPolicy
            ((M.addHuman menu goals' target' cond' joint').cond h.castSucc (Sum.inl g))))
        (fun x => decide (x.stage = 0) &&
          (M.addHuman menu goals' target' cond' joint').target (Sum.inl g) x.base)
        (fun _ => 0) (RoundState.round s₁) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : St → K, ∀ s₁, V s₁ =
      M.toWorld.toEventGameForm.gac (fun _ => 1)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy (M.cond h g)))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0)
        (RoundState.round s₁) := ⟨_, fun _ => rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  rw [domQB_cap_eq, domQB_cap_eq]
  unfold EventGameForm.gac
  split_ifs with h1 h2 h2
  · rfl
  · simp only [RoundState.stage, RoundState.base, addHuman, RoundModel.addHuman] at h1 h2
    simp_all
  · simp only [RoundState.stage, RoundState.base, addHuman, RoundModel.addHuman] at h1 h2
    simp_all
  cases hs : M.terminal s
  · rw [RoundForm.domQB_gacBelow_round (M.addHuman menu goals' target' cond' joint').toRoundForm
      hM'wf.form _ rfl _ (fun _ _ => rfl) hr0 πh' _ (s := s) hs
      (hM'wf.cond_joint _ _ hmem s hs),
      RoundForm.domQB_gacBelow_round M.toRoundForm hM.form _ rfl _ (fun _ _ => rfl) hr0 πh _ hs
        (hM.cond_joint h g hg s hs)]
    simp only [one_mul, ← hV', ← hV]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have har := hr0 s p.1 ⟨p.2, hp, hp0⟩
    refine Eq.trans (?_ : _ = ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).expect
      fun l => (M.trans s p.1 l).expect fun s₁ => V' s₁) ?_
    · rw [FinDist.expect_map]
      rfl
    rw [← FinDist.expect_toFinsupp, hmarg s hs, FinDist.expect_toFinsupp]
    refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    have hj := (hM.cond_joint h g hg s hs).2 q.1 ⟨q.2, hq, hq0⟩
    refine FinDist.expect_congr _ _ _ fun r hr' hr0' => ?_
    have hlt := hM.form.rank_lt s hs p.1 har q.1 hj r.1 ⟨r.2, hr', hr0'⟩
    have := ih _ (hk ▸ hlt) r.1 rfl
    rw [domQB_cap_eq, domQB_cap_eq, ← hV', ← hV] at this
    exact this
  · rw [RoundForm.domQB_gacBelow_terminal _ _ rfl hR' _ hr0 πh' _ _ hs,
      RoundForm.domQB_gacBelow_terminal _ _ rfl hR _ hr0 πh _ _ hs]

/-- **adding a human keeps weak coverage**, under the hypotheses of `TickModel.addHuman_weak`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `Γ'`: the goal labels of the new human
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model with `n` humans
* `hM`: the laws of `M` (`M.WF`)
* `menu`: the new human's menu at each state
* `goals'`: the new human's goal labels
* `target'`: the set of states of each new goal label
* `cond'`: the joint law of the `n + 1` humans' actions while a human has a goal (old or new)
* `joint'`: the joint law of the `n + 1` humans' actions when no goal is conditioned on
* `M'`: the model with the new human
* `hM'`: `M'` is `M.addHuman menu goals' target' cond' joint'`
* `hM'wf`: the laws of `M'`
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each of the `n + 1` humans in `M'`
* `hmarg`: the old marginals are kept: for every old human `h`, goal `g` of `h` and state `s` that
  is not terminal, the law of the first `n` actions under `cond' h (inl g) s` is `M.cond h g s`
* `hw`: weak coverage of `M` under `πr` and `πh`: at every state of stage 0 (the start of a round)
  every human has a goal with a positive capability (weight 1, continuation 0)
* `hnew`: the new human (`Fin.last n`) satisfies it in `M'`: at every state of stage 0 some new goal
  has a positive capability (weight 1, continuation 0)

The result is weak coverage of `M'` under `πr` and `πh'` for all `n + 1` humans at the states of
stage 0. -/
theorem addHuman_weak {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) {menu : St → List Ah}
    {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)} {M' : SemiMarkovModel (n + 1) St Ar Ah (Γ ⊕ Γ') K}
    (hM' : M' = M.addHuman menu goals' target' cond' joint') (hM'wf : M'.WF)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin (n + 1) → St → FinDist K Ah)
    (hmarg : ∀ (h : Fin n), ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
      ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0)
    (hnew : ∀ x : RoundState St Ar Ah, x.stage = 0 → ∃ g ∈ goals',
      0 < M'.toHumanModel.cap M'.toWorld.toEventGameForm (fun _ => 1)
        (M'.toRoundForm.toProfile πr πh') (RoundMover.human (Fin.last n)) (fun _ _ => 0)
        (Sum.inr g) x) :
    WeakCoverage M'.toWorld M'.toHumanModel (M'.toRoundForm.toProfile πr πh')
      ((List.finRange (n + 1)).map RoundMover.human) fun x => x.stage == 0 := by
  subst hM'
  intro i hi x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  cases x with
  | mid s' ar' as => simp [RoundState.stage] at hx
  | round s =>
    by_cases hj : j.val < n
    · obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.castSucc := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
      obtain ⟨g, hg, hpos⟩ := hw _ (List.mem_map.2 ⟨j', List.mem_finRange _, rfl⟩)
        (RoundState.round s) rfl
      replace hg : g ∈ M.goals j' := hg
      refine ⟨Sum.inl g, ?_, ?_⟩
      · show Sum.inl g ∈ (M.addHuman menu goals' target' cond' joint').goals j'.castSucc
        simpa [addHuman, RoundModel.addHuman] using hg
      · rw [domQB_addHuman_old M hM menu goals' target' cond' joint' hM'wf hr πh πh' j' g hg
          (hmarg j' g hg) _ s rfl]
        exact hpos
    · obtain rfl : j = Fin.last n := Fin.ext (by simp; omega)
      obtain ⟨g, hg, hpos⟩ := hnew (RoundState.round s) rfl
      refine ⟨Sum.inr g, ?_, hpos⟩
      show Sum.inr g ∈ (M.addHuman menu goals' target' cond' joint').goals (Fin.last n)
      simpa [addHuman, RoundModel.addHuman] using hg

/-- **the capabilities after a delay**: with a weight under which no wait weighs 1, the capability
of every goal at the new state is the weight of the law of the delay times the capability at
`s₀`; at the old states it is the old capability.
In a formula, with `C` the capability (`HumanModel.cap`, weight `toWorld.weight δ`, continuation 0)
of `M` under `πr`, `πh`, and `C'` that of the delayed model under `TickModel.delayPolicy πr ar`,
`πh'`: `C'_h^g(none) = δ(…) · C_h^g(s₀)` and `C'_h^g(some s) = C_h^g(s)`, at the starts of rounds.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the SemiMarkov domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `s₀`: the state before which the delay is put
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state
* `l`: the law of the wait of the new round
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `Option St` of the delayed model
* `δ`: the discount weight of a law of waiting time; a move weighs `δ` of the law of its wait
  (`toWorld.weight δ`)
* `hδ`: no wait weighs 1, `δ WaitLaw.none = 1`
* `h`: the human
* `g`: the goal label
* `s`: a state of `M`

The result is the conjunction of the two equations: at the start of the round at the new state
`none`, the new capability is `δ l`, the weight of the law of the delay, times the old one at the
start of the round at `s₀`; at `some s` it is the old one at `s`. -/
theorem delay_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (h : Fin n) (g : Γ) (s : St) :
    (M.delay s₀ ar ah l).toHumanModel.cap (M.delay s₀ ar ah l).toWorld.toEventGameForm
        ((M.delay s₀ ar ah l).toWorld.weight δ)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round none)
      = δ l * M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s₀) ∧
    (M.delay s₀ ar ah l).toHumanModel.cap (M.delay s₀ ar ah l).toWorld.toEventGameForm
        ((M.delay s₀ ar ah l).toWorld.weight δ)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (some s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  have some_eq := fun s => domQB_delay_some M hM s₀ ar ah l hr πh πh' δ h g _ s rfl
  refine ⟨?_, some_eq s⟩
  have hr0' : ∀ s a, (TickModel.delayPolicy πr ar s).Charges a →
      a ∈ (M.delay s₀ ar ah l).toRoundForm.robotMenu s := by
    rintro (_ | s) a ha
    · exact List.mem_singleton.2 (FinDist.Charges.of_pure ha)
    · exact (hr s).1 a ha
  have hw : ∀ m : Move (M.delay s₀ ar ah l).toRoundForm.sig (RoundState (Option St) Ar Ah),
      m.e ≠ RoundMover.chance → (M.delay s₀ ar ah l).toWorld.weight δ m = 1 := by
    intro m hm
    show δ (if m.e = RoundMover.chance then _ else _) = 1
    simp only [hm, ↓reduceIte, hδ]
  rw [← some_eq s₀, domQB_cap_eq, domQB_cap_eq]
  have e0 := EventGameForm.gac.eq_1 (M.delay s₀ ar ah l).toWorld.toEventGameForm
  rw [e0, e0]
  simp only [show (decide ((RoundState.round none : RoundState (Option St) Ar Ah).stage = 0) &&
    (M.delay s₀ ar ah l).target g (RoundState.round none).base) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [RoundForm.domQB_gacBelow_round (M.delay s₀ ar ah l).toRoundForm
    (TickModel.delay_wf (toTick0_wf hM) s₀ ar ah false).form _ rfl _ hw hr0' πh' _ (s := none) rfl
    (RoundForm.domQB_joint_pure _ none ah fun _ => List.mem_singleton.2 rfl)]
  have e1 : (M.delay s₀ ar ah l).cond h g none = FinDist.pure (List.replicate n ah) := rfl
  have e2 : ∀ a l', (M.delay s₀ ar ah l).toRoundForm.trans none a l' = FinDist.pure (some s₀) :=
    fun _ _ => rfl
  have e3 : TickModel.delayPolicy πr ar none = FinDist.pure ar := rfl
  rw [e3, e1, FinDist.expect_pure, FinDist.expect_pure, e2, FinDist.expect_pure]
  rfl

/-- **a delay keeps weak coverage**, as `TickModel.delay_weak`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the SemiMarkov domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `s₀`: the state before which the delay is put
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state
* `l`: the law of the wait of the new round
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `Option St` of the delayed model
* `hw`: weak coverage of `M` under `πr` and `πh`: at every state of stage 0 (the start of a round)
  every human has a goal with a positive capability (weight 1, continuation 0)

The result is weak coverage of `M.delay s₀ ar ah l` under the robot's policy
`TickModel.delayPolicy πr ar` (the point mass on `ar` at the new state, `πr` elsewhere) and
`πh'`, at the states of stage 0. -/
theorem delay_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.delay s₀ ar ah l).toWorld (M.delay s₀ ar ah l).toHumanModel
      ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  intro i hi x hx
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
  have hw1 : ((M.delay s₀ ar ah l).toWorld.weight fun _ => (1 : K)) = fun _ => 1 := rfl
  have hw0 : (M.toWorld.weight fun _ => (1 : K)) = fun _ => 1 := rfl
  cases x with
  | mid s' ar' as => simp [RoundState.stage] at hx
  | round s' =>
    cases s' with
    | none =>
      obtain ⟨g, hg, hpos⟩ := hw _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
        (RoundState.round s₀) rfl
      refine ⟨g, hg, ?_⟩
      have := (delay_cap M hM s₀ ar ah l hr πh πh' (fun _ => 1) rfl h g s₀).1
      simp only [hw1, hw0, one_mul] at this
      rw [this]
      exact hpos
    | some s =>
      obtain ⟨g, hg, hpos⟩ := hw _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
        (RoundState.round s) rfl
      refine ⟨g, hg, ?_⟩
      have := (delay_cap M hM s₀ ar ah l hr πh πh' (fun _ => 1) rfl h g s).2
      simp only [hw1, hw0] at this
      rw [this]
      exact hpos

/-- **(R0) at the level of capabilities**: with a weight under which no wait and the wait of
duration 0 weigh 1, the capability of every goal at the original and at the copy of a state
equals the old capability at the state.
In a formula, with `C` and `C'` the capabilities (weight `toWorld.weight δ`, continuation 0) of `M`
under `πr`, `πh` and of the refined model under `TickModel.insertPolicy A πr ar`, `πh'`: `C'_h^g((s,
b)) = C_h^g(s)` at the starts of rounds, for `b` false (the original) and true (the copy).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the SemiMarkov domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `A`: the states to refine (a copy is inserted before each start state `s` with `A s`)
* `ar`: the robot's single action at an inserted round
* `ah`: each human's single action at an inserted round
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `St × Bool` of the refined model
* `δ`: the discount weight of a law of waiting time; a move weighs `δ` of the law of its wait
  (`toWorld.weight δ`)
* `hδ`: no wait weighs 1, `δ WaitLaw.none = 1`
* `hδ0`: the wait of duration 0 weighs 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `g`: the goal label
* `s`: a state of `M`
* `b`: the copy flag (`false` the original of `s`, `true` its copy)

The result is that equation. -/
theorem insertCopy_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (hδ0 : δ (WaitLaw.fixed 0) = 1) (h : Fin n) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, b))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  have key : ∀ k (s : St), M.rank s = k → ∀ b,
      (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
          ((M.insertCopy A ar ah).toWorld.weight δ)
          ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
          (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, b))
        = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
            (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
            (RoundState.round s) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro s hk b
    have hnext := fun s₁ (hlt : M.rank s₁ < M.rank s) => ih _ (hk ▸ hlt) s₁ rfl false
    have hcopy := domQB_insertCopy_nr M hM A ar ah hr πh πh' δ h g s true rfl hnext
    cases hb : TickModel.refined A (s, b)
    · exact domQB_insertCopy_nr M hM A ar ah hr πh πh' δ h g s b hb hnext
    · have hb' : b = false ∧ A s = true := by simpa [TickModel.refined] using hb
      obtain ⟨rfl, hA⟩ := hb'
      rw [domQB_insertCopy_r M hM A ar ah hr πh' δ hδ hδ0 h g s hA]
      exact hcopy
  exact key _ s rfl b

/-- **inserting copies keeps weak coverage**, with the transported robot policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the SemiMarkov domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `A`: the states to refine (a copy is inserted before each start state `s` with `A s`)
* `ar`: the robot's single action at an inserted round
* `ah`: each human's single action at an inserted round
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `St × Bool` of the refined model
* `hw`: weak coverage of `M` under `πr` and `πh`: at every state of stage 0 (the start of a round)
  every human has a goal with a positive capability (weight 1, continuation 0)

The result is weak coverage of `M.insertCopy A ar ah` under the robot's policy
`TickModel.insertPolicy A πr ar` (the single action `ar` at an inserted round) and `πh'`, at the
states of stage 0. -/
theorem insertCopy_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.insertCopy A ar ah).toWorld (M.insertCopy A ar ah).toHumanModel
      ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  intro i hi x hx
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
  have hw1 : ((M.insertCopy A ar ah).toWorld.weight fun _ => (1 : K)) = fun _ => 1 := rfl
  have hw0 : (M.toWorld.weight fun _ => (1 : K)) = fun _ => 1 := rfl
  cases x with
  | mid s' ar' as => simp [RoundState.stage] at hx
  | round x =>
    obtain ⟨s, b⟩ := x
    obtain ⟨g, hg, hpos⟩ := hw _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
      (RoundState.round s) rfl
    refine ⟨g, hg, ?_⟩
    have := insertCopy_cap M hM A ar ah hr πh πh' (fun _ => 1) rfl rfl h g s b
    simp only [hw1, hw0] at this
    rw [this]
    exact hpos

end SemiMarkovModel

end SafeAgents
