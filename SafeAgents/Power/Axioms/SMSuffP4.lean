import SafeAgents.Power.Axioms.SMLevelsWF
import SafeAgents.Power.Axioms.SMSuffP
import SafeAgents.Power.Axioms.SMSuffPW
import SafeAgents.Power.Axioms.SemiMarkovOps

/-!
# (P4a) with the laws of the models for the weighted log-sum aggregate

The aggregate `smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ` of
`SafeAgents/Power/Axioms/SMSuffP.lean` meets (P4a) with the laws of the models
(`AxiomP4aSMWF`, `smWLogSumPP_axiomP4aSMWF`), for `ξ > 0`:

* `SemiMarkovModel.addHuman_cap_old`: adding a human keeps the capability of an old human's goal
  under the weight `δ` of the law of the wait of every move, where `δ` gives no wait the weight 1
  (the lemma `SemiMarkovModel.domQB_addHuman_old` has the weight 1): the waits of the model with
  the new human read the actions of the old humans only, so the weight of a landing is a function
  of them;
* `addHuman_ipv_old`: so the old humans keep their powers `λ ld Σ_g C_g` with the discount weights
  of `levelCEndGAC ω`;
* `smWLogSumPP_axiomP4aSMWF`: the aggregate with the new human is `−κ ld (S + 2^(−ξ I_new))`,
  `S` the old sum, which tends to `−κ ld S` as `I_new` grows.

With the transfer `axiomP4aSMWF_sinWeight` (`PPObject.sinWeight` meets the variant where `P` does)
these refute the variant `SMFirstTheoremPWeightedWF` of the claim (trial
`Trial/Power/SMCounterWF.lean`).
-/

namespace SafeAgents

open Set

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Adding a human keeps the capability of an old human's goal, under the weights of the waits**:
as `domQB_addHuman_old`, with the weight `δ` of the law of the wait of every move in place of 1,
where `δ` gives no wait the weight 1: the wait of a landing in the model with the new human is
that of the old model at the old humans' actions, so the chain rule over a round carries.

* `k`: a natural number
* `s`: the state of the model
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `Γ'`: the goal labels of the new human (implicit)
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
* `πr`: the robot's policy (implicit)
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile of `M` (not read)
* `πh'`: the humans' part of the profile of the model with the new human (not read)
* `δ`: the weight of a law of waiting time
* `hδ`: no wait has the weight 1
* `h`: the old human
* `g`: the goal label of `h`
* `hg`: `g` is a goal of `h`
* `hmarg`: the old marginal under `g` is kept at every state that is not terminal

The result: for every `k` and every state `s` of rank `k`, the capability of `h` for `inl g` at
`round s` with the weights `δ` in the model with the new human is that of `h` for `g` in `M`. -/
theorem addHuman_cap_old {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah))
    (hM'wf : (M.addHuman menu goals' target' cond' joint').WF)
    {πr : St → FinDist K Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s)
    (πh : Fin n → St → FinDist K Ah) (πh' : Fin (n + 1) → St → FinDist K Ah)
    (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1) (h : Fin n) (g : Γ) (hg : g ∈ M.goals h)
    (hmarg : ∀ s, M.terminal s = false →
      ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp) :
    ∀ k (s : St), M.rank s = k →
      (M.addHuman menu goals' target' cond' joint').toHumanModel.cap
          (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm
          ((M.addHuman menu goals' target' cond' joint').toWorld.weight δ)
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          (RoundMover.human h.castSucc) (fun _ _ => 0) (Sum.inl g) (RoundState.round s)
        = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
            (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
            (RoundState.round s) := by
  have hR := RoundForm.domQB_rankLaw M.toRoundForm hM.form M.toWorld.toEventGameForm rfl
  have hR' := RoundForm.domQB_rankLaw (M.addHuman menu goals' target' cond' joint').toRoundForm
    hM'wf.form (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm rfl
  have hw : ∀ m : Move M.toRoundForm.sig (RoundState St Ar Ah), m.e ≠ RoundMover.chance →
      M.toWorld.weight δ m = 1 := fun m hm => by rw [domQB_weight_ne _ _ _ hm, hδ]
  have hw' : ∀ m : Move (M.addHuman menu goals' target' cond' joint').toRoundForm.sig
      (RoundState St Ar Ah), m.e ≠ RoundMover.chance →
      (M.addHuman menu goals' target' cond' joint').toWorld.weight δ m = 1 := fun m hm => by
    rw [domQB_weight_ne _ _ _ hm, hδ]
  have hmem : Sum.inl g ∈ (M.addHuman menu goals' target' cond' joint').goals h.castSucc := by
    simp [addHuman, RoundModel.addHuman, hg]
  obtain ⟨V', hV'⟩ : ∃ V' : St → K, ∀ s₁, V' s₁ =
      (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.gac
        ((M.addHuman menu goals' target' cond' joint').toWorld.weight δ)
        ((M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.closeWith
          (fun i => decide (i = RoundMover.robot))
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toInfoPolicy
            ((M.addHuman menu goals' target' cond' joint').cond h.castSucc (Sum.inl g))))
        (fun x => decide (x.stage = 0) &&
          (M.addHuman menu goals' target' cond' joint').target (Sum.inl g) x.base)
        (fun _ => 0) (RoundState.round s₁) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : St → K, ∀ s₁, V s₁ =
      M.toWorld.toEventGameForm.gac (M.toWorld.weight δ)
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
      hM'wf.form _ rfl _ hw' hr πh' _ (s := s) hs
      (hM'wf.cond_joint _ _ hmem s hs),
      RoundForm.domQB_gacBelow_round M.toRoundForm hM.form _ rfl _ hw hr πh _ hs
        (hM.cond_joint h g hg s hs)]
    simp only [← hV', ← hV]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have har := hr s p.1 ⟨p.2, hp, hp0⟩
    refine Eq.trans (?_ : _ = ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).expect
      fun l => (M.trans s p.1 l).expect fun s₁ =>
        M.toWorld.weight δ ⟨.mid s p.1 l, RoundMover.chance, .mid s p.1 l, RoundAct.go,
          .round s₁⟩ * V' s₁) ?_
    · rw [FinDist.expect_map]
      rfl
    rw [← FinDist.expect_toFinsupp, hmarg s hs, FinDist.expect_toFinsupp]
    refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    have hj := (hM.cond_joint h g hg s hs).2 q.1 ⟨q.2, hq, hq0⟩
    refine FinDist.expect_congr _ _ _ fun r hr' hr0' => ?_
    have hlt := hM.form.rank_lt s hs p.1 har q.1 hj r.1 ⟨r.2, hr', hr0'⟩
    have := ih _ (hk ▸ hlt) r.1 rfl
    rw [domQB_cap_eq, domQB_cap_eq, ← hV', ← hV] at this
    rw [this]
  · rw [RoundForm.domQB_gacBelow_terminal _ _ rfl hR' _ hr πh' _ _ hs,
      RoundForm.domQB_gacBelow_terminal _ _ rfl hR _ hr πh _ _ hs]

end SemiMarkovModel

/-! ### The old humans keep their powers -/

/-- **the object at a start state is the capability with the discount weights**: no move inside
an event lands at a start state.

* `ω`: the rate (implicit)
* `σ`: the situation
* `hst`: the start states of `σ` are start states of its form
* `x`: the state (implicit)
* `hx`: `x` is a start state
* `h`: the human
* `g`: the goal

The result is `σ.capv (levelCEndGAC ω) h g x = σ.H.cap σ.W.toEventGameForm
(levelCEndWeight ω σ.W) σ.π h (fun _ _ => 0) g x`. -/
theorem levelCEnd_capv_start {ω : ℝ} (σ : SemiMarkovSit ℝ)
    (hst : σ.W.toEventGameForm.StartStates σ.start) {x : σ.X} (hx : σ.start x = true)
    (h : σ.S.M) (g : σ.Γ) :
    σ.capv (levelCEndGAC ω) h g x
      = σ.H.cap σ.W.toEventGameForm (levelCEndWeight ω σ.W) σ.π h (fun _ _ => 0) g x := by
  unfold SemiMarkovSit.capv levelCEndGAC
  dsimp only
  split_ifs with hc
  · exact absurd hc (levelCEnd_not_sub_of_start _ hst hx)
  · rfl

open Classical in
/-- **adding a human keeps the powers of the old humans**, for `smLdSumIP (levelCEndGAC ω) λ`, on
well-formed models: each capability `C_g` at `round s` is the capability with the discount weights
of `levelCEndGAC ω` (`round s` is a start state, where no move inside an event lands), which
`SemiMarkovModel.addHuman_cap_old` keeps, and the goals of the old human `h` in the model with
the new human are those of `h`, as `inl g`.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of old humans, the states, the actions, the old
  and the new goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model with `n` humans
* `hM`: the laws of `M`
* `πr`: the robot's policy
* `πh`: the humans' policies in `M`
* `hA`: the situation of `M` is admissible
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `πh'`: the humans' policies in the model with the new human
* `hM'`: the laws of the model with the new human
* `hA'`: its situation is admissible
* `hK`: the old behaviour is kept (`KeepsOldBehaviour`)
* `h`: the old human
* `s`: the state of the model

The result is that the power of `h` at `round s` is the same in the two situations. -/
theorem addHuman_ipv_old {ω lam : ℝ} {n : ℕ} {St Ar Ah Γ Γ' : Type} [DecidableEq St]
    [DecidableEq Ar] [DecidableEq Ah] (M : SemiMarkovModel n St Ar Ah Γ ℝ) (hM : M.WF)
    (πr : St → FinDist ℝ Ar) (πh : Fin n → St → FinDist ℝ Ah) (hA : (M.sit πr πh).Adm)
    (menu : St → List Ah) (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (πh' : Fin (n + 1) → St → FinDist ℝ Ah)
    (hM' : (M.addHuman menu goals' target' cond' joint').WF)
    (hA' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').Adm)
    (hK : M.toRoundModel.KeepsOldBehaviour goals' cond' joint') (h : Fin n) (s : St) :
    ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
        (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human h.castSucc) (RoundState.round s)
      = (M.sit πr πh).ipv (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human h)
          (RoundState.round s) := by
  have hr : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s := fun s a ha => by
    have := hA.2.1.onMenu RoundMover.robot (s, none) (RoundAct.r a)
      (FinDist.charges_map_iff.2 ⟨a, ha, rfl⟩)
    obtain ⟨a', ha', he⟩ := List.mem_map.1 this
    cases he
    exact ha'
  have hgoals : (M.addHuman menu goals' target' cond' joint').goals h.castSucc
      = (M.goals h).map Sum.inl := by
    simp [SemiMarkovModel.addHuman, RoundModel.addHuman]
  have hL' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').H.goals
      (RoundMover.human h.castSucc) = GoalSet.listed ((M.goals h).map Sum.inl)
        (fun g x => decide (x.stage = 0) &&
          (M.addHuman menu goals' target' cond' joint').target g x.base) fun _ => 1 := by
    show GoalSet.listed ((M.addHuman menu goals' target' cond' joint').goals h.castSucc) _ _ = _
    rw [hgoals]
    rfl
  have hL : (M.sit πr πh).H.goals (RoundMover.human h) = GoalSet.listed (M.goals h)
      (fun g x => decide (x.stage = 0) && M.target g x.base) fun _ => 1 := rfl
  rw [SemiMarkovSit.ipv_smLdSumIP ((M.addHuman menu goals' target' cond' joint').sit πr πh')
      (levelCEndGAC ω) lam hL' (RoundState.round s),
    SemiMarkovSit.ipv_smLdSumIP (M.sit πr πh) (levelCEndGAC ω) lam hL (RoundState.round s)]
  congr 2
  refine (@List.sum_toFinset _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _
    ((hM.goals_nodup h).map Sum.inl_injective)).trans (Eq.trans ?_
      (@List.sum_toFinset _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _
        (hM.goals_nodup h)).symm)
  refine congrArg List.sum (List.map_map.trans (List.map_congr_left fun g hg => ?_))
  exact (levelCEnd_capv_start _ hA'.1.starts rfl _ _).trans
    ((SemiMarkovModel.addHuman_cap_old M hM menu goals' target' cond' joint' hM' hr πh πh' _
      (levelCEnd_discount_none ω (expFactor ω)) h g hg (fun s _ => hK.2.1 h g hg s) _ s
      rfl).trans (levelCEnd_capv_start _ hA.1.starts rfl _ _).symm)

/-- **the weighted log-sum aggregate in the situation of a model** is `−κ ld Σ_i 2^(−ξ I_i)`,
the sum over the humans of the model: they are counted at every state, with the weight 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `I`: the individual power object
* `κ`, `ξ`: the factors of the form
* `x`: the state

The result is `(M.sit πr πh).ppv (smWLogSumPP I κ ξ) x = −κ ld Σ_i 2^(−ξ I_i(x))`. -/
theorem sit_ppv_smWLogSumPP {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar]
    [DecidableEq Ah] (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (πh : Fin n → St → FinDist ℝ Ah) (I : IPObject ℝ) (κ ξ : ℝ) (x : RoundState St Ar Ah) :
    (M.sit πr πh).ppv (smWLogSumPP I κ ξ) x
      = -κ * Real.logb 2 (∑ i : Fin n,
          (2 : ℝ) ^ (-(ξ * (M.sit πr πh).ipv I (RoundMover.human i) x))) := by
  rw [Fin.sum_univ_def]
  show -κ * Real.logb 2 ((((List.finRange n).map RoundMover.human).map fun h =>
    (1 : ℝ) * (2 : ℝ) ^ (-(ξ * (M.sit πr πh).ipv I h x))).sum) = _
  congr 2
  exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun i _ => one_mul (_ : ℝ)))

/-! ### (P4a) with the laws of the models -/

/-- **(P4a) with the laws of the models for the weighted log-sum aggregate**, `ξ > 0`: with unit
weights the aggregate at `round s` is `−κ ld S` with `S = Σ_h 2^(−ξ I_h)` over the old humans,
and with the new human `−κ ld (S + 2^(−ξ I_new))` (`addHuman_ipv_old`), which lies within `ε` of
`−κ ld S` once `2^(−ξ I_new) < η`, `η` the modulus of continuity of `−κ ld` at `S`, that is once
`I_new > −(ld η)/ξ`.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hξ`: `0 < ξ`

The result is `AxiomP4aSMWF (smLdSumIP (levelCEndGAC ω) λ)
(smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ)`. -/
theorem smWLogSumPP_axiomP4aSMWF {ω lam κ ξ : ℝ} (hξ : 0 < ξ) :
    AxiomP4aSMWF (smLdSumIP (levelCEndGAC ω) lam)
      (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) := by
  intro n St Ar Ah Γ _ _ _ M πr πh s hM hA _ hne ε hε
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => hne (by subst h0; rfl)
  set S : ℝ := ∑ i : Fin n, (2 : ℝ) ^ (-(ξ * (M.sit πr πh).ipv (smLdSumIP (levelCEndGAC ω) lam)
    (RoundMover.human i) (RoundState.round s))) with hSdef
  have hS : 0 < S := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos two_pos _)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have e₀ : (M.sit πr πh).ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ)
      (RoundState.round s) = -κ * Real.logb 2 S :=
    sit_ppv_smWLogSumPP M πr πh _ κ ξ _
  obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
    ((firstP_negLogb_continuousOn κ).continuousAt (Ioi_mem_nhds hS)) ε hε
  refine ⟨-Real.logb 2 η / ξ, fun {Γ'} menu goals' target' cond' joint' πh' hM' hA' _ _ hK hB => ?_⟩
  set t : ℝ := (2 : ℝ) ^ (-(ξ * ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
    (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human (Fin.last n)) (RoundState.round s)))
    with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos two_pos _
  have ht : t < η := by
    have h1 : -(ξ * ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
        (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human (Fin.last n)) (RoundState.round s))
        < Real.logb 2 η := by
      have h2 := mul_lt_mul_of_pos_left hB hξ
      rw [mul_div_cancel₀ _ hξ.ne'] at h2
      linarith
    calc t < (2 : ℝ) ^ Real.logb 2 η := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
      _ = η := Real.rpow_logb two_pos (by norm_num) hη
  have hold : ∀ i : Fin n, ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
      (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human i.castSucc) (RoundState.round s)
      = (M.sit πr πh).ipv (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human i)
        (RoundState.round s) := fun i =>
    addHuman_ipv_old M hM πr πh hA menu goals' target' cond' joint' πh' hM' hA' hK i s
  have e₁ : ((M.addHuman menu goals' target' cond' joint').sit πr πh').ppv
      (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) (RoundState.round s)
      = -κ * Real.logb 2 (S + t) := by
    rw [sit_ppv_smWLogSumPP, Fin.sum_univ_castSucc]
    simp only [hold]
    rfl
  rw [e₀, e₁]
  have := hlog (x := S + t) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
    exact ht)
  rwa [Real.dist_eq] at this

/-! ### The perturbed aggregate -/

/-- **the perturbed aggregate meets (P4a) with the laws of the models** where `P` does: with unit
weights the perturbation `sin (π W)` is 0 (`ppv_sinWeight_of_unit`).

* `I`: the individual power object over ℝ
* `P`: the aggregate object over ℝ
* `h`: (P4a) with the laws of the models for `I` and `P`

The result is `AxiomP4aSMWF I P.sinWeight`. -/
theorem axiomP4aSMWF_sinWeight (I : IPObject ℝ) (P : PPObject ℝ) (h : AxiomP4aSMWF I P) :
    AxiomP4aSMWF I P.sinWeight := by
  intro n St Ar Ah Γ _ _ _ M πr πh s hM hA hU hne ε hε
  obtain ⟨B, hB⟩ := h M πr πh s hM hA hU hne ε hε
  refine ⟨B, fun {Γ'} menu goals' target' cond' joint' πh' hM' hA' hU' hπ hK hlt => ?_⟩
  have hB' := hB menu goals' target' cond' joint' πh' hM' hA' hU' hπ hK hlt
  convert hB' using 3
  · exact ppv_sinWeight_of_unit _ P hU' _
  · exact ppv_sinWeight_of_unit _ P hU _

end SafeAgents
