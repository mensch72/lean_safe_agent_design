import SafeAgents.Power.Axioms.SMSuffPMean

/-!
# (P4a) on all models for the weighted log-sum aggregate

The aggregate `smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ` of
`SafeAgents/Power/Axioms/SMSuffP.lean` meets plain (P4a) (`AxiomP4aSM`, on every model of the
type `SemiMarkovModel`, without its laws), for `ξ > 0` (`smWLogSumPP_axiomP4aSM`). The proof of
the variant with the laws of the models (`smWLogSumPP_axiomP4aSMWF`,
`SafeAgents/Power/Axioms/SMSuffP4.lean`) reads the laws of the models for the chain rule of the
conditional laws; here the rounds are compared sub-move by sub-move instead, with what the
admissibility of the two situations gives:

* the rank law of the event game forms (`IsSemiMarkov.gameWF`), so the capability is the
  solution of its one-step equation (`EventGameForm.gacBelow_eq`), and the landings lower the
  rank of the model (`SMP4.rank_lt`);
* the conditional law of an old human's sub-move under the joint law of the `n + 1` humans is
  that under the old joint law when the old marginal is kept (`SMP4.condNext_eq`): it reads the
  masses of prefixes no longer than `n` only;
* the new human, who moves last, has a conditional law of the mass 1 at its draws, since the
  aimed policy is a policy at the draws (`HumanModel.aimed_isPolicy`), and the transition kernel
  and the waits do not read its action (`SMP4.mass_new`).

So the old humans keep their capabilities (`SMP4.cap_old`) and powers (`SMP4.ipv_old`).

Hence the hypotheses of `SMFirstTheoremPSum` are met together (`exists_axiomsPSum`), and with the
scaling of the weights (`smWLogSumPP_axiomPWScale`) those of `SMFirstTheoremPWeightedScale`
(`exists_axiomsPWScale`).
-/

namespace SafeAgents

open Set

namespace SMP4

/-! ### The conditional laws of the old humans -/

section Masses

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- The mass of a filtered weighted list is the expectation of the indicator.

* `α`: the points (implicit)
* `d`: the weighted list
* `p`: the test

The result is `(d.filter p).mass = E_d[1_p]`. -/
theorem mass_filter_eq_expect (d : FinDist ℝ α) (p : α → Bool) :
    (d.filter p).mass = d.expect fun a => if p a then (1 : ℝ) else 0 := by
  obtain ⟨L⟩ := d
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [FinDist.filter, FinDist.mass, FinDist.expect, List.filter_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    by_cases hp : p e.1 = true
    · simp only [hp, ↓reduceIte, List.map_cons, List.sum_cons, smul_eq_mul, mul_one, ih]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, ih]

/-- **The masses of the prefixes no longer than `n` read the marginal of the first `n` entries**:
if the image of `d'` under keeping the first `n` entries denotes `d`, the two give every prefix
of length at most `n` the same mass.

* `α`: the entries (implicit)
* `[DecidableEq α]`: decidable equality of the entries
* `n`: the number of entries kept (implicit)
* `d'`, `d`: the two joint laws
* `hd`: the image of `d'` denotes `d`
* `bs`: the prefix (implicit)
* `hb`: its length is at most `n`

The result is `prefixMass d' bs = prefixMass d bs`. -/
theorem prefixMass_eq {n : ℕ} (d' d : FinDist ℝ (List α))
    (hd : (d'.map (List.take n)).toFinsupp = d.toFinsupp) {bs : List α} (hb : bs.length ≤ n) :
    FinDist.prefixMass d' bs = FinDist.prefixMass d bs := by
  unfold FinDist.prefixMass
  rw [mass_filter_eq_expect, mass_filter_eq_expect, ← FinDist.expect_toFinsupp d, ← hd,
    FinDist.expect_toFinsupp, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun l _ _ => ?_
  simp only [List.prefix_take_iff, hb, and_true]

/-- **The law of an entry before the `n`-th reads the marginal of the first `n` entries**.

* `α`: the entries (implicit)
* `[DecidableEq α]`: decidable equality of the entries
* `n`: the number of entries kept (implicit)
* `d'`, `d`: the two joint laws
* `hd`: the image of `d'` under keeping the first `n` entries denotes `d`
* `k`: the index (implicit)
* `hk`: `k < n`
* `a`: the value

The result is `coordMass d' k a = coordMass d k a`. -/
theorem coordMass_eq {n : ℕ} (d' d : FinDist ℝ (List α))
    (hd : (d'.map (List.take n)).toFinsupp = d.toFinsupp) {k : ℕ} (hk : k < n) (a : α) :
    FinDist.coordMass d' k a = FinDist.coordMass d k a := by
  unfold FinDist.coordMass
  rw [mass_filter_eq_expect, mass_filter_eq_expect, ← FinDist.expect_toFinsupp d, ← hd,
    FinDist.expect_toFinsupp, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun l _ _ => ?_
  simp only [List.getElem?_take, hk, ↓reduceIte]

/-- **The conditional law of an entry before the `n`-th reads the marginal of the first `n`
entries**: the masses it reads are those of prefixes no longer than `n` and of entries before
the `n`-th.

* `α`: the entries (implicit)
* `[DecidableEq α]`: decidable equality of the entries
* `n`: the number of entries kept (implicit)
* `d'`, `d`: the two joint laws
* `hd`: the image of `d'` under keeping the first `n` entries denotes `d`
* `as`: the earlier entries (implicit)
* `hl`: `as` is shorter than `n`
* `menu`: the listed values

The result is `condNext d' as menu = condNext d as menu`. -/
theorem condNext_eq {n : ℕ} (d' d : FinDist ℝ (List α))
    (hd : (d'.map (List.take n)).toFinsupp = d.toFinsupp) {as : List α} (hl : as.length < n)
    (menu : List α) : FinDist.condNext d' as menu = FinDist.condNext d as menu := by
  have h₁ := prefixMass_eq d' d hd hl.le
  unfold FinDist.condNext
  rw [h₁]
  split_ifs
  · exact congrArg FinDist.mk (List.map_congr_left fun a _ => by rw [coordMass_eq d' d hd hl])
  · refine congrArg FinDist.mk (List.map_congr_left fun a _ => ?_)
    rw [prefixMass_eq d' d hd (by rw [List.length_append, List.length_singleton]; omega)]

end Masses

/-! ### One sub-move of a round -/

section Rounds

variable {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **From the start of a round**: under the weight `δ` of the waits, with no wait of the weight
1, `gacBelow` at `round s` is the expectation over the robot's action of `gacBelow` after it.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model
* `hR`: the rank law of its event game form
* `δ`: the weight of a law of waiting time
* `hδ`: no wait has the weight 1
* `πr`: the robot's policy (implicit)
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans at each state
* `tg`: the reach goal
* `s`: the state (implicit)
* `hs`: `s` is not terminal

The result is that equation. -/
theorem gacBelow_round (M : SemiMarkovModel n St Ar Ah Γ ℝ)
    (hR : M.toWorld.toEventGameForm.RankLaw) (δ : WaitLaw ℝ → ℝ) (hδ : δ WaitLaw.none = 1)
    {πr : St → FinDist ℝ Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s)
    (πh : Fin n → St → FinDist ℝ Ah) (ν : St → FinDist ℝ (List Ah))
    (tg : RoundState St Ar Ah → Bool) {s : St} (hs : M.terminal s = false) :
    M.toWorld.toEventGameForm.gacBelow (M.toWorld.weight δ)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy ν)) tg (fun _ => 0)
        (RoundState.round s)
      = (πr s).expect fun ar => M.toWorld.toEventGameForm.gacBelow (M.toWorld.weight δ)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy ν)) tg (fun _ => 0)
        (RoundState.mid s ar []) := by
  have hon := RoundForm.domQB_onMenu M.toRoundForm M.toWorld.toEventGameForm rfl hr πh ν
  have hwp := RoundForm.domQB_wp M.toRoundForm M.toWorld.toEventGameForm rfl
  rw [EventGameForm.gacBelow_eq _ hR _ _ hon,
    RoundForm.domQB_moveLawAt_round M.toRoundForm _ rfl _ πr πh _ hs]
  simp only [ite_self, zero_add]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rw [SemiMarkovModel.domQB_weight_ne M δ _ (by simp), hδ, one_smul]
  simp only [EventGameForm.hit, hwp, reduceCtorEq, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- **One sub-move of a human**: at a valid state inside a round where not every human has
moved, `gacBelow` is the expectation, under the conditional law of the next human's action, of
`gacBelow` after it.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model
* `hR`: the rank law of its event game form
* `δ`: the weight of a law of waiting time
* `hδ`: no wait has the weight 1
* `πr`: the robot's policy (implicit)
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans at each state
* `tg`: the reach goal
* `s`, `ar`, `as`: the state inside the round (implicit)
* `hv`: it is valid
* `hl`: not every human has moved

The result is that equation. -/
theorem gacBelow_human (M : SemiMarkovModel n St Ar Ah Γ ℝ)
    (hR : M.toWorld.toEventGameForm.RankLaw) (δ : WaitLaw ℝ → ℝ) (hδ : δ WaitLaw.none = 1)
    {πr : St → FinDist ℝ Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s)
    (πh : Fin n → St → FinDist ℝ Ah) (ν : St → FinDist ℝ (List Ah))
    (tg : RoundState St Ar Ah → Bool) {s : St} {ar : Ar} {as : List Ah}
    (hv : M.validMid s ar as = true) (hl : as.length < n) :
    M.toWorld.toEventGameForm.gacBelow (M.toWorld.weight δ)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy ν)) tg (fun _ => 0)
        (RoundState.mid s ar as)
      = (FinDist.condNext (ν s) as (M.humanMenu ⟨as.length, hl⟩ s)).expect fun a =>
        M.toWorld.toEventGameForm.gacBelow (M.toWorld.weight δ)
          (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
            (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy ν)) tg (fun _ => 0)
          (RoundState.mid s ar (as ++ [a])) := by
  have hon := RoundForm.domQB_onMenu M.toRoundForm M.toWorld.toEventGameForm rfl hr πh ν
  have hwp := RoundForm.domQB_wp M.toRoundForm M.toWorld.toEventGameForm rfl
  rw [EventGameForm.gacBelow_eq _ hR _ _ hon,
    RoundForm.domQB_moveLawAt_human M.toRoundForm _ rfl _ πr πh ν hv hl]
  simp only [ite_self, zero_add]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rw [SemiMarkovModel.domQB_weight_ne M δ _ (by simp), hδ, one_smul]
  simp only [EventGameForm.hit, hwp, reduceCtorEq, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- **The landing of chance**: at a valid state inside a round where every human has moved,
`gacBelow` is the expectation over the landing of its weight times the capability there.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model
* `hR`: the rank law of its event game form
* `δ`: the weight of a law of waiting time
* `πr`: the robot's policy (implicit)
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans at each state
* `tg`: the reach goal
* `s`, `ar`, `as`: the state inside the round (implicit)
* `hv`: it is valid
* `hl`: every human has moved

The result is that equation. -/
theorem gacBelow_chance (M : SemiMarkovModel n St Ar Ah Γ ℝ)
    (hR : M.toWorld.toEventGameForm.RankLaw) (δ : WaitLaw ℝ → ℝ)
    {πr : St → FinDist ℝ Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s)
    (πh : Fin n → St → FinDist ℝ Ah) (ν : St → FinDist ℝ (List Ah))
    (tg : RoundState St Ar Ah → Bool) {s : St} {ar : Ar} {as : List Ah}
    (hv : M.validMid s ar as = true) (hl : as.length = n) :
    M.toWorld.toEventGameForm.gacBelow (M.toWorld.weight δ)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy ν)) tg (fun _ => 0)
        (RoundState.mid s ar as)
      = (M.trans s ar as).expect fun s' =>
        M.toWorld.weight δ ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go,
          .round s'⟩ *
        M.toWorld.toEventGameForm.gac (M.toWorld.weight δ)
          (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
            (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy ν)) tg (fun _ => 0)
          (RoundState.round s') := by
  have hon := RoundForm.domQB_onMenu M.toRoundForm M.toWorld.toEventGameForm rfl hr πh ν
  have hwp := RoundForm.domQB_wp M.toRoundForm M.toWorld.toEventGameForm rfl
  rw [EventGameForm.gacBelow_eq _ hR _ _ hon,
    RoundForm.domQB_moveLawAt_chance M.toRoundForm _ rfl _ πr πh _ hv hl]
  simp only [ite_self, zero_add]
  simp only [EventGameForm.hit, hwp, decide_true, Bool.true_and, smul_eq_mul,
    EventGameForm.gac]

/-- **A landing lowers the rank of the model**: by the rank law of the event game form at the
landing of chance from a valid state where every human has moved.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model
* `hR`: the rank law of its event game form
* `s`, `ar`, `as`: the state inside the round (implicit)
* `hv`: it is valid
* `hl`: every human has moved
* `s'`: the landing (implicit)
* `hs'`: the transition kernel charges it

The result is `M.rank s' < M.rank s`. -/
theorem rank_lt (M : SemiMarkovModel n St Ar Ah Γ ℝ) (hR : M.toWorld.toEventGameForm.RankLaw)
    {s : St} {ar : Ar} {as : List Ah} (hv : M.validMid s ar as = true) (hl : as.length = n)
    {s' : St} (hs' : (M.trans s ar as).Charges s') : M.rank s' < M.rank s := by
  have hl' : ¬ as.length < n := by omega
  have := hR ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩
    ⟨by simp [SemiMarkovModel.toWorld, SemiMarkovModel.toGame, RoundForm.toGame, hv, hl',
          FinDist.Charges, FinDist.pure],
      by simp [EventGameForm.menuAt, RoundForm.sig],
      by simpa [SemiMarkovModel.toWorld, SemiMarkovModel.toGame, RoundForm.toGame] using
          FinDist.charges_map_iff.2 ⟨s', hs', rfl⟩⟩
  simp only [SemiMarkovModel.toWorld, SemiMarkovModel.toGame, RoundForm.toGame, hl,
    Nat.sub_self, add_zero] at this
  have h2 : (n + 2) * M.rank s' < (n + 2) * M.rank s := by omega
  exact Nat.lt_of_mul_lt_mul_left h2

end Rounds

/-! ### The sub-moves with the new human -/

section AddHuman

variable {n : ℕ} {St Ar Ah Γ Γ' : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

omit [DecidableEq St] in
/-- **A valid state of a round stays valid when a human is added**: the old humans keep their
menus, and a prefix of the old humans' actions is no longer than `n`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of humans, the states, the actions, the old and
  the new goal labels (implicit)
* `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of the actions
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `s`, `ar`, `as`: the state inside the round (implicit)
* `hv`: it is valid in `M`

The result is that it is valid in the model with the new human. -/
theorem validMid_addHuman (M : SemiMarkovModel n St Ar Ah Γ ℝ) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) {s : St} {ar : Ar} {as : List Ah}
    (hv : M.validMid s ar as = true) :
    (M.addHuman menu goals' target' cond' joint').validMid s ar as = true := by
  rw [RoundForm.domQB_validMid_iff] at hv ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨h1, h2, by omega, fun i a ha => ?_⟩
  by_cases hi : i.val < n
  · have := h4 ⟨i.val, hi⟩ a ha
    simpa [SemiMarkovModel.addHuman, RoundModel.addHuman, hi] using this
  · rw [List.getElem?_eq_none (by omega)] at ha
    cases ha

omit [DecidableEq St] in
/-- **The next human's action from its menu keeps a state of a round valid**.

* `n`, `St`, `Ar`, `Ah`: the number of humans, the states and the actions (implicit)
* `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of the actions
* `K`: the scalars (implicit)
* `F`: the form
* `s`, `ar`, `as`: the state inside the round (implicit)
* `a`: the next human's action (implicit)
* `hv`: the state is valid
* `hl`: not every human has moved
* `ha`: `a` is on the menu of the next human

The result is `F.validMid s ar (as ++ [a]) = true`. -/
theorem validMid_append {K : Type} (F : RoundForm n St Ar Ah K) {s : St} {ar : Ar}
    {as : List Ah} {a : Ah} (hv : F.validMid s ar as = true) (hl : as.length < n)
    (ha : a ∈ F.humanMenu ⟨as.length, hl⟩ s) : F.validMid s ar (as ++ [a]) = true := by
  rw [RoundForm.domQB_validMid_iff] at hv ⊢
  exact ⟨hv.1, hv.2.1, RoundForm.domQB_okPrefix_append F hv.2.2 hl ha⟩

/-- **The conditional law of a human's sub-move has the mass 1** at a valid state of a round, in
an admissible situation: the aimed policy of a goal is a policy at the draws
(`HumanModel.aimed_isPolicy`), so the law of the move there is a probability
(`EventGameForm.moveLaw_isProb`), and it is the image of the conditional law.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `hA`: the situation of `M` is admissible
* `h`: the human whose goal is conditioned on
* `g`: the goal label
* `hg`: `g` is a goal of `h`
* `s`, `ar`, `as`: the state inside the round (implicit)
* `hv`: it is valid
* `hl`: not every human has moved

The result is `(condNext (M.cond h g s) as (M.humanMenu ⟨as.length, hl⟩ s)).mass = 1`. -/
theorem condNext_mass_one (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (πh : Fin n → St → FinDist ℝ Ah) (hA : (M.sit πr πh).Adm) (h : Fin n) (g : Γ)
    (hg : g ∈ M.goals h) {s : St} {ar : Ar} {as : List Ah} (hv : M.validMid s ar as = true)
    (hl : as.length < n) :
    (FinDist.condNext (M.cond h g s) as (M.humanMenu ⟨as.length, hl⟩ s)).mass = 1 := by
  have hL : (M.sit πr πh).H.goals (RoundMover.human h) = GoalSet.listed (M.goals h)
      (fun g x => decide (x.stage = 0) && M.target g x.base) fun _ => 1 := rfl
  have hrel : (RoundMover.human h : (M.sit πr πh).S.M) ∈
      (M.sit πr πh).H.relevant (RoundState.mid s ar as) :=
    (congrArg (fun l => (RoundMover.human h : (M.sit πr πh).S.M) ∈ l)
      (hA.1.relevant_eq (RoundState.mid s ar as))).mpr
      (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
  have hc : ((M.sit πr πh).H.goals (RoundMover.human h)).carrier g := by rw [hL]; exact hg
  have ha : g ∈ ((M.sit πr πh).H.goals (RoundMover.human h)).aims g := by
    rw [hL]; exact List.mem_singleton_self g
  have hσ : (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
      (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy (M.cond h g))).IsPolicyAtDraws
      M.toWorld.toEventGameForm :=
    (M.sit πr πh).H.aimed_isPolicy hA.1.dataWF.1 hA.2.1 hrel hc ha
  have ht : M.toWorld.toEventGameForm.isTerminal (RoundState.mid s ar as) = false := by
    simp [EventGameForm.isTerminal, SemiMarkovModel.toWorld, SemiMarkovModel.toGame,
      RoundForm.toGame, hv, hl, FinDist.pure]
  have hp := M.toWorld.toEventGameForm.moveLaw_isProb hA.1.gameWF hσ ht
  have e := RoundForm.domQB_moveLawAt_human M.toRoundForm M.toWorld.toEventGameForm rfl
    (fun _ => (1 : ℝ)) πr πh (M.cond h g) hv hl (fun _ => (1 : ℝ))
  rw [EventGameForm.moveLawAt, FinDist.expect_reweight] at e
  simp only [smul_eq_mul, mul_one] at e
  rw [FinDist.mass_eq_expect, ← e, ← FinDist.mass_eq_expect]
  exact hp.2

/-- **The landing after the new human's sub-move** has the weight of the landing in the old
model: the waits of the model with the new human read the old humans' actions only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of humans, the states, the actions, the old and
  the new goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `δ`: the weight of a law of waiting time
* `s`, `ar`, `as`: the state inside the round (implicit)
* `a`: the new human's action
* `hl`: the old humans have moved
* `s'`: the landing

The result is that equation of the weights. -/
theorem weight_addHuman (M : SemiMarkovModel n St Ar Ah Γ ℝ) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (δ : WaitLaw ℝ → ℝ) {s : St} {ar : Ar}
    {as : List Ah} (a : Ah) (hl : as.length = n) (s' : St) :
    (M.addHuman menu goals' target' cond' joint').toWorld.weight δ
        ⟨.mid s ar (as ++ [a]), RoundMover.chance, .mid s ar (as ++ [a]), RoundAct.go,
          .round s'⟩
      = M.toWorld.weight δ ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go,
          .round s'⟩ := by
  have ht : (as ++ [a]).take n = as := by rw [← hl]; simp
  simp [EventGameForm.weight, SemiMarkovModel.toWorld, SemiMarkovModel.toGame,
    SemiMarkovModel.addHuman, RoundState.map, ht]

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **The transition after the new human's sub-move** is that of the old model: the transition
kernel of the model with the new human reads the old humans' actions only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of humans, the states, the actions, the old and
  the new goal labels (implicit)
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `s`, `ar`, `as`: the state inside the round (implicit)
* `a`: the new human's action
* `hl`: the old humans have moved

The result is `trans s ar (as ++ [a]) = M.trans s ar as`. -/
theorem trans_addHuman (M : SemiMarkovModel n St Ar Ah Γ ℝ) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) {s : St} {ar : Ar} {as : List Ah} (a : Ah)
    (hl : as.length = n) :
    (M.addHuman menu goals' target' cond' joint').trans s ar (as ++ [a]) = M.trans s ar as := by
  have ht : (as ++ [a]).take n = as := by rw [← hl]; simp
  show M.trans s ar ((as ++ [a]).take n) = _
  rw [ht]

end AddHuman

/-- **A sum over the left images of a list of goals** is the sum over the list: `inl` is
injective. The decidable equalities are implicit, so that any instances in a statement match.

* `Γ`, `Γ'`: the left and the right labels (implicit)
* `d'`: a decidable equality of `Γ ⊕ Γ'` (implicit)
* `d`: a decidable equality of `Γ` (implicit)
* `L`: the list
* `f`: the summand

The result is `∑ g ∈ (L.map inl).toFinset, f g = ∑ g ∈ L.toFinset, f (inl g)`. -/
theorem sum_toFinset_map_inl {Γ Γ' : Type} {d' : DecidableEq (Γ ⊕ Γ')} {d : DecidableEq Γ}
    (L : List Γ) (f : Γ ⊕ Γ' → ℝ) :
    ∑ g ∈ (L.map Sum.inl).toFinset, f g = ∑ g ∈ L.toFinset, f (Sum.inl g) := by
  rw [← Finset.sum_image fun _ _ _ _ he => Sum.inl_injective he]
  congr 1
  ext x
  simp

/-! ### The old humans keep their capabilities -/

section Old

variable {n : ℕ} {St Ar Ah Γ Γ' : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Adding a human keeps the capability of an old human's goal, under the weights of the
waits**, on all models with admissible situations: as `SemiMarkovModel.addHuman_cap_old`, without
the laws of the models. A round is compared sub-move by sub-move: the old humans' conditional
laws read the old marginal only (`SMP4.condNext_eq`), the new human's has the mass 1
(`SMP4.condNext_mass_one`), and the landing after it has the transition and the weight of the
old landing (`SMP4.trans_addHuman`, `SMP4.weight_addHuman`); the landings lower the rank
(`SMP4.rank_lt`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of humans, the states, the actions, the old and
  the new goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model with `n` humans
* `πr`: the robot's policy
* `πh`: the humans' policies in `M`
* `hA`: the situation of `M` is admissible
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `πh'`: the humans' policies in the model with the new human
* `hA'`: its situation is admissible
* `δ`: the weight of a law of waiting time
* `hδ`: no wait has the weight 1
* `h`: the old human
* `g`: the goal label of `h`
* `hg`: `g` is a goal of `h`
* `hmarg`: the old marginal under `g` is kept at every state that is not terminal
* `s`: the state

The result is that the capability of `h` for `inl g` at `round s` with the weights `δ` in the
model with the new human is that of `h` for `g` in `M`. -/
theorem cap_old (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (πh : Fin n → St → FinDist ℝ Ah) (hA : (M.sit πr πh).Adm) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (πh' : Fin (n + 1) → St → FinDist ℝ Ah)
    (hA' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').Adm)
    (δ : WaitLaw ℝ → ℝ) (hδ : δ WaitLaw.none = 1) (h : Fin n) (g : Γ) (hg : g ∈ M.goals h)
    (hmarg : ∀ s, M.terminal s = false →
      ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp)
    (s : St) :
    (M.addHuman menu goals' target' cond' joint').toHumanModel.cap
          (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm
          ((M.addHuman menu goals' target' cond' joint').toWorld.weight δ)
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          (RoundMover.human h.castSucc) (fun _ _ => 0) (Sum.inl g) (RoundState.round s)
        = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
            (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
            (RoundState.round s) := by
  have hr : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s := fun s a ha => by
    have := hA.2.1.onMenu RoundMover.robot (s, none) (RoundAct.r a)
      (FinDist.charges_map_iff.2 ⟨a, ha, rfl⟩)
    obtain ⟨a', ha', he⟩ := List.mem_map.1 this
    cases he
    exact ha'
  have hR : M.toWorld.toEventGameForm.RankLaw := hA.1.gameWF.rank_lt
  have hR' : (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.RankLaw :=
    hA'.1.gameWF.rank_lt
  have hmem : Sum.inl g ∈ (M.addHuman menu goals' target' cond' joint').goals h.castSucc := by
    simp [SemiMarkovModel.addHuman, RoundModel.addHuman, hg]
  obtain ⟨B', hB'⟩ : ∃ B' : RoundState St Ar Ah → ℝ, ∀ x, B' x =
      (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.gacBelow
        ((M.addHuman menu goals' target' cond' joint').toWorld.weight δ)
        ((M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.closeWith
          (fun i => decide (i = RoundMover.robot))
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toInfoPolicy
            (cond' h.castSucc (Sum.inl g))))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : RoundState St Ar Ah → ℝ, ∀ x, B x =
      M.toWorld.toEventGameForm.gacBelow (M.toWorld.weight δ)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy (M.cond h g)))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) x :=
    ⟨_, fun _ => rfl⟩
  have hgac' : ∀ s₁ : St,
      (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.gac
        ((M.addHuman menu goals' target' cond' joint').toWorld.weight δ)
        ((M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.closeWith
          (fun i => decide (i = RoundMover.robot))
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toInfoPolicy
            (cond' h.castSucc (Sum.inl g))))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) (RoundState.round s₁)
      = if M.target g s₁ then 1 else B' (RoundState.round s₁) := fun s₁ => by
    rw [hB']
    simp [EventGameForm.gac, RoundState.stage, RoundState.base]
  have hgac : ∀ s₁ : St,
      M.toWorld.toEventGameForm.gac (M.toWorld.weight δ)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy (M.cond h g)))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) (RoundState.round s₁)
      = if M.target g s₁ then 1 else B (RoundState.round s₁) := fun s₁ => by
    rw [hB]
    simp [EventGameForm.gac, RoundState.stage, RoundState.base]
  have key : ∀ k (s : St), M.rank s = k → B' (RoundState.round s) = B (RoundState.round s) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro s hk
    cases hs : M.terminal s
    · have inner : ∀ ar, ∀ d (as : List Ah), M.validMid s ar as = true → as.length + d = n →
          B' (RoundState.mid s ar as) = B (RoundState.mid s ar as) := by
        intro ar d
        induction d with
        | zero =>
          intro as hv hl
          rw [add_zero] at hl
          have hv' := validMid_addHuman M menu goals' target' cond' joint' hv
          have hl' : as.length < n + 1 := by omega
          have hm : (FinDist.condNext (cond' h.castSucc (Sum.inl g) s) as
              ((M.addHuman menu goals' target' cond' joint').humanMenu ⟨as.length, hl'⟩ s)).mass
              = 1 :=
            condNext_mass_one _ πr πh' hA' h.castSucc (Sum.inl g) hmem hv' hl'
          rw [hB', gacBelow_human (M.addHuman menu goals' target' cond' joint') hR' δ hδ hr πh'
            _ _ hv' hl']
          refine (FinDist.expect_congr _ _ (fun _ => B (RoundState.mid s ar as))
            fun p hp hp0 => ?_).trans (by rw [FinDist.domQB_expect_const, hm, one_smul])
          have hma := FinDist.condNext_charges_mem ⟨p.2, hp, hp0⟩
          have hva := validMid_append _ hv' hl' hma
          rw [gacBelow_chance (M.addHuman menu goals' target' cond' joint') hR' δ hr πh' _ _ hva
              (by rw [List.length_append, List.length_singleton, hl]),
            trans_addHuman M menu goals' target' cond' joint' p.1 hl, hB,
            gacBelow_chance M hR δ hr πh _ _ hv hl]
          refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
          rw [weight_addHuman M menu goals' target' cond' joint' δ p.1 hl, hgac', hgac,
            ih _ (hk ▸ rank_lt M hR hv hl ⟨q.2, hq, hq0⟩) q.1 rfl]
        | succ d ihd =>
          intro as hv hl
          have hl0 : as.length < n := by omega
          have hl' : as.length < n + 1 := by omega
          have hv' := validMid_addHuman M menu goals' target' cond' joint' hv
          have hmenu : (M.addHuman menu goals' target' cond' joint').humanMenu
              ⟨as.length, hl'⟩ s = M.humanMenu ⟨as.length, hl0⟩ s := by
            simp [SemiMarkovModel.addHuman, RoundModel.addHuman, hl0]
          rw [hB', hB, gacBelow_human (M.addHuman menu goals' target' cond' joint') hR' δ hδ hr
              πh' _ _ hv' hl', gacBelow_human M hR δ hδ hr πh _ _ hv hl0, hmenu,
            condNext_eq _ _ (hmarg s hs) hl0]
          refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
          have hma := FinDist.condNext_charges_mem ⟨p.2, hp, hp0⟩
          rw [← hB', ← hB]
          exact ihd _ (validMid_append _ hv hl0 hma)
            (by rw [List.length_append, List.length_singleton]; omega)
      rw [hB', hB, gacBelow_round (M.addHuman menu goals' target' cond' joint') hR' δ hδ hr πh'
          _ _ hs, gacBelow_round M hR δ hδ hr πh _ _ hs]
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      have har := hr s p.1 ⟨p.2, hp, hp0⟩
      rw [← hB', ← hB]
      refine inner p.1 n [] ?_ (by simp)
      rw [RoundForm.domQB_validMid_iff]
      exact ⟨hs, har, by simp [RoundForm.OkPrefix]⟩
    · rw [hB', hB, RoundForm.domQB_gacBelow_terminal
          (M.addHuman menu goals' target' cond' joint').toRoundForm _ rfl hR' _ hr πh' _ _ hs,
        RoundForm.domQB_gacBelow_terminal M.toRoundForm _ rfl hR _ hr πh _ _ hs]
  show (M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.gac
        ((M.addHuman menu goals' target' cond' joint').toWorld.weight δ)
        ((M.addHuman menu goals' target' cond' joint').toWorld.toEventGameForm.closeWith
          (fun i => decide (i = RoundMover.robot))
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toProfile πr πh')
          ((M.addHuman menu goals' target' cond' joint').toRoundForm.toInfoPolicy
            (cond' h.castSucc (Sum.inl g))))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) (RoundState.round s)
      = M.toWorld.toEventGameForm.gac (M.toWorld.weight δ)
        (M.toWorld.toEventGameForm.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy (M.cond h g)))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) (RoundState.round s)
  rw [hgac', hgac, key _ s rfl]

open Classical in
/-- **Adding a human keeps the powers of the old humans**, for `smLdSumIP (levelCEndGAC ω) λ`, on
all models with admissible situations: as `addHuman_ipv_old`, with `SMP4.cap_old` in place of
`SemiMarkovModel.addHuman_cap_old`; the goals of the old human `h` in the model with the new
human are those of `h`, as `inl g`, and `inl` is injective, so no law of the goal lists is read.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of old humans, the states, the actions, the old
  and the new goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model with `n` humans
* `πr`: the robot's policy
* `πh`: the humans' policies in `M`
* `hA`: the situation of `M` is admissible
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `πh'`: the humans' policies in the model with the new human
* `hA'`: its situation is admissible
* `hK`: the old behaviour is kept (`KeepsOldBehaviour`)
* `h`: the old human
* `s`: the state of the model

The result is that the power of `h` at `round s` is the same in the two situations. -/
theorem ipv_old {ω lam : ℝ} (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (πh : Fin n → St → FinDist ℝ Ah) (hA : (M.sit πr πh).Adm) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (πh' : Fin (n + 1) → St → FinDist ℝ Ah)
    (hA' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').Adm)
    (hK : M.toRoundModel.KeepsOldBehaviour goals' cond' joint') (h : Fin n) (s : St) :
    ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
        (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human h.castSucc) (RoundState.round s)
      = (M.sit πr πh).ipv (smLdSumIP (levelCEndGAC ω) lam) (RoundMover.human h)
          (RoundState.round s) := by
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
  refine (sum_toFinset_map_inl (M.goals h) _).trans (Finset.sum_congr rfl fun g hg => ?_)
  have hg' : g ∈ M.goals h := List.mem_toFinset.1 hg
  exact (levelCEnd_capv_start _ hA'.1.starts rfl _ _).trans
    ((cap_old M πr πh hA menu goals' target' cond' joint' πh' hA' _
      (levelCEnd_discount_none ω (expFactor ω)) h g hg' (fun s _ => hK.2.1 h g hg' s) s).trans
      (levelCEnd_capv_start _ hA.1.starts rfl _ _).symm)

end Old

end SMP4

/-! ### (P4a) on all models -/

/-- **(P4a) for the weighted log-sum aggregate**, `ξ > 0`, on every model of the type
`SemiMarkovModel` with admissible situations, without the laws of the models: as
`smWLogSumPP_axiomP4aSMWF`, with `SMP4.ipv_old` in place of `addHuman_ipv_old`. With unit
weights the aggregate at `round s` is `−κ ld S` with `S = Σ_h 2^(−ξ I_h)` over the old humans,
and with the new human `−κ ld (S + 2^(−ξ I_new))`, which lies within `ε` of `−κ ld S` once
`I_new > −(ld η)/ξ`, `η` the modulus of continuity of `−κ ld` at `S`.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hξ`: `0 < ξ`

The result is `AxiomP4aSM (smLdSumIP (levelCEndGAC ω) λ)
(smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ)`. -/
theorem smWLogSumPP_axiomP4aSM {ω lam κ ξ : ℝ} (hξ : 0 < ξ) :
    AxiomP4aSM (smLdSumIP (levelCEndGAC ω) lam)
      (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) := by
  intro n St Ar Ah Γ _ _ _ M πr πh s hA _ hne ε hε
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
  refine ⟨-Real.logb 2 η / ξ, fun {Γ'} menu goals' target' cond' joint' πh' hA' _ _ hK hB => ?_⟩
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
    SMP4.ipv_old M πr πh hA menu goals' target' cond' joint' πh' hA' hK i s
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

/-! ### The hypotheses of the sum forms are met together -/

/-- **The hypotheses of `SMFirstTheoremPSum` are met together**: by `levelCEndGAC 1`,
`smLdSumIP (levelCEndGAC 1) 1` and `smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1`, as in
`exists_axiomsPSumWF`, with `smWLogSumPP_axiomP4aSM` for (P4a) as read.

It has no parameters; the result is the existence of `C`, `I` and `P` that meet the level C,
(I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC). -/
theorem exists_axiomsPSum : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  obtain ⟨p1, p2, p3, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact ⟨levelCEndGAC 1, smLdSumIP (levelCEndGAC 1) 1,
    smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1, levelCEndGAC_axiomC1cSM 1,
    levelCEndGAC_axiomC2aSM zero_le_one, levelCEndGAC_axiomC3tSM one_pos,
    levelCEndGAC_axiomC4tSMEnd zero_le_one, levelCEndGAC_axiomC5aSMEnd zero_le_one, i1, i2, i3,
    i4, smLdSumIP_axiomI7S zero_le_one, p1, p2,
    smWLogSumPP_axiomP8S (smLdSumIP_axiomI7S zero_le_one), p3, smWLogSumPP_axiomP4aSM one_pos,
    smWLogSumPP_axiomP5SC zero_le_one⟩

/-- **The weighted log-sum aggregate meets the scaling of the weights**: on a realised weighted
profile it is `−κ ld S` with `S = Σ w 2^(−ξ x) > 0` (`smWLogSumPP_wppAt`), and with every weight
multiplied by `c > 0` it is `−κ ld (c S) = −κ ld c − κ ld S`, so the change is `−κ ld c`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)

The result is `AxiomPWScaleSM I (smWLogSumPP I κ ξ)`. -/
theorem smWLogSumPP_axiomPWScale {I : IPObject ℝ} {κ ξ : ℝ} :
    AxiomPWScaleSM I (smWLogSumPP I κ ξ) := by
  have key : ∀ {c : ℝ}, 0 < c → ∀ {m : Multiset (ℝ × ℝ)} {v w : ℝ},
      SMWPPAt I (smWLogSumPP I κ ξ) m v →
      SMWPPAt I (smWLogSumPP I κ ξ) (m.map fun p => (c * p.1, p.2)) w →
      w - v = -κ * Real.logb 2 c := by
    intro c hc m v w hv hw
    obtain ⟨hne, hpos, rfl⟩ := smWLogSumPP_wppAt hv
    obtain ⟨-, -, rfl⟩ := smWLogSumPP_wppAt hw
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hS : 0 < (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum :=
      lt_of_lt_of_le (mul_pos (hpos a ha) (Real.rpow_pos_of_pos two_pos _))
        (Multiset.single_le_sum (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hy
          exact (mul_pos (hpos p hp) (Real.rpow_pos_of_pos two_pos _)).le) _
          (Multiset.mem_map.2 ⟨a, ha, rfl⟩))
    have e : ((m.map fun p => (c * p.1, p.2)).map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum
        = c * (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => by
        simp only [Function.comp_apply, mul_assoc])
    rw [e, Real.logb_mul hc.ne' hS.ne']
    ring
  intro m m' c v w v' w' hc h₁ h₂ h₃ h₄
  rw [key hc h₁ h₂, key hc h₃ h₄]

/-- **The hypotheses of `SMFirstTheoremPWeightedScale` are met together**: by the objects of
`exists_axiomsPSum`, with the weighted readings of `smWLogSumPP_axiomsW` and
`smWLogSumPP_axiomPWScale`.

It has no parameters; the result is the existence of `C`, `I` and `P` that meet the level C,
(I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a), (P5-SC), (P1a) for weighted players,
(Split), the continuity in a weight and the scaling of the weights. -/
theorem exists_axiomsPWScale : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧ Weighted.AxiomP1a (SMWPPAt I P) ∧ Weighted.AxiomSplit (SMWPPAt I P) ∧
    AxiomPWContSM I P ∧ AxiomPWScaleSM I P := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  obtain ⟨p1, p2, p3, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  obtain ⟨w1, ws, wc, -⟩ :=
    smWLogSumPP_axiomsW (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact ⟨levelCEndGAC 1, smLdSumIP (levelCEndGAC 1) 1,
    smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1, levelCEndGAC_axiomC1cSM 1,
    levelCEndGAC_axiomC2aSM zero_le_one, levelCEndGAC_axiomC3tSM one_pos,
    levelCEndGAC_axiomC4tSMEnd zero_le_one, levelCEndGAC_axiomC5aSMEnd zero_le_one, i1, i2, i3,
    i4, smLdSumIP_axiomI7S zero_le_one, p1, p2,
    smWLogSumPP_axiomP8S (smLdSumIP_axiomI7S zero_le_one), p3, smWLogSumPP_axiomP4aSM one_pos,
    smWLogSumPP_axiomP5SC zero_le_one, w1, ws, wc, smWLogSumPP_axiomPWScale⟩

end SafeAgents
