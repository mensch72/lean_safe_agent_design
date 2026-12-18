import SafeAgents.Power.Axioms.SMSuffP4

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

end SMP4

end SafeAgents
