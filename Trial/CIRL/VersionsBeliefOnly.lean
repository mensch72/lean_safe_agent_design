import Trial.CIRL.VersionsBeliefRight

/-!
# When values that are read from the plain belief are right: alike weights are needed

`right_of_alike` says that the value read from the plain belief is right if at each move discount
times factor is alike for all labels that are possible after it.  This file has the converse.

* `memValue_shaped`: with fitting rewards the value of each label is any wanted function of the
  state (`shaped`), if no discount is 0.
* `alike_of_right`: **if the value is right for all rewards and all values of the ends, then at
  each move that can come next discount times factor is alike for all labels that are possible after
  it**, if the state after a move tells which move it was (`LandingTells`).
* `right_iff_alike`: both directions together.

Without `LandingTells` the converse is false: `VersionsBeliefEx.lean`.
-/

namespace SafeAgents.CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ Mem : Type} [Field K]

/-- **The same discounts and factors with other rewards** and other values of the ends.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `𝒰`: the utilities of the labels
* `r`: the new reward of each label at each move
* `f`: the new value of each end, for each label

The result is the family of the new utilities. -/
def withRewards {K : Type} (𝒰 : UtilFamily S X K D Γ) (r : Γ → Move S X → K) (f : Γ → X → K) :
    UtilFamily S X K D Γ :=
  ⟨𝒰.carrier, fun θ => ⟨r θ, (𝒰.meaning θ).factor, f θ, (𝒰.meaning θ).disc⟩, 𝒰.aims⟩

/-- **Rewards for which each label has a wanted value at each state**: each move brings the wanted
value of the state that it leaves, and takes back what is still to come.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels, read for the discounts and factors
* `w`: the wanted value of each label at each state

The result is the family of the new utilities. -/
def shaped (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (w : Γ → X → K) :
    UtilFamily S X K D Γ :=
  withRewards 𝒰 (fun θ m => w θ m.src / (𝒰.meaning θ).disc (G.hold m)
    - (𝒰.meaning θ).factor m * w θ m.dst) w

variable [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] {G : EventGameForm S X K D}
  {𝒰 : UtilFamily S X K D Γ} {own : S.M → Bool} {F : Mind.Filter (Move S X) Mem K Γ}
  {σ : Γ → StatePolicy S X K} {rule : Mem → S.E → S.B → FinDist K S.A}

omit [IsStrictOrderedRing K] in
/-- **With these rewards each label has the wanted value**, at each state and with each memory.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `𝒰`: the utilities of the labels, read for the discounts and factors
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hG`: the hypothesis that the event game form is well formed
* `hσ`: the hypothesis that each behaviour is a policy at the draws
* `hr`: the hypothesis that the rule chooses from the menus
* `hrm`: the hypothesis that its chances add up to 1 wherever there is something to choose
* `hd`: the hypothesis that no discount of a possible move is 0
* `w`: the wanted value of each label at each state
* `θ`: the label
* `x`: the state
* `μ`: the memory
* `s`: the source of the last move, which is not read

The result is an equation of scalars. -/
theorem memValue_shaped (hG : G.WF) (hσ : ∀ θ, (σ θ).IsPolicyAtDraws G) (hr : RuleOnMenu rule)
    (hrm : ∀ μ e b, S.menu e b ≠ [] → (rule μ e b).mass = 1)
    (hd : ∀ θ m, G.IsMove m → (𝒰.meaning θ).disc (G.hold m) ≠ 0) (w : Γ → X → K) (θ : Γ) (x : X)
    (μ : Mem) (s : X) : memValue G (shaped G 𝒰 w) own F σ rule θ (x, (μ, s)) = w θ x := by
  have hc : ∀ {α : Type} (d : FinDist K α) (c : K), d.mass = 1 → (d.expect fun _ => c) = c := by
    intro α d c hm
    have h1 := FinDist.expect_const_mul d (fun _ => 1) c
    rw [← FinDist.mass_eq_expect, hm] at h1
    simpa only [mul_one] using h1
  induction hn : G.rank x using Nat.strong_induction_on generalizing x μ s with
  | _ n ih =>
    rw [memValue_step G hG.rank_lt _ own F (fun θ => (hσ θ).onMenu) hr θ x μ s]
    by_cases ht : G.isTerminal x = true
    · have h0 : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
      simp [ht, FinDist.expect, h0, shaped, withRewards]
    · have hm : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left ht
      rw [ite_eq_right ht, zero_add]
      refine Eq.trans (FinDist.expect_congr _ _ (fun _ => w θ x) fun p hp hp0 => ?_)
        (hc _ _ hm)
      have hpc : (G.pre x).Charges p.1 := ⟨p.2, hp, hp0⟩
      have hmenu := (hG.menu_ok x p.1 hpc).1
      have hpol : (memPolicy G own σ rule θ p.1.1 (p.1.2, (μ, x))).mass = 1 := by
        unfold memPolicy
        split_ifs
        · exact hrm _ _ _ hmenu
        · exact ((hσ θ).prob x p.1 hpc hmenu).2
      refine Eq.trans (FinDist.expect_congr _ _ (fun _ => w θ x) fun q hq hq0 => ?_) (hc _ _ hpol)
      have hqc : q.1 ∈ G.menuAt p.1.1 p.1.2 :=
        memPolicy_onMenu G own F (fun θ => (hσ θ).onMenu) hr θ p.1.1 (p.1.2, (μ, x)) q.1
          ⟨q.2, hq, hq0⟩
      refine Eq.trans (FinDist.expect_congr _ _ (fun _ => w θ x) fun r hr0 hr1 => ?_)
        (hc _ _ (hG.land_prob x p.1 hpc q.1 hqc).2)
      have hmv : G.IsMove ⟨x, p.1.1, p.1.2, q.1, r.1⟩ := ⟨hpc, hqc, ⟨r.2, hr0, hr1⟩⟩
      have hlt := hG.rank_lt _ hmv
      rw [ih _ (hn ▸ hlt) r.1 _ x rfl]
      have hd' := hd θ _ hmv
      simp only [shaped, withRewards]
      field_simp
      ring

/-- **If the value read from the plain belief is right for all rewards and all values of the ends,
then at each move that can come next discount times factor is alike for all labels that are possible
after it**, if the state after a move tells which move it was.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `𝒰`: the utilities of the labels, read for the discounts and factors
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hG`: the hypothesis that the event game form is well formed
* `hσ`: the hypothesis that each behaviour is a policy at the draws
* `hσn`: the hypothesis that no behaviour has a negative weight
* `hr`: the hypothesis that the rule chooses from the menus
* `hrm`: the hypothesis that its chances add up to 1 wherever there is something to choose
* `hF`: the hypothesis that the filter follows the plain rule
* `hd`: the hypothesis that no discount of a possible move is 0
* `ht`: the hypothesis that the state after a move tells which move it was
* `P`: the set of situations
* `hP`: the hypothesis that it is closed
* `h`: the hypothesis that the value is right in each situation of the set, for all rewards and all
  values of the ends
* `μ`: the memory
* `m`: the move
* `hm`: the hypothesis that the situation before it is in the set
* `hp`: the hypothesis that it can come next

The result is `Alike G 𝒰 F μ m`. -/
theorem alike_of_right (hG : G.WF) (hσ : ∀ θ, (σ θ).IsPolicyAtDraws G)
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (hr : RuleOnMenu rule)
    (hrm : ∀ μ e b, S.menu e b ≠ [] → (rule μ e b).mass = 1) (hF : IsPlain own F σ)
    (hd : ∀ θ m, G.IsMove m → (𝒰.meaning θ).disc (G.hold m) ≠ 0) (ht : LandingTells G)
    {P : X → Mem → Prop} (hP : Closed G own F σ rule P)
    (h : ∀ r f x μ s, P x μ → Right G (withRewards 𝒰 r f) own F σ rule (x, (μ, s))) (μ : Mem)
    (m : Move S X) (hm : P m.src μ) (hp : Predicted G own F σ rule μ m) : Alike G 𝒰 F μ m := by
  classical
  have hσ' : ∀ θ, (σ θ).OnMenu G := fun θ => (hσ θ).onMenu
  set b := F.bel (F.upd μ m) with hb
  have hb0 : Meas.NonNeg b.toFinsupp := hP.1 _ _ (hP.2 μ m hm hp)
  -- the two means after the move agree, for every wanted value at the landing state
  have key : ∀ c : Γ → K, ((Mind.normalise b).expect fun θ => onWeight G 𝒰 m θ * c θ)
      = (Mind.normalise b).expect (onWeight G 𝒰 m) * (Mind.normalise b).expect c := by
    intro c
    set w : Γ → X → K := fun θ y => if y = m.dst then c θ else 0 with hw
    set 𝒱 := shaped G 𝒰 w with hV
    have hval : ∀ θ x μ s, memValue G 𝒱 own F σ rule θ (x, (μ, s)) = w θ x := fun θ x μ s =>
      memValue_shaped hG hσ hr hrm hd w θ x μ s
    have hR : ∀ x μ s, P x μ → Right G 𝒱 own F σ rule (x, (μ, s)) := fun x μ s hx => h _ _ x μ s hx
    have e1 := labelMean_step G 𝒱 hG.rank_lt hσ' hσn hr hF m.src m.src (hP.1 _ _ hm)
    have e2 := beliefValue_step_plain G 𝒱 hG.rank_lt hσ' hr hF m.src m.src (hP.1 _ _ hm)
    have e3 : beliefValue G 𝒱 own F σ rule (m.src, (μ, m.src))
        = labelMean G 𝒱 own F σ rule (m.src, (μ, m.src)) := hR _ _ _ hm
    rw [e1, e2] at e3
    simp only [FinDist.expect_add_fun, hval] at e3
    have e4 := add_left_cancel (add_left_cancel e3)
    have hlm : ∀ m', m'.src = m.src → Predicted G own F σ rule μ m' →
        beliefValue G 𝒱 own F σ rule (m'.dst, (F.upd μ m', m.src))
          = (Mind.normalise (F.bel (F.upd μ m'))).expect fun θ => w θ m'.dst := by
      intro m' hs hp'
      have h1 : beliefValue G 𝒱 own F σ rule (m'.dst, (F.upd μ m', m.src))
          = labelMean G 𝒱 own F σ rule (m'.dst, (F.upd μ m', m.src)) :=
        hR _ _ _ (hP.2 μ m' (hs ▸ hm) hp')
      rw [h1, labelMean]
      simp only [hval]
    have hw0 : ∀ m', m'.src = m.src → Predicted G own F σ rule μ m' → m' ≠ m →
        ∀ θ, w θ m'.dst = 0 := by
      intro m' hs hp' hne θ
      exact ite_eq_right fun hd' => hne (ht m' m (hp'.isMove hσ' hr) (hp.isMove hσ' hr) hs hd')
    rw [expect_predicted_single (G := G) (own := own) (F := F) (σ := σ) (rule := rule) (μ := μ) m
        (Φ := fun m' => (Mind.normalise (F.bel (F.upd μ m'))).expect (onWeight G 𝒱 m')
          * beliefValue G 𝒱 own F σ rule (m'.dst, (F.upd μ m', m.src))) (fun m' hs hp' hne => by
            rw [hlm m' hs hp']
            simp only [hw0 m' hs hp' hne, expect_zero_fun, mul_zero]),
      expect_predicted_single (G := G) (own := own) (F := F) (σ := σ) (rule := rule) (μ := μ) m
        (Φ := fun m' => (Mind.normalise (F.bel (F.upd μ m'))).expect fun θ =>
          onWeight G 𝒱 m' θ * w θ m'.dst) (fun m' hs hp' hne => by
            simp only [hw0 m' hs hp' hne, mul_zero, expect_zero_fun]),
      hlm m rfl hp] at e4
    have e5 := mul_left_cancel₀ hp.2.2 (mul_left_cancel₀ hp.2.1 (mul_left_cancel₀ hp.1 e4))
    have hw1 : ∀ θ, w θ m.dst = c θ := fun θ => ite_eq_left rfl
    simp only [hw1] at e5
    exact e5.symm
  -- so each label with a belief other than 0 has the mean weight
  have hone : ∀ θ, b.toFinsupp θ ≠ 0 →
      onWeight G 𝒰 m θ = (Mind.normalise b).expect (onWeight G 𝒰 m) := by
    intro θ hθ
    have hM : b.mass ≠ 0 := by
      intro hM
      have h1 : ∑ θ ∈ b.toFinsupp.support, b.toFinsupp θ = 0 := by
        have h2 : Meas.mass b.toFinsupp = 0 := by rw [FinDist.mass_toFinsupp, hM]
        exact h2
      exact hθ ((Finset.sum_eq_zero_iff_of_nonneg fun θ _ => (Meas.nonNeg_iff _).1 hb0 θ).1 h1 θ
        (Finsupp.mem_support_iff.2 hθ))
    have h1 := key fun θ' => if θ' = θ then 1 else 0
    have h2 : ((Mind.normalise b).expect fun θ' => onWeight G 𝒰 m θ' * if θ' = θ then 1 else 0)
        = (Mind.normalise b).weight θ * onWeight G 𝒰 m θ := by
      rw [FinDist.expect_single _ θ fun θ' hne _ => by rw [ite_eq_right hne, mul_zero]]
      simp
    rw [h2, ← FinDist.weight_eq_expect, mul_comm] at h1
    refine mul_right_cancel₀ (b := (Mind.normalise b).weight θ) ?_ h1
    rw [Mind.normalise_weight, ← FinDist.toFinsupp_apply]
    exact mul_ne_zero hθ (inv_ne_zero hM)
  exact fun θ θ' h1 h2 => (hone θ h1).trans (hone θ' h2).symm

/-- **The value read from the plain belief is right for all rewards and all values of the ends
exactly if at each move that can come next discount times factor is alike for all labels that are
possible after it**, if the state after a move tells which move it was.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `𝒰`: the utilities of the labels, read for the discounts and factors
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hG`: the hypothesis that the event game form is well formed
* `hσ`: the hypothesis that each behaviour is a policy at the draws
* `hσn`: the hypothesis that no behaviour has a negative weight
* `hr`: the hypothesis that the rule chooses from the menus
* `hrm`: the hypothesis that its chances add up to 1 wherever there is something to choose
* `hF`: the hypothesis that the filter follows the plain rule
* `hd`: the hypothesis that no discount of a possible move is 0
* `ht`: the hypothesis that the state after a move tells which move it was
* `P`: the set of situations
* `hP`: the hypothesis that it is closed

The result is the equivalence; both sides speak of all situations of the set. -/
theorem right_iff_alike (hG : G.WF) (hσ : ∀ θ, (σ θ).IsPolicyAtDraws G)
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (hr : RuleOnMenu rule)
    (hrm : ∀ μ e b, S.menu e b ≠ [] → (rule μ e b).mass = 1) (hF : IsPlain own F σ)
    (hd : ∀ θ m, G.IsMove m → (𝒰.meaning θ).disc (G.hold m) ≠ 0) (ht : LandingTells G)
    {P : X → Mem → Prop} (hP : Closed G own F σ rule P) :
    (∀ r f x μ s, P x μ → Right G (withRewards 𝒰 r f) own F σ rule (x, (μ, s))) ↔
      ∀ μ m, P m.src μ → Predicted G own F σ rule μ m → Alike G 𝒰 F μ m :=
  ⟨fun h μ m hm hp => alike_of_right hG hσ hσn hr hrm hF hd ht hP h μ m hm hp,
    fun h r f x μ s hx => right_of_alike (𝒰 := withRewards 𝒰 r f) hG.rank_lt
      (fun θ => (hσ θ).onMenu) hσn hr hF hP (fun μ m hm hp => h μ m hm hp) x μ s hx⟩

end SafeAgents.CIRL
