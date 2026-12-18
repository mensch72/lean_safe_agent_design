import SafeAgents.Models.Domains.Operations
import SafeAgents.Models.Domains.SemiMarkov

/-!
# The synchronous product on the SemiMarkov and Tick domains: proofs

Proofs of the statements on the synchronous product `syncProd` stated in the trials of the parallel
products on the SemiMarkov and Tick domains, with the statements unchanged.

* `syncProd_isSemiMarkov`: the synchronous product of two members of the SemiMarkov domain with
  synchronous rounds is a member, with the first component's waits.
* `syncProd_isTick`: the same on the Tick domain, with the first component's times.

The laws of the form and of the record are those of `IsRound.prod_gameWF`, `IsRound.prod_isPolicyOn`
and `IsRound.prod_dataWF`, whose proofs read only the clauses that `IsSemiMarkov` shares with
`IsRound`; they are repeated here for members of the SemiMarkov domain.  The rounds
(`RoundClauses`) make the two components end their events together, so that a move of the product
ends an event exactly where the move of the first component does.

Specification: `notes/semi-markov-domain.md`, Section 3.3, and `notes/tick-domain.md`, Section 2.6.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}

/-! ### The synchronous product on the SemiMarkov domain -/

section Round

variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
  {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **A move of the synchronous product ends an event exactly where the move of the first
component does**, for components with rounds of the same length: a draw of the product is made at
a common stage, and each component ends its event at the last stage of its round.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[Ring K]`: the arithmetic of the laws
* `W₁`, `W₂`: the world models of the two components
* `r₁`, `r₂`, `humans₁`, `humans₂`, `stage₁`, `stage₂`, `μ`: the data of the rounds and of the
  product
* `hs₁`, `hs₂`: the components have rounds with these stages (`RoundClauses`)
* `hn`: the rounds have the same number of humans
* `m`: a move of the product
* `hm`: `m` is a move of `W₁.syncProd W₂ μ stage₁ stage₂`

The result is that the product's `wp` at `m` is the first component's `wp` at its part of `m`. -/
private theorem parSGY_wp_eq (hs₁ : RoundClauses W₁ r₁ humans₁ stage₁)
    (hs₂ : RoundClauses W₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    {m : Move (S₁.prod S₂) (X₁ × X₂)} (hm : (W₁.syncProd W₂ μ stage₁ stage₂).IsMove m) :
    (W₁.syncProd W₂ μ stage₁ stage₂).wp m.e m.y = W₁.wp m.e.1 m.y.1 := by
  obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hm.1
  have w1 := hs₁.wp_iff _ _ c1
  have w2 := hs₂.wp_iff _ _ c2
  have e : W₂.wp m.e.2 m.y.2 = W₁.wp m.e.1 m.y.1 :=
    Bool.eq_iff_iff.2 ⟨fun h => w1.2 (by rw [hst, w2.1 h, hn]),
      fun h => w2.2 (by rw [← hst, w1.1 h, hn])⟩
  show (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = _
  rw [e, Bool.and_self]

/-- **The laws of the form hold for the synchronous product of two well-formed forms**, where the
owners of simultaneous draws are matched and a mover is matched with a mover of its kind; the
proof of `IsRound.prod_gameWF`, which reads only the laws of the two forms.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in the section
* `W₁`, `W₂`: the world models of the two components
* `stage₁`, `stage₂`, `μ`: the stage maps and the matching of the product
* `g₁`, `g₂`: the forms of `W₁` and `W₂` are well formed
* `hk`: a mover is matched with a mover of its kind
* `hμ`: the owners of simultaneous draws are matched (`OwnersMatch`)

The result is the well-formedness of the form of the synchronous product. -/
private theorem parSGY_gameWF (g₁ : W₁.toEventGameForm.WF) (g₂ : W₂.toEventGameForm.WF)
    (hk : ∀ i, S₂.kind (μ i) = S₁.kind i)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).WF := by
  refine ⟨fun x => ?_, fun x => ?_, fun x p hp => ?_, fun x p hp hc => ?_,
    fun x p hp a ha => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · show (if stage₁ x.1 = stage₂ x.2 then
        ((W₁.pre x.1).prod (W₂.pre x.2)).map fun p =>
          (((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2))
      else FinDist.zero).NonNeg
    split
    · exact (FinDist.NonNeg.prod (g₁.pre_nonneg x.1) (g₂.pre_nonneg x.2)).map _
    · intro p hp
      simp [FinDist.zero] at hp
  · by_cases hst : stage₁ x.1 = stage₂ x.2
    · rw [EventGameForm.syncProd_isTerminal _ _ _ _ _ hst]
      rcases g₁.pre_mass x.1 with t1 | m1
      · left; simp [t1]
      · rcases g₂.pre_mass x.2 with t2 | m2
        · left; simp [t2]
        · right
          have hp : (((W₁.pre x.1).prod (W₂.pre x.2)).map fun p =>
              (((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2))).IsProb :=
            (FinDist.IsProb.prod ⟨g₁.pre_nonneg x.1, m1⟩ ⟨g₂.pre_nonneg x.2, m2⟩).map _
          show (if stage₁ x.1 = stage₂ x.2 then
              ((W₁.pre x.1).prod (W₂.pre x.2)).map fun p =>
                (((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2))
            else FinDist.zero).mass = 1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hst)]
          exact hp.2
    · left
      simp [EventGameForm.isTerminal, EventGameForm.syncProd, hst, FinDist.zero]
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [EventGameForm.syncProd_menuAt _ _ _ _ _ _ (hμ _ _ _ _ hst c1 c2)]
    obtain ⟨n1, d1⟩ := g₁.menu_ok x.1 _ c1
    obtain ⟨n2, d2⟩ := g₂.menu_ok x.2 _ c2
    refine ⟨?_, d1.product d2⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ n1
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ n2
    exact List.ne_nil_of_mem (List.pair_mem_product.2 ⟨ha, hb⟩)
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    have ho : S₂.owner p.1.2 = μ (S₁.owner p.1.1) := hμ _ _ _ _ hst c1 c2
    have hc₁ : S₁.kind (S₁.owner p.1.1) = Kind.chance := hc
    have hc₂ : S₂.kind (S₂.owner p.1.2) = Kind.chance := by rw [ho, hk, hc₁]
    have l1 : (W₁.menuAt p.1.1 p.2.1).length = 1 := g₁.chance_forced x.1 _ c1 hc₁
    have l2 : (W₂.menuAt p.1.2 p.2.2).length = 1 := g₂.chance_forced x.2 _ c2 hc₂
    calc ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).menuAt p.1 p.2).length
        = ((W₁.menuAt p.1.1 p.2.1).product (W₂.menuAt p.1.2 p.2.2)).length :=
          congrArg List.length (EventGameForm.syncProd_menuAt _ _ _ _ _ _ ho)
      _ = (W₁.menuAt p.1.1 p.2.1).length * (W₂.menuAt p.1.2 p.2.2).length :=
          List.length_product _ _
      _ = 1 := by rw [l1, l2]
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [EventGameForm.syncProd_menuAt _ _ _ _ _ _ (hμ _ _ _ _ hst c1 c2)] at ha
    obtain ⟨ha1, ha2⟩ := List.pair_mem_product.1 ha
    exact FinDist.IsProb.prod (g₁.land_prob x.1 _ c1 a.1 ha1) (g₂.land_prob x.2 _ c2 a.2 ha2)
  · obtain ⟨-, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    exact Nat.add_lt_add (g₁.rank_lt _ hm1) (g₂.rank_lt _ hm2)
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    exact g₁.hold_wf _ hm1

/-- **The product of two joint policies that are policies on the believed players is a policy on
the believed players of the synchronous product**, for two members of the SemiMarkov domain and a
matching that sends the robot to the robot; the proof of `IsRound.prod_isPolicyOn`.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels, the component
  states and the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in the section
* `W₁`, `H₁`, `r₁`, `humans₁`, `start₁`: the data of `IsSemiMarkov` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `start₂`: the data of `IsSemiMarkov` of the second member
* `stage₁`, `stage₂`: the stage maps of the product
* `μ`: the match in the second signature of each mover of the first
* `κ`: the map back
* `h₁`, `h₂`: the hypotheses `IsSemiMarkov` of the two members
* `hmk`: `μ` and `κ` are a matching of the movers
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hμ`: the owners of simultaneous draws are matched (`OwnersMatch`)
* `τ₁`, `τ₂`: the two joint policies
* `hτ₁`, `hτ₂`: they are policies on the believed players of their components

The result is that `InfoPolicy.prod μ κ H₁.own H₂.own τ₁ τ₂` is a policy on the believed players
of the product. -/
private theorem parSGY_isPolicyOn (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂) (hmk : GameSig.IsMatching S₁ S₂ μ κ)
    (hr : μ r₁ = r₂) (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    {τ₁ : InfoPolicy S₁ K} {τ₂ : InfoPolicy S₂ K}
    (hτ₁ : τ₁.IsPolicyOn W₁.toEventGameForm (believed S₁ H₁.own))
    (hτ₂ : τ₂.IsPolicyOn W₂.toEventGameForm (believed S₂ H₂.own)) :
    (InfoPolicy.prod μ κ H₁.own H₂.own τ₁ τ₂).IsPolicyOn
      (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂)
      (believed (S₁.prod S₂) fun i => H₁.own i && H₂.own (μ i)) := by
  refine ⟨fun e _ y a ha => ?_, fun x p hp hb _ => ?_⟩
  · rw [EventGameForm.liftInfo_syncProd _ _ _ _ hmk] at ha
    split at ha
    · rename_i hc
      obtain ⟨ho, hb1, hb2⟩ := hc
      obtain ⟨c1, c2⟩ := FinDist.Charges.of_prod ha
      rw [EventGameForm.syncProd_menuAt _ _ _ _ _ _ ho]
      exact List.pair_mem_product.2 ⟨hτ₁.onMenu e.1 hb1 y.1 a.1 c1, hτ₂.onMenu e.2 hb2 y.2 a.2 c2⟩
    · obtain ⟨w, hw, -⟩ := ha
      cases hw
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    have ho : S₂.owner p.1.2 = μ (S₁.owner p.1.1) := hμ _ _ _ _ hst c1 c2
    have hb' : believed (S₁.prod S₂) (fun i => H₁.own i && H₂.own (μ i)) (S₁.owner p.1.1)
        = true := hb
    have hkp : S₁.kind (S₁.owner p.1.1) = Kind.player := by
      have h := hb'
      simp only [believed, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hne : S₁.owner p.1.1 ≠ r₁ := by
      intro h
      have h' := hb'
      simp only [believed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff] at h'
      rcases h'.2 with h0 | h0
      · have h1 : H₁.own (S₁.owner p.1.1) = true := (h₁.robot _).2 h
        rw [h1] at h0
        exact Bool.noConfusion h0
      · have h2 : H₂.own (μ (S₁.owner p.1.1)) = true := (h₂.robot _).2 (by rw [h, hr])
        rw [h2] at h0
        exact Bool.noConfusion h0
    have hb1 : believed S₁ H₁.own (S₁.owner p.1.1) = true := by
      have ho₁ : H₁.own (S₁.owner p.1.1) = false :=
        Bool.eq_false_iff.2 fun h => hne ((h₁.robot _).1 h)
      simp [believed, hkp, ho₁]
    have hb2 : believed S₂ H₂.own (S₂.owner p.1.2) = true := by
      have hk₂ : S₂.kind (μ (S₁.owner p.1.1)) = Kind.player := by rw [hmk.kind_eq, hkp]
      have ho₂ : H₂.own (μ (S₁.owner p.1.1)) = false :=
        Bool.eq_false_iff.2 fun h =>
          hne (hmk.injective (((h₂.robot _).1 h).trans hr.symm))
      rw [ho]
      simp [believed, hk₂, ho₂]
    rw [EventGameForm.liftInfo_syncProd _ _ _ _ hmk,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨ho, hb1, hb2⟩)]
    exact FinDist.IsProb.prod
      (hτ₁.prob x.1 (p.1.1, p.2.1) c1 hb1 (h₁.gameWF.menu_ok x.1 _ c1).1)
      (hτ₂.prob x.2 (p.1.2, p.2.2) c2 hb2 (h₂.gameWF.menu_ok x.2 _ c2).1)

/-- **The laws of the record hold for the synchronous product of two members of the SemiMarkov
domain** along a matching that sends the robot to the robot and the humans to the humans in their
listed order; the proof of `IsRound.prod_dataWF`.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels, the component
  states and the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in the section
* `W₁`, `H₁`, `r₁`, `humans₁`, `start₁`: the data of `IsSemiMarkov` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `start₂`: the data of `IsSemiMarkov` of the second member
* `stage₁`, `stage₂`: the stage maps of the product
* `μ`: the match in the second signature of each mover of the first
* `κ`: the map back
* `h₁`, `h₂`: the hypotheses `IsSemiMarkov` of the two members
* `hmk`: `μ` and `κ` are a matching of the movers
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the humans are sent to the humans in their order, `humans₁.map μ = humans₂`
* `hμ`: the owners of simultaneous draws are matched (`OwnersMatch`)

The result is the laws of the product record and of its goal sets. -/
private theorem parSGY_dataWF (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂) (hmk : GameSig.IsMatching S₁ S₂ μ κ)
    (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    (HumanModel.prod μ κ H₁ H₂).WF
        (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂) GoalSet.toGoalFamily ∧
      ∀ h ∈ humans₁, ((HumanModel.prod μ κ H₁ H₂).goals h).WF := by
  have d₁ := h₁.dataWF.1
  have d₂ := h₂.dataWF.1
  refine ⟨⟨fun i hi => ?_, fun x => ?_, fun x h hh' => ?_, ?_, fun x h hh' g hg a ha => ?_⟩,
    fun h hmem => ?_⟩
  · have hi' : (H₁.own i && H₂.own (μ i)) = true := hi
    exact d₁.own_player i (Bool.and_eq_true_iff.1 hi').1
  · exact (d₁.relevant_nodup x.1).filter _
  · obtain ⟨hm1, -⟩ := List.mem_filter.1 hh'
    have hb : believed S₁ H₁.own h = true := d₁.relevant_believed x.1 h hm1
    have hk : S₁.kind h = Kind.player ∧ H₁.own h = false := by simpa [believed] using hb
    show believed (S₁.prod S₂) (fun i => H₁.own i && H₂.own (μ i)) h = true
    simp [believed, GameSig.prod, hk.1, hk.2]
  · exact parSGY_isPolicyOn h₁ h₂ hmk hr hμ d₁.joint_isPolicy d₂.joint_isPolicy
  · obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hh'
    have hm2' : μ h ∈ H₂.relevant x.2 := of_decide_eq_true hm2
    have ha' : (a.1, a.2) ∈ ((H₁.goals h).aims g.1).zip ((H₂.goals (μ h)).aims g.2) := ha
    obtain ⟨a1, a2⟩ := List.of_mem_zip ha'
    exact parSGY_isPolicyOn h₁ h₂ hmk hr hμ (d₁.cond_isPolicy x.1 h hm1 g.1 hg.1 a.1 a1)
      (d₂.cond_isPolicy x.2 (μ h) hm2' g.2 hg.2 a.2 a2)
  · have hmem₂ : μ h ∈ humans₂ := hh ▸ List.mem_map_of_mem hmem
    have w₁ := h₁.dataWF.2 h hmem
    have w₂ := h₂.dataWF.2 (μ h) hmem₂
    refine ⟨fun g hg => ?_, fun g t hg _ => ?_, fun g cells hg hm => ?_⟩
    · exact mul_pos (w₁.volume_pos g.1 hg.1) (w₂.volume_pos g.2 hg.2)
    · obtain ⟨t₁, e₁⟩ := h₁.reach h hmem g.1 hg.1
      obtain ⟨t₂, e₂⟩ := h₂.reach (μ h) hmem₂ g.2 hg.2
      show (((H₁.goals h).aims g.1).zip ((H₂.goals (μ h)).aims g.2)).length = 1
      rw [List.length_zip, w₁.aims_reach g.1 t₁ hg.1 e₁, w₂.aims_reach g.2 t₂ hg.2 e₂]
      rfl
    · obtain ⟨t₁, e₁⟩ := h₁.reach h hmem g.1 hg.1
      obtain ⟨t₂, e₂⟩ := h₂.reach (μ h) hmem₂ g.2 hg.2
      have hm' : ((H₁.goals h).meaning g.1).prod ((H₂.goals (μ h)).meaning g.2)
          = Meaning.waypoints cells := hm
      rw [e₁, e₂] at hm'
      simp [Meaning.prod] at hm'

/-- **the synchronous product does not lead out of the SemiMarkov domain**, with the first
component's waits, as `syncProd_isTick`; no time is needed

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  ring
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `stage₁`, `stage₂`: the number of sub-moves made in the round of each state, in each component
* `μ`: the match in `S₂` of each mover of `S₁`
* `κ`: the map back, from the movers of `S₂` to those of `S₁`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `hs₁`, `hs₂`: the components have rounds with these stages (`RoundClauses`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hown`: the owners of simultaneous draws are matched (`OwnersMatch`)

The result is `IsSemiMarkov` of `W₁.syncProd W₂ μ stage₁ stage₂` and `HumanModel.prod μ κ H₁ H₂`,
with robot `r₁`, counted humans `humans₁` and the pairs of start states (proved). -/
theorem syncProd_isSemiMarkov (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂) (hs₁ : RoundClauses W₁ r₁ humans₁ stage₁)
    (hs₂ : RoundClauses W₂ r₂ humans₂ stage₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hown : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    IsSemiMarkov (W₁.syncProd W₂ μ stage₁ stage₂) (HumanModel.prod μ κ H₁ H₂) r₁ humans₁
      fun x => start₁ x.1 && start₂ x.2 := by
  have hn : humans₁.length = humans₂.length := by rw [← hh, List.length_map]
  have hmem₂ : ∀ h ∈ humans₁, μ h ∈ humans₂ := fun h hmem => hh ▸ List.mem_map_of_mem hmem
  refine
    { gameWF := parSGY_gameWF h₁.gameWF h₂.gameWF hμ.kind_eq hown
      dataWF := parSGY_dataWF h₁ h₂ hμ hr hh hown
      flat := ?_
      posWeights := fun x h hh' => h₁.posWeights x.1 h (List.mem_filter.1 hh').1
      robot := ?_
      relevant_eq := ?_
      listed := ?_
      reach := ?_
      starts := ⟨fun m hm hw => ?_, fun m hm hw => ?_⟩
      sub := fun m hm hw => ?_ }
  · intro x h hh' g hg
    obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hh'
    have hm2' : μ h ∈ H₂.relevant x.2 := of_decide_eq_true hm2
    show (H₁.goals h).volume g.1 * (H₂.goals (μ h)).volume g.2 = 1
    rw [h₁.flat x.1 h hm1 g.1 hg.1, h₂.flat x.2 (μ h) hm2' g.2 hg.2, mul_one]
  · intro i
    show (H₁.own i && H₂.own (μ i)) = true ↔ i = r₁
    rw [Bool.and_eq_true, h₁.robot i, h₂.robot (μ i)]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hr]⟩⟩
  · intro x
    show (H₁.relevant x.1).filter (fun h => decide (μ h ∈ H₂.relevant x.2)) = humans₁
    rw [h₁.relevant_eq x.1, h₂.relevant_eq x.2, List.filter_eq_self]
    intro h hmem
    exact decide_eq_true (hmem₂ h hmem)
  · intro h hmem
    obtain ⟨g₁, u₁, v₁, e₁⟩ := h₁.listed h hmem
    obtain ⟨g₂, u₂, v₂, e₂⟩ := h₂.listed (μ h) (hmem₂ h hmem)
    refine ⟨g₁.product g₂, fun g x => u₁ g.1 x.1 && u₂ g.2 x.2, fun g => v₁ g.1 * v₂ g.2, ?_⟩
    show (H₁.goals h).prod (H₂.goals (μ h)) = _
    rw [e₁, e₂, GoalSet.listed_prod]
  · intro h hmem g hg
    obtain ⟨u₁, e₁⟩ := h₁.reach h hmem g.1 hg.1
    obtain ⟨u₂, e₂⟩ := h₂.reach (μ h) (hmem₂ h hmem) g.2 hg.2
    refine ⟨fun x => u₁ x.1 && u₂ x.2, ?_⟩
    show Meaning.prod ((H₁.goals h).meaning g.1) ((H₂.goals (μ h)).meaning g.2) = _
    rw [e₁, e₂]
    rfl
  · obtain ⟨-, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hown hm
    have hw' : (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = true := hw
    obtain ⟨w1, w2⟩ := Bool.and_eq_true_iff.1 hw'
    show (start₁ m.dst.1 && start₂ m.dst.2) = true
    rw [h₁.starts.wp_lands _ hm1 w1, h₂.starts.wp_lands _ hm2 w2]
    rfl
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hown hm
    rw [parSGY_wp_eq hs₁ hs₂ hn hm] at hw
    show (start₁ m.dst.1 && start₂ m.dst.2) = false
    rw [h₁.starts.sub_lands _ hm1 hw, Bool.false_and]
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hown hm
    rw [parSGY_wp_eq hs₁ hs₂ hn hm] at hw
    exact h₁.sub _ hm1 hw

end Round

/-! ### The synchronous product on the Tick domain -/

section RoundTick

variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **the synchronous product does not lead out of the clauses of the Tick domain**, with the
first component's clock: two members with synchronous rounds, along a matching that sends the
robot to the robot and the counted humans to the counted humans, under which the owners of
simultaneous draws are matched.  The start states are the pairs of start states.  No hypothesis on
the horizons is needed; where the two rounds of a pair have different durations the product runs
the second component at the first one's pace.

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  ring
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the integer times and event times of component 1
* `t₂`, `τ₂`: the integer times and event times of component 2
* `stage₁`, `stage₂`: the number of sub-moves made in the round of each state, in each component
* `μ`: the match in `S₂` of each mover of `S₁`
* `κ`: the map back, from the movers of `S₂` to those of `S₁`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hs₁`, `hs₂`: the components have rounds with these stages (`RoundClauses`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hown`: the owners of simultaneous draws are matched (`OwnersMatch`)

The result is `IsTick` of `W₁.syncProd W₂ μ stage₁ stage₂` and `HumanModel.prod μ κ H₁ H₂`, with
robot `r₁`, counted humans `humans₁`, the pairs of start states and the times `t₁`, `τ₁` of
component 1 (proved). -/
theorem syncProd_isTick (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hs₁ : RoundClauses W₁ r₁ humans₁ stage₁)
    (hs₂ : RoundClauses W₂ r₂ humans₂ stage₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hown : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    IsTick (W₁.syncProd W₂ μ stage₁ stage₂) (HumanModel.prod μ κ H₁ H₂) r₁ humans₁
      (fun x => start₁ x.1 && start₂ x.2) (fun x => t₁ x.1) (fun x => τ₁ x.1) := by
  have hn : humans₁.length = humans₂.length := by rw [← hh, List.length_map]
  have hS := syncProd_isSemiMarkov h₁.toSemiMarkov h₂.toSemiMarkov hs₁ hs₂ hμ hr hh hown
  refine
    { gameWF := hS.gameWF
      dataWF := hS.dataWF
      flat := hS.flat
      unitWeights := HumanModel.prod_unitWeights h₁.unitWeights
      robot := hS.robot
      relevant_eq := hS.relevant_eq
      listed := hS.listed
      reach := hS.reach
      starts := hS.starts
      time := fun m hm => ?_
      unit := fun m hm hw => ?_
      sub := hS.sub
      events := ⟨fun m hm hw => ?_, fun m hm hw p hp => ?_, fun x p hp => ?_⟩ }
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hown hm
    rw [parSGY_wp_eq hs₁ hs₂ hn hm]
    exact h₁.time _ hm1
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hown hm
    rw [parSGY_wp_eq hs₁ hs₂ hn hm] at hw
    exact h₁.unit _ hm1 hw
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hown hm
    rw [parSGY_wp_eq hs₁ hs₂ hn hm] at hw
    exact h₁.events.land_time _ hm1 hw
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hown hm
    rw [parSGY_wp_eq hs₁ hs₂ hn hm] at hw
    obtain ⟨-, c1, -⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    exact h₁.events.keep _ hm1 hw _ c1
  · obtain ⟨-, c1, -⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    exact h₁.events.not_past x.1 _ c1

end RoundTick

end SafeAgents
