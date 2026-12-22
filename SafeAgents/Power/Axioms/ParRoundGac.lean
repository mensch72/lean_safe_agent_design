import SafeAgents.Power.Axioms.ParPathTime
import SafeAgents.Models.Waypoints
import SafeAgents.Models.Domains.OperationsProd

/-!
# Capability recurrences through rounds

This file collects generic consequences of `nextWaypointAt_eq` and `gacBelow_eq` used by the
synchronous-round comparison.
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **GAC below a nonterminal state is read at the next waypoint.**

* `S`: the signature
* `X`, `K`: the states and scalars
* `[Field K]`: the scalars
* `G`: the event game form
* `hG`: every move lowers the rank
* `hwe`: every move to a terminal state is a waypoint
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only menu actions
* `g`: the reach goal
* `cont`: the continuation value at terminal states
* `x`: the start state
* `ht`: the start is not terminal

The result evaluates the next-waypoint law with `1` on a hit and `gacBelow` otherwise. -/
theorem gacBelow_eq_nextWaypointAt (G : EventGameForm S X K) (hG : G.RankLaw)
    (hwe : G.WaypointBeforeEnd) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K) {x : X}
    (ht : G.isTerminal x = false) :
    G.gacBelow w σ g cont x = (G.nextWaypointAt w σ x).expect fun z =>
      if g z then 1 else G.gacBelow w σ g cont z := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.gacBelow_eq hG w σ hσ g cont x, G.nextWaypointAt_eq hG w σ hσ x]
    simp only [ht, Bool.false_eq_true, ↓reduceIte, zero_add]
    simp only [← FinDist.expect_toFinsupp]
    conv_rhs => rw [← Meas.bind_eq_expect, Meas.expect_bind]
    apply Meas.expect_congr
    intro m hm
    have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    by_cases hwp : G.wp m.e m.y = true
    · simp [hwp, EventGameForm.hit]
    · have hnt : G.isTerminal m.dst = false := by
        cases hterm : G.isTerminal m.dst with
        | false => rfl
        | true => exact absurd (hwe m hmove.2.1 hterm) hwp
      simp only [hwp, Bool.false_eq_true, ↓reduceIte, EventGameForm.hit]
      have hlt := hG m hmove.2.1
      rw [hmove.1] at hlt
      rw [ih (G.rank m.dst) (by rw [← hN]; exact hlt) hnt]
      all_goals simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **GAC at the next waypoint, with a move-preserved state predicate.**

* `S`: the signature
* `X`, `K`: the states and scalars
* `[Field K]`: the scalars
* `G`: the event game form
* `P`: a predicate preserved by valid moves
* `hG`: every move lowers the rank
* `hP`: valid moves preserve `P`
* `hwe`: under `P`, every move to a terminal state is a waypoint
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only menu actions
* `g`: the reach goal
* `cont`: the continuation value at terminal states
* `x`: the start state
* `ht`: the start is not terminal
* `hx`: `P x`

The result evaluates the next-waypoint law with `1` on a hit and `gacBelow` otherwise. -/
theorem gacBelow_eq_nextWaypointAt_of_preserved (G : EventGameForm S X K)
    (P : X → Prop) (hG : G.RankLaw)
    (hP : ∀ m, G.IsMove m → P m.src → P m.dst)
    (hwe : ∀ m, G.IsMove m → P m.src → G.isTerminal m.dst = true → G.wp m.e m.y = true)
    (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K) {x : X}
    (ht : G.isTerminal x = false) (hx : P x) :
    G.gacBelow w σ g cont x = (G.nextWaypointAt w σ x).expect fun z =>
      if g z then 1 else G.gacBelow w σ g cont z := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.gacBelow_eq hG w σ hσ g cont x, G.nextWaypointAt_eq hG w σ hσ x]
    simp only [ht, Bool.false_eq_true, ↓reduceIte, zero_add]
    simp only [← FinDist.expect_toFinsupp]
    conv_rhs => rw [← Meas.bind_eq_expect, Meas.expect_bind]
    apply Meas.expect_congr
    intro m hm
    have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    by_cases hwp : G.wp m.e m.y = true
    · simp [hwp, EventGameForm.hit]
    · have hnt : G.isTerminal m.dst = false := by
        cases hterm : G.isTerminal m.dst with
        | false => rfl
        | true => exact absurd (hwe m hmove.2.1 (hmove.1.symm ▸ hx) hterm) hwp
      simp only [hwp, Bool.false_eq_true, ↓reduceIte, EventGameForm.hit]
      have hlt := hG m hmove.2.1
      rw [hmove.1] at hlt
      rw [ih (G.rank m.dst) (by rw [← hN]; exact hlt) hnt (hP m hmove.2.1 (hmove.1.symm ▸ hx))]
      all_goals simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Terminal evaluation of GAC below a state.**

* `S`: the signature
* `X`, `K`: the states and scalars
* `[Field K]`: the scalars
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only menu actions
* `g`: the reach goal
* `cont`: the continuation value at terminal states
* `x`: the state
* `ht`: the state is terminal

The result is `gacBelow w σ g cont x = cont x`. -/
theorem gacBelow_terminal (G : EventGameForm S X K) (hG : G.RankLaw)
    (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K) {x : X}
    (ht : G.isTerminal x = true) : G.gacBelow w σ g cont x = cont x := by
  rw [G.gacBelow_eq hG w σ hσ g cont x]
  have he : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
  simp [ht, EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.bind, FinDist.reweight,
    FinDist.expect, he]

end EventGameForm

/-- **A Round-domain move into a terminal state is a waypoint.**

* `S`, `Γ`, `X`, `K`: the signature, goal labels, states and scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W`, `H`: the world model and record
* `r`, `humans`, `stage`: the robot and round structure
* `T`: the horizon
* `_h`: the Round-domain witness, used only through `hT`
* `hT`: the horizon law
* `m`: a component move
* `hm`: the move is valid
* `hterm`: its landing is terminal

The result is `W.toEventGameForm.wp m.e m.y = true`. -/
theorem IsRound.waypointBeforeEnd {S : GameSig} {Γ X K : Type}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K}
    {r : S.M} {humans : List S.M} {stage : X → ℕ} {T : X → ℕ}
    (_h : IsRound W H r humans stage) (hT : W.toEventGameForm.HasHorizon stage T)
    {m : Move S X} (hm : W.toEventGameForm.IsMove m)
    (hterm : W.toEventGameForm.isTerminal m.dst = true) :
    W.toEventGameForm.wp m.e m.y = true :=
  hT.whole m hm hterm

/-- **Every charged next-waypoint landing starts a round and lowers the horizon by one.**

* `S`, `Γ`, `X`, `K`: the signature, goal labels, states and scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W`, `H`: the world model and record
* `r`, `humans`, `stage`: the robot and round structure
* `T`: the horizon
* `h`: the Round-domain witness
* `hT`: the horizon law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only menu actions
* `x`: the start state
* `z`: a charged next-waypoint landing
* `hz`: `z` is in the support of the next-waypoint law

The result is `stage z = 0` and `T z + 1 = T x`. -/
theorem IsRound.nextWaypointAt_stage_horizon {S : GameSig} {Γ X K : Type}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K}
    {r : S.M} {humans : List S.M} {stage : X → ℕ} {T : X → ℕ}
    (h : IsRound W H r humans stage) (hT : W.toEventGameForm.HasHorizon stage T)
    {w : Move S X → K} {σ : StatePolicy S X K} (hσ : σ.OnMenu W.toEventGameForm)
    {x z : X} (hz : z ∈ (W.toEventGameForm.nextWaypointAt w σ x).support) :
    stage z = 0 ∧ T z + 1 = T x := by
  obtain ⟨N, hN⟩ : ∃ N, W.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [EventGameForm.nextWaypointAt_eq _ h.gameWF.rank_lt w σ hσ x, Finsupp.mem_support_iff] at hz
    simp only [← FinDist.expect_toFinsupp, Meas.expect, Finsupp.sum] at hz
    rw [Finset.sum_apply'] at hz
    change (∑ m ∈ (W.toEventGameForm.moveLawAt w σ x).toFinsupp.support,
      (W.toEventGameForm.moveLawAt w σ x).toFinsupp m •
        (if W.toEventGameForm.wp m.e m.y then Meas.pure m.dst else
          W.toEventGameForm.nextWaypointAt w σ m.dst) z) ≠ 0 at hz
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hmove := W.toEventGameForm.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    by_cases hwp : W.toEventGameForm.wp m.e m.y = true
    · have hz' : z = m.dst := by
        by_contra hneeq
        simp [hwp, Meas.pure, hneeq] at hne
      subst z
      have hs := (h.wp_iff m.src (m.e, m.y) hmove.2.1.1).1 hwp
      exact ⟨by rw [h.stage_next m hmove.2.1, ite_eq_left hs], by
        simpa [hmove.1] using hT.step m hmove.2.1 hwp⟩
    · have hne' : (W.toEventGameForm.nextWaypointAt w σ m.dst) z ≠ 0 := by
        simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hne
        exact fun h0 => hne (by rw [h0, smul_zero])
      have hz' : z ∈ (W.toEventGameForm.nextWaypointAt w σ m.dst).support :=
        Finsupp.mem_support_iff.2 hne'
      have hlt := h.gameWF.rank_lt m hmove.2.1
      rw [hmove.1] at hlt
      have hrec := ih (W.rank m.dst) (by rw [← hN]; exact hlt) hz'
      rw [hT.inside m hmove.2.1 (Bool.eq_false_of_not_eq_true hwp), hmove.1] at hrec
      exact hrec rfl

/-- **Charged synchronous next-waypoint landings start a round and decrease rank.**

* `S₁`, `S₂`: the signatures
* `Γ₁`, `Γ₂`: the goal labels
* `X₁`, `X₂`, `K`: the states and scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W₁`, `W₂`, `H₁`, `H₂`: the component models and records
* `r₁`, `r₂`, `humans₁`, `humans₂`, `stage₁`, `stage₂`: the round structures
* `μ`: the matching of movers
* `T₁`, `T₂`: the horizons
* `h₁`, `h₂`: the Round-domain witnesses
* `hn`: the rounds have equal numbers of players
* `ho`: simultaneous owners are matched
* `hT₁`, `hT₂`: the horizon laws
* `w`: the weight of each move
* `σ`: the product state policy
* `hσ`: it charges only menu actions
* `x`: the start pair
* `hx`: the components are at the same stage and horizon
* `z`: a charged next-waypoint landing
* `hz`: it is in the support of the next-waypoint law

The landing starts both rounds, has equal horizons, and has smaller synchronous-product rank. -/
theorem syncProd_nextWaypointAt_stage_horizon {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M}
    {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}
    (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂)
    {w : Move (S₁.prod S₂) (X₁ × X₂) → K} {σ : StatePolicy (S₁.prod S₂) (X₁ × X₂) K}
    (hσ : σ.OnMenu (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂))
    {x : X₁ × X₂} (hx : stage₁ x.1 = stage₂ x.2 ∧ T₁ x.1 = T₂ x.2)
    {z : X₁ × X₂}
    (hz : z ∈ ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt w σ x).support) :
    stage₁ z.1 = 0 ∧ stage₂ z.2 = 0 ∧ T₁ z.1 = T₂ z.2 ∧
      (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).rank z <
        (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).rank x := by
  let Y := W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂
  have hYrank : Y.RankLaw := EventGameForm.domRF_syncProd_rankLaw h₁.gameWF.rank_lt
    h₂.gameWF.rank_lt ho
  obtain ⟨N, hN⟩ : ∃ N, Y.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [EventGameForm.nextWaypointAt_eq _ hYrank w σ hσ x] at hz
    have hz' : (Y.moveLawAt w σ x).expect (fun m =>
        if Y.wp m.e m.y then Meas.pure m.dst else Y.nextWaypointAt w σ m.dst) z ≠ 0 :=
      (Finsupp.mem_support_iff).1 hz
    simp only [← FinDist.expect_toFinsupp, Meas.expect, Finsupp.sum] at hz'
    rw [Finset.sum_apply'] at hz'
    change (∑ m ∈ (Y.moveLawAt w σ x).toFinsupp.support, (Y.moveLawAt w σ x).toFinsupp m •
      (if Y.wp m.e m.y then Meas.pure m.dst else Y.nextWaypointAt w σ m.dst) z) ≠ 0 at hz'
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
    have hmove := Y.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    obtain ⟨hst, hm₁, hm₂⟩ := EventGameForm.syncProd_isMove W₁.toEventGameForm
      W₂.toEventGameForm stage₁ stage₂ ho hmove.2.1
    by_cases hwp : Y.wp m.e m.y = true
    · have hwpY := hwp
      change W₁.toEventGameForm.wp m.e.1 m.y.1 && W₂.toEventGameForm.wp m.e.2 m.y.2 = true at hwp
      have hw := hwp
      rw [Bool.and_eq_true] at hw
      have hw₁ := (h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm₁.1).1 hw.1
      have hw₂ := (h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm₂.1).1 hw.2
      have hz' : z = m.dst := by
        by_contra hneeq
        simp [hwpY, Meas.pure, Ne.symm hneeq] at hne
      subst z
      have hr := hYrank m hmove.2.1
      exact ⟨by rw [h₁.stage_next _ hm₁, ite_eq_left hw₁],
        by rw [h₂.stage_next _ hm₂, ite_eq_left hw₂], by
          have hstep₁ := hT₁.step _ hm₁ hw.1
          have hstep₂ := hT₂.step _ hm₂ hw.2
          rw [hmove.1] at hstep₁ hstep₂
          have hsum : T₁ m.dst.1 + 1 = T₂ m.dst.2 + 1 := by
            rw [hstep₁, hstep₂]
            exact hx.2
          exact Nat.add_right_cancel hsum, by simpa [hmove.1] using hr⟩
    · have hnf : stage₁ m.src.1 ≠ humans₁.length + 1 := by
        intro hk
        have hw₁ := (h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm₁.1).2 hk
        have hw₂ := (h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm₂.1).2 (by rw [← hst, hk, hn])
        apply hwp
        change W₁.toEventGameForm.wp m.e.1 m.y.1 && W₂.toEventGameForm.wp m.e.2 m.y.2 = true
        simp [hw₁, hw₂]
      have hw₁ : W₁.toEventGameForm.wp m.e.1 m.y.1 = false :=
        Bool.eq_false_of_not_eq_true (fun h => hnf ((h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm₁.1).1 h))
      have hnf₂ : stage₂ m.src.2 ≠ humans₂.length + 1 := by
        intro hk
        apply hnf
        rw [← hst, ← hn] at hk
        exact hk
      have hw₂ : W₂.toEventGameForm.wp m.e.2 m.y.2 = false :=
        Bool.eq_false_of_not_eq_true (fun h => hnf₂ ((h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm₂.1).1 h))
      have hne' : (Y.nextWaypointAt w σ m.dst) z ≠ 0 := by
        simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hne
        exact fun h0 => hne (by rw [h0, smul_zero])
      have hz' : z ∈ (Y.nextWaypointAt w σ m.dst).support := Finsupp.mem_support_iff.2 hne'
      have hlt := hYrank m hmove.2.1
      rw [hmove.1] at hlt
      have hrec := ih (Y.rank m.dst) (by rw [← hN]; exact hlt)
        (by
          have hs₁ := h₁.stage_next _ hm₁
          have hs₂ := h₂.stage_next _ hm₂
          have he₁ := hT₁.inside _ hm₁ hw₁
          have he₂ := hT₂.inside _ hm₂ hw₂
          rw [hmove.1] at he₁ he₂
          exact ⟨by rw [hs₁, hs₂, hst, hn], by rw [he₁, he₂, hx.2]⟩) hz' rfl
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, lt_trans hrec.2.2.2 hlt⟩

section SyncGac

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
  {humans₁ : List S₁.M} {humans₂ : List S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}

/-- **Pair-goal GAC follows from the synchronous next-waypoint equality.**

* `S₁`, `S₂`: the signatures
* `Γ₁`, `Γ₂`: the goal labels
* `X₁`, `X₂`, `K`: the states and scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `W₁`, `W₂`, `H₁`, `H₂`: the component models and records
* `r₁`, `r₂`, `humans₁`, `humans₂`, `stage₁`, `stage₂`: the round structures
* `μ`, `κ`: the matching of movers
* `T₁`, `T₂`: the horizons
* `h₁`, `h₂`: the Round-domain witnesses
* `hn`: the rounds have equal numbers of players
* `_hμ`, `ho`, `hm`: the matching and owner conditions
* `hT₁`, `hT₂`: the horizon laws
* `π₁`, `π₂`: the component profiles
* `hπ₁`, `hπ₂`: both are policies
* `δ`: the weight on finite waiting laws
* `_hδ`: no wait weighs 1
* `hround`: the next-waypoint kernels agree at every equal-horizon round start
* `g₁`, `g₂`: the component reach goals
* `x₁`, `x₂`: the start states
* `hx₁`, `hx₂`: both start at stage 0
* `hT`: their horizons agree

The result is equality of pair-goal GAC on `parA` and `syncProd`. -/
theorem parA_sync_gac_of_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (_hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (δ : WaitLaw K → K) (_hδ : δ WaitLaw.none = 1)
    (hround : ∀ {x₁ : X₁} {x₂ : X₂}, stage₁ x₁ = 0 → stage₂ x₂ = 0 → T₁ x₁ = T₂ x₂ →
      (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
        (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).nextWaypointAt
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).weight δ)
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).lift
          (Profile.par S₁ S₂ κ π₁ π₂)) (x₁, x₂, .fresh)
      = Meas.map (fun z => (z.1, z.2, .fresh))
        ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ)
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift
            (π₁.prod π₂)) (x₁, x₂)))
    (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) {x₁ : X₁} {x₂ : X₂}
    (hx₁ : stage₁ x₁ = 0) (hx₂ : stage₂ x₂ = 0) (hT : T₁ x₁ = T₂ x₂) :
    (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
        (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).gac
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).weight δ)
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).lift
          (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)
      = (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).gac
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ)
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift
            (π₁.prod π₂))
          (fun x => g₁ x.1 && g₂ x.2) (fun _ => 0) (x₁, x₂) := by
  let P := W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
    (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
  let Y := W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂
  have hPrank : P.RankLaw := EventGameForm.parA_rankLaw W₁.toEventGameForm W₂.toEventGameForm
    μ κ WaitLaw.fixed (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
    hm h₁.gameWF.rank_lt h₂.gameWF.rank_lt
  have hPwe : P.WaypointBeforeEnd := EventGameForm.parA_waypointBeforeEnd_of_timeInState
    W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
    (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂) hm hT₁.whole hT₂.whole
    (h₁.eventTimes hT₁) (h₁.timeInState hT₁)
  have hYwe : Y.WaypointBeforeEnd := (h₁.prod_hasHorizon h₂ hn ho hT₁ hT₂).whole
  have hYrank : Y.RankLaw := EventGameForm.domRF_syncProd_rankLaw h₁.gameWF.rank_lt
    h₂.gameWF.rank_lt ho
  have hσ₁ : (W₁.lift π₁).IsPolicyAtDraws W₁.toEventGameForm :=
    ⟨fun e y a ha => hπ₁.onMenu e _ a ha, fun _ p _ hne => hπ₁.prob p.1 _ hne⟩
  have hσ₂ : (W₂.lift π₂).IsPolicyAtDraws W₂.toEventGameForm :=
    ⟨fun e y a ha => hπ₂.onMenu e _ a ha, fun _ p _ hne => hπ₂.prob p.1 _ hne⟩
  have hpol₁ : ∀ e y, P.lift (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inl e) y =
      ((W₁.lift π₁) e y.1).map Sum.inl := by
    intro e y
    rfl
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      P.lift (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inr e) y = ((W₂.lift π₂) e y.2.1).map Sum.inr := by
    intro e y he
    simp only [P, EventGameForm.lift, EventGameForm.infoAt, EventGameForm.parA, Profile.par, GameSig.par]
    rw [he]
  have hσP : (P.lift (Profile.par S₁ S₂ κ π₁ π₂)).IsPolicyAtDraws P := by
    refine ⟨parSG_lift_par_onMenu W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
      hπ₁.onMenu hπ₂.onMenu, ?_⟩
    rintro x ⟨e | e, y⟩ hp hne
    · rw [hpol₁]
      obtain ⟨z, hz⟩ : ∃ z, (W₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
          (roundEventTime T₁) (roundEventTime T₂) hp with ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      exact (hσ₁.prob z (e, y.1) hz (h₁.gameWF.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr W₁.toEventGameForm W₂.toEventGameForm μ κ
        WaitLaw.fixed (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂) hp
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (hσ₂.prob z (e, y.2.1) hz (h₂.gameWF.menu_ok z _ hz).1).map _
  have hσY : (Y.lift (π₁.prod π₂)).OnMenu Y :=
    EventGameForm.domRF_lift_prod_onMenu _ _ μ stage₁ stage₂ hπ₁.onMenu hπ₂.onMenu
  change P.gac (P.weight δ) (P.lift (Profile.par S₁ S₂ κ π₁ π₂))
      (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh) =
    Y.gac (Y.weight δ) (Y.lift (π₁.prod π₂)) (fun x => g₁ x.1 && g₂ x.2) (fun _ => 0) (x₁, x₂)
  obtain ⟨N, hN⟩ : ∃ N, W₁.rank x₁ + W₂.rank x₂ = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x₁ x₂ with
  | _ N ih =>
    by_cases hg : (g₁ x₁ && g₂ x₂) = true
    · simp [EventGameForm.gac, hg]
    by_cases ht : P.isTerminal (x₁, x₂, .fresh) = true
    · have hboth := parPathInv_terminal (G₁ := W₁.toEventGameForm) (G₂ := W₂.toEventGameForm)
        (μ := μ) (κ := κ) (fixed := WaitLaw.fixed) (t₁ := roundTime T₁)
        (τ₁ := roundEventTime T₁) (t₂ := roundTime T₂) (τ₂ := roundEventTime T₂)
        (parPathInv_fresh W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁) x₁ x₂) ht
      have htY : Y.isTerminal (x₁, x₂) = true := by
        rw [EventGameForm.syncProd_isTerminal _ _ _ _ _ (hx₁.trans hx₂.symm), Bool.or_eq_true]
        exact Or.inl hboth.1
      simp only [EventGameForm.gac, hg, Bool.false_eq_true, ↓reduceIte]
      rw [EventGameForm.gacBelow_terminal P hPrank _ _ hσP.onMenu _ _ ht,
        EventGameForm.gacBelow_terminal Y hYrank _ _ hσY _ _ htY]
    · have ht₁f : W₁.toEventGameForm.isTerminal x₁ = false := by
        cases hterm : W₁.toEventGameForm.isTerminal x₁ with
        | false => rfl
        | true =>
          have h0 := (hT₁.terminal_iff x₁ hx₁).1 hterm
          have h0' : T₂ x₂ = 0 := by rw [← hT]; exact h0
          have hterm₂ := (hT₂.terminal_iff x₂ hx₂).2 h0'
          have htermP : P.isTerminal (x₁, x₂, .fresh) = true := by
            change (EventGameForm.parPre W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
            (roundEventTime T₁) (roundEventTime T₂) (x₁, x₂, .fresh)).entries.isEmpty = true
            rw [parPathInv_pre_isEmpty (G₁ := W₁.toEventGameForm) (G₂ := W₂.toEventGameForm)
            (t₁ := roundTime T₁) (τ₁ := roundEventTime T₁) (τ₂ := roundEventTime T₂)
            (x₁, x₂, .fresh) (parPathInv_fresh W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁) x₁ x₂)]
            simp [hterm, hterm₂, parHistSrc₁]
          exact (ht htermP).elim
      have ht₂f : W₂.toEventGameForm.isTerminal x₂ = false := by
        cases hterm : W₂.toEventGameForm.isTerminal x₂ with
        | false => rfl
        | true =>
          have h0 := (hT₂.terminal_iff x₂ hx₂).1 hterm
          have h0' : T₁ x₁ = 0 := by rw [hT]; exact h0
          have hterm₁ := (hT₁.terminal_iff x₁ hx₁).2 h0'
          have htermP : P.isTerminal (x₁, x₂, .fresh) = true := by
            change (EventGameForm.parPre W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
            (roundEventTime T₁) (roundEventTime T₂) (x₁, x₂, .fresh)).entries.isEmpty = true
            rw [parPathInv_pre_isEmpty (G₁ := W₁.toEventGameForm) (G₂ := W₂.toEventGameForm)
            (t₁ := roundTime T₁) (τ₁ := roundEventTime T₁) (τ₂ := roundEventTime T₂)
            (x₁, x₂, .fresh) (parPathInv_fresh W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁) x₁ x₂)]
            simp [hterm, hterm₁, parHistSrc₁]
          exact (ht htermP).elim
      have htY : Y.isTerminal (x₁, x₂) = false := by
        rw [EventGameForm.syncProd_isTerminal _ _ _ _ _ (hx₁.trans hx₂.symm),
          Bool.or_eq_false_iff]
        exact ⟨ht₁f, ht₂f⟩
      have hgf : (g₁ x₁ && g₂ x₂) = false := by
        apply Bool.eq_false_of_not_eq_true
        intro h
        exact hg (by simpa only [Bool.and_eq_true] using h)
      simp only [EventGameForm.gac, hgf, Bool.false_eq_true, ↓reduceIte]
      rw [EventGameForm.gacBelow_eq_nextWaypointAt P hPrank hPwe _ _ hσP.onMenu _ _
        (Bool.eq_false_of_not_eq_true ht),
        EventGameForm.gacBelow_eq_nextWaypointAt Y hYrank hYwe _ _ hσY _ _ htY,
        hround hx₁ hx₂ hT, Meas.expect_map]
      apply Meas.expect_congr
      intro z hz
      have hrec := syncProd_nextWaypointAt_stage_horizon h₁ h₂ hn ho hT₁ hT₂ hσY
        ⟨hx₁.trans hx₂.symm, hT⟩ hz
      by_cases hg' : (g₁ z.1 && g₂ z.2) = true
      · simp [hg']
      · have hgf' : (g₁ z.1 && g₂ z.2) = false := by
          apply Bool.eq_false_of_not_eq_true
          intro h
          exact hg' (by simpa only [Bool.and_eq_true] using h)
        have hlt : W₁.rank z.1 + W₂.rank z.2 < N := by
          rw [← hN]
          change Y.rank z < Y.rank (x₁, x₂)
          exact hrec.2.2.2
        have hrec' := ih (W₁.rank z.1 + W₂.rank z.2) hlt hrec.1 hrec.2.1 hrec.2.2.1 rfl
        simpa [EventGameForm.gac, hgf'] using hrec'

end SyncGac

end SafeAgents
