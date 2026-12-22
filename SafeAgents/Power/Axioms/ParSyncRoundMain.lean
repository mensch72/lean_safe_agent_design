import SafeAgents.Power.Axioms.ParSyncRoundCore

namespace SafeAgents

section RoundSync

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
  {humans₁ : List S₁.M} {humans₂ : List S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}
  {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}

local notation "𝒫" => W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed
  (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
local notation "σ₁" => W₁.toEventGameForm.lift π₁
local notation "σ₂" => W₂.toEventGameForm.lift π₂
local notation "σP" => EventGameForm.lift
  (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
    (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂))
  (Profile.par S₁ S₂ κ π₁ π₂)
local notation "N₁" => W₁.toEventGameForm.nextWaypointAt (fun _ => 1) σ₁
local notation "N₂" => W₂.toEventGameForm.nextWaypointAt (fun _ => 1) σ₂
local notation "D₁" => EventGameForm.nextWaypointAtDraw W₁.toEventGameForm σ₁
local notation "D₂" => EventGameForm.nextWaypointAtDraw W₂.toEventGameForm σ₂
local notation "𝒮" => W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂
local notation "σS" => EventGameForm.lift
  (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂) (π₁.prod π₂)

/-- **In the first part of a joint round, the product runs the first component to its waypoint.**

* `S₁`: the first component signature
* `S₂`: the second component signature
* `Γ₁`: the first component goal-label type
* `Γ₂`: the second component goal-label type
* `X₁`: the first component state type
* `X₂`: the second component state type
* `K`: the scalar type
* `[Field K]`: the field structure on the scalars
* `[LinearOrder K]`: the linear order on the scalars
* `[IsStrictOrderedRing K]`: the ordered-ring structure on the scalars
* `[DecidableEq X₁]`: decidable equality on first component states
* `[DecidableEq X₂]`: decidable equality on second component states
* `W₁`: the first component world model
* `H₁`: the first component human model
* `W₂`: the second component world model
* `H₂`: the second component human model
* `r₁`: the first component robot mover
* `r₂`: the second component robot mover
* `humans₁`: the first component human movers
* `humans₂`: the second component human movers
* `stage₁`: the first component round stage
* `stage₂`: the second component round stage
* `μ`: the forward matching of movers
* `κ`: the backward matching of movers
* `T₁`: the first component horizon time
* `T₂`: the second component horizon time
* `π₁`: the first component profile
* `π₂`: the second component profile
* `h₁`: the first component Round-domain hypothesis
* `h₂`: the second component Round-domain hypothesis
* `hm`: every owner of a second component draw is matched back to itself
* `hT₁`: `T₁` is a horizon for `stage₁`
* `hT₂`: `T₂` is a horizon for `stage₂`
* `hπ₁`: `π₁` is a policy
* `hπ₂`: `π₂` is a policy
* `δ`: the waiting-law weight
* `hδ`: no wait has weight one
* `a`: the current first component state
* `old`: the stored pre-joint first component state
* `b`: the second component state
* `p₂`: the stored second component draw
* `hI`: the sampling invariant at `(a, b, joint₁ old p₂)`
* `hT`: the two pre-joint horizon times agree

The result is the product waypoint kernel at `(a, b, joint₁ old p₂)`, expressed as
`δ (WaitLaw.fixed 1)` times the fresh-phase image of `domRFPair (N₁ a) (D₂ b p₂)`. -/
theorem parA_nextWaypointAt_joint₁_of_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂)
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    {a old : X₁} {b : X₂} {p₂ : S₂.E × X₂}
    (hI : parSampleInv W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
      (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂) (a, b, .joint₁ old p₂))
    (hT : T₁ old = T₂ b) :
    (𝒫).nextWaypointAt ((𝒫).weight δ) σP (a, b, .joint₁ old p₂) =
      δ (WaitLaw.fixed 1) • Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
        (Meas.domRFPair (N₁ a) (D₂ b p₂)) := by
  have hR : (𝒫).RankLaw := EventGameForm.parA_rankLaw W₁.toEventGameForm W₂.toEventGameForm
    μ κ WaitLaw.fixed (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
    hm h₁.gameWF.rank_lt h₂.gameWF.rank_lt
  have hσP : (σP).OnMenu 𝒫 := parSG_lift_par_onMenu W₁.toEventGameForm W₂.toEventGameForm
    μ κ WaitLaw.fixed (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
    hπ₁.onMenu hπ₂.onMenu
  have hσ₁ : (σ₁).OnMenu W₁.toEventGameForm := W₁.toEventGameForm.domRF_lift_onMenu hπ₁.onMenu
  have hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl := fun _ _ => rfl
  obtain ⟨N, hN⟩ : ∃ N, W₁.rank a = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    rw [(𝒫).nextWaypointAt_eq hR _ _ hσP,
      W₁.toEventGameForm.nextWaypointAt_eq h₁.gameWF.rank_lt _ _ hσ₁]
    simp only [EventGameForm.moveLawAt, FinDist.expect_reweight, FinDist.domRF_reweight_one]
    rw [← Meas.finDist_expect_domRFPair_left, Meas.map_finDist_expect,
      ← Meas.finDist_expect_smul]
    apply Finsupp.ext
    intro z
    rw [FinDist.expect_meas_apply, FinDist.expect_meas_apply,
      parSG_pr_moveLaw_joint₁ W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
        (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
        σP σ₁ hpol₁ a b old p₂ ⟨hI.1.2.1, hI.1.2.2⟩]
    refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    obtain ⟨m, v⟩ := q
    obtain ⟨hsrc, hmv, -⟩ := W₁.toEventGameForm.moveLaw_charges hσ₁ (x := a) (m := m)
      ⟨v, hq, hq0⟩
    have hm' := parA_isMove_joint₁ (W₁ := W₁) (W₂ := W₂) (μ := μ) (κ := κ)
      (T₁ := T₁) (T₂ := T₂) hI.1.2.1 hI.1.2.2 m hsrc hmv
    have hI' := parSampleInv_move W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
      hm hT₁.whole hT₂.whole (h₁.timeInState hT₁) (h₁.eventTimes hT₁) (h₂.eventTimes hT₂)
      hm' hI
    have hwpP : (𝒫).wp (Sum.inl m.e) (m.y, b, .joint₁ old p₂) = false :=
      EventGameForm.parA_wp_joint₁ W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
        (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
        m.e m.y b old p₂
    have hw : (𝒫).weight δ (⟨(a, b, .joint₁ old p₂), Sum.inl m.e,
        (m.y, b, .joint₁ old p₂), Sum.inl m.a,
        parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm old b p₂ m.e m.y m.dst⟩ :
        Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) = 1 := by
      change δ (if (𝒫).wp (Sum.inl m.e) (m.y, b, .joint₁ old p₂) then WaitLaw.fixed _
        else WaitLaw.none) = 1
      rw [hwpP]
      exact hδ
    cases hwp : W₁.toEventGameForm.wp m.e m.y with
    | false =>
      simp only [parSGPrJ₁, hwp, Bool.false_eq_true, ↓reduceIte] at hw hI'
      have hr := h₁.gameWF.rank_lt m hmv
      rw [hsrc, hN] at hr
      have hrec := ih _ hr hI' rfl
      simpa [hwpP, hwp, hw, parSGPrJ₁] using
        congrArg (fun d : Meas K (ParState S₁ S₂ X₁ X₂) => d z) hrec
    | true =>
      simp only [parSGPrJ₁, hwp, ↓reduceIte] at hw hI'
      have hrec := parA_nextWaypointAt_jointMid_of_round h₁ h₂ hm hT₁ hT₂ hπ₁ hπ₂ δ hδ hI' hT
      simpa [hwpP, hwp, hw, parSGPrJ₁, Meas.domRFPair_pure_left, Meas.map_map,
        Function.comp_def] using congrArg (fun d : Meas K (ParState S₁ S₂ X₁ X₂) => d z) hrec

omit [DecidableEq X₁] [DecidableEq X₂] in
/-- **A simultaneous initial pair of round draws satisfies the joint sampling invariant.**

* `S₁`: the first component signature
* `S₂`: the second component signature
* `Γ₁`: the first component goal-label type
* `Γ₂`: the second component goal-label type
* `X₁`: the first component state type
* `X₂`: the second component state type
* `K`: the scalar type
* `[Field K]`: the field structure on the scalars
* `[LinearOrder K]`: the linear order on the scalars
* `[IsStrictOrderedRing K]`: the ordered-ring structure on the scalars
* `W₁`: the first component world model
* `H₁`: the first component human model
* `W₂`: the second component world model
* `H₂`: the second component human model
* `r₁`: the first component robot mover
* `r₂`: the second component robot mover
* `humans₁`: the first component human movers
* `humans₂`: the second component human movers
* `stage₁`: the first component round stage
* `stage₂`: the second component round stage
* `T₁`: the first component horizon time
* `T₂`: the second component horizon time
* `h₁`: the first component Round-domain hypothesis
* `h₂`: the second component Round-domain hypothesis
* `hT₁`: `T₁` is a horizon for `stage₁`
* `a`: the first component state
* `b`: the second component state
* `p₂`: the second component draw
* `hp₂`: `p₂` is charged at `b`
* `ht₁`: `a` is not terminal
* `hT`: the two horizon times agree

The result is the sampling invariant at `(a, b, joint₁ a p₂)`. -/
theorem parSampleInv_joint₁_of_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    {a : X₁} {b : X₂} {p₂ : S₂.E × X₂} (hp₂ : (W₂.pre b).Charges p₂)
    (ht₁ : W₁.toEventGameForm.isTerminal a = false) (hT : T₁ a = T₂ b) :
    parSampleInv W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁) (roundEventTime T₁)
      (roundTime T₂) (roundEventTime T₂) (a, b, .joint₁ a p₂) := by
  refine ⟨⟨ht₁, hp₂, le_rfl⟩, ?_⟩
  intro p hp
  have ht : roundTime (K := K) T₂ b = roundTime (K := K) T₁ a := by
    simp [roundTime, hT]
  refine ⟨?_, ?_⟩
  · rw [ht]
    exact (h₁.eventTimes hT₁).not_past a p hp
  · simp only [roundEventTime, h₁.draw_same a p hp, h₂.draw_same b p₂ hp₂, hT]

/-- **The first-part joint identity below one fixed draw of component 1.**

* `S₁`: the first component signature
* `S₂`: the second component signature
* `Γ₁`: the first component goal-label type
* `Γ₂`: the second component goal-label type
* `X₁`: the first component state type
* `X₂`: the second component state type
* `K`: the scalar type
* `[Field K]`: the field structure on the scalars
* `[LinearOrder K]`: the linear order on the scalars
* `[IsStrictOrderedRing K]`: the ordered-ring structure on the scalars
* `[DecidableEq X₁]`: decidable equality on first component states
* `[DecidableEq X₂]`: decidable equality on second component states
* `W₁`: the first component world model
* `H₁`: the first component human model
* `W₂`: the second component world model
* `H₂`: the second component human model
* `r₁`: the first component robot mover
* `r₂`: the second component robot mover
* `humans₁`: the first component human movers
* `humans₂`: the second component human movers
* `stage₁`: the first component round stage
* `stage₂`: the second component round stage
* `μ`: the forward matching of movers
* `κ`: the backward matching of movers
* `T₁`: the first component horizon time
* `T₂`: the second component horizon time
* `π₁`: the first component profile
* `π₂`: the second component profile
* `h₁`: the first component Round-domain hypothesis
* `h₂`: the second component Round-domain hypothesis
* `hm`: every owner of a second component draw is matched back to itself
* `hT₁`: `T₁` is a horizon for `stage₁`
* `hT₂`: `T₂` is a horizon for `stage₂`
* `hπ₁`: `π₁` is a policy
* `hπ₂`: `π₂` is a policy
* `δ`: the waiting-law weight
* `hδ`: no wait has weight one
* `a`: the current first component state
* `old`: the stored pre-joint first component state
* `b`: the second component state
* `p₁`: the fixed first component draw
* `p₂`: the stored second component draw
* `hp₁`: `p₁` is charged at `a`
* `hI`: the sampling invariant at `(a, b, joint₁ old p₂)`
* `hT`: the two pre-joint horizon times agree

The result evaluates the weighted product continuation below `p₁` as `δ (WaitLaw.fixed 1)` times
the fresh-phase image of `domRFPair (D₁ a p₁) (D₂ b p₂)`. -/
theorem parA_nextWaypointAt_joint₁_draw_of_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂)
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    {a old : X₁} {b : X₂} {p₁ : S₁.E × X₁} {p₂ : S₂.E × X₂}
    (hp₁ : (W₁.pre a).Charges p₁)
    (hI : parSampleInv W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
      (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂) (a, b, .joint₁ old p₂))
    (hT : T₁ old = T₂ b) :
    (parSGDrawLaw W₁.toEventGameForm σ₁ a p₁).expect (fun m =>
        (𝒫).weight δ (⟨(a, b, .joint₁ old p₂), Sum.inl m.e, (m.y, b, .joint₁ old p₂),
          Sum.inl m.a, parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm old b p₂ m.e m.y m.dst⟩ :
          Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) •
        (𝒫).nextWaypointAt ((𝒫).weight δ) σP
          (parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm old b p₂ m.e m.y m.dst)) =
      δ (WaitLaw.fixed 1) • Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
        (Meas.domRFPair (D₁ a p₁) (D₂ b p₂)) := by
  have hσ₁ : (σ₁).OnMenu W₁.toEventGameForm := W₁.toEventGameForm.domRF_lift_onMenu hπ₁.onMenu
  rw [show D₁ a p₁ = (parSGDrawLaw W₁.toEventGameForm σ₁ a p₁).expect (fun m =>
    if W₁.toEventGameForm.wp m.e m.y then Meas.pure m.dst
    else W₁.toEventGameForm.nextWaypointAt (fun _ => 1) σ₁ m.dst) from rfl]
  rw [← Meas.finDist_expect_domRFPair_left, Meas.map_finDist_expect,
    ← Meas.finDist_expect_smul]
  apply Finsupp.ext
  intro z
  rw [FinDist.expect_meas_apply, FinDist.expect_meas_apply]
  refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
  obtain ⟨m, v⟩ := q
  obtain ⟨hsrc, he, hy, hmv, ha⟩ := parSG_drawLaw_charges W₁.toEventGameForm hσ₁ hp₁
    ⟨v, hq, hq0⟩
  have hm' := parA_isMove_joint₁ (W₁ := W₁) (W₂ := W₂) (μ := μ) (κ := κ)
    (T₁ := T₁) (T₂ := T₂) hI.1.2.1 hI.1.2.2 m hsrc hmv
  have hI' := parSampleInv_move W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
    (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
    hm hT₁.whole hT₂.whole (h₁.timeInState hT₁) (h₁.eventTimes hT₁) (h₂.eventTimes hT₂) hm' hI
  have hwpP : (𝒫).wp (Sum.inl m.e) (m.y, b, .joint₁ old p₂) = false :=
    EventGameForm.parA_wp_joint₁ W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂) m.e m.y b old p₂
  have hw : (𝒫).weight δ (⟨(a, b, .joint₁ old p₂), Sum.inl m.e,
      (m.y, b, .joint₁ old p₂), Sum.inl m.a,
      parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm old b p₂ m.e m.y m.dst⟩ :
      Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) = 1 := by
    change δ (if (𝒫).wp (Sum.inl m.e) (m.y, b, .joint₁ old p₂) then WaitLaw.fixed _
      else WaitLaw.none) = 1
    rw [hwpP]
    exact hδ
  cases hwp : W₁.toEventGameForm.wp m.e m.y with
  | false =>
    simp only [parSGPrJ₁, hwp, Bool.false_eq_true, ↓reduceIte] at hw hI'
    have hrec := parA_nextWaypointAt_joint₁_of_round h₁ h₂ hm hT₁ hT₂ hπ₁ hπ₂ δ hδ hI' hT
    simpa [hwp, hw, parSGPrJ₁] using
      congrArg (fun d : Meas K (ParState S₁ S₂ X₁ X₂) => d z) hrec
  | true =>
    simp only [parSGPrJ₁, hwp, ↓reduceIte] at hw hI'
    have hrec := parA_nextWaypointAt_jointMid_of_round h₁ h₂ hm hT₁ hT₂ hπ₁ hπ₂ δ hδ hI' hT
    simpa [hwp, hw, parSGPrJ₁, Meas.domRFPair_pure_left, Meas.map_map, Function.comp_def] using
      congrArg (fun d : Meas K (ParState S₁ S₂ X₁ X₂) => d z) hrec

/-- **Every move of a Round-domain model has sub-move weight one and waypoint weight `δ (fixed 1)`.**

* `S`: the game signature
* `Γ`: the goal-label type
* `X`: the state type
* `K`: the scalar type
* `[Field K]`: the field structure on the scalars
* `[LinearOrder K]`: the linear order on the scalars
* `[IsStrictOrderedRing K]`: the ordered-ring structure on the scalars
* `W`: the world model
* `H`: the human model
* `r`: the robot mover
* `humans`: the human movers
* `stage`: the round stage
* `h`: the Round-domain hypothesis
* `δ`: the waiting-law weight
* `hδ`: no wait has weight one
* `m`: the move
* `hmv`: the move is valid

The result is `W.toEventGameForm.weight δ m = if W.toEventGameForm.wp m.e m.y then
δ (WaitLaw.fixed 1) else 1`. -/
theorem IsRound.weight_of_round {S : GameSig} {Γ X K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {W : WorldModel S X K}
    {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}
    (h : IsRound W H r humans stage) (δ : WaitLaw K → K)
    (hδ : δ WaitLaw.none = 1) (m : Move S X) (hmv : W.toEventGameForm.IsMove m) :
    W.toEventGameForm.weight δ m = if W.toEventGameForm.wp m.e m.y then δ (WaitLaw.fixed 1) else 1 := by
  change δ (W.toEventGameForm.hold m) = _
  rw [h.time m hmv]
  cases hwp : W.toEventGameForm.wp m.e m.y <;> simp [hδ]

omit [DecidableEq X₁] [DecidableEq X₂] in
/-- **The synchronous product has the same sub-move and waypoint weights as its first component.**

* `S₁`: the first component signature
* `S₂`: the second component signature
* `Γ₁`: the first component goal-label type
* `Γ₂`: the second component goal-label type
* `X₁`: the first component state type
* `X₂`: the second component state type
* `K`: the scalar type
* `[Field K]`: the field structure on the scalars
* `[LinearOrder K]`: the linear order on the scalars
* `[IsStrictOrderedRing K]`: the ordered-ring structure on the scalars
* `W₁`: the first component world model
* `H₁`: the first component human model
* `W₂`: the second component world model
* `H₂`: the second component human model
* `r₁`: the first component robot mover
* `r₂`: the second component robot mover
* `humans₁`: the first component human movers
* `humans₂`: the second component human movers
* `stage₁`: the first component round stage
* `stage₂`: the second component round stage
* `μ`: the matching of movers
* `h₁`: the first component Round-domain hypothesis
* `h₂`: the second component Round-domain hypothesis
* `hn`: the components have equally many human movers
* `ho`: component owners agree under `μ` at corresponding stages
* `δ`: the waiting-law weight
* `hδ`: no wait has weight one
* `m`: the synchronous-product move
* `hmv`: the move is valid in the synchronous product

The result is that `m` has weight `δ (WaitLaw.fixed 1)` at a product waypoint and weight one
elsewhere. -/
theorem IsRound.syncProd_weight_of_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1) (m : Move (S₁.prod S₂) (X₁ × X₂))
    (hmv : (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).IsMove m) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ m =
      if (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).wp m.e m.y then
        δ (WaitLaw.fixed 1) else 1 := by
  obtain ⟨hst, hm₁, hm₂⟩ := EventGameForm.syncProd_isMove W₁.toEventGameForm
    W₂.toEventGameForm stage₁ stage₂ ho hmv
  have hw₁ := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm₁.1
  have hw₂ := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm₂.1
  have hwp : W₂.toEventGameForm.wp m.e.2 m.y.2 = W₁.toEventGameForm.wp m.e.1 m.y.1 := by
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => hw₁.2 (by rw [hst, hw₂.1 h, hn]),
      fun h => hw₂.2 (by rw [← hst, hw₁.1 h, hn])⟩
  change δ (W₁.toEventGameForm.hold ⟨m.src.1, m.e.1, m.y.1, m.a.1, m.dst.1⟩) =
    if (W₁.toEventGameForm.wp m.e.1 m.y.1 && W₂.toEventGameForm.wp m.e.2 m.y.2) then
      δ (WaitLaw.fixed 1) else 1
  rw [hwp, Bool.and_self]
  exact h₁.weight_of_round δ hδ ⟨m.src.1, m.e.1, m.y.1, m.a.1, m.dst.1⟩ hm₁

/-- **At a fresh pair of round starts, `parA` has the product of the component waypoint kernels.**

* `S₁`: the first component signature
* `S₂`: the second component signature
* `Γ₁`: the first component goal-label type
* `Γ₂`: the second component goal-label type
* `X₁`: the first component state type
* `X₂`: the second component state type
* `K`: the scalar type
* `[Field K]`: the field structure on the scalars
* `[LinearOrder K]`: the linear order on the scalars
* `[IsStrictOrderedRing K]`: the ordered-ring structure on the scalars
* `[DecidableEq X₁]`: decidable equality on first component states
* `[DecidableEq X₂]`: decidable equality on second component states
* `W₁`: the first component world model
* `H₁`: the first component human model
* `W₂`: the second component world model
* `H₂`: the second component human model
* `r₁`: the first component robot mover
* `r₂`: the second component robot mover
* `humans₁`: the first component human movers
* `humans₂`: the second component human movers
* `stage₁`: the first component round stage
* `stage₂`: the second component round stage
* `μ`: the forward matching of movers
* `κ`: the backward matching of movers
* `T₁`: the first component horizon time
* `T₂`: the second component horizon time
* `π₁`: the first component profile
* `π₂`: the second component profile
* `h₁`: the first component Round-domain hypothesis
* `h₂`: the second component Round-domain hypothesis
* `hm`: every owner of a second component draw is matched back to itself
* `hT₁`: `T₁` is a horizon for `stage₁`
* `hT₂`: `T₂` is a horizon for `stage₂`
* `hπ₁`: `π₁` is a policy
* `hπ₂`: `π₂` is a policy
* `x₁`: the first component round-start state
* `x₂`: the second component round-start state
* `hx₁`: `x₁` has stage zero
* `hx₂`: `x₂` has stage zero
* `hT`: the two horizon times agree
* `δ`: the waiting-law weight
* `hδ`: no wait has weight one

The result is the `parA` waypoint kernel at `(x₁, x₂, fresh)`, expressed as
`δ (WaitLaw.fixed 1)` times the fresh-phase image of `domRFPair (N₁ x₁) (N₂ x₂)`. -/
theorem parA_nextWaypointAt_fresh_of_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂)
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂}
    (hx₁ : stage₁ x₁ = 0) (hx₂ : stage₂ x₂ = 0) (hT : T₁ x₁ = T₂ x₂)
    (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1) :
    (𝒫).nextWaypointAt ((𝒫).weight δ) σP (x₁, x₂, .fresh) =
      δ (WaitLaw.fixed 1) • Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
        (Meas.domRFPair (N₁ x₁) (N₂ x₂)) := by
  have hR : (𝒫).RankLaw := EventGameForm.parA_rankLaw W₁.toEventGameForm W₂.toEventGameForm
    μ κ WaitLaw.fixed (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
    hm h₁.gameWF.rank_lt h₂.gameWF.rank_lt
  have hσP : (σP).OnMenu 𝒫 := parSG_lift_par_onMenu W₁.toEventGameForm W₂.toEventGameForm
    μ κ WaitLaw.fixed (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
    hπ₁.onMenu hπ₂.onMenu
  have hσ₁ : (σ₁).OnMenu W₁.toEventGameForm := W₁.toEventGameForm.domRF_lift_onMenu hπ₁.onMenu
  have hσ₂ : (σ₂).OnMenu W₂.toEventGameForm := W₂.toEventGameForm.domRF_lift_onMenu hπ₂.onMenu
  have hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl := fun _ _ => rfl
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr := by
    intro e y he
    simp only [EventGameForm.lift, EventGameForm.infoAt, EventGameForm.parA, Profile.par,
      GameSig.par]
    rw [he]
  have htime : roundTime (K := K) T₁ x₁ = roundTime (K := K) T₂ x₂ := by
    simp [roundTime, hT]
  have hIf := parSampleInv_fresh W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
    (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂) htime
  by_cases h0 : T₁ x₁ = 0
  · have h02 : T₂ x₂ = 0 := hT ▸ h0
    have ht₁ : W₁.toEventGameForm.isTerminal x₁ = true := (hT₁.terminal_iff x₁ hx₁).2 h0
    have ht₂ : W₂.toEventGameForm.isTerminal x₂ = true := (hT₂.terminal_iff x₂ hx₂).2 h02
    have htP : (𝒫).isTerminal (x₁, x₂, .fresh) = true := by
      change (EventGameForm.parPre W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
        (roundEventTime T₁) (roundEventTime T₂) (x₁, x₂, .fresh)).entries.isEmpty = true
      rw [parPathInv_pre_isEmpty W₁.toEventGameForm W₂.toEventGameForm (roundTime T₁)
        (roundEventTime T₁) (roundEventTime T₂) (x₁, x₂, .fresh) hIf.1]
      simp [parHistSrc₁, ht₁, ht₂]
    rw [EventGameForm.nextWaypointAt_of_terminal 𝒫 hR _ σP hσP htP,
      EventGameForm.nextWaypointAt_of_terminal W₁.toEventGameForm h₁.gameWF.rank_lt _ σ₁ hσ₁ ht₁,
      EventGameForm.nextWaypointAt_of_terminal W₂.toEventGameForm h₂.gameWF.rank_lt _ σ₂ hσ₂ ht₂]
    simp [Meas.domRFPair, Meas.bind, Meas.map]
  · have h02 : T₂ x₂ ≠ 0 := by rwa [← hT]
    have ht₁ : W₁.toEventGameForm.isTerminal x₁ = false := by
      apply Bool.eq_false_of_not_eq_true
      intro ht
      exact h0 ((hT₁.terminal_iff x₁ hx₁).1 ht)
    have ht₂ : W₂.toEventGameForm.isTerminal x₂ = false := by
      apply Bool.eq_false_of_not_eq_true
      intro ht
      exact h02 ((hT₂.terminal_iff x₂ hx₂).1 ht)
    have hE₁ : (W₁.pre x₁).entries.isEmpty = false := ht₁
    have hE₂ : (W₂.pre x₂).entries.isEmpty = false := ht₂
    have hpair : Meas.domRFPair ((W₁.pre x₁).expect (D₁ x₁)) ((W₂.pre x₂).expect (D₂ x₂)) =
        (W₁.pre x₁).expect fun p => (W₂.pre x₂).expect fun q =>
          Meas.domRFPair (D₁ x₁ p) (D₂ x₂ q) := by
      rw [← Meas.finDist_expect_domRFPair_left]
      refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
      exact (Meas.finDist_expect_domRFPair_right (W₂.pre x₂) (D₁ x₁ q.1) (D₂ x₂)).symm
    rw [(𝒫).nextWaypointAt_eq hR _ _ hσP,
      EventGameForm.nextWaypointAt_eq_draw W₁.toEventGameForm h₁.gameWF.rank_lt σ₁ hσ₁,
      EventGameForm.nextWaypointAt_eq_draw W₂.toEventGameForm h₂.gameWF.rank_lt σ₂ hσ₂]
    simp only [EventGameForm.moveLawAt, FinDist.expect_reweight]
    rw [hpair]
    simp only [Meas.map_finDist_expect, ← Meas.finDist_expect_smul]
    apply Finsupp.ext
    intro z
    simp only [FinDist.expect_meas_apply]
    rw [parSG_pr_moveLaw_race W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (roundTime T₁) (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)
      hm σP σ₁ σ₂ hpol₁ hpol₂ x₁ x₂ .fresh (Or.inl rfl)]
    simp only [EventGameForm.parLaw₁, EventGameForm.parLaw₂, hE₁, hE₂, Bool.false_eq_true,
      ↓reduceIte]
    refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    obtain ⟨p, v⟩ := q
    have hp : (W₁.pre x₁).Charges p := ⟨v, hq, hq0⟩
    refine FinDist.expect_congr _ _ _ fun r hr hr0 => ?_
    obtain ⟨q, w⟩ := r
    have hq : (W₂.pre x₂).Charges q := ⟨w, hr, hr0⟩
    have htau : roundEventTime (K := K) T₁ p.2 = roundEventTime (K := K) T₂ q.2 := by
      simp only [roundEventTime, h₁.draw_same x₁ p hp, h₂.draw_same x₂ q hq, hT]
    have hJI := parSampleInv_joint₁_of_round (T₂ := T₂) h₁ h₂ hT₁ hq ht₁ hT
    have hJ := parA_nextWaypointAt_joint₁_draw_of_round (μ := μ) (κ := κ)
      h₁ h₂ hm hT₁ hT₂ hπ₁ hπ₂ δ hδ hp hJI hT
    have hweight (m : Move S₁ X₁) : (𝒫).weight δ
        (⟨(x₁, x₂, .fresh), Sum.inl m.e, (m.y, x₂, .joint₁ x₁ q), Sum.inl m.a,
          parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm x₁ x₂ q m.e m.y m.dst⟩ :
          Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) =
      (𝒫).weight δ (⟨(x₁, x₂, .joint₁ x₁ q), Sum.inl m.e, (m.y, x₂, .joint₁ x₁ q),
          Sum.inl m.a, parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm x₁ x₂ q m.e m.y m.dst⟩ :
          Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) := by
      simp only [EventGameForm.weight, EventGameForm.parA, parTime]
    have hJ' : (parSGDrawLaw W₁.toEventGameForm σ₁ x₁ p).expect (fun m =>
        (𝒫).weight δ (⟨(x₁, x₂, .fresh), Sum.inl m.e, (m.y, x₂, .joint₁ x₁ q),
          Sum.inl m.a, parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm x₁ x₂ q m.e m.y m.dst⟩ :
          Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) •
        (𝒫).nextWaypointAt ((𝒫).weight δ) σP
          (parSGPrJ₁ (S₂ := S₂) W₁.toEventGameForm x₁ x₂ q m.e m.y m.dst)) =
      δ (WaitLaw.fixed 1) • Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
        (Meas.domRFPair (D₁ x₁ p) (D₂ x₂ q)) := by
      simpa only [hweight] using hJ
    simp only [htau, lt_self_iff_false, Bool.false_eq_true, ↓reduceIte,
      EventGameForm.parA_wp_joint₁]
    have hJz := congrArg (fun d : Meas K (ParState S₁ S₂ X₁ X₂) => d z) hJ'
    rw [FinDist.expect_meas_apply] at hJz
    exact hJz

/-- **One event of `parA` between two Round-domain models is one round of `syncProd`.**

* `S₁`: the first component signature
* `S₂`: the second component signature
* `Γ₁`: the first component goal-label type
* `Γ₂`: the second component goal-label type
* `X₁`: the first component state type
* `X₂`: the second component state type
* `K`: the scalar type
* `[Field K]`: the field structure on the scalars
* `[LinearOrder K]`: the linear order on the scalars
* `[IsStrictOrderedRing K]`: the ordered-ring structure on the scalars
* `[DecidableEq X₁]`: decidable equality on first component states
* `[DecidableEq X₂]`: decidable equality on second component states
* `W₁`: the first component world model
* `H₁`: the first component human model
* `W₂`: the second component world model
* `H₂`: the second component human model
* `r₁`: the first component robot mover
* `r₂`: the second component robot mover
* `humans₁`: the first component human movers
* `humans₂`: the second component human movers
* `stage₁`: the first component round stage
* `stage₂`: the second component round stage
* `μ`: the forward matching of movers
* `κ`: the backward matching of movers
* `T₁`: the first component horizon time
* `T₂`: the second component horizon time
* `π₁`: the first component profile
* `π₂`: the second component profile
* `h₁`: the first component Round-domain hypothesis
* `h₂`: the second component Round-domain hypothesis
* `hn`: the components have equally many human movers
* `hμ`: `μ` and `κ` match the two signatures
* `ho`: component owners agree under `μ` at corresponding stages
* `hm`: every owner of a second component draw is matched back to itself
* `hT₁`: `T₁` is a horizon for `stage₁`
* `hT₂`: `T₂` is a horizon for `stage₂`
* `hπ₁`: `π₁` is a policy
* `hπ₂`: `π₂` is a policy
* `x₁`: the first component round-start state
* `x₂`: the second component round-start state
* `hx₁`: `x₁` has stage zero
* `hx₂`: `x₂` has stage zero
* `hT`: the two horizon times agree
* `δ`: the waiting-law weight
* `hδ`: no wait has weight one

The result identifies the weighted `parA` next-waypoint kernel at `(x₁, x₂, fresh)` with the
fresh-phase image of the weighted `syncProd` next-waypoint kernel at `(x₁, x₂)`. -/
theorem parA_sync_round_of_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂)
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂} (hx₁ : stage₁ x₁ = 0)
    (hx₂ : stage₂ x₂ = 0) (hT : T₁ x₁ = T₂ x₂) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1) :
    (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
        (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).nextWaypointAt
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).weight δ)
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).lift
          (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)
      = Meas.map (fun z => (z.1, z.2, .fresh))
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt
            ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ)
            ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift
              (π₁.prod π₂))
            (x₁, x₂)) := by
  have hR : (𝒮).RankLaw := (IsRound.prod_gameWF h₁ h₂ hμ.kind_eq ho).rank_lt
  have hσ : (σS).OnMenu 𝒮 := EventGameForm.domRF_lift_prod_onMenu W₁.toEventGameForm
    W₂.toEventGameForm μ stage₁ stage₂ hπ₁.onMenu hπ₂.onMenu
  have hscale : (𝒮).nextWaypointAt ((𝒮).weight δ) σS (x₁, x₂) =
      δ (WaitLaw.fixed 1) • (𝒮).nextWaypointAt (fun _ => 1) σS (x₁, x₂) :=
    EventGameForm.nextWaypointAt_eq_smul_of_weight 𝒮 hR ((𝒮).weight δ) (δ (WaitLaw.fixed 1))
      σS hσ (fun m hmv => h₁.syncProd_weight_of_round h₂ hn ho δ hδ m hmv) (x₁, x₂)
  have hfresh := parA_nextWaypointAt_fresh_of_round h₁ h₂ hm hT₁ hT₂ hπ₁ hπ₂ hx₁ hx₂ hT δ hδ
  have hprod := h₁.domRF_prod_nextWaypointAt_of_stage h₂ hn ho hπ₁.onMenu hπ₂.onMenu
    (x₁, x₂) (hx₁.trans hx₂.symm)
  calc
    (𝒫).nextWaypointAt ((𝒫).weight δ) σP (x₁, x₂, .fresh) =
        δ (WaitLaw.fixed 1) • Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
          (Meas.domRFPair (N₁ x₁) (N₂ x₂)) := hfresh
    _ = δ (WaitLaw.fixed 1) • Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
        ((𝒮).nextWaypointAt (fun _ => 1) σS (x₁, x₂)) := by rw [hprod]
    _ = Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
        (δ (WaitLaw.fixed 1) • (𝒮).nextWaypointAt (fun _ => 1) σS (x₁, x₂)) :=
      (Meas.map_smul _ _ _).symm
    _ = Meas.map (fun z => (z.1, z.2, ParPhase.fresh))
        ((𝒮).nextWaypointAt ((𝒮).weight δ) σS (x₁, x₂)) := by rw [← hscale]

end RoundSync

end SafeAgents
