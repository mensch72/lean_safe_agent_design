import SafeAgents.Power.Axioms.ParWeakSteps

/-!
# The race product of two members: weak coverage under goal persistence

The reach probability of a pair of persistent reach goals in the race product `parA`
(`SafeAgents/Models/Domains/Parallel/Product.lean`) is positive when each component's is: the
product follows a play of each component that reaches its goal, with positive weight.  A
component that is in its goal stays there and every event of it ends with a waypoint move, so it
may go on moving; the pair is hit at the later of the two hits.

* The closed policies of two records (`parSG_gac_pos_closeWith`), from the invariant of the
  phases (`parSG_par_step`, `SafeAgents/Power/Axioms/ParWeakSteps.lean`).
* The repairs of the statements formerly named `parA_weak_of_persistent` and
  `parA_weak_of_persistent'` (false as stated: `not_parAWeakOfPersistent` and
  `not_parAWeakOfPersistent'`, in `Trial/Parallel/TickProduct.lean` and
  `Trial/Parallel/SemiMarkovProduct.lean`), every play of both components ending with a waypoint
  move: `parA_weak_of_persistent_of_waypointEnd` and `parA_weak_of_persistent_of_waypointEnd'`.
-/

namespace SafeAgents

/-! ### The closed policies of two records -/

section Closed

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/- In this section `𝒫` is the race product `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **The reach probability of a pair of persistent goals is positive** at a fresh state under
the closed policy of the product of two records, whose own movers are matched with own movers
both ways, when it is positive for each component under its closed policy: the closed policy is
replaced by its part on the menu, which at the draws of the product plays the components' closed
policies, and the invariant of the phases holds at the fresh state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hP`: the product is well formed
* `hG₁`, `hG₂`: both forms are well formed
* `hti₁`: the time `t₁` is in the states of `G₁` (`TimeInState`)
* `hev₁`: `t₁`, `τ₁` are event times of `G₁`
* `hwe₁`, `hwe₂`: every play of each form ends with a waypoint move (`WaypointBeforeEnd`)
* `own₁`, `own₂`: the own movers of the two records
* `hown`: an own mover `i` of component 1 is matched with an own mover `μ i` of component 2
* `hown₂`: an own mover `j` of component 2 is matched back to an own mover `κ j` of component 1
* `π₁`, `π₂`: the profiles of the movers that are not believed
* `ρ₁`, `ρ₂`: the joint policies of the believed players
* `hσ₁`, `hσ₂`: the closed policies of the components are policies at their draws
* `g₁`, `g₂`: the reach goals of the two components
* `hp₁`, `hp₂`: they are persistent
* `x₁`, `x₂`: the component states
* `h₁`: the reach probability of `g₁` from `x₁` is positive (the state counted)
* `h₂`: the reach probability of `g₂` from `x₂` is positive (the state counted)

The result is `0 < GAC(g₁ ∧ g₂, (x₁, x₂, fresh))` under the closed policy of the product, with
the weight 1 of every move and the continuation value 0. -/
theorem parSG_gac_pos_closeWith (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hP : (𝒫).WF) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hti₁ : G₁.TimeInState fixed t₁) (hev₁ : G₁.EventTimes t₁ τ₁)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd) (own₁ : S₁.M → Bool)
    (own₂ : S₂.M → Bool) (hown : ∀ i, (own₁ i && own₂ (μ i)) = own₁ i)
    (hown₂ : ∀ j, own₂ j = true → own₁ (κ j) = true) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (ρ₁ : InfoPolicy S₁ K) (ρ₂ : InfoPolicy S₂ K)
    (hσ₁ : (G₁.closeWith own₁ π₁ ρ₁).IsPolicyAtDraws G₁)
    (hσ₂ : (G₂.closeWith own₂ π₂ ρ₂).IsPolicyAtDraws G₂) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool)
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) (x₁ : X₁) (x₂ : X₂)
    (h₁ : 0 < G₁.gac (fun _ => 1) (G₁.closeWith own₁ π₁ ρ₁) g₁ (fun _ => 0) x₁)
    (h₂ : 0 < G₂.gac (fun _ => 1) (G₂.closeWith own₂ π₂ ρ₂) g₂ (fun _ => 0) x₂) :
    0 < (𝒫).gac (fun _ => 1)
        ((𝒫).closeWith (fun i => own₁ i && own₂ (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
          (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂)) (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
        (x₁, x₂, .fresh) := by
  set σ' := (𝒫).closeWith (fun i => own₁ i && own₂ (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
    (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂) with hσ'
  have hinl : ∀ e y, σ' (Sum.inl e) y = (G₁.closeWith own₁ π₁ ρ₁ e y.1).map Sum.inl :=
    fun e y => parSG_closeWith_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ own₁ own₂ hown π₁ π₂ ρ₁ ρ₂ e y
  have hinr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σ' (Sum.inr e) y = (G₂.closeWith own₂ π₂ ρ₂ e y.2.1).map Sum.inr := fun e y he =>
    parSG_closeWith_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hμ own₁ own₂ hown₂ π₁ π₂ ρ₁ ρ₂ e y he
  have honl : ∀ e y a, (σ' (Sum.inl e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inl e) y := by
    intro e y
    rw [hinl]
    exact parSG_menu_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y _ (hσ₁.onMenu e y.1)
  have honr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      ∀ a, (σ' (Sum.inr e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inr e) y := by
    intro e y he
    rw [hinr e y he]
    exact parSG_menu_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y he _ (hσ₂.onMenu e y.2.1)
  have hon : ∀ x p, ((𝒫).pre x).Charges p → σ' p.1 p.2 = parSGMenuPart (𝒫) σ' p.1 p.2 := by
    rintro x ⟨e | e, y⟩ hp
    · exact (parSG_menuPart_eq _ _ (honl e y)).symm
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      exact (parSG_menuPart_eq _ _ (honr e y (hm z (e, y.2.1) hz))).symm
  have hpol₁ : ∀ e y, parSGMenuPart (𝒫) σ' (Sum.inl e) y
      = (G₁.closeWith own₁ π₁ ρ₁ e y.1).map Sum.inl := fun e y => by
    rw [parSG_menuPart_eq _ _ (honl e y), hinl]
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → parSGMenuPart (𝒫) σ' (Sum.inr e) y
      = (G₂.closeWith own₂ π₂ ρ₂ e y.2.1).map Sum.inr := fun e y he => by
    rw [parSG_menuPart_eq _ _ (honr e y he), hinr e y he]
  have hσ'' : (parSGMenuPart (𝒫) σ').IsPolicyAtDraws (𝒫) := by
    refine ⟨parSG_menuPart_onMenu _ _, ?_⟩
    rintro x ⟨e | e, y⟩ hp -
    · obtain ⟨z, hz⟩ : ∃ z, (G₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hp with ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      show (parSGMenuPart (𝒫) σ' (Sum.inl e) y).IsProb
      rw [hpol₁]
      exact (hσ₁.prob z (e, y.1) hz (hG₁.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      show (parSGMenuPart (𝒫) σ' (Sum.inr e) y).IsProb
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (hσ₂.prob z (e, y.2.1) hz (hG₂.menu_ok z _ hz).1).map _
  rw [parSG_gac_congr (𝒫) _ σ' (parSGMenuPart (𝒫) σ') hon]
  unfold EventGameForm.gac
  by_cases hg : g₁ x₁ = true ∧ g₂ x₂ = true
  · rw [ite_eq_left (by simp [hg.1, hg.2])]
    exact zero_lt_one
  · rw [ite_eq_right (by simpa using hg)]
    refine parSG_gacBelow_pos_of_step (𝒫) hP hσ'' _ _ (fun x hI => parSG_par_step G₁ G₂ μ κ
      fixed t₁ τ₁ t₂ τ₂ hm hG₁ hG₂ hti₁ hev₁ hwe₁ hwe₂ hσ₁ hσ₂ hpol₁ hpol₂ hp₁ hp₂ x hI) _ ?_
    simp only [parSGPosInv]
    exact ⟨parSG_pos_of_gac_pos _ _ _ h₁, parSG_pos_of_gac_pos _ _ _ h₂, hg⟩

end Closed

/-! ### Weak coverage of the product -/

section CapSemiMarkov

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **weak coverage of the product under goal persistence**, at the start states with no pending
draw and both components at start states, as `parA_weak_of_persistent`, repaired: every play of both
components ends with a waypoint move (the repair of `ParAWeakOfPersistent'`)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `hp₁`, `hp₂`: the goals of the counted humans are persistent in each component
  (`GoalsPersistent`)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `hw₁`, `hw₂`: weak coverage of each component at its start states under its profile
  (`WeakCoverage`)

The result is `WeakCoverage` of the product `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂`, the record
`HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the start
states `parFreshStart start₁ start₂` (proved). -/
theorem parA_weak_of_persistent_of_waypointEnd' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    (hp₁ : GoalsPersistent W₁ H₁ humans₁) (hp₂ : GoalsPersistent W₂ H₂ humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (hw₁ : WeakCoverage W₁ H₁ π₁ humans₁ start₁) (hw₂ : WeakCoverage W₂ H₂ π₂ humans₂ start₂) :
    WeakCoverage (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂) := by
  intro h hmem x hx
  obtain ⟨x₁, x₂, φ⟩ := x
  have hx' : (start₁ x₁ = true ∧ start₂ x₂ = true) ∧ φ.isFresh = true := by
    simpa only [parFreshStart, Bool.and_eq_true] using hx
  obtain ⟨⟨hs₁, hs₂⟩, hf⟩ := hx'
  have hφ : φ = .fresh := by
    cases φ <;> first | rfl | simp [ParPhase.isFresh] at hf
  subst hφ
  have hmem₂ : μ h ∈ humans₂ := hh ▸ List.mem_map_of_mem hmem
  obtain ⟨g₁, hg₁, hc₁⟩ := hw₁ h hmem x₁ hs₁
  obtain ⟨g₂, hg₂, hc₂⟩ := hw₂ (μ h) hmem₂ x₂ hs₂
  refine ⟨(g₁, g₂), show _ ∧ _ from ⟨hg₁, hg₂⟩, ?_⟩
  obtain ⟨goals₁, target₁, vol₁, hl₁⟩ := h₁.listed h hmem
  obtain ⟨goals₂, target₂, vol₂, hl₂⟩ := h₂.listed (μ h) hmem₂
  have hown : ∀ i, (H₁.own i && H₂.own (μ i)) = H₁.own i := by
    intro i
    cases h1 : H₁.own i
    · rfl
    · have hi : i = r₁ := (h₁.robot i).1 h1
      have h2 : H₂.own (μ i) = true := (h₂.robot (μ i)).2 (by rw [hi, hr])
      rw [h2]
      rfl
  have hown₂ : ∀ j, H₂.own j = true → H₁.own (κ j) = true := by
    intro j hj
    rw [(h₂.robot j).1 hj, ← hr, hμ.back_to]
    exact (h₁.robot r₁).2 rfl
  have hσ₁ : (H₁.aimed W₁.toEventGameForm π₁ h g₁).IsPolicyAtDraws W₁.toEventGameForm :=
    HumanModel.aimed_isPolicy h₁.dataWF.1 hπ₁ (x := x₁) (by rw [h₁.relevant_eq]; exact hmem) hg₁
      (by rw [hl₁]; exact List.mem_singleton.2 rfl)
  have hσ₂ : (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂).IsPolicyAtDraws W₂.toEventGameForm :=
    HumanModel.aimed_isPolicy h₂.dataWF.1 hπ₂ (x := x₂) (by rw [h₂.relevant_eq]; exact hmem₂) hg₂
      (by rw [hl₂]; exact List.mem_singleton.2 rfl)
  have hpe₁ : W₁.toEventGameForm.Persistent (target₁ g₁) :=
    hp₁ h hmem g₁ hg₁ (target₁ g₁) (by rw [hl₁]; rfl)
  have hpe₂ : W₂.toEventGameForm.Persistent (target₂ g₂) :=
    hp₂ (μ h) hmem₂ g₂ hg₂ (target₂ g₂) (by rw [hl₂]; rfl)
  have hL : (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      (fun _ => 1) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0) (g₁, g₂)
      = (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).gac (fun _ => 1)
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && target₂ g₂ x.2.1) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, hl₁, hl₂, GoalSet.listed,
      Meaning.par, List.zip_cons_cons, List.zip_nil_left, HumanModel.capability]
  rw [hL]
  rw [HumanModel.cap_listed hl₁ g₁] at hc₁
  rw [HumanModel.cap_listed hl₂ g₂] at hc₂
  exact parSG_gac_pos_closeWith W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁ t₂
    τ₂ hμ hm (EventGameForm.parA_wf (hμ := hμ) (hm := hm)
      (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := h₁.gameWF)
      (hG₂ := h₂.gameWF) (he₁ := ht₁.events) (he₂ := ht₂.events)) h₁.gameWF h₂.gameWF ht₁.time
    ht₁.events hwe₁ hwe₂ H₁.own H₂.own hown hown₂ π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) hσ₁
    hσ₂ (target₁ g₁) (target₂ g₂) hpe₁ hpe₂ x₁ x₂ hc₁ hc₂

end CapSemiMarkov

section CapTick

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **weak coverage of the product under goal persistence**, at the start states with no pending
draw and both components at start states.  At a start state with a pending draw it can fail
(`TickExample.PendingExample`). Repaired: every play of both components ends with a waypoint move
(the repair of `ParAWeakOfPersistent`).

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `hp₁`, `hp₂`: the goals of the counted humans are persistent in each component
  (`GoalsPersistent`)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `hw₁`, `hw₂`: weak coverage of each component at its start states under its profile
  (`WeakCoverage`)

The result is `WeakCoverage` of the product `W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂`, the record
`HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the start
states `parFreshStart start₁ start₂` (proved). -/
theorem parA_weak_of_persistent_of_waypointEnd (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    (hp₁ : GoalsPersistent W₁ H₁ humans₁) (hp₂ : GoalsPersistent W₂ H₂ humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (hw₁ : WeakCoverage W₁ H₁ π₁ humans₁ start₁) (hw₂ : WeakCoverage W₂ H₂ π₂ humans₂ start₂) :
    WeakCoverage (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂) :=
  parA_weak_of_persistent_of_waypointEnd' h₁.toSemiMarkov ⟨h₁.time, h₁.events⟩ h₂.toSemiMarkov
    ⟨h₂.time, h₂.events⟩ hμ hm hr hh hwe₁ hwe₂ hp₁ hp₂ hπ₁ hπ₂ hw₁ hw₂

end CapTick

end SafeAgents
