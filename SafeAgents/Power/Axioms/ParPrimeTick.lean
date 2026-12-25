import SafeAgents.Power.Axioms.ParPrimeCap

/-!
# (PE1) on the Tick domain: the capability of a pair of persistent goals

`parA_pair_ge_of_carrier`: for two members of the Tick domain whose plays end with a waypoint move,
and two persistent goals in the goal sets of a counted human, the capability of the pair goal in
the race product is at least the product of the component capabilities, at a fresh state with
equal integer component times. The statement was open in the trial folder; the proof is that of
`parA_pair_ge_of_carrier_of_goalAtWaypoint` with the assembly of `ParPrimeCap`, which needs no
hypothesis on how component 2's goal is entered.
-/

namespace SafeAgents

section CapTick

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **(PE1) on the Tick domain**: for persistent goals, from a pair of states at the same time, the
capability of the pair goal is at least the product of the capabilities, for every weight that gives
no wait and the duration 0 the factor 1 and the duration 1 a factor in `[0, 1]` (the weight γ^d of
formula (1) in time), repaired twice: every play of both components ends with a waypoint move, and
both goals are in the goal sets (the repair of `ParAPairGeOfWaypointEnd`)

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
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδn`: `δ` gives no wait the factor 1, `δ WaitLaw.none = 1`
* `hδ0`: `δ` gives the duration 0 the factor 1
* `hγ0`, `hγ1`: the factor of the duration 1 is in `[0, 1]`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₁`, `tg₂`: the target states of `g₁` and of `g₂`
* `htg₁`, `htg₂`: `g₁` of `h` means reaching `tg₁`, `g₂` of `μ h` means reaching `tg₂`
* `hp₁`, `hp₂`: `tg₁` is persistent in `W₁`, `tg₂` in `W₂` (`Persistent`)
* `x₁`, `x₂`: the states of the two components
* `hx`: they are at the same time, `t₁ x₁ = t₂ x₂`
* `hg₁`: the goal `g₁` is in the goal set of `h` in component 1 (`carrier`)
* `hg₂`: the goal `g₂` is in the goal set of `μ h` in component 2 (`carrier`)

The result is the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂, fresh)`, with `C`
the capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value
0 (proved; the earlier form `parA_pair_ge_of_carrier_of_goalAtWaypoint` of `ParPairCap.lean`
assumes in addition that component 2's goal is entered from outside only at a waypoint, which is
not needed). -/
theorem parA_pair_ge_of_carrier (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδn : δ WaitLaw.none = 1) (hδ0 : δ (WaitLaw.fixed 0) = 1)
    (hγ0 : 0 ≤ δ (WaitLaw.fixed 1)) (hγ1 : δ (WaitLaw.fixed 1) ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh) := by
  obtain ⟨goals₁, target₁, vol₁, hl₁⟩ := h₁.listed h hmem
  have hmem₂ : μ h ∈ humans₂ := hh ▸ List.mem_map_of_mem hmem
  obtain ⟨goals₂, target₂, vol₂, hl₂⟩ := h₂.listed (μ h) hmem₂
  have htg₁' : target₁ g₁ = tg₁ := by
    rw [hl₁] at htg₁
    exact Meaning.reach.inj htg₁
  have htg₂' : target₂ g₂ = tg₂ := by
    rw [hl₂] at htg₂
    exact Meaning.reach.inj htg₂
  have hp₁' : W₁.toEventGameForm.Persistent (target₁ g₁) := htg₁'.symm ▸ hp₁
  have hp₂' : W₂.toEventGameForm.Persistent (target₂ g₂) := htg₂'.symm ▸ hp₂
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
  have hunit₁ : W₁.toEventGameForm.UnitWeight (W₁.weight δ) := by
    intro m hmv
    show 0 ≤ δ (W₁.hold m) ∧ δ (W₁.hold m) ≤ 1
    cases hwp : W₁.wp m.e m.y
    · rw [h₁.sub m hmv hwp, hδn]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(h₁.time m hmv).1 hwp]
      change 0 ≤ δ (WaitLaw.fixed ((t₁ m.dst : K) - (t₁ m.src : K))) ∧
        δ (WaitLaw.fixed ((t₁ m.dst : K) - (t₁ m.src : K))) ≤ 1
      rcases h₁.unit m hmv hwp with hu | hu
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 0 := sub_eq_zero.2 huK
        rw [hd, hδ0]
        exact ⟨zero_le_one, le_rfl⟩
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [Int.cast_add, Int.cast_one] at huK
        have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 1 := by linarith
        rw [hd]
        exact ⟨hγ0, hγ1⟩
  have hunit₂ : W₂.toEventGameForm.UnitWeight (W₂.weight δ) := by
    intro m hmv
    show 0 ≤ δ (W₂.hold m) ∧ δ (W₂.hold m) ≤ 1
    cases hwp : W₂.wp m.e m.y
    · rw [h₂.sub m hmv hwp, hδn]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(h₂.time m hmv).1 hwp]
      change 0 ≤ δ (WaitLaw.fixed ((t₂ m.dst : K) - (t₂ m.src : K))) ∧
        δ (WaitLaw.fixed ((t₂ m.dst : K) - (t₂ m.src : K))) ≤ 1
      rcases h₂.unit m hmv hwp with hu | hu
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 0 := sub_eq_zero.2 huK
        rw [hd, hδ0]
        exact ⟨zero_le_one, le_rfl⟩
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [Int.cast_add, Int.cast_one] at huK
        have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 1 := by linarith
        rw [hd]
        exact ⟨hγ0, hγ1⟩
  have hwfix₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = true →
      W₁.weight δ m = parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₁ m.dst : K) - (t₁ m.src : K)) := by
    intro m hmv hwp
    show δ (W₁.hold m) = _
    rw [(h₁.time m hmv).1 hwp]
    change δ (WaitLaw.fixed ((t₁ m.dst : K) - (t₁ m.src : K))) =
      parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₁ m.dst : K) - (t₁ m.src : K))
    rcases h₁.unit m hmv hwp with hu | hu
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 0 := sub_eq_zero.2 huK
      rw [hd, hδ0]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 0).symm
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      simp only [Int.cast_add, Int.cast_one] at huK
      have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 1 := by linarith
      rw [hd]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 1).symm
  have hwfix₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = true →
      W₂.weight δ m = parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₂ m.dst : K) - (t₂ m.src : K)) := by
    intro m hmv hwp
    show δ (W₂.hold m) = _
    rw [(h₂.time m hmv).1 hwp]
    change δ (WaitLaw.fixed ((t₂ m.dst : K) - (t₂ m.src : K))) =
      parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₂ m.dst : K) - (t₂ m.src : K))
    rcases h₂.unit m hmv hwp with hu | hu
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 0 := sub_eq_zero.2 huK
      rw [hd, hδ0]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 0).symm
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      simp only [Int.cast_add, Int.cast_one] at huK
      have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 1 := by linarith
      rw [hd]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 1).symm
  have hwsub₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false → W₁.weight δ m = 1 := by
    intro m hmv hwp
    show δ (W₁.hold m) = 1
    rw [h₁.sub m hmv hwp, hδn]
  have hwsub₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = false → W₂.weight δ m = 1 := by
    intro m hmv hwp
    show δ (W₂.hold m) = 1
    rw [h₂.sub m hmv hwp, hδn]
  have H : parSGPrHyps (timeDom := fun d => ∃ z : ℤ, (z : K) = d)
      W₁.toEventGameForm W₂.toEventGameForm (fun x => (t₁ x : K)) (fun y => (τ₁ y : K))
      (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) (W₁.weight δ) (W₂.weight δ)
      (H₁.aimed W₁.toEventGameForm π₁ h g₁) (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂)
      (target₁ g₁) (target₂ g₂) (parSGTickFactor (δ (WaitLaw.fixed 1))) := {
    wf₁ := h₁.gameWF
    wf₂ := h₂.gameWF
    pol₁ := hσ₁
    pol₂ := hσ₂
    unit₁ := hunit₁
    unit₂ := hunit₂
    ev₁ := h₁.events
    ev₂ := h₂.events
    ts₁ := fun m hmv hwp => (h₁.time m hmv).2 hwp
    ts₂ := fun m hmv hwp => (h₂.time m hmv).2 hwp
    wfix₁ := hwfix₁
    wfix₂ := hwfix₂
    wsub₁ := hwsub₁
    wsub₂ := hwsub₂
    end₁ := hwe₁
    end₂ := hwe₂
    pers₁ := hp₁'
    pers₂ := hp₂'
    χmem := fun d _ => parSGTickFactor_mem hγ0 hγ1 d
    dom_zero := ⟨0, by simp⟩
    dom_add := by
      rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za + zb, by simp⟩
    dom_sub := by
      rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za - zb, by simp⟩
    tmem₁ := fun x => ⟨t₁ x, rfl⟩
    tmem₂ := fun x => ⟨t₂ x, rfl⟩
    τmem₁ := fun y => ⟨τ₁ y, rfl⟩
    τmem₂ := fun y => ⟨τ₂ y, rfl⟩
    χmul := fun _ _ ha hb hia hib => parSGTickFactor_mul_of_int _ ha hb hia hib }
  have hP := EventGameForm.parA_wf (hμ := hμ) (hm := hm)
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := h₁.gameWF)
    (hG₂ := h₂.gameWF) (he₁ := h₁.events) (he₂ := h₂.events)
  have hc := parSG_gac_ge_closeWith_menu_anyEntry W₁.toEventGameForm W₂.toEventGameForm μ κ
    WaitLaw.fixed
    (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
    (W₁.weight δ) (W₂.weight δ) H₁.own H₂.own π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂)
    (target₁ g₁) (target₂ g₂) (parSGTickFactor (δ (WaitLaw.fixed 1))) H hμ hm hP hown
    hown₂ x₁ x₂ (congrArg (Int.cast : ℤ → K) hx)
  set P := (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
  set σ' := P.closeWith (fun i => H₁.own i && H₂.own (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
    (InfoPolicy.par κ H₁.own H₂.own (H₁.cond h g₁) (H₂.cond (μ h) g₂)) with hσ'
  have hinl : ∀ e y, σ' (Sum.inl e) y = (H₁.aimed W₁.toEventGameForm π₁ h g₁ e y.1).map Sum.inl :=
    fun e y => parSG_closeWith_inl W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
      H₁.own H₂.own hown π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) e y
  have hinr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σ' (Sum.inr e) y = (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂ e y.2.1).map Sum.inr :=
    fun e y he => parSG_closeWith_inr W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) hμ
      H₁.own H₂.own hown₂ π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) e y he
  have honl : ∀ e y a, (σ' (Sum.inl e) y).Charges a → a ∈ P.menuAt (Sum.inl e) y := by
    intro e y
    rw [hinl]
    exact parSG_menu_inl W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) e y
      _ (hσ₁.onMenu e y.1)
  have honr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      ∀ a, (σ' (Sum.inr e) y).Charges a → a ∈ P.menuAt (Sum.inr e) y := by
    intro e y he
    rw [hinr e y he]
    exact parSG_menu_inr W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) e y
      he _ (hσ₂.onMenu e y.2.1)
  have hon : ∀ x p, (P.pre x).Charges p → σ' p.1 p.2 = parSGMenuPart P σ' p.1 p.2 := by
    rintro x ⟨e | e, y⟩ hp
    · exact (parSG_menuPart_eq _ _ (honl e y)).symm
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr W₁.toEventGameForm W₂.toEventGameForm μ κ
        WaitLaw.fixed (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K))
        (fun y => (τ₂ y : K)) hp
      exact (parSG_menuPart_eq _ _ (honr e y (hm z (e, y.2.1) hz))).symm
  have hpol₁ : ∀ e y, parSGMenuPart P σ' (Sum.inl e) y
      = (H₁.aimed W₁.toEventGameForm π₁ h g₁ e y.1).map Sum.inl := fun e y => by
    rw [parSG_menuPart_eq _ _ (honl e y), hinl]
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → parSGMenuPart P σ' (Sum.inr e) y
      = (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂ e y.2.1).map Sum.inr := fun e y he => by
    rw [parSG_menuPart_eq _ _ (honr e y he), hinr e y he]
  have hσP : (parSGMenuPart P σ').IsPolicyAtDraws P := by
    refine ⟨parSG_menuPart_onMenu _ _, ?_⟩
    rintro x ⟨e | e, y⟩ hp -
    · obtain ⟨z, hz⟩ : ∃ z, (W₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges W₁.toEventGameForm W₂.toEventGameForm (fun x => (t₁ x : K))
          (fun y => (τ₁ y : K)) (fun y => (τ₂ y : K)) hp with
          ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      show (parSGMenuPart P σ' (Sum.inl e) y).IsProb
      rw [hpol₁]
      exact (hσ₁.prob z (e, y.1) hz (h₁.gameWF.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr W₁.toEventGameForm W₂.toEventGameForm μ κ
        WaitLaw.fixed (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K))
        (fun y => (τ₂ y : K)) hp
      show (parSGMenuPart P σ' (Sum.inr e) y).IsProb
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (hσ₂.prob z (e, y.2.1) hz (h₂.gameWF.menu_ok z _ hz).1).map _
  have hs₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false → t₁ m.dst = t₁ m.src := by
    intro m hmv hwp
    exact Int.cast_injective ((h₁.time m hmv).2 hwp)
  have hweight : ∀ m, P.IsMove m → Relation.ReflTransGen P.Succ (x₁, x₂, .fresh) m.src →
      parSGPrWeight W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
        (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
        (parSGTickFactor (δ (WaitLaw.fixed 1))) m = P.weight δ m := by
    intro m hmv hr
    obtain ⟨l, hl, hend⟩ := parSG_history_of_reachable P hr
    have hhist : P.IsHistory (x₁, x₂, .fresh) (l ++ [m]) := by
      apply parSG_isHistory_append P l [m] (x₁, x₂, .fresh) hl
      rw [hend]
      exact ⟨rfl, hmv, trivial⟩
    have hu := EventGameForm.parA_unit_of_history (G₁ := W₁.toEventGameForm)
      (G₂ := W₂.toEventGameForm) (fixed := WaitLaw.fixed) hm hs₁ h₁.unit h₂.unit (x₁, x₂, .fresh)
      (by rfl) l m hhist
    change (if P.wp m.e m.y then parSGTickFactor (δ (WaitLaw.fixed 1))
      (parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.dst -
        parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.src) else 1) =
      δ (if P.wp m.e m.y then WaitLaw.fixed
        (parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.dst -
          parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.src) else WaitLaw.none)
    split_ifs with hwp
    · rcases hu hwp with hu | hu
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [← parTime_cast] at huK
        rw [sub_eq_zero.2 huK, hδ0]
        simpa using parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 0
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [← parTime_cast, Int.cast_add, Int.cast_one] at huK
        have hd : parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.dst -
            parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.src = 1 := by linarith
        rw [hd]
        simpa using parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 1
    · exact hδn.symm
  have hcongr := parSG_gac_congr_reachable P hP (parSGMenuPart P σ') hσP
    (parSGPrWeight W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
      (parSGTickFactor (δ (WaitLaw.fixed 1)))) (P.weight δ)
    (fun x => target₁ g₁ x.1 && target₂ g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh) hweight
    (x₁, x₂, .fresh) Relation.ReflTransGen.refl
  change _ ≤ P.gac _ (parSGMenuPart P σ') _ _ _ at hc
  rw [hcongr, ← parSG_gac_congr P (P.weight δ) σ' (parSGMenuPart P σ') hon] at hc
  have hL : (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
      (g₁, g₂) = (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).gac ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ)
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && target₂ g₂ x.2.1) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, hl₁, hl₂, GoalSet.listed,
      Meaning.par, List.zip_cons_cons, List.zip_nil_left, HumanModel.capability]
  rw [hL, HumanModel.cap_listed hl₁ g₁, HumanModel.cap_listed hl₂ g₂]
  exact hc

end CapTick

end SafeAgents
