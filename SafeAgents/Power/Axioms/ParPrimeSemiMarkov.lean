import SafeAgents.Power.Axioms.ParPrimeCap

/-!
# (PE1) on the SemiMarkov domain: the capability of a pair of persistent goals

`parA_pair_ge_of_carrier'`: for two timed members of the SemiMarkov domain whose plays end with a
waypoint move, and two persistent goals in the goal sets of a counted human, the capability of the
pair goal in the race product is at least the product of the component capabilities, at a fresh
state with equal component times. The statement was open in the trial folder; the proof is that
of `parA_pair_ge_of_carrier_of_goalAtWaypoint'` with the assembly of `ParPrimeCap`, which needs no
hypothesis on how component 2's goal is entered.
-/

namespace SafeAgents

section CapSemiMarkov

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **(PE1) on the SemiMarkov domain**: for persistent goals, from a pair of states at the same
time, the capability of the pair goal is at least the product of the capabilities, for the standard
weight `WaitLaw.discount ω χ` with a factor `χ` that is multiplicative, 1 at 0 and in `[0, 1]` on
the durations that are not negative, repaired twice: every play of both components ends with a
waypoint move, and both goals are in the goal sets (the repair of `ParAPairGeOfWaypointEnd'`)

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
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `ω`: the discount rate of the standard weight `WaitLaw.discount ω χ`
* `χ`: its factor of a fixed duration
* `hχ0`: `χ 0 = 1`
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `hχ`: `0 ≤ χ d ≤ 1` for `d ≥ 0`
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
the capability `HumanModel.cap` under the weights `weight (WaitLaw.discount ω χ)` and the
continuation value 0 (proved; the earlier form
`parA_pair_ge_of_carrier_of_goalAtWaypoint'` of `ParPairCap.lean` assumes in addition that
component 2's goal is entered from outside only at a waypoint, which is not needed). -/
theorem parA_pair_ge_of_carrier' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (ω : K) (χ : K → K) (hχ0 : χ 0 = 1) (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight (WaitLaw.discount ω χ)) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight (WaitLaw.discount ω χ)) π₂ (μ h) (fun _ _ => 0) g₂
          x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
        (fun _ _ => 0) (g₁, g₂) (x₁, x₂, .fresh) := by
  have _hδ0 : WaitLaw.discount ω χ (WaitLaw.fixed 0) = 1 := by
    rw [WaitLaw.discount_fixed, hχ0]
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
  have hunit₁ : W₁.toEventGameForm.UnitWeight (W₁.weight (WaitLaw.discount ω χ)) := by
    intro m hmv
    show 0 ≤ WaitLaw.discount ω χ (W₁.hold m) ∧ WaitLaw.discount ω χ (W₁.hold m) ≤ 1
    cases hwp : W₁.wp m.e m.y
    · rw [h₁.sub m hmv hwp]
      change 0 ≤ WaitLaw.discount ω χ WaitLaw.none ∧ WaitLaw.discount ω χ WaitLaw.none ≤ 1
      rw [WaitLaw.discount_none]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(ht₁.time m hmv).1 hwp, WaitLaw.discount_fixed]
      exact hχ _ (sub_nonneg.2 (ht₁.time_le hmv hwp))
  have hunit₂ : W₂.toEventGameForm.UnitWeight (W₂.weight (WaitLaw.discount ω χ)) := by
    intro m hmv
    show 0 ≤ WaitLaw.discount ω χ (W₂.hold m) ∧ WaitLaw.discount ω χ (W₂.hold m) ≤ 1
    cases hwp : W₂.wp m.e m.y
    · rw [h₂.sub m hmv hwp]
      change 0 ≤ WaitLaw.discount ω χ WaitLaw.none ∧ WaitLaw.discount ω χ WaitLaw.none ≤ 1
      rw [WaitLaw.discount_none]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(ht₂.time m hmv).1 hwp, WaitLaw.discount_fixed]
      exact hχ _ (sub_nonneg.2 (ht₂.time_le hmv hwp))
  have hwfix₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = true →
      W₁.weight (WaitLaw.discount ω χ) m = χ (t₁ m.dst - t₁ m.src) := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₁.hold m) = _
    rw [(ht₁.time m hmv).1 hwp, WaitLaw.discount_fixed]
  have hwfix₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = true →
      W₂.weight (WaitLaw.discount ω χ) m = χ (t₂ m.dst - t₂ m.src) := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₂.hold m) = _
    rw [(ht₂.time m hmv).1 hwp, WaitLaw.discount_fixed]
  have hwsub₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false →
      W₁.weight (WaitLaw.discount ω χ) m = 1 := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₁.hold m) = 1
    rw [h₁.sub m hmv hwp]
    change WaitLaw.discount ω χ WaitLaw.none = 1
    exact WaitLaw.discount_none _ _
  have hwsub₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = false →
      W₂.weight (WaitLaw.discount ω χ) m = 1 := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₂.hold m) = 1
    rw [h₂.sub m hmv hwp]
    change WaitLaw.discount ω χ WaitLaw.none = 1
    exact WaitLaw.discount_none _ _
  have H : parSGPrHyps (timeDom := fun _ => True) W₁.toEventGameForm W₂.toEventGameForm t₁ τ₁ t₂ τ₂
      (W₁.weight (WaitLaw.discount ω χ)) (W₂.weight (WaitLaw.discount ω χ))
      (H₁.aimed W₁.toEventGameForm π₁ h g₁) (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂)
      (target₁ g₁) (target₂ g₂) χ := {
    wf₁ := h₁.gameWF
    wf₂ := h₂.gameWF
    pol₁ := hσ₁
    pol₂ := hσ₂
    unit₁ := hunit₁
    unit₂ := hunit₂
    ev₁ := ht₁.events
    ev₂ := ht₂.events
    ts₁ := fun m hmv hwp => (ht₁.time m hmv).2 hwp
    ts₂ := fun m hmv hwp => (ht₂.time m hmv).2 hwp
    wfix₁ := hwfix₁
    wfix₂ := hwfix₂
    wsub₁ := hwsub₁
    wsub₂ := hwsub₂
    end₁ := hwe₁
    end₂ := hwe₂
    pers₁ := hp₁'
    pers₂ := hp₂'
    χmem := hχ
    dom_zero := trivial
    dom_add := fun _ _ => trivial
    dom_sub := fun _ _ => trivial
    tmem₁ := fun _ => trivial
    tmem₂ := fun _ => trivial
    τmem₁ := fun _ => trivial
    τmem₂ := fun _ => trivial
    χmul := fun a b ha hb _ _ => hχmul a b ha hb }
  have hP := EventGameForm.parA_wf (hμ := hμ) (hm := hm)
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := h₁.gameWF)
    (hG₂ := h₂.gameWF) (he₁ := ht₁.events) (he₂ := ht₂.events)
  have hc := parSG_gac_ge_closeWith_anyEntry W₁.toEventGameForm W₂.toEventGameForm μ κ
    WaitLaw.fixed t₁ τ₁
    t₂ τ₂ (W₁.weight (WaitLaw.discount ω χ)) (W₂.weight (WaitLaw.discount ω χ)) H₁.own H₂.own π₁
    π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) (target₁ g₁) (target₂ g₂) χ H hμ hm hP hown
    hown₂ x₁ x₂ hx
  have hweight : parSGPrWeight W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂
      χ = (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ) := by
    funext m
    show (if (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).wp m.e m.y then
        χ (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else 1) = _
    change _ = WaitLaw.discount ω χ (if (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).wp m.e m.y then
      WaitLaw.fixed (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else WaitLaw.none)
    split_ifs <;> simp [WaitLaw.discount_fixed, WaitLaw.discount_none]
  rw [hweight] at hc
  have hL : (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
      (fun _ _ => 0) (g₁, g₂) = (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).gac
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ))
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && target₂ g₂ x.2.1) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, hl₁, hl₂, GoalSet.listed,
      Meaning.par, List.zip_cons_cons, List.zip_nil_left, HumanModel.capability]
  rw [hL, HumanModel.cap_listed hl₁ g₁, HumanModel.cap_listed hl₂ g₂]
  exact hc

end CapSemiMarkov

end SafeAgents
