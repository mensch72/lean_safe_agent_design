import SafeAgents.Power.Axioms.ParUnitMono
import SafeAgents.Power.Axioms.ParPrimeCap

/-!
# The race product: the pair capability when the sub-moves have discounts of at most 1

The race product discards the waits of the sub-moves of its components: it weighs a sub-move by
1 and a waypoint move by the elapsed product time. A component weighs a sub-move by the discount
of its own wait. When that discount is at most 1, the component capability can only grow when
its sub-moves are weighed by 1 instead (`parSG_gac_mono_weight`), and for such weights the
product of the component capabilities is below the pair capability (`parSG_gac_ge_anyEntry`).
Hence the bound for the standard exponentially discounted capabilities, with no hypothesis on
the waits of the sub-moves beyond their discount, and none on how a goal is entered.
-/

namespace SafeAgents

section UnitWeight

variable {S : GameSig} {X : Type} {G : EventGameForm S X ℝ} {t τ : X → ℝ}

/-- **The standard discount is a unit weight when the sub-moves have discounts of at most 1.**

* `S`: the signature
* `X`: the states
* `G`: the real form with finite waiting laws
* `t`, `τ`: the times and event times
* `hG`: the form is well formed
* `ht`: the times are in the states, with fixed waiting laws at the waypoint moves
* `he`: the times and event times satisfy `EventTimes`
* `ω`: the discount rate
* `hω`: the rate is nonnegative
* `hu`: the discount of the wait of every sub-move is at most 1

The result is that the weight `G.weight (WaitLaw.discount ω (expFactor ω))` of every move lies in
`[0, 1]`. -/
theorem parSG_discount_unitWeight (hG : G.WF) (ht : G.TimeInState WaitLaw.fixed t)
    (he : G.EventTimes t τ) {ω : ℝ} (hω : 0 ≤ ω)
    (hu : ∀ m, G.IsMove m → G.wp m.e m.y = false →
      WaitLaw.discount ω (expFactor ω) (G.hold m) ≤ 1) :
    G.UnitWeight (G.weight (WaitLaw.discount ω (expFactor ω))) := by
  intro m hmv
  show 0 ≤ WaitLaw.discount ω (expFactor ω) (G.hold m) ∧
    WaitLaw.discount ω (expFactor ω) (G.hold m) ≤ 1
  refine ⟨WaitLaw.discount_nonneg hω (fun d _ => (expFactor_pos ω d).le)
    (fun d hd => expFactor_le_one hω hd) (hG.hold_wf m hmv), ?_⟩
  cases hwp : G.wp m.e m.y
  · exact hu m hmv hwp
  · rw [(ht m hmv).1 hwp, WaitLaw.discount_fixed]
    exact expFactor_le_one hω (sub_nonneg.2 (EventGameForm.Timed.time_le ⟨ht, he⟩ hmv hwp))

end UnitWeight

section Relations

variable {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}

/-- **(PE1) with waypoint-ending plays and sub-move discounts of at most 1**: the pair capability
under lifted product profiles is at least the product of the component capabilities.

* `S₁`, `S₂`: the signatures of the components
* `X₁`, `X₂`: their states
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states have decidable equality
* `G₁`, `G₂`: the two real forms with finite waiting laws
* `μ`, `κ`: the matching of movers
* `t₁`, `τ₁`, `t₂`, `τ₂`: the component times and event times
* `hμ`: `μ` and `κ` are a matching
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hG₁`, `hG₂`: both forms are well formed
* `hwe₁`, `hwe₂`: every play of each form ends with a waypoint move
* `ht₁`, `ht₂`: the times are in the states, with fixed waiting laws
* `he₁`, `he₂`: the times and event times satisfy `EventTimes`
* `π₁`, `π₂`: the component profiles
* `hπ₁`, `hπ₂`: both profiles are policies
* `g₁`, `g₂`: the reach goals
* `hp₁`, `hp₂`: both goals are persistent
* `ω`: the discount rate
* `hω`: the rate is nonnegative
* `hu₁`, `hu₂`: in each form, the discount of the wait of every sub-move is at most 1
* `x₁`, `x₂`: the component states
* `hx`: the states have the same time

The result is the product inequality for the standard exponentially discounted capabilities. -/
theorem parA_gac_pair_ge_of_waypointEnd_of_subUnit
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (ht₁ : G₁.TimeInState WaitLaw.fixed t₁) (ht₂ : G₂.TimeInState WaitLaw.fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {π₁ : Profile S₁ ℝ} {π₂ : Profile S₂ ℝ} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    {g₁ : X₁ → Bool} {g₂ : X₂ → Bool} (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂)
    {ω : ℝ} (hω : 0 ≤ ω)
    (hu₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false →
      WaitLaw.discount ω (expFactor ω) (G₁.hold m) ≤ 1)
    (hu₂ : ∀ m, G₂.IsMove m → G₂.wp m.e m.y = false →
      WaitLaw.discount ω (expFactor ω) (G₂.hold m) ≤ 1)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) :
    G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh) := by
  have hσ₁ : (G₁.lift π₁).IsPolicyAtDraws G₁ :=
    ⟨fun e y a ha => hπ₁.onMenu e _ a ha, fun _ p _ hne => hπ₁.prob p.1 _ hne⟩
  have hσ₂ : (G₂.lift π₂).IsPolicyAtDraws G₂ :=
    ⟨fun e y a ha => hπ₂.onMenu e _ a ha, fun _ p _ hne => hπ₂.prob p.1 _ hne⟩
  have hunit₁ := parSG_discount_unitWeight hG₁ ht₁ he₁ hω hu₁
  have hunit₂ := parSG_discount_unitWeight hG₂ ht₂ he₂ hω hu₂
  obtain ⟨hunit₁', hle₁, hon₁, hoff₁⟩ := parSGSubOne_spec G₁ hunit₁
  obtain ⟨hunit₂', hle₂, hon₂, hoff₂⟩ := parSGSubOne_spec G₂ hunit₂
  have hwfix₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = true →
      parSGSubOne G₁ (G₁.weight (WaitLaw.discount ω (expFactor ω))) m
        = expFactor ω (t₁ m.dst - t₁ m.src) := by
    intro m hmv hwp
    rw [hon₁ m hwp]
    show WaitLaw.discount ω (expFactor ω) (G₁.hold m) = _
    rw [(ht₁ m hmv).1 hwp, WaitLaw.discount_fixed]
  have hwfix₂ : ∀ m, G₂.IsMove m → G₂.wp m.e m.y = true →
      parSGSubOne G₂ (G₂.weight (WaitLaw.discount ω (expFactor ω))) m
        = expFactor ω (t₂ m.dst - t₂ m.src) := by
    intro m hmv hwp
    rw [hon₂ m hwp]
    show WaitLaw.discount ω (expFactor ω) (G₂.hold m) = _
    rw [(ht₂ m hmv).1 hwp, WaitLaw.discount_fixed]
  have H : parSGPrHyps (timeDom := fun _ => True) G₁ G₂ t₁ τ₁ t₂ τ₂
      (parSGSubOne G₁ (G₁.weight (WaitLaw.discount ω (expFactor ω))))
      (parSGSubOne G₂ (G₂.weight (WaitLaw.discount ω (expFactor ω)))) (G₁.lift π₁) (G₂.lift π₂)
      g₁ g₂ (expFactor ω) := {
    wf₁ := hG₁
    wf₂ := hG₂
    pol₁ := hσ₁
    pol₂ := hσ₂
    unit₁ := hunit₁'
    unit₂ := hunit₂'
    ev₁ := he₁
    ev₂ := he₂
    ts₁ := fun m hmv hwp => (ht₁ m hmv).2 hwp
    ts₂ := fun m hmv hwp => (ht₂ m hmv).2 hwp
    wfix₁ := hwfix₁
    wfix₂ := hwfix₂
    wsub₁ := fun m _ hwp => hoff₁ m hwp
    wsub₂ := fun m _ hwp => hoff₂ m hwp
    end₁ := hwe₁
    end₂ := hwe₂
    pers₁ := hp₁
    pers₂ := hp₂
    χmem := fun _ hd => ⟨(expFactor_pos _ _).le, expFactor_le_one hω hd⟩
    dom_zero := trivial
    dom_add := fun _ _ => trivial
    dom_sub := fun _ _ => trivial
    tmem₁ := fun _ => trivial
    tmem₂ := fun _ => trivial
    τmem₁ := fun _ => trivial
    τmem₂ := fun _ => trivial
    χmul := fun a b _ _ _ _ => expFactor_add ω a b }
  have hP := EventGameForm.parA_wf (hμ := hμ) (hm := hm)
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := hG₁)
    (hG₂ := hG₂) (he₁ := he₁) (he₂ := he₂)
  have hpol₁ : ∀ e y, (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift
      (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inl e) y = ((G₁.lift π₁) e y.1).map Sum.inl := by
    intro e y
    rfl
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inr e) y
        = ((G₂.lift π₂) e y.2.1).map Sum.inr := by
    intro e y he
    simp only [EventGameForm.lift, EventGameForm.infoAt, EventGameForm.parA, Profile.par,
      GameSig.par]
    rw [he]
  have hσP : ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift
      (Profile.par S₁ S₂ κ π₁ π₂)).IsPolicyAtDraws
      (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂) := by
    refine ⟨parSG_lift_par_onMenu G₁ G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂ hπ₁.onMenu hπ₂.onMenu, ?_⟩
    rintro x ⟨e | e, y⟩ hp hne
    · rw [hpol₁]
      obtain ⟨z, hz⟩ : ∃ z, (G₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hp with ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      exact (hσ₁.prob z (e, y.1) hz (hG₁.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂ hp
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (hσ₂.prob z (e, y.2.1) hz (hG₂.menu_ok z _ hz).1).map _
  have hc := parSG_gac_ge_anyEntry G₁ G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂
    (parSGSubOne G₁ (G₁.weight (WaitLaw.discount ω (expFactor ω))))
    (parSGSubOne G₂ (G₂.weight (WaitLaw.discount ω (expFactor ω)))) (G₁.lift π₁) (G₂.lift π₂)
    g₁ g₂ (expFactor ω) H hm hP _ hσP hpol₁ hpol₂ x₁ x₂ hx
  have hweight : parSGPrWeight G₁ G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂ (expFactor ω) =
      (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)) := by
    funext m
    show (if (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).wp m.e m.y then
        expFactor ω (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else 1) = _
    change _ = WaitLaw.discount ω (expFactor ω)
      (if (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).wp m.e m.y then
        WaitLaw.fixed (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else WaitLaw.none)
    split_ifs <;> simp [WaitLaw.discount_fixed, WaitLaw.discount_none]
  rw [hweight] at hc
  exact le_trans (mul_le_mul
    (parSG_gac_mono_weight G₁ hG₁ hσ₁ hunit₁ hle₁ (g := g₁) x₁)
    (parSG_gac_mono_weight G₂ hG₂ hσ₂ hunit₂ hle₂ (g := g₂) x₂)
    (parSG_gac_mem G₂ hG₂ hσ₂ hunit₂ (g := g₂) x₂).1
    (parSG_gac_mem G₁ hG₁ hσ₁ hunit₁' (g := g₁) x₁).1) hc

end Relations

end SafeAgents
