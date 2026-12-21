import SafeAgents.Power.Axioms.ParPairDraws

/-!
# The division-free pair value is a sub-solution at the non-race phases

At `in₁`, `in₂`, `joint₁`, and `joint₂`, the product move law is first rewritten as the move law
of the moving component, then as an expectation over its draws. At `jointMid`, it is already the
law of the moves starting with the stored draw. The four draw lemmas of `ParPairDraws` then give
the one-step inequality for `parSGPrV`.
-/

namespace SafeAgents

section Steps

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (w₁ : Move S₁ X₁ → K) (w₂ : Move S₂ X₂ → K)
  (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool)
  (χ : K → K) {timeDom : K → Prop}

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
local notation "𝒯" => parSGPrT G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "𝒱" => parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "ℐ" => parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂

/-- **The one-step inequality at `in₁`.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `σP`: the product state policy
* `hpol₁`: at component 1's events, `σP` is `σ₁` carried by `inl`
* `a`, `b`: the component states
* `q`: component 2's stored draw, if any
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_in₁ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (a : X₁) (b : X₂) (q : Option (S₂.E × X₂)) (hI : ℐ (a, b, .in₁ q)) :
    𝒱 (a, b, .in₁ q) ≤ ((𝒫).moveLaw σP (a, b, .in₁ q)).expect 𝒯 := by
  simp only [parSGPrV]
  rw [parSG_pr_moveLaw_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ a b q 𝒯,
    parSG_moveLaw_eq_bind, FinDist.expect_bind]
  have hm : (G₁.pre a).mass = 1 := (H.wf₁.pre_mass a).resolve_left (by simpa using hI.1)
  rw [parSG_optVal_eq_expect G₁ (g₁ a && !g₂ b) a none (max (t₁ a) (t₂ b)) hm,
    ← parSG_expect_mul_right]
  exact parSG_expect_le (H.wf₁.pre_nonneg a) fun p hp =>
    parSG_pr_draw_in₁ H (a, b, .in₁ q) a b q rfl p hp (hI.2.1 p hp)
      (fun q' h => ⟨(hI.2.2.2 q' h).1, (hI.2.2.2 q' h).2.1, (hI.2.2.2 q' h).2.2 p hp⟩)
      hI.2.2.1 (g₁ a && !g₂ b) (by simp)

/-- **The one-step inequality at `in₂`.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `hm`: every owner of a draw of component 2 is matched back to itself
* `σP`: the product state policy
* `hpol₂`: at component 2's events with a matched owner, `σP` is `σ₂` carried by `inr`
* `a`, `b`: the component states
* `q`: component 1's stored draw, if any
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_in₂ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (q : Option (S₁.E × X₁)) (hI : ℐ (a, b, .in₂ q)) :
    𝒱 (a, b, .in₂ q) ≤ ((𝒫).moveLaw σP (a, b, .in₂ q)).expect 𝒯 := by
  simp only [parSGPrV]
  rw [parSG_pr_moveLaw_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm σP σ₂ hpol₂ a b q 𝒯,
    parSG_moveLaw_eq_bind, FinDist.expect_bind]
  have hmass : (G₂.pre b).mass = 1 := (H.wf₂.pre_mass b).resolve_left (by simpa using hI.1)
  rw [parSG_optVal_eq_expect G₂ (g₂ b && !g₁ a) b none (max (t₁ a) (t₂ b)) hmass,
    ← parSG_expect_mul_left]
  exact parSG_expect_le (H.wf₂.pre_nonneg b) fun p hp =>
    parSG_pr_draw_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H (a, b, .in₂ q) a b q rfl p hp (hI.2.1 p hp)
      (fun p' h => ⟨(hI.2.2.2 p' h).1, (hI.2.2.2 p' h).2.1, (hI.2.2.2 p' h).2.2 p hp⟩)
      hI.2.2.1 (g₂ b && !g₁ a) (by simp)

/-- **The one-step inequality at `joint₁`.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `σP`: the product state policy
* `hpol₁`: at component 1's events, `σP` is `σ₁` carried by `inl`
* `a`, `old`: component 1's current and pre-joint states
* `b`: component 2's state
* `q`: component 2's stored draw
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_joint₁ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (a old : X₁) (b : X₂) (q : S₂.E × X₂) (hI : ℐ (a, b, .joint₁ old q)) :
    𝒱 (a, b, .joint₁ old q) ≤ ((𝒫).moveLaw σP (a, b, .joint₁ old q)).expect 𝒯 := by
  simp only [parSGPrV]
  rw [parSG_pr_moveLaw_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ a b old q
      ⟨hI.2.1, hI.2.2.1⟩ 𝒯,
    parSG_moveLaw_eq_bind, FinDist.expect_bind]
  have hm : (G₁.pre a).mass = 1 := (H.wf₁.pre_mass a).resolve_left (by simpa using hI.1)
  rw [parSG_optVal_eq_expect G₁ (g₁ a && !g₂ b) a none (max (t₁ old) (t₂ b)) hm,
    ← parSG_expect_mul_right]
  exact parSG_expect_le (H.wf₁.pre_nonneg a) fun p hp =>
    parSG_pr_draw_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H (a, b, .joint₁ old q) a old b q rfl p hp hI.2.2.1 hI.2.1
      hI.2.2.2.2 (hI.2.2.2.1 p hp) (g₁ a && !g₂ b) (by simp)

/-- **The one-step inequality at `jointMid`, with goals entered only at waypoints.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `henter`: component 2's goal is entered from outside only at a waypoint
* `hm`: every owner of a draw of component 2 is matched back to itself
* `σP`: the product state policy
* `hpol₂`: at component 2's events with a matched owner, `σP` is `σ₂` carried by `inr`
* `old`, `new`: component 1's pre-joint and landing states
* `b`: component 2's state
* `q`: component 2's stored draw
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_jointMid (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (henter : parSGGoalAtWaypoint G₂ g₂) (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old new : X₁) (b : X₂) (q : S₂.E × X₂) (hI : ℐ (old, b, .jointMid new q)) :
    𝒱 (old, b, .jointMid new q) ≤ ((𝒫).moveLaw σP (old, b, .jointMid new q)).expect 𝒯 := by
  simp only [parSGPrV]
  rw [parSG_pr_moveLaw_jointMid G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm σP σ₂ hpol₂ old b new q
      ⟨hI.1, hI.2.1⟩ 𝒯,
    parSG_optVal_some]
  exact parSG_pr_draw_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H henter (old, b, .jointMid new q) old new b rfl q hI.1 hI.2.1
    (by rw [hI.2.2.1]; exact hI.2.2.2) hI.2.2.1.symm

/-- **The one-step inequality at `joint₂`, with goals entered only at waypoints.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `henter`: component 2's goal is entered from outside only at a waypoint
* `hm`: every owner of a draw of component 2 is matched back to itself
* `σP`: the product state policy
* `hpol₂`: at component 2's events with a matched owner, `σP` is `σ₂` carried by `inr`
* `old`, `new`: component 1's pre-joint and landing states
* `b`: component 2's state
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_joint₂ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (henter : parSGGoalAtWaypoint G₂ g₂) (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old new : X₁) (b : X₂) (hI : ℐ (old, b, .joint₂ new)) :
    𝒱 (old, b, .joint₂ new) ≤ ((𝒫).moveLaw σP (old, b, .joint₂ new)).expect 𝒯 := by
  simp only [parSGPrV]
  rw [parSG_pr_moveLaw_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm σP σ₂ hpol₂ old b new hI.2.1 𝒯,
    parSG_moveLaw_eq_bind, FinDist.expect_bind]
  have hmass : (G₂.pre b).mass = 1 := (H.wf₂.pre_mass b).resolve_left (by simpa using hI.1)
  rw [parSG_optVal_eq_expect G₂ (g₂ b) b none (max (t₁ old) (t₂ b)) hmass,
    ← parSG_expect_mul_left]
  exact parSG_expect_le (H.wf₂.pre_nonneg b) fun p hp =>
    parSG_pr_draw_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H henter (old, b, .joint₂ new) old new b rfl p hp hI.2.1 hI.2.2.2
      (hI.2.2.1 p hp)

end Steps

end SafeAgents
