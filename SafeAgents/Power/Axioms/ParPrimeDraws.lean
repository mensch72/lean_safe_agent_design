import SafeAgents.Power.Axioms.ParPairSteps

/-!
# The race product: component 2's joint draw when its goal is entered by any move

`parSG_pr_draw_joint₂` assumes that component 2's goal is entered from outside only at a waypoint
(`parSGGoalAtWaypoint`). The hypothesis is not needed. It is used in one case only: component 1
has landed in its goal, and component 2, outside its goal, enters it by a sub-move. Before that
sub-move the division-free value `parSGPrV` is `χ Δ` times the value inside component 2's event,
which is at most 1 (`parSG_mid_mem`); after it the value is `χ Δ`, with `Δ` the time from the
product state to component 1's landing. This file proves the draw lemma and the two one-step
inequalities that use it without the hypothesis.
-/

namespace SafeAgents

section Draws

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (w₁ : Move S₁ X₁ → K) (w₂ : Move S₂ X₂ → K)
  (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool)
  (χ : K → K) {timeDom : K → Prop}

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
local notation "𝒪₁" => parSGOptVal G₁ w₁ σ₁ g₁ χ τ₁
local notation "𝒪₂" => parSGOptVal G₂ w₂ σ₂ g₂ χ τ₂
local notation "𝒟₁" => parSGDrawRel G₁ w₁ σ₁ g₁ χ τ₁
local notation "𝒟₂" => parSGDrawRel G₂ w₂ σ₂ g₂ χ τ₂
local notation "𝒢₁" => EventGameForm.gac G₁ w₁ σ₁ g₁ (fun _ => 0)
local notation "𝒢₂" => EventGameForm.gac G₂ w₂ σ₂ g₂ (fun _ => 0)
local notation "𝒯" => parSGPrT G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "𝒱" => parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "ℐ" => parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂

/-- **A draw of component 2 in its part of a joint event, with its goal entered by any
move**: the value of component 1 already landed, times component 2's value relative to the
time of the product state (or 1 in its goal), is at most the expectation of the integrand over
the product moves that start with the draw.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`, with an ordered field and
  well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the weights, state policies and goals of the
  components and the factor of a duration
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the hypotheses on the components (`parSGPrHyps`)
* `src`: the source of the moves of the product
* `old`, `new`: component 1's pre-joint and landing states
* `b`: component 2's state
* `hsrc`: the time of `src` is `max (t₁ old) (t₂ b)`
* `p`: the draw of component 2
* `hp`: `G₂.pre b` charges `p`
* `hold`: the pre-joint time is not after component 1's landing time
* `hPnew`: component 1's landing time is not before the time of `src`
* `heq`: the draw's event time is component 1's landing time

The result is the inequality of the values with the expectation of `parSGPrT` over
`parSGDrawLaw G₂ σ₂ b p`, carried into the product. This is
`parSG_pr_draw_joint₂` without its hypothesis `parSGGoalAtWaypoint`. -/
theorem parSG_pr_draw_joint₂_anyEntry
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (src : ParState S₁ S₂ X₁ X₂) (old new : X₁) (b : X₂)
    (hsrc : parTime t₁ t₂ src = max (t₁ old) (t₂ b)) (p : S₂.E × X₂)
    (hp : (G₂.pre b).Charges p) (hold : t₁ old ≤ t₁ new)
    (hPnew : max (t₁ old) (t₂ b) ≤ t₁ new)
    (heq : τ₂ p.2 = t₁ new) :
    (if g₁ new && !g₂ b then 1 else χ (t₁ new - max (t₁ old) (t₂ b)) * 𝒢₁ new) *
        (if g₂ b then 1 else 𝒟₂ b p (max (t₁ old) (t₂ b)))
      ≤ (parSGDrawLaw G₂ σ₂ b p).expect fun m => 𝒯 ⟨src, Sum.inr m.e, (old, m.y, .joint₂ new),
          Sum.inr m.a, parSGPrJ₂ G₂ old new m.e m.y m.dst⟩ := by
  set P := max (t₁ old) (t₂ b) with hP
  set Δ := t₁ new - P with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 hPnew
  have hχΔ := H.χmem Δ hΔ0
  have hΓ₁ := parSG_gac_mem G₁ H.wf₁ H.pol₁ H.unit₁ (g := g₁) new
  have hprob := parSG_drawLaw_isProb G₂ H.wf₂ H.pol₂ hp
  have key : ∀ m, (parSGDrawLaw G₂ σ₂ b p).Charges m →
      (if g₁ new && !g₂ b then 1 else χ Δ * 𝒢₁ new) *
        (if g₂ b then 1 else χ (τ₂ m.y - P) * parSGEv G₂ w₂ σ₂ g₂ m)
        ≤ 𝒯 ⟨src, Sum.inr m.e, (old, m.y, .joint₂ new), Sum.inr m.a,
          parSGPrJ₂ G₂ old new m.e m.y m.dst⟩ := by
    intro m hm
    obtain ⟨hsb, -, hy, hmv, -⟩ := parSG_drawLaw_charges G₂ H.pol₂.onMenu hp hm
    have hΓ₂' := parSG_gac_mem G₂ H.wf₂ H.pol₂ H.unit₂ (g := g₂) m.dst
    unfold parSGPrT
    simp only [EventGameForm.hit, parSG_wp_joint₂]
    have hwp_cases : G₂.wp m.e m.y = false ∨ G₂.wp m.e m.y = true := by
      cases h : G₂.wp m.e m.y <;> simp
    rcases hwp_cases with hwp | hwp
    · have hd : parSGPrJ₂ (S₁ := S₁) G₂ old new m.e m.y m.dst =
        (old, m.dst, .joint₂ new) := by
        simp [parSGPrJ₂, hwp]
      have hkeep : ∀ p', (G₂.pre m.dst).Charges p' → τ₂ p'.2 = τ₂ p.2 := fun p' h' =>
        (H.ev₂.keep m hmv hwp p' h').trans (congrArg τ₂ hy)
      have ht : t₂ m.dst = t₂ b := (H.ts₂ m hmv hwp).trans (congrArg t₂ hsb)
      have hI : ℐ (old, m.dst, .joint₂ new) := by
        refine ⟨?_, hold, ?_, ?_⟩
        · cases ht' : G₂.isTerminal m.dst
          · rfl
          · have := H.end₂ m hmv ht'
            rw [hwp] at this
            exact absurd this Bool.false_ne_true
        · intro p' h'
          rw [hkeep p' h']
          exact heq
        · rw [ht]
          exact hPnew
      have hev : parSGEv G₂ w₂ σ₂ g₂ m = parSGMid G₂ w₂ σ₂ g₂ m.dst := by
        simp [parSGEv, hwp]
      have hsub := parSG_rel_sub G₂ H.wf₂.rank_lt H.pol₂.onMenu H.ev₂ hmv hwp (w := w₂)
        (g := g₂) (χ := χ) P
      have hmem := parSG_rel_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g := g₂) (τ := τ₂)
        (z := m.dst) (s := P) fun p' h' => by rw [hkeep p' h', heq]; exact hPnew
      have hnext : χ (τ₂ m.y - P) * parSGMid G₂ w₂ σ₂ g₂ m.dst ≤
          𝒪₂ (g₂ m.dst) m.dst none P := by
        rw [parSG_optVal_none]
        cases h2 : g₂ m.dst
        · simp only [Bool.false_eq_true, ↓reduceIte, ← hsub]
          exact le_rfl
        · simp only [↓reduceIte]
          rw [hsub] at hmem
          exact hmem.2
      simp only [hwp, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [parSG_restr_of hI]
      simp only [parSGPrV, one_mul]
      rw [hev, ht, ← hP, ← hΔ]
      cases hb : g₂ b
      · cases hg1 : g₁ new
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left hnext (mul_nonneg hχΔ.1 hΓ₁.1)
        · cases h2 : g₂ m.dst
          · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul]
            simpa only [h2] using hnext
          · -- component 2 enters its goal by a sub-move while component 1 is in its goal
            have hG1 : 𝒢₁ new = 1 := by simp [EventGameForm.gac, hg1]
            have hτ : τ₂ m.y - P = Δ := by rw [hΔ, hy, heq]
            have hmid := (parSG_mid_mem G₂ H.wf₂ H.pol₂ H.unit₂ (g := g₂) m.dst).2
            simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, one_mul, parSGOptVal, mul_one, hG1, hτ]
            exact mul_le_of_le_one_right hχΔ.1 hmid
      · have h2 := H.pers₂ m hmv (hsb ▸ hb)
        simp only [h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          parSGOptVal, mul_one]
        exact le_rfl
    · have hd : parSGPrJ₂ (S₁ := S₁) G₂ old new m.e m.y m.dst = (new, m.dst, .fresh) := by
        simp [parSGPrJ₂, hwp]
      have ht : t₂ m.dst = t₁ new :=
        ((H.ev₂.land_time m hmv hwp).trans (congrArg τ₂ hy)).trans heq
      have htime : parTime t₁ t₂ ((new, m.dst, .fresh) : ParState S₁ S₂ X₁ X₂) -
          parTime t₁ t₂ src = Δ := by
        rw [hsrc]
        simp [parTime, ht, hΔ, hP]
      have hev : parSGEv G₂ w₂ σ₂ g₂ m = 𝒢₂ m.dst := by simp [parSGEv, hwp]
      have hgac1 : 𝒪₁ (g₁ new) new none (t₁ new) = 𝒢₁ new := by
        cases h1 : g₁ new
        · rw [parSG_optVal_none]
          simpa only [h1] using (parSG_gac_eq_rel G₁ (g := g₁) H.wf₁.rank_lt H.pol₁.onMenu
            H.ev₁ H.ts₁ H.wfix₁ H.wsub₁ new).symm
        · simp [parSGOptVal, EventGameForm.gac, h1]
      have hgac2 : 𝒪₂ (g₂ m.dst) m.dst none (t₁ new) = 𝒢₂ m.dst := by
        cases h2 : g₂ m.dst
        · rw [← ht, parSG_optVal_none]
          simpa only [h2] using (parSG_gac_eq_rel G₂ (g := g₂) H.wf₂.rank_lt H.pol₂.onMenu
            H.ev₂ H.ts₂ H.wfix₂ H.wsub₂ m.dst).symm
        · simp [parSGOptVal, EventGameForm.gac, h2]
      simp only [hwp, hd]
      rw [htime, hev, hy, heq, ← hΔ]
      have hI_of_not_both (hnb : ¬(g₁ new = true ∧ g₂ m.dst = true)) :
          ℐ (new, m.dst, .fresh) := by
        refine ⟨hnb, ?_, ?_⟩
        · intro p' h'
          refine ⟨h', ?_⟩
          rw [ht, max_self]
          exact H.ev₁.not_past _ _ h'
        · intro p' h'
          refine ⟨h', ?_⟩
          rw [ht, max_self, ← ht]
          exact H.ev₂.not_past _ _ h'
      have hV_of_false (hb : (g₁ new && g₂ m.dst) = false) :
          (if (true && (g₁ new && g₂ m.dst)) = true then 1
            else parSGRestr ℐ 𝒱 (new, m.dst, .fresh)) = 𝒢₁ new * 𝒢₂ m.dst := by
        have hI := hI_of_not_both (by
          intro ⟨h1, h2⟩
          rw [h1, h2] at hb
          simp at hb)
        rw [parSG_restr_of hI]
        simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, parSGPrV,
          parSGPrSt₁, parSGPrSt₂, ht, max_self]
        rw [hgac1, hgac2]
      simp only [ite_true]
      cases hg1 : g₁ new
      · cases h2 : g₂ m.dst
        · have hV := hV_of_false (by simp [hg1, h2])
          simp only [hg1, h2] at hV
          rw [hV]
          cases hb : g₂ b
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            calc (χ Δ * 𝒢₁ new) * (χ Δ * 𝒢₂ m.dst)
                = χ Δ * (χ Δ * (𝒢₁ new * 𝒢₂ m.dst)) := by ring
              _ ≤ χ Δ * (1 * (𝒢₁ new * 𝒢₂ m.dst)) :=
                mul_le_mul_of_nonneg_left (by
                  exact mul_le_mul_of_nonneg_right hχΔ.2 (mul_nonneg hΓ₁.1 hΓ₂'.1)) hχΔ.1
              _ = χ Δ * (𝒢₁ new * 𝒢₂ m.dst) := by ring
          · have h2' := H.pers₂ m hmv (hsb ▸ hb)
            simp [hg1, h2', EventGameForm.gac]
        · have hV := hV_of_false (by simp [hg1, h2])
          simp only [hg1, h2] at hV
          rw [hV]
          cases hb : g₂ b
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            calc (χ Δ * 𝒢₁ new) * (χ Δ * 𝒢₂ m.dst)
                = χ Δ * (χ Δ * (𝒢₁ new * 𝒢₂ m.dst)) := by ring
              _ ≤ χ Δ * (1 * (𝒢₁ new * 𝒢₂ m.dst)) :=
                mul_le_mul_of_nonneg_left (by
                  exact mul_le_mul_of_nonneg_right hχΔ.2 (mul_nonneg hΓ₁.1 hΓ₂'.1)) hχΔ.1
              _ = χ Δ * (𝒢₁ new * 𝒢₂ m.dst) := by ring
          · have h2' := H.pers₂ m hmv (hsb ▸ hb)
            simp [hg1, h2', EventGameForm.gac]
      · cases h2 : g₂ m.dst
        · have hV := hV_of_false (by simp [hg1, h2])
          simp only [hg1, h2] at hV
          rw [hV]
          cases hb : g₂ b
          · simp [hg1, h2, EventGameForm.gac]
          · have h2' := H.pers₂ m hmv (hsb ▸ hb)
            simp [h2'] at h2
        · have hb : (true && (g₁ new && g₂ m.dst)) = true := by simp [hg1, h2]
          simp only [hg1, h2] at hb
          rw [hb]
          simp only [↓reduceIte, mul_one]
          cases hb' : g₂ b
          · simp [h2, EventGameForm.gac]
          · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, mul_one]
            simpa using mul_le_mul_of_nonneg_left hΓ₁.2 hχΔ.1
  calc (if g₁ new && !g₂ b then 1 else χ Δ * 𝒢₁ new) *
        (if g₂ b then 1 else 𝒟₂ b p P)
      = (parSGDrawLaw G₂ σ₂ b p).expect fun m =>
          (if g₁ new && !g₂ b then 1 else χ Δ * 𝒢₁ new) *
            (if g₂ b then 1 else χ (τ₂ m.y - P) * parSGEv G₂ w₂ σ₂ g₂ m) := by
        rw [parSG_expect_mul_left]
        congr 1
        cases hb : g₂ b
        · rfl
        · exact (parSG_expect_const_one hprob.2 1).symm
    _ ≤ _ := parSG_expect_le hprob.1 key

end Draws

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

/-- **The one-step inequality at `jointMid`**, with component 2's goal entered by any move.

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
* `old`, `new`: component 1's pre-joint and landing states
* `b`: component 2's state
* `q`: component 2's stored draw
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_jointMid_anyEntry
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old new : X₁) (b : X₂) (q : S₂.E × X₂) (hI : ℐ (old, b, .jointMid new q)) :
    𝒱 (old, b, .jointMid new q) ≤ ((𝒫).moveLaw σP (old, b, .jointMid new q)).expect 𝒯 := by
  simp only [parSGPrV]
  rw [parSG_pr_moveLaw_jointMid G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm σP σ₂ hpol₂ old b new q
      ⟨hI.1, hI.2.1⟩ 𝒯,
    parSG_optVal_some]
  exact parSG_pr_draw_joint₂_anyEntry G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H (old, b,
    .jointMid new q) old new b rfl q hI.1 hI.2.1
    (by rw [hI.2.2.1]; exact hI.2.2.2) hI.2.2.1.symm

/-- **The one-step inequality at `joint₂`**, with component 2's goal entered by any move.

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
* `old`, `new`: component 1's pre-joint and landing states
* `b`: component 2's state
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_joint₂_anyEntry
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old new : X₁) (b : X₂) (hI : ℐ (old, b, .joint₂ new)) :
    𝒱 (old, b, .joint₂ new) ≤ ((𝒫).moveLaw σP (old, b, .joint₂ new)).expect 𝒯 := by
  simp only [parSGPrV]
  rw [parSG_pr_moveLaw_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm σP σ₂ hpol₂ old b new hI.2.1 𝒯,
    parSG_moveLaw_eq_bind, FinDist.expect_bind]
  have hmass : (G₂.pre b).mass = 1 := (H.wf₂.pre_mass b).resolve_left (by simpa using hI.1)
  rw [parSG_optVal_eq_expect G₂ (g₂ b) b none (max (t₁ old) (t₂ b)) hmass,
    ← parSG_expect_mul_left]
  exact parSG_expect_le (H.wf₂.pre_nonneg b) fun p hp =>
    parSG_pr_draw_joint₂_anyEntry G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H (old, b,
      .joint₂ new) old new b rfl p hp hI.2.1 hI.2.2.2
      (hI.2.2.1 p hp)

end Steps

end SafeAgents
