import SafeAgents.Power.Axioms.ParPairV

/-!
# The division-free pair value at the draws of the race product

The remaining draw lemmas for `parSGPrV`: a component's draw outside a joint event, and the two
components' draws inside one. In each case the current value is at most the expectation of
`parSGPrT` over the product moves that start with that draw. No discounted value is divided.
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

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The waypoint flag at a move of component 2 outside a joint event** is that of the
component.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`:
  as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`: component 1's state
* `e`, `y`: component 2's draw
* `q`: component 1's stored draw, if any

The result is `parA … .wp (inr e) (a, y, in₂ q) = G₂.wp e y`. -/
theorem parSG_wp_in₂ (a : X₁) (e : S₂.E) (y : X₂) (q : Option (S₁.E × X₁)) :
    (𝒫).wp (Sum.inr e) (a, y, .in₂ q) = G₂.wp e y := rfl

/-- **A draw of component 2 outside a joint event**: the value of component 1 with its stored
draw, times component 2's value relative to the time of the product state (or 1 under the flag
that component 2 is in its goal and component 1 is not), is at most the expectation of the
integrand over the moves of the product that start with the draw.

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
* `a`, `b`: the component states
* `q`: component 1's stored draw, if any
* `hsrc`: the time of `src` is `max (t₁ a) (t₂ b)`
* `p`: the draw of component 2
* `hp`: `G₂.pre b` charges `p`
* `hPp`: the event time of `p` is not before the time of `src`
* `hq`: every draw of component 1's law is charged at `a`, with an event time not before the time
  of `src` and not before that of `p`
* `hn`: without a stored draw component 1 is at a terminal state
* `c`: the flag of the value 1
* `hc`: under the flag component 2 is in its goal and component 1 is not

The result is the inequality of the values with the expectation of `parSGPrT` over
`parSGDrawLaw G₂ σ₂ b p`, carried into the product. -/
theorem parSG_pr_draw_in₂ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (src : ParState S₁ S₂ X₁ X₂) (a : X₁) (b : X₂) (q : Option (S₁.E × X₁))
    (hsrc : parTime t₁ t₂ src = max (t₁ a) (t₂ b)) (p : S₂.E × X₂) (hp : (G₂.pre b).Charges p)
    (hPp : max (t₁ a) (t₂ b) ≤ τ₂ p.2)
    (hq : ∀ p', (parSGPrOpt G₁ a q).Charges p' → (G₁.pre a).Charges p' ∧
      max (t₁ a) (t₂ b) ≤ τ₁ p'.2 ∧ τ₂ p.2 ≤ τ₁ p'.2)
    (hn : q = none → G₁.isTerminal a = true) (c : Bool)
    (hc : c = true → g₂ b = true ∧ g₁ a = false) :
    𝒪₁ (g₁ a) a q (max (t₁ a) (t₂ b)) * (if c then 1 else 𝒟₂ b p (max (t₁ a) (t₂ b)))
      ≤ (parSGDrawLaw G₂ σ₂ b p).expect fun m => 𝒯 ⟨src, Sum.inr m.e, (a, m.y, .in₂ q),
          Sum.inr m.a, parSGPrIn₂ G₂ a q m.e m.y m.dst⟩ := by
  set P := max (t₁ a) (t₂ b) with hP
  have hPa : t₁ a ≤ P := le_max_left _ _
  have hA₁ := parSG_optVal_mem G₁ (g := g₁) H.wf₁ H.pol₁ H.unit₁ H.χmem (g₁ a) a q P
    fun p' h => ⟨(hq p' h).1, (hq p' h).2.1⟩
  have hprob := parSG_drawLaw_isProb G₂ H.wf₂ H.pol₂ hp
  have key : ∀ m, (parSGDrawLaw G₂ σ₂ b p).Charges m →
      𝒪₁ (g₁ a) a q P * (if c then 1 else χ (τ₂ m.y - P) * parSGEv G₂ w₂ σ₂ g₂ m)
        ≤ 𝒯 ⟨src, Sum.inr m.e, (a, m.y, .in₂ q), Sum.inr m.a,
          parSGPrIn₂ G₂ a q m.e m.y m.dst⟩ := by
    intro m hm
    obtain ⟨hsb, -, hy, hmv, -⟩ := parSG_drawLaw_charges G₂ H.pol₂.onMenu hp hm
    have hcg : c = true → g₂ m.dst = true ∧ g₁ a = false := fun h =>
      ⟨H.pers₂ m hmv (hsb ▸ (hc h).1), (hc h).2⟩
    unfold parSGPrT
    simp only [EventGameForm.hit]
    simp only [parSG_wp_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂]
    have hwp_cases : G₂.wp m.e m.y = false ∨ G₂.wp m.e m.y = true := by
      cases h : G₂.wp m.e m.y <;> simp
    rcases hwp_cases with hwp | hwp
    · have hd : parSGPrIn₂ G₂ a q m.e m.y m.dst = (a, m.dst, .in₂ q) := by
        simp [parSGPrIn₂, hwp]
      have ht : t₂ m.dst = t₂ b := (H.ts₂ m hmv hwp).trans (congrArg t₂ hsb)
      have hkeep : ∀ p', (G₂.pre m.dst).Charges p' → τ₂ p'.2 = τ₂ p.2 := fun p' h' =>
        (H.ev₂.keep m hmv hwp p' h').trans (congrArg τ₂ hy)
      have hI : ℐ (a, m.dst, .in₂ q) := by
        refine ⟨?_, ?_, hn, ?_⟩
        · cases ht' : G₂.isTerminal m.dst
          · rfl
          · have := H.end₂ m hmv ht'
            rw [hwp] at this
            exact absurd this Bool.false_ne_true
        · intro p' h'
          rw [ht, hkeep p' h']
          exact hPp
        · intro p' h'
          refine ⟨(hq p' h').1, by rw [ht]; exact (hq p' h').2.1, fun p'' h'' => ?_⟩
          rw [hkeep p'' h'']
          exact (hq p' h').2.2
      simp only [hwp, hd]
      rw [Bool.false_and, parSG_restr_of hI]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, parSGPrV]
      rw [ht]
      refine mul_le_mul_of_nonneg_left ?_ hA₁.1
      have hev : parSGEv G₂ w₂ σ₂ g₂ m = parSGMid G₂ w₂ σ₂ g₂ m.dst := by
        simp [parSGEv, hwp]
      have hsub := parSG_rel_sub G₂ H.wf₂.rank_lt H.pol₂.onMenu H.ev₂ hmv hwp (w := w₂)
        (g := g₂) (χ := χ) P
      have hmem := parSG_rel_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g := g₂) (τ := τ₂)
        (z := m.dst) (s := P) fun p' h' => by rw [hkeep p' h']; exact hPp
      rw [parSG_optVal_none]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hev, ← hsub]
        split_ifs
        · exact hmem.2
        · exact le_rfl
      · obtain ⟨h1, h2⟩ := hcg rfl
        simp [h1, h2]
    · have hd : parSGPrIn₂ G₂ a q m.e m.y m.dst = (a, m.dst, ParPhase.after₂ q) := by
        simp [parSGPrIn₂, hwp]
      have ht : t₂ m.dst = τ₂ p.2 := (H.ev₂.land_time m hmv hwp).trans (congrArg τ₂ hy)
      have hP' : max (t₁ a) (t₂ m.dst) = τ₂ p.2 := by
        rw [ht]
        exact max_eq_right (hPa.trans hPp)
      simp only [hwp, hd]
      rw [(parSG_parTime_after a m.dst none q).2, hP', hsrc, Bool.true_and, hy]
      simp only [↓reduceIte]
      have hev : parSGEv G₂ w₂ σ₂ g₂ m = 𝒢₂ m.dst := by simp [parSGEv, hwp]
      rw [hev]
      have hΓ := parSG_gac_mem G₂ H.wf₂ H.pol₂ H.unit₂ (g := g₂) m.dst
      have hχP := H.χmem (τ₂ p.2 - P) (by linarith)
      cases hhit : (g₁ a && g₂ m.dst)
      · have hI : ℐ (a, m.dst, ParPhase.after₂ q) := by
          refine parSG_prInv_after₂ ?_ ?_ ?_
          · intro ⟨h1, h2⟩
            rw [h1, h2] at hhit
            exact Bool.noConfusion hhit
          · intro p' h'
            rw [hP']
            exact ⟨(hq p' h').1, (hq p' h').2.2⟩
          · intro p' h'
            rw [hP', ← ht]
            exact H.ev₂.not_past _ _ h'
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [parSG_restr_of hI, parSG_prV_after₂, hP']
        have hgac : 𝒪₂ (g₂ m.dst) m.dst none (τ₂ p.2) = 𝒢₂ m.dst := by
          rw [← ht]
          exact (parSG_gac_eq_rel G₂ H.wf₂.rank_lt H.pol₂.onMenu H.ev₂ H.ts₂ H.wfix₂ H.wsub₂
            m.dst).symm
        rw [hgac]
        have hq'' : ∀ p', (parSGPrOpt G₁ a q).Charges p' → (G₁.pre a).Charges p' ∧
            τ₂ p.2 ≤ τ₁ p'.2 := fun p' h => ⟨(hq p' h).1, (hq p' h).2.2⟩
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmono := parSG_optVal_mono_at G₁ (g := g₁) H.wf₁ H.pol₁ H.unit₁ H.χmem
            (g₁ a) a q (fun p' hp' => H.χmul_shift (H.max_time_mem a b) (H.τmem₁ p'.2)
              (H.τmem₂ p.2) (sub_nonneg.2 (hq'' p' hp').2) (sub_nonneg.2 hPp)) hPp hq''
          calc 𝒪₁ (g₁ a) a q P * (χ (τ₂ p.2 - P) * 𝒢₂ m.dst)
              = χ (τ₂ p.2 - P) * (𝒪₁ (g₁ a) a q P * 𝒢₂ m.dst) := by ring
            _ ≤ χ (τ₂ p.2 - P) * (𝒪₁ (g₁ a) a q (τ₂ p.2) * 𝒢₂ m.dst) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hΓ.1) hχP.1
        · obtain ⟨h1, h2⟩ := hcg rfl
          have hg2 : 𝒢₂ m.dst = 1 := by simp [EventGameForm.gac, h1]
          simp only [↓reduceIte, hg2, h2, mul_one]
          exact le_of_eq (parSG_optVal_shift_at G₁ (g := g₁) H.pol₁.onMenu a q
            (fun p' hp' => H.χmul_shift (H.max_time_mem a b) (H.τmem₁ p'.2) (H.τmem₂ p.2)
              (sub_nonneg.2 (hq'' p' hp').2) (sub_nonneg.2 hPp)) hPp hq'')
      · simp only [↓reduceIte, mul_one]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          calc 𝒪₁ (g₁ a) a q P * (χ (τ₂ p.2 - P) * 𝒢₂ m.dst)
              = χ (τ₂ p.2 - P) * (𝒪₁ (g₁ a) a q P * 𝒢₂ m.dst) := by ring
            _ ≤ χ (τ₂ p.2 - P) * 1 :=
              mul_le_mul_of_nonneg_left (by
                simpa using mul_le_mul hA₁.2 hΓ.2 hΓ.1 zero_le_one) hχP.1
            _ = χ (τ₂ p.2 - P) := mul_one _
        · obtain ⟨-, h2⟩ := hcg rfl
          rw [h2, Bool.false_and] at hhit
          exact Bool.noConfusion hhit
  calc 𝒪₁ (g₁ a) a q P * (if c then 1 else 𝒟₂ b p P)
      = (parSGDrawLaw G₂ σ₂ b p).expect fun m =>
          𝒪₁ (g₁ a) a q P * (if c then 1 else χ (τ₂ m.y - P) * parSGEv G₂ w₂ σ₂ g₂ m) := by
        rw [parSG_expect_mul_left]
        congr 1
        cases c
        · rfl
        · exact (parSG_expect_const_one hprob.2 1).symm
    _ ≤ _ := parSG_expect_le hprob.1 key

/-- **A draw of component 1 in its part of a joint event**: its value relative to the time of
the product state (or 1 under the flag that component 1 is in its goal and component 2 is not),
times component 2's value with its stored draw, is at most the expectation of the integrand over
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
* `a`, `old`, `b`: component 1's current and pre-joint states and component 2's state
* `q`: component 2's stored draw
* `_hsrc`: the time of `src` is `max (t₁ old) (t₂ b)` (not needed by the proof)
* `p`: the draw of component 1
* `hp`: `G₁.pre a` charges `p`
* `hold`: the pre-joint time is not after the current time of component 1
* `hq`: component 2's stored draw is charged
* `hPq`: its event time is not before the time of `src`
* `heq`: the two draws have the same event time
* `c`: the flag of the value 1
* `hc`: under the flag component 1 is in its goal and component 2 is not

The result is the inequality of the values with the expectation of `parSGPrT` over
`parSGDrawLaw G₁ σ₁ a p`, carried into the product. -/
theorem parSG_pr_draw_joint₁ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (src : ParState S₁ S₂ X₁ X₂) (a old : X₁) (b : X₂) (q : S₂.E × X₂)
    (_hsrc : parTime t₁ t₂ src = max (t₁ old) (t₂ b)) (p : S₁.E × X₁)
    (hp : (G₁.pre a).Charges p) (hold : t₁ old ≤ t₁ a) (hq : (G₂.pre b).Charges q)
    (hPq : max (t₁ old) (t₂ b) ≤ τ₂ q.2) (heq : τ₁ p.2 = τ₂ q.2) (c : Bool)
    (hc : c = true → g₁ a = true ∧ g₂ b = false) :
    (if c then 1 else 𝒟₁ a p (max (t₁ old) (t₂ b))) * 𝒪₂ (g₂ b) b (some q)
        (max (t₁ old) (t₂ b)) ≤ (parSGDrawLaw G₁ σ₁ a p).expect fun m =>
      𝒯 ⟨src, Sum.inl m.e, (m.y, b, .joint₁ old q), Sum.inl m.a,
        parSGPrJ₁ G₁ old b q m.e m.y m.dst⟩ := by
  set P := max (t₁ old) (t₂ b) with hP
  have hPp : P ≤ τ₁ p.2 := hPq.trans_eq heq.symm
  have hA₂ := parSG_optVal_mem G₂ (g := g₂) H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b (some q) P
    fun q' h => by rw [FinDist.Charges.of_pure h]; exact ⟨hq, hPq⟩
  have hprob := parSG_drawLaw_isProb G₁ H.wf₁ H.pol₁ hp
  have key : ∀ m, (parSGDrawLaw G₁ σ₁ a p).Charges m →
      (if c then 1 else χ (τ₁ m.y - P) * parSGEv G₁ w₁ σ₁ g₁ m) *
        𝒪₂ (g₂ b) b (some q) P ≤ 𝒯 ⟨src, Sum.inl m.e, (m.y, b, .joint₁ old q), Sum.inl m.a,
          parSGPrJ₁ G₁ old b q m.e m.y m.dst⟩ := by
    intro m hm
    obtain ⟨hsa, -, hy, hmv, -⟩ := parSG_drawLaw_charges G₁ H.pol₁.onMenu hp hm
    have hcg : c = true → g₁ m.dst = true ∧ g₂ b = false := fun h =>
      ⟨H.pers₁ m hmv (hsa ▸ (hc h).1), (hc h).2⟩
    unfold parSGPrT
    simp only [EventGameForm.hit, EventGameForm.parA_wp_joint₁, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    have hwp_cases : G₁.wp m.e m.y = false ∨ G₁.wp m.e m.y = true := by
      cases h : G₁.wp m.e m.y <;> simp
    rcases hwp_cases with hwp | hwp
    · have hd : parSGPrJ₁ G₁ old b q m.e m.y m.dst = (m.dst, b, .joint₁ old q) := by
        simp [parSGPrJ₁, hwp]
      have ht : t₁ m.dst = t₁ a := (H.ts₁ m hmv hwp).trans (congrArg t₁ hsa)
      have hkeep : ∀ p', (G₁.pre m.dst).Charges p' → τ₁ p'.2 = τ₁ p.2 := fun p' h' =>
        (H.ev₁.keep m hmv hwp p' h').trans (congrArg τ₁ hy)
      have hI : ℐ (m.dst, b, .joint₁ old q) := by
        refine ⟨?_, hq, ?_, ?_, hPq⟩
        · cases ht' : G₁.isTerminal m.dst
          · rfl
          · have := H.end₁ m hmv ht'
            rw [hwp] at this
            exact absurd this Bool.false_ne_true
        · rw [ht]
          exact hold
        · intro p' h'
          rw [hkeep p' h']
          exact heq
      rw [hd, parSG_restr_of hI]
      simp only [parSGPrV, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ hA₂.1
      have hev : parSGEv G₁ w₁ σ₁ g₁ m = parSGMid G₁ w₁ σ₁ g₁ m.dst := by
        simp [parSGEv, hwp]
      have hsub := parSG_rel_sub G₁ H.wf₁.rank_lt H.pol₁.onMenu H.ev₁ hmv hwp (w := w₁)
        (g := g₁) (χ := χ) P
      have hmem := parSG_rel_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g := g₁) (τ := τ₁)
        (z := m.dst) (s := P) fun p' h' => by rw [hkeep p' h']; exact hPp
      rw [parSG_optVal_none]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hev, ← hsub]
        split_ifs
        · exact hmem.2
        · exact le_rfl
      · obtain ⟨h1, h2⟩ := hcg rfl
        simp [h1, h2]
    · have hd : parSGPrJ₁ G₁ old b q m.e m.y m.dst = (old, b, .jointMid m.dst q) := by
        simp [parSGPrJ₁, hwp]
      have haP : t₁ a ≤ τ₁ p.2 := H.ev₁.not_past a p hp
      have ht : t₁ m.dst = τ₁ p.2 := (H.ev₁.land_time m hmv hwp).trans (congrArg τ₁ hy)
      have hnew : t₁ old ≤ t₁ m.dst := by
        rw [ht]
        exact hold.trans haP
      have hI : ℐ (old, b, .jointMid m.dst q) := ⟨hq, hnew, ht.trans heq, hPq⟩
      rw [hd, parSG_restr_of hI]
      simp only [parSGPrV]
      have hev : parSGEv G₁ w₁ σ₁ g₁ m = 𝒢₁ m.dst := by simp [parSGEv, hwp]
      rw [hev, hy, ← ht, ← hP]
      have hΓ := parSG_gac_mem G₁ H.wf₁ H.pol₁ H.unit₁ (g := g₁) m.dst
      have hχP := H.χmem (t₁ m.dst - P) (by rw [ht]; exact sub_nonneg.2 hPp)
      cases hhit : (g₁ m.dst && !g₂ b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          exact le_rfl
        · obtain ⟨h1, h2⟩ := hcg rfl
          simp [h1, h2] at hhit
      · simp only [↓reduceIte, one_mul]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hfactor : χ (t₁ m.dst - P) * 𝒢₁ m.dst ≤ 1 := by
            calc χ (t₁ m.dst - P) * 𝒢₁ m.dst ≤ 1 * 1 :=
              mul_le_mul hχP.2 hΓ.2 hΓ.1 zero_le_one
            _ = 1 := one_mul 1
          calc (χ (t₁ m.dst - P) * 𝒢₁ m.dst) * 𝒪₂ (g₂ b) b (some q) P
              ≤ 1 * 𝒪₂ (g₂ b) b (some q) P :=
            mul_le_mul_of_nonneg_right hfactor hA₂.1
          _ = 𝒪₂ (g₂ b) b (some q) P := one_mul _
        · simp only [↓reduceIte, one_mul]
          exact le_rfl
  calc (if c then 1 else 𝒟₁ a p P) * 𝒪₂ (g₂ b) b (some q) P
      = (parSGDrawLaw G₁ σ₁ a p).expect fun m =>
          (if c then 1 else χ (τ₁ m.y - P) * parSGEv G₁ w₁ σ₁ g₁ m) *
            𝒪₂ (g₂ b) b (some q) P := by
        rw [parSG_expect_mul_right]
        congr 1
        cases c
        · rfl
        · exact (parSG_expect_const_one hprob.2 1).symm
    _ ≤ _ := parSG_expect_le hprob.1 key

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D]
  [WaitWF D] in
/-- **A goal is entered only at a waypoint**: every move from outside the goal to inside it ends
an event. This is the extra hypothesis used by the repaired `joint₂` draw lemma; `Persistent`
alone does not imply it.

* `S₂`, `X₂`, `K`, `D`: the signature, states, scalars and waiting laws
* `[Field K]`: the zero used by `IsMove`
* `G`: the game form
* `g`: the goal

The result is the proposition that every entry of `g` from outside is a waypoint move. -/
def parSGGoalAtWaypoint (G : EventGameForm S₂ X₂ K D) (g : X₂ → Bool) : Prop :=
  ∀ m, G.IsMove m → g m.src = false → g m.dst = true → G.wp m.e m.y = true

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The waypoint flag at a move of component 2 in its part of a joint event** is that of the
component.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`:
  as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `old`, `new`: component 1's pre-joint and landing states
* `e`, `y`: component 2's draw

The result is `parA … .wp (inr e) (old, y, joint₂ new) = G₂.wp e y`. -/
theorem parSG_wp_joint₂ (old new : X₁) (e : S₂.E) (y : X₂) :
    (𝒫).wp (Sum.inr e) (old, y, .joint₂ new) = G₂.wp e y := rfl

/-- **A draw of component 2 in its part of a joint event, with goals entered only at
waypoints**: the value of component 1 already landed, times component 2's value relative to the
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
* `henter`: component 2's goal is entered from outside only at a waypoint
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
`parSGDrawLaw G₂ σ₂ b p`, carried into the product. -/
theorem parSG_pr_draw_joint₂ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (henter : parSGGoalAtWaypoint G₂ g₂) (src : ParState S₁ S₂ X₁ X₂) (old new : X₁) (b : X₂)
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
        · have h2 : g₂ m.dst = false := by
            cases h2 : g₂ m.dst
            · rfl
            · have hw := henter m hmv (by rw [hsb, hb]) h2
              rw [hwp] at hw
              exact Bool.noConfusion hw
          simp only [h2, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul]
          simpa only [h2] using hnext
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

end SafeAgents
