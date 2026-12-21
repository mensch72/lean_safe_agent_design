import SafeAgents.Power.Axioms.ParPairSteps

/-!
# The division-free pair value is a sub-solution at the race phases

The value is nonnegative on every invariant state. If one component has no draw in the race, the
current value is zero; otherwise the two stored values are nested expectations over the draws,
and the time comparison selects `in₁`, `in₂`, or `joint₁`.
-/

namespace SafeAgents

section Race

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (w₁ : Move S₁ X₁ → K) (w₂ : Move S₂ X₂ → K)
  (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool)
  (χ : K → K) {timeDom : K → Prop}

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
local notation "𝒪₁" => parSGOptVal G₁ w₁ σ₁ g₁ χ τ₁
local notation "𝒪₂" => parSGOptVal G₂ w₂ σ₂ g₂ χ τ₂
local notation "𝒢₁" => EventGameForm.gac G₁ w₁ σ₁ g₁ (fun _ => 0)
local notation "𝒯" => parSGPrT G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "𝒱" => parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "ℐ" => parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂

omit [DecidableEq X₁] [DecidableEq X₂] [NoWait D] in
/-- **The division-free value is nonnegative on every invariant state.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`: the component forms and times
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `x`: the product state
* `hI`: its invariant

The result is `0 ≤ parSGPrV x`. -/
theorem parSGPrV_nonneg_of_inv (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (x : ParState S₁ S₂ X₁ X₂) (hI : ℐ x) : 0 ≤ 𝒱 x := by
  rcases x with ⟨a, b, φ⟩
  cases φ with
  | fresh =>
    exact mul_nonneg
      (parSG_optVal_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g₁ a) a none (max (t₁ a) (t₂ b))
        (fun p h => ⟨(hI.2.1 p h).1, (hI.2.1 p h).2⟩)).1
      (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b none (max (t₁ a) (t₂ b))
        (fun q h => ⟨(hI.2.2 q h).1, (hI.2.2 q h).2⟩)).1
  | pend₁ p =>
    exact mul_nonneg
      (parSG_optVal_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g₁ a) a (some p) (max (t₁ a) (t₂ b))
        (fun p' h => ⟨(hI.2.1 p' h).1, (hI.2.1 p' h).2⟩)).1
      (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b none (max (t₁ a) (t₂ b))
        (fun q h => ⟨(hI.2.2 q h).1, (hI.2.2 q h).2⟩)).1
  | pend₂ q =>
    exact mul_nonneg
      (parSG_optVal_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g₁ a) a none (max (t₁ a) (t₂ b))
        (fun p h => ⟨(hI.2.1 p h).1, (hI.2.1 p h).2⟩)).1
      (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b (some q) (max (t₁ a) (t₂ b))
        (fun q' h => ⟨(hI.2.2 q' h).1, (hI.2.2 q' h).2⟩)).1
  | in₁ q =>
    exact mul_nonneg
      (parSG_optVal_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g₁ a && !g₂ b) a none
        (max (t₁ a) (t₂ b)) (fun p h => ⟨h, hI.2.1 p h⟩)).1
      (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b q (max (t₁ a) (t₂ b))
        (fun q' h => ⟨(hI.2.2.2 q' h).1, (hI.2.2.2 q' h).2.1⟩)).1
  | in₂ q =>
    exact mul_nonneg
      (parSG_optVal_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g₁ a) a q (max (t₁ a) (t₂ b))
        (fun p' h => ⟨(hI.2.2.2 p' h).1, (hI.2.2.2 p' h).2.1⟩)).1
      (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b && !g₁ a) b none
        (max (t₁ a) (t₂ b)) (fun p h => ⟨h, hI.2.1 p h⟩)).1
  | joint₁ pre q =>
    exact mul_nonneg
      (parSG_optVal_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g₁ a && !g₂ b) a none
        (max (t₁ pre) (t₂ b)) (fun p h => ⟨h, hI.2.2.2.2.trans_eq (hI.2.2.2.1 p h).symm⟩)).1
      (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b (some q)
        (max (t₁ pre) (t₂ b)) (fun q' h => by
          rw [FinDist.Charges.of_pure h]
          exact ⟨hI.2.1, hI.2.2.2.2⟩)).1
  | jointMid new q =>
    have hP : max (t₁ a) (t₂ b) ≤ t₁ new := by rw [hI.2.2.1]; exact hI.2.2.2
    apply mul_nonneg
    · split_ifs
      · exact zero_le_one
      · exact mul_nonneg (H.χmem _ (sub_nonneg.2 hP)).1 (parSG_gac_mem G₁ H.wf₁ H.pol₁ H.unit₁
          (g := g₁) new).1
    · exact (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b (some q)
        (max (t₁ a) (t₂ b)) (fun q' h => by
          rw [FinDist.Charges.of_pure h]
          exact ⟨hI.1, hI.2.2.2⟩)).1
  | joint₂ new =>
    apply mul_nonneg
    · split_ifs
      · exact zero_le_one
      · exact mul_nonneg (H.χmem _ (sub_nonneg.2 hI.2.2.2)).1
          (parSG_gac_mem G₁ H.wf₁ H.pol₁ H.unit₁ (g := g₁) new).1
    · exact (parSG_optVal_mem G₂ H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b none
        (max (t₁ a) (t₂ b)) (fun p h => ⟨h, by rw [hI.2.2.1 p h]; exact hI.2.2.2⟩)).1

/-- **The integrand at a move of component 1 outside a joint event is nonnegative.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `src`: the source of the product move
* `a`, `b`: the component states
* `q`: component 2's stored draw, if any
* `hsrc`: the time of `src` is `max (t₁ a) (t₂ b)`
* `m`: the move of component 1
* `hs`: its source is `a`
* `hmv`: it is a move of component 1

The result is `0 ≤ parSGPrT` at the carried product move. -/
theorem parSGPrT_in₁_nonneg (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (src : ParState S₁ S₂ X₁ X₂) (a : X₁) (b : X₂) (q : Option (S₂.E × X₂))
    (hsrc : parTime t₁ t₂ src = max (t₁ a) (t₂ b)) (m : Move S₁ X₁) (hs : m.src = a)
    (hmv : G₁.IsMove m) :
    0 ≤ 𝒯 ⟨src, Sum.inl m.e, (m.y, b, .in₁ q), Sum.inl m.a,
      parSGPrIn₁ G₁ b q m.e m.y m.dst⟩ := by
  have ht : t₁ m.src ≤ t₁ m.dst := by
    cases hwp : G₁.wp m.e m.y
    · rw [H.ts₁ m hmv hwp]
    · rw [H.ev₁.land_time m hmv hwp]
      exact H.ev₁.not_past _ _ hmv.1
  apply mul_nonneg
  · rw [hsrc]
    cases hwp : G₁.wp m.e m.y
    · simp only [parSG_wp_in₁, hwp, Bool.false_eq_true, ↓reduceIte]
      exact zero_le_one
    · simp only [parSGPrIn₁, hwp, parSG_wp_in₁, ↓reduceIte]
      rw [(parSG_parTime_after m.dst b q none).1, ← hs]
      exact (H.χmem _ (sub_nonneg.2 (max_le_max ht le_rfl))).1
  · split_ifs
    · exact zero_le_one
    · exact parSG_restr_nonneg (parSGPrV_nonneg_of_inv G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H) _

/-- **The integrand at a move of component 2 outside a joint event is nonnegative.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `src`: the source of the product move
* `a`, `b`: the component states
* `q`: component 1's stored draw, if any
* `hsrc`: the time of `src` is `max (t₁ a) (t₂ b)`
* `m`: the move of component 2
* `hs`: its source is `b`
* `hmv`: it is a move of component 2

The result is `0 ≤ parSGPrT` at the carried product move. -/
theorem parSGPrT_in₂_nonneg (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (src : ParState S₁ S₂ X₁ X₂) (a : X₁) (b : X₂) (q : Option (S₁.E × X₁))
    (hsrc : parTime t₁ t₂ src = max (t₁ a) (t₂ b)) (m : Move S₂ X₂) (hs : m.src = b)
    (hmv : G₂.IsMove m) :
    0 ≤ 𝒯 ⟨src, Sum.inr m.e, (a, m.y, .in₂ q), Sum.inr m.a,
      parSGPrIn₂ G₂ a q m.e m.y m.dst⟩ := by
  have ht : t₂ m.src ≤ t₂ m.dst := by
    cases hwp : G₂.wp m.e m.y
    · rw [H.ts₂ m hmv hwp]
    · rw [H.ev₂.land_time m hmv hwp]
      exact H.ev₂.not_past _ _ hmv.1
  apply mul_nonneg
  · rw [hsrc]
    cases hwp : G₂.wp m.e m.y
    · simp only [parSG_wp_in₂, hwp, Bool.false_eq_true, ↓reduceIte]
      exact zero_le_one
    · simp only [parSGPrIn₂, hwp, parSG_wp_in₂, ↓reduceIte]
      rw [(parSG_parTime_after a m.dst none q).2, ← hs]
      exact (H.χmem _ (sub_nonneg.2 (max_le_max le_rfl ht))).1
  · split_ifs
    · exact zero_le_one
    · exact parSG_restr_nonneg (parSGPrV_nonneg_of_inv G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H) _

/-- **The race step from explicit stored-law equalities.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `hm`: every owner of a draw of component 2 is matched back to itself
* `σP`: the product state policy
* `hpol₁`, `hpol₂`: the component policies carried into the product
* `a`, `b`: the component states
* `φ`: a race phase (`fresh`, `pend₁`, or `pend₂`)
* `hφ`: proof that `φ` has one of those forms
* `hO₁`, `hO₂`: the stored-draw laws equal the component laws in the race
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_race_aux (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂)
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    (hO₁ : parSGPrOpt G₁ a (parSGPrSt₁ φ) = EventGameForm.parLaw₁ G₁ (a, b, φ))
    (hO₂ : parSGPrOpt G₂ b (parSGPrSt₂ φ) = EventGameForm.parLaw₂ G₂ (a, b, φ))
    (hI : ℐ (a, b, φ)) :
    𝒱 (a, b, φ) ≤ ((𝒫).moveLaw σP (a, b, φ)).expect 𝒯 := by
  have hV : 𝒱 (a, b, φ) = 𝒪₁ (g₁ a) a (parSGPrSt₁ φ) (max (t₁ a) (t₂ b)) *
      𝒪₂ (g₂ b) b (parSGPrSt₂ φ) (max (t₁ a) (t₂ b)) := by
    rcases hφ with rfl | ⟨p, rfl⟩ | ⟨q, rfl⟩ <;> rfl
  rw [hV, parSG_pr_moveLaw_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm σP σ₁ σ₂ hpol₁ hpol₂ a b φ hφ 𝒯]
  have hI' : ¬(g₁ a = true ∧ g₂ b = true) ∧
      (∀ p, (parSGPrOpt G₁ a (parSGPrSt₁ φ)).Charges p → (G₁.pre a).Charges p ∧
        max (t₁ a) (t₂ b) ≤ τ₁ p.2) ∧
      (∀ q, (parSGPrOpt G₂ b (parSGPrSt₂ φ)).Charges q → (G₂.pre b).Charges q ∧
        max (t₁ a) (t₂ b) ≤ τ₂ q.2) := by
    rcases hφ with rfl | ⟨p, rfl⟩ | ⟨q, rfl⟩ <;> exact hI
  have htime : parTime t₁ t₂ (a, b, φ) = max (t₁ a) (t₂ b) := by
    rcases hφ with rfl | ⟨p, rfl⟩ | ⟨q, rfl⟩ <;> rfl
  split_ifs with hE₁ hE₂
  by_cases hE₂ : (EventGameForm.parLaw₂ G₂ (a, b, φ)).entries.isEmpty
  · have hE₁' : (parSGPrOpt G₁ a (parSGPrSt₁ φ)).entries.isEmpty = true := by
      rw [hO₁]
      exact hE₁
    have hE₂' : (parSGPrOpt G₂ b (parSGPrSt₂ φ)).entries.isEmpty = true := by
      rw [hO₂]
      exact hE₂
    obtain ⟨hn₁, -⟩ := parSG_opt_empty G₁ hE₁'
    obtain ⟨hn₂, -⟩ := parSG_opt_empty G₂ hE₂'
    rw [hn₁] at hE₁'
    rw [hn₂] at hE₂'
    rw [parSG_expect_empty hE₂]
    simp only [hn₁, hn₂]
    have hz₁ : 𝒪₁ (g₁ a) a none (max (t₁ a) (t₂ b)) = if g₁ a then 1 else 0 := by
      unfold parSGOptVal
      rw [parSG_expect_empty hE₁']
    have hz₂ : 𝒪₂ (g₂ b) b none (max (t₁ a) (t₂ b)) = if g₂ b then 1 else 0 := by
      unfold parSGOptVal
      rw [parSG_expect_empty hE₂']
    rw [hz₁, hz₂]
    cases hg₁ : g₁ a <;> cases hg₂ : g₂ b
    · simp
    · simp
    · simp
    · exact (hI'.1 ⟨hg₁, hg₂⟩).elim
  · obtain ⟨hn₁, hterm₁⟩ := parSG_opt_empty G₁ (by rw [hO₁]; exact hE₁)
    have hm₂ : (parSGPrOpt G₂ b (parSGPrSt₂ φ)).mass = 1 :=
      parSG_opt_mass G₂ H.wf₂ (by rw [hO₂]; exact Bool.eq_false_of_not_eq_true hE₂)
    simp only [hn₁]
    rw [parSG_optVal_eq_expect G₂ (g₂ b) b (parSGPrSt₂ φ) (max (t₁ a) (t₂ b)) hm₂,
      ← parSG_expect_mul_left, ← hO₂]
    apply parSG_expect_le (d := parSGPrOpt G₂ b (parSGPrSt₂ φ)) (parSG_opt_nonneg G₂ H.wf₂ b (parSGPrSt₂ φ))
    intro q hq
    exact parSG_pr_draw_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H
      (a, b, φ) a b none htime q (hI'.2.2 q hq).1 (hI'.2.2 q hq).2
      (fun p' h' => by
        have hE : (parSGPrOpt G₁ a (parSGPrSt₁ φ)).entries.isEmpty = true := by
          rw [hO₁]
          exact hE₁
        rw [hn₁] at hE
        simp [FinDist.Charges, List.isEmpty_iff.1 hE] at h')
      (fun _ => hterm₁) (g₂ b) (by intro h; exact ⟨h, by simpa [h] using hI'.1⟩)
  · obtain ⟨hn₂, hterm₂⟩ := parSG_opt_empty G₂ (by rw [hO₂]; exact hE₂)
    have hm₁ : (parSGPrOpt G₁ a (parSGPrSt₁ φ)).mass = 1 :=
      parSG_opt_mass G₁ H.wf₁ (by rw [hO₁]; exact Bool.eq_false_of_not_eq_true hE₁)
    simp only [hn₂]
    rw [parSG_optVal_eq_expect G₁ (g₁ a) a (parSGPrSt₁ φ) (max (t₁ a) (t₂ b)) hm₁,
      ← parSG_expect_mul_right, ← hO₁]
    apply parSG_expect_le (d := parSGPrOpt G₁ a (parSGPrSt₁ φ)) (parSG_opt_nonneg G₁ H.wf₁ a (parSGPrSt₁ φ))
    intro p hp
    exact parSG_pr_draw_in₁ H (a, b, φ) a b none htime p (hI'.2.1 p hp).1
      (hI'.2.1 p hp).2
      (fun q' h' => by
        have hE : (parSGPrOpt G₂ b (parSGPrSt₂ φ)).entries.isEmpty = true := by
          rw [hO₂]
          exact hE₂
        rw [hn₂] at hE
        simp [FinDist.Charges, List.isEmpty_iff.1 hE] at h')
      (fun _ => hterm₂) (g₁ a) (by intro h; exact ⟨h, by simpa [h] using hI'.1⟩)
  · have hm₁ : (parSGPrOpt G₁ a (parSGPrSt₁ φ)).mass = 1 :=
      parSG_opt_mass G₁ H.wf₁ (by rw [hO₁]; exact Bool.eq_false_of_not_eq_true hE₁)
    have hm₂ : (parSGPrOpt G₂ b (parSGPrSt₂ φ)).mass = 1 :=
      parSG_opt_mass G₂ H.wf₂ (by rw [hO₂]; exact Bool.eq_false_of_not_eq_true hE₂)
    rw [parSG_optVal_eq_expect G₁ (g₁ a) a (parSGPrSt₁ φ) (max (t₁ a) (t₂ b)) hm₁,
      parSG_optVal_eq_expect G₂ (g₂ b) b (parSGPrSt₂ φ) (max (t₁ a) (t₂ b)) hm₂,
      ← parSG_expect_mul_right, ← hO₁]
    apply parSG_expect_le (d := parSGPrOpt G₁ a (parSGPrSt₁ φ)) (parSG_opt_nonneg G₁ H.wf₁ a (parSGPrSt₁ φ))
    intro p hp
    rw [← parSG_expect_mul_left, ← hO₂]
    apply parSG_expect_le (d := parSGPrOpt G₂ b (parSGPrSt₂ φ)) (parSG_opt_nonneg G₂ H.wf₂ b (parSGPrSt₂ φ))
    intro q hq
    rcases lt_trichotomy (τ₁ p.2) (τ₂ q.2) with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]
      rw [← parSG_optVal_some (G := G₂) (w := w₂) (σ := σ₂) (g := g₂) (χ := χ) (τ := τ₂)]
      exact parSG_pr_draw_in₁ H (a, b, φ) a b (some q) htime p (hI'.2.1 p hp).1 (hI'.2.1 p hp).2
        (fun q' h' => by
          rw [FinDist.Charges.of_pure h']
          exact ⟨(hI'.2.2 q hq).1, (hI'.2.2 q hq).2, hlt.le⟩)
        (by simp) (g₁ a) (by intro h; exact ⟨h, by simpa [h] using hI'.1⟩)
    · simp only [heq, lt_irrefl, ↓reduceIte]
      rw [← parSG_optVal_some (G := G₂) (w := w₂) (σ := σ₂) (g := g₂) (χ := χ) (τ := τ₂)]
      exact parSG_pr_draw_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H
        (a, b, φ) a a b q htime p (hI'.2.1 p hp).1 le_rfl (hI'.2.2 q hq).1 (hI'.2.2 q hq).2
        heq (g₁ a)
        (by intro h; exact ⟨h, by simpa [h] using hI'.1⟩)
    · simp only [hgt, hgt.asymm, ↓reduceIte]
      rw [← parSG_optVal_some]
      exact parSG_pr_draw_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H
        (a, b, φ) a b (some p) htime q (hI'.2.2 q hq).1 (hI'.2.2 q hq).2
        (fun p' h' => by
          rw [FinDist.Charges.of_pure h']
          exact ⟨(hI'.2.1 p hp).1, (hI'.2.1 p hp).2, hgt.le⟩)
        (by simp) (g₂ b) (by intro h; exact ⟨h, by simpa [h] using hI'.1⟩)


/-- **The one-step inequality at a race phase (`fresh`, `pend₁`, or `pend₂`).**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses (`parSGPrHyps`)
* `hm`: every owner of a draw of component 2 is matched back to itself
* `σP`: the product state policy
* `hpol₁`, `hpol₂`: the component policies carried into the product
* `a`, `b`: the component states
* `φ`: the race phase
* `hφ`: proof that `φ` is `fresh`, `pend₁`, or `pend₂`
* `hI`: the phase invariant

The result is `parSGPrV` at most the expectation of `parSGPrT` over the product moves. -/
theorem parSG_pr_step_race (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂)
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p) (hI : ℐ (a, b, φ)) :
    𝒱 (a, b, φ) ≤ ((𝒫).moveLaw σP (a, b, φ)).expect 𝒯 := by
  rcases hφ with rfl | ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact parSG_pr_step_race_aux G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₁ hpol₂ a b .fresh (by simp) (by rfl) (by rfl) hI
  · have hp : (G₁.pre a).Charges p := (hI.2.1 p (FinDist.charges_pure p)).1
    have hO₁ : parSGPrOpt G₁ a (parSGPrSt₁ ((.pend₁ p : ParPhase S₁.E X₁ S₂.E X₂))) =
        EventGameForm.parLaw₁ G₁ (a, b, (.pend₁ p : ParPhase S₁.E X₁ S₂.E X₂)) := by
      simp [parSGPrSt₁, parSGPrOpt, EventGameForm.parLaw₁, hp]
    exact parSG_pr_step_race_aux G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₁ hpol₂ a b (.pend₁ p) (by simp) hO₁ (by rfl) hI
  · have hq : (G₂.pre b).Charges q := (hI.2.2 q (FinDist.charges_pure q)).1
    have hO₂ : parSGPrOpt G₂ b (parSGPrSt₂ ((.pend₂ q : ParPhase S₁.E X₁ S₂.E X₂))) =
        EventGameForm.parLaw₂ G₂ (a, b, (.pend₂ q : ParPhase S₁.E X₁ S₂.E X₂)) := by
      simp [parSGPrSt₂, parSGPrOpt, EventGameForm.parLaw₂, hq]
    exact parSG_pr_step_race_aux G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₁ hpol₂ a b (.pend₂ q) (by simp) (by rfl) hO₂ hI

end Race

end SafeAgents
