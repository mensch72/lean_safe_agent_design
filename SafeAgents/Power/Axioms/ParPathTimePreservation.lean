import SafeAgents.Power.Axioms.ParPathTimeRaceOutcomes

namespace SafeAgents

section Preservation

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D]
  (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-1 move outside a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`: the source product state
* `x₁`: the displayed source of component 1
* `e₁`, `y₁`, `a₁`, `x₁'`: the component-1 move data
* `q`: component 2's optional stored draw
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hpre`: the charged product draw in phase `in₁ q`
* `hI`: the sampling invariant at `src`

The result is the time guard at the move's landing phase. -/
theorem parTimeGuard_move_left (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    {q : Option (S₂.E × X₂)} (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩)
    (hsrc : src.1 = x₁) (hpre : ((𝒫).pre src).Charges
      (Sum.inl e₁, (y₁, src.2.1, .in₁ q)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₁.wp e₁ y₁ then (x₁', src.2.1, ParPhase.after₁ q)
        else (x₁', src.2.1, .in₁ q)) := by
  obtain ⟨a, b, φ⟩ := src
  change a = x₁ at hsrc
  subst a
  have step (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
      (hc : t₂ b ≤ τ₁ y₁) :
      parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
        (if G₁.wp e₁ y₁ then (x₁', b, ParPhase.after₁ q) else (x₁', b, .in₁ q)) := by
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      cases q with
      | none =>
        have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        refine ⟨fun _ => ht₂, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        exact ⟨hc, by simp⟩
      | some q =>
        have hq := parSG_pre_in₁_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        refine ⟨hc, ?_⟩
        intro q' hq'
        injection hq' with hq''
        subst q'
        exact hq.2
    | true =>
      cases q with
      | none =>
        have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        exact Or.inr (Or.inr ⟨ht₂, (he₁.land_time _ hmv₁ hwp).symm ▸ hc⟩)
      | some q =>
        have hq := parSG_pre_in₁_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        simp only [↓reduceIte, ParPhase.after₁]
        change t₂ b ≤ t₁ x₁' ∧ t₁ x₁' ≤ τ₂ q.2
        rw [he₁.land_time _ hmv₁ hwp]
        exact ⟨hc, hq.2⟩
  rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    have hg := hI.2
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      cases q with
      | none =>
        refine ⟨by simpa using hg.1 rfl, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        exact ⟨(hg.2 (e₁, y₁) hmv₁.1).1, by simp⟩
      | some q =>
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        exact hg.2 (e₁, y₁) hmv₁.1
    | true =>
      cases q with
      | none =>
        exact Or.inr (Or.inr ⟨hg.1 rfl,
          (he₁.land_time _ hmv₁ hwp).symm ▸ (hg.2 (e₁, y₁) hmv₁.1).1⟩)
      | some q =>
        simp only [↓reduceIte, ParPhase.after₁]
        change t₂ b ≤ t₁ x₁' ∧ t₁ x₁' ≤ τ₂ q.2
        rw [he₁.land_time _ hmv₁ hwp]
        exact ⟨(hg.2 (e₁, y₁) hmv₁.1).1, (hg.2 (e₁, y₁) hmv₁.1).2 q rfl⟩
  · simp only at hφ
    subst φ
    have ht₁ : G₁.isTerminal x₁ = false := by
      obtain ⟨w, hw, h0⟩ := hmv₁.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    cases q with
    | none =>
      have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hI.1 hpre
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
      · simp [ht₁] at ht₁'
      · exact hb.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)
    | some q =>
      have hq := parSG_pre_in₁_some_times G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hpre
      have ht₂ : G₂.isTerminal b = false := by
        obtain ⟨w, hw, h0⟩ := hq.1
        exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
      · simp [ht₁] at ht₁'
      · simp [ht₂] at ht₂'
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inl ⟨p, rfl⟩))
    have hy := parSG_pre_pend₁_in₁_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    rw [hy]
    exact hI.2.2
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inr ⟨p, rfl⟩))
    exact hI.2.1.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-2 move outside a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`: the displayed source of component 2
* `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `q`: component 1's optional stored draw
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hpre`: the charged product draw in phase `in₂ q`
* `hI`: the sampling invariant at `src`

The result is the time guard at the move's landing phase. -/
theorem parTimeGuard_move_right (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {q : Option (S₁.E × X₁)} (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩)
    (hsrc : src.2.1 = x₂) (hpre : ((𝒫).pre src).Charges
      (Sum.inr e₂, (src.1, y₂, .in₂ q)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₂.wp e₂ y₂ then (src.1, x₂', ParPhase.after₂ q)
        else (src.1, x₂', .in₂ q)) := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  have step (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
      (hc : t₁ a ≤ τ₂ y₂) :
      parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
        (if G₂.wp e₂ y₂ then (a, x₂', ParPhase.after₂ q) else (a, x₂', .in₂ q)) := by
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      cases q with
      | none =>
        have ht₁ := parSG_pre_in₂_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        refine ⟨fun _ => ht₁, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        exact ⟨hc, by simp⟩
      | some q =>
        have hq := parSG_pre_in₂_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        refine ⟨hc, ?_⟩
        intro p' hp'
        injection hp' with hp''
        subst p'
        exact hq.2
    | true =>
      cases q with
      | none =>
        have ht₁ := parSG_pre_in₂_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        exact Or.inr (Or.inl ⟨ht₁, (he₂.land_time _ hmv₂ hwp).symm ▸ hc⟩)
      | some q =>
        have hq := parSG_pre_in₂_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        simp only [↓reduceIte, ParPhase.after₂]
        change t₁ a ≤ t₂ x₂' ∧ t₂ x₂' ≤ τ₁ q.2
        rw [he₂.land_time _ hmv₂ hwp]
        exact ⟨hc, hq.2⟩
  rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    have hg := hI.2
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      cases q with
      | none =>
        refine ⟨by simpa using hg.1 rfl, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        exact ⟨(hg.2 (e₂, y₂) hmv₂.1).1, by simp⟩
      | some q =>
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        exact hg.2 (e₂, y₂) hmv₂.1
    | true =>
      cases q with
      | none =>
        exact Or.inr (Or.inl ⟨hg.1 rfl,
          (he₂.land_time _ hmv₂ hwp).symm ▸ (hg.2 (e₂, y₂) hmv₂.1).1⟩)
      | some q =>
        simp only [↓reduceIte, ParPhase.after₂]
        change t₁ a ≤ t₂ x₂' ∧ t₂ x₂' ≤ τ₁ q.2
        rw [he₂.land_time _ hmv₂ hwp]
        exact ⟨(hg.2 (e₂, y₂) hmv₂.1).1, (hg.2 (e₂, y₂) hmv₂.1).2 q rfl⟩
  · simp only at hφ
    subst φ
    have ht₂ : G₂.isTerminal x₂ = false := by
      obtain ⟨w, hw, h0⟩ := hmv₂.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    cases q with
    | none =>
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁, hb⟩ | ⟨ht₂', hb⟩
      · exact heq ▸ he₂.not_past x₂ (e₂, y₂) hmv₂.1
      · exact hb.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
      · simp [ht₂] at ht₂'
    | some q =>
      have hq := parSG_pre_in₂_some_times G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hpre
      have ht₁ : G₁.isTerminal a = false := by
        obtain ⟨w, hw, h0⟩ := hq.1
        exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq ▸ he₂.not_past x₂ (e₂, y₂) hmv₂.1
      · simp [ht₁] at ht₁'
      · simp [ht₂] at ht₂'
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inl ⟨p, rfl⟩))
    exact hI.2.1.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inr ⟨p, rfl⟩))
    have hy := parSG_pre_pend₂_in₂_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    rw [hy]
    exact hI.2.2

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-1 move in a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`: the source product state
* `x₁`, `e₁`, `y₁`, `a₁`, `x₁'`: the component-1 move data
* `old`, `p₂`: the pre-joint state and component-2 draw
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hpre`: the charged product draw in phase `joint₁ old p₂`
* `hI`: the sampling invariant at `src`

The result is the time guard at the joint landing phase. -/
theorem parTimeGuard_move_joint₁ (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    {old : X₁} {p₂ : S₂.E × X₂} (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩)
    (hsrc : src.1 = x₁) (hpre : ((𝒫).pre src).Charges
      (Sum.inl e₁, (y₁, src.2.1, .joint₁ old p₂)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₁.wp e₁ y₁ then (old, src.2.1, .jointMid x₁' p₂)
        else (x₁', src.2.1, .joint₁ old p₂)) := by
  obtain ⟨a, b, φ⟩ := src
  change a = x₁ at hsrc
  subst a
  have step (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
      (hc : t₂ b ≤ τ₁ y₁) (ht : τ₁ y₁ = τ₂ p₂.2) :
      parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
        (if G₁.wp e₁ y₁ then (old, b, .jointMid x₁' p₂) else (x₁', b, .joint₁ old p₂)) := by
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      change ∀ p, (G₁.pre x₁').Charges p → t₂ b ≤ τ₁ p.2 ∧ τ₁ p.2 = τ₂ p₂.2
      intro p hp
      rw [he₁.keep _ hmv₁ hwp p hp]
      exact ⟨hc, ht⟩
    | true =>
      change t₁ x₁' = τ₂ p₂.2
      rw [he₁.land_time _ hmv₁ hwp]
      exact ht
  rcases parSG_pre_joint₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    have hg := hI.2
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      change ∀ p, (G₁.pre x₁').Charges p → t₂ b ≤ τ₁ p.2 ∧ τ₁ p.2 = τ₂ p₂.2
      intro p hp
      rw [he₁.keep _ hmv₁ hwp p hp]
      exact hg (e₁, y₁) hmv₁.1
    | true =>
      change t₁ x₁' = τ₂ p₂.2
      rw [he₁.land_time _ hmv₁ hwp]
      exact (hg (e₁, y₁) hmv₁.1).2
  · simp only at hφ
    subst φ
    have ht := parSG_pre_joint₁_times G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hpre
    apply step (Or.inl rfl) _ ht.2
    have ht₁ : G₁.isTerminal x₁ = false := by
      obtain ⟨w, hw, h0⟩ := hmv₁.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    have ht₂ : G₂.isTerminal b = false := by
      obtain ⟨w, hw, h0⟩ := ht.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    have heq : t₁ x₁ = t₂ b := by
      rcases hI.2 with heq | ht₁' | ht₂'
      · exact heq
      · simp [ht₁] at ht₁'
      · simp [ht₂] at ht₂'
    exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
  · simp only at hφ
    subst φ
    have ht := parSG_pre_joint₁_times G₁ G₂ t₁ τ₁ τ₂ (Or.inr (Or.inl ⟨p, rfl⟩)) hpre
    apply step (Or.inr (Or.inl ⟨p, rfl⟩)) _ ht.2
    have hy := parSG_pre_pend₁_joint₁_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    rw [hy]
    exact hI.2.2
  · simp only at hφ
    subst φ
    have ht := parSG_pre_joint₁_times G₁ G₂ t₁ τ₁ τ₂ (Or.inr (Or.inr ⟨p, rfl⟩)) hpre
    apply step (Or.inr (Or.inr ⟨p, rfl⟩)) _ ht.2
    exact hI.2.1.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-2 move in a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `new`: component 1's stored landing
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hpre`: the charged product draw in phase `joint₂ new`
* `hI`: the sampling invariant at `src`

The result is the time guard at the joint landing phase. -/
theorem parTimeGuard_move_joint₂ (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {new : X₁} (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩)
    (hsrc : src.2.1 = x₂) (hpre : ((𝒫).pre src).Charges
      (Sum.inr e₂, (src.1, y₂, .joint₂ new)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₂.wp e₂ y₂ then (new, x₂', .fresh) else (src.1, x₂', .joint₂ new)) := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  rcases parSG_pre_joint₂_phase hpre with ⟨p, hφ⟩ | hφ
  · simp only at hφ
    subst φ
    have hp : p = (e₂, y₂) := by
      change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, x₂, .jointMid new p)).Charges
        (Sum.inr e₂, (a, y₂, .joint₂ new)) at hpre
      simp only [EventGameForm.parPre] at hpre
      have hg : (G₂.pre x₂).Charges p ∧ t₁ a ≤ t₁ new := hI.1
      rw [ite_eq_left hg] at hpre
      have he := FinDist.Charges.of_pure hpre
      simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      exact Prod.ext he.1.symm he.2.2.1.symm
    subst p
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      change ∀ p, (G₂.pre x₂').Charges p → t₁ new = τ₂ p.2
      intro p hp
      rw [he₂.keep _ hmv₂ hwp p hp]
      exact hI.2
    | true =>
      simp only [↓reduceIte, parTimeGuard]
      exact Or.inl (hI.2.trans (he₂.land_time _ hmv₂ hwp).symm)
  · simp only at hφ
    subst φ
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      change ∀ p, (G₂.pre x₂').Charges p → t₁ new = τ₂ p.2
      intro p hp
      rw [he₂.keep _ hmv₂ hwp p hp]
      exact hI.2 (e₂, y₂) hmv₂.1
    | true =>
      simp only [↓reduceIte, parTimeGuard]
      exact Or.inl ((hI.2 (e₂, y₂) hmv₂.1).trans (he₂.land_time _ hmv₂ hwp).symm)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A completed joint event has equal component landing times.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `new`: component 1's stored landing
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `joint₂ new`
* `hI`: the sampling invariant at `src`

The result is `t₁ new = t₂ x₂'`. -/
theorem parTimeGuard_joint₂_time (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {new : X₁} (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩)
    (hsrc : src.2.1 = x₂) (hwp : G₂.wp e₂ y₂ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inr e₂, (src.1, y₂, .joint₂ new)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) : t₁ new = t₂ x₂' := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  rcases parSG_pre_joint₂_phase hpre with ⟨p, hφ⟩ | hφ
  · simp only at hφ
    subst φ
    have hp : p = (e₂, y₂) := by
      change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, x₂, .jointMid new p)).Charges
        (Sum.inr e₂, (a, y₂, .joint₂ new)) at hpre
      simp only [EventGameForm.parPre] at hpre
      have hg : (G₂.pre x₂).Charges p ∧ t₁ a ≤ t₁ new := hI.1
      rw [ite_eq_left hg] at hpre
      have he := FinDist.Charges.of_pure hpre
      simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      exact Prod.ext he.1.symm he.2.2.1.symm
    subst p
    exact hI.2.trans (he₂.land_time _ hmv₂ hwp).symm
  · simp only at hφ
    subst φ
    exact (hI.2 (e₂, y₂) hmv₂.1).trans (he₂.land_time _ hmv₂ hwp).symm

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Every product move preserves the sampling invariant.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `m`: the product move
* `hmv`: it is a move of the product
* `hI`: the sampling invariant at its source

The result is the sampling invariant at its landing. -/
theorem parSampleInv_move (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (hmv : (𝒫).IsMove m) (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ m.src) :
    parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ m.dst := by
  obtain ⟨src, e, y, a, dst⟩ := m
  have hpre := hmv.1
  rcases EventGameForm.parA_isMove_cases hmatch hmv with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
  · simp only [← hsrc₂, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₂] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_left G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁ hmv₁ hsrc₁ (q := q) hpre hI)
      simpa only [← hsrc₂] using htime
  · simp only [← hsrc₁, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₁] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_right G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂ hmv₂ hsrc₂ (q := q) hpre hI)
      simpa only [← hsrc₂] using htime
  · simp only [← hsrc₂, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₂] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁ hmv₁ hsrc₁ (old := old) (p₂ := p₂) hpre hI)
      simpa only [← hsrc₂] using htime
  · simp only [← hsrc₁, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₁] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂ hmv₂ hsrc₂ (new := new) hpre hI)
      simpa only [← hsrc₁] using htime

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The sampling invariant holds at the end of every product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `x`, `h`: the start state and product history
* `hh`: `h` is a history from `x`
* `hI`: the sampling invariant at `x`

The result is the sampling invariant at `endState x h`. -/
theorem parSampleInv_endState_of_isHistory (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hh : (𝒫).IsHistory x h) (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ x) :
    parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ (EventGameForm.endState x h) := by
  induction h generalizing x with
  | nil => simpa [EventGameForm.endState] using hI
  | cons m h ih =>
    obtain ⟨rfl, hmv, hh⟩ := hh
    rw [EventGameForm.endState_cons]
    exact ih hh (parSampleInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hmv hI)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 2 is no later than a completed component-1 waypoint with no pending draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`: the source product state
* `x₁`, `e₁`, `y₁`, `a₁`, `x₁'`: the component-1 move data
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₁ none`
* `hI`: the sampling invariant at `src`

The result is `t₂ src.2.1 ≤ t₁ x₁'`. -/
theorem parTimeGuard_after₁_none_time (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩) (hsrc : src.1 = x₁)
    (hwp : G₁.wp e₁ y₁ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, src.2.1, .in₁ none)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) : t₂ src.2.1 ≤ t₁ x₁' := by
  obtain ⟨a, b, φ⟩ := src
  change a = x₁ at hsrc
  subst a
  have ht₁ : G₁.isTerminal x₁ = false := by
    obtain ⟨w, hw, h0⟩ := hmv₁.1
    exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
  rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    exact (he₁.land_time _ hmv₁ hwp).symm ▸ ((hI.2).2 (e₁, y₁) hmv₁.1).1
  · simp only at hφ
    subst φ
    have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hI.1 hpre
    have hb : t₂ b ≤ τ₁ y₁ := by
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
      · simp [ht₁] at ht₁'
      · exact hb.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)
    exact (he₁.land_time _ hmv₁ hwp).symm ▸ hb
  · simp only at hφ
    subst φ
    have hy := parSG_pre_pend₁_in₁_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    exact (he₁.land_time _ hmv₁ hwp).symm ▸ (hy.symm ▸ hI.2.2)
  · simp only at hφ
    subst φ
    exact (he₁.land_time _ hmv₁ hwp).symm ▸
      hI.2.1.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 1 is no later than a completed component-2 waypoint with no pending draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₂ none`
* `hI`: the sampling invariant at `src`

The result is `t₁ src.1 ≤ t₂ x₂'`. -/
theorem parTimeGuard_after₂_none_time (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩) (hsrc : src.2.1 = x₂)
    (hwp : G₂.wp e₂ y₂ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inr e₂, (src.1, y₂, .in₂ none)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) : t₁ src.1 ≤ t₂ x₂' := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  have ht₂ : G₂.isTerminal x₂ = false := by
    obtain ⟨w, hw, h0⟩ := hmv₂.1
    exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
  rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    exact (he₂.land_time _ hmv₂ hwp).symm ▸ ((hI.2).2 (e₂, y₂) hmv₂.1).1
  · simp only at hφ
    subst φ
    have hb : t₁ a ≤ τ₂ y₂ := by
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq ▸ he₂.not_past x₂ (e₂, y₂) hmv₂.1
      · exact hb.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
      · simp [ht₂] at ht₂'
    exact (he₂.land_time _ hmv₂ hwp).symm ▸ hb
  · simp only at hφ
    subst φ
    exact (he₂.land_time _ hmv₂ hwp).symm ▸
      hI.2.1.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
  · simp only at hφ
    subst φ
    have hy := parSG_pre_pend₂_in₂_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    exact (he₂.land_time _ hmv₂ hwp).symm ▸ (hy.symm ▸ hI.2.2)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 2 is no later than any completed component-1 waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`, `x₁`, `e₁`, `y₁`, `a₁`, `x₁'`, `q`: the move and optional stored draw
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₁ q`
* `hIpre`, `hIpost`: the sampling invariant before and after the move

The result is `t₂ src.2.1 ≤ t₁ x₁'`. -/
theorem parTimeGuard_after₁_le (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    {q : Option (S₂.E × X₂)}
    (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩) (hsrc : src.1 = x₁)
    (hwp : G₁.wp e₁ y₁ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, src.2.1, .in₁ q)))
    (hIpre : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src)
    (hIpost : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
      (x₁', src.2.1, ParPhase.after₁ q)) : t₂ src.2.1 ≤ t₁ x₁' := by
  cases q with
  | none => exact parTimeGuard_after₁_none_time G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁ hmv₁ hsrc hwp hpre hIpre
  | some q =>
    have ht := hIpost.2
    simp only [ParPhase.after₁, parTimeGuard] at ht
    exact ht.1

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 1 is no later than any completed component-2 waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`, `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`, `q`: the move and optional stored draw
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source is `x₂`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₂ q`
* `hIpre`, `hIpost`: the sampling invariant before and after the move

The result is `t₁ src.1 ≤ t₂ x₂'`. -/
theorem parTimeGuard_after₂_le (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {q : Option (S₁.E × X₁)}
    (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩) (hsrc : src.2.1 = x₂)
    (hwp : G₂.wp e₂ y₂ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inr e₂, (src.1, y₂, .in₂ q)))
    (hIpre : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src)
    (hIpost : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
      (src.1, x₂', ParPhase.after₂ q)) : t₁ src.1 ≤ t₂ x₂' := by
  cases q with
  | none => exact parTimeGuard_after₂_none_time G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂ hmv₂ hsrc hwp hpre hIpre
  | some q =>
    have ht := hIpost.2
    simp only [ParPhase.after₂, parTimeGuard] at ht
    exact ht.1

end Preservation

section Waypoint

variable {S : GameSig} {X K D : Type} [Zero K]

/-- **A history ending in one move decomposes into its prefix and that move.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Zero K]`: the zero used by histories
* `G`: the game form
* `x`: the start state
* `l`, `m`: the prefix and final move
* `hh`: the complete snoc history

The result is the prefix history, the final move's source, and its validity. -/
theorem parSG_isHistory_snoc (G : EventGameForm S X K D) {x : X}
    {l : List (Move S X)} {m : Move S X} (hh : G.IsHistory x (l ++ [m])) :
    G.IsHistory x l ∧ m.src = EventGameForm.endState x l ∧ G.IsMove m := by
  induction l generalizing x with
  | nil => simpa [EventGameForm.IsHistory, EventGameForm.endState] using hh
  | cons a l ih =>
    obtain ⟨hsrc, hmv, hh⟩ := hh
    obtain ⟨hl, hms, hm⟩ := ih hh
    exact ⟨⟨hsrc, hmv, hl⟩, by simpa [EventGameForm.endState_cons] using hms, hm⟩

omit [Zero K] in
/-- **The last waypoint after appending one move.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[LinearOrder K]`: the order of times
* `G`: the game form
* `t`: the time at each state
* `T`: the time bound
* `x₀`: the start state
* `l`, `m`: the prefix and final move

The result replaces the previous answer exactly when the new move is a waypoint in time. -/
theorem lastWaypointBy_snoc [LinearOrder K] (G : EventGameForm S X K D)
    (t : X → K) (T : K) (x₀ : X) (l : List (Move S X)) (m : Move S X) :
    G.lastWaypointBy t T x₀ (l ++ [m]) =
      if G.wp m.e m.y && decide (t m.dst ≤ T) then m.dst else G.lastWaypointBy t T x₀ l := by
  simp only [EventGameForm.lastWaypointBy, List.filter_append, List.filter_cons]
  split_ifs with hw <;> simp

omit [Zero K] in
/-- **Appending a block with exactly one waypoint updates the last waypoint.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[LinearOrder K]`: the order of times
* `G`: the game form
* `t`: the time at each state
* `T`: the time bound
* `x₀`: the start state
* `l`, `b`: the earlier history and appended block
* `m`: the unique waypoint of the block
* `hf`: the waypoint filter of `b` is exactly `[m]`

The result selects `m.dst` when it is in time and otherwise uses the earlier history. -/
theorem lastWaypointBy_append_of_filter [LinearOrder K] (G : EventGameForm S X K D)
    (t : X → K) (T : K) (x₀ : X) (l b : List (Move S X)) {m : Move S X}
    (hf : b.filter (fun n => G.wp n.e n.y) = [m]) :
    G.lastWaypointBy t T x₀ (l ++ b) =
      if decide (t m.dst ≤ T) then m.dst else G.lastWaypointBy t T x₀ l := by
  have hb : b.filter (fun n => G.wp n.e n.y && decide (t n.dst ≤ T)) =
      (b.filter fun n => G.wp n.e n.y).filter fun n => decide (t n.dst ≤ T) := by
    simp only [List.filter_filter, Bool.and_comm]
  unfold EventGameForm.lastWaypointBy
  rw [List.filter_append, hb, hf]
  by_cases ht : t m.dst ≤ T <;> simp [ht]

/-- **The component-1 projection preserves append.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `l`: the two product histories

The result is `parHist₁ (h ++ l) = parHist₁ h ++ parHist₁ l`. -/
theorem parHist₁_append {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h l : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parHist₁ (h ++ l) = parHist₁ h ++ parHist₁ l := by
  simp [parHist₁, List.filterMap_append]

/-- **The component-1 projection of a history extended by one product move.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the prefix history
* `m`: the final product move

The result appends `parMove₁ m`. -/
theorem parHist₁_snoc {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :
    parHist₁ (h ++ [m]) = parHist₁ h ++ (parMove₁ m).toList := by
  obtain ⟨src, e, y, a, dst⟩ := m
  cases e <;> cases a <;> simp [parHist₁, parMove₁, List.filterMap_append]
  cases dst.2.2 <;> rfl

/-- **The component-2 projection of a history extended by one product move.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the prefix history
* `m`: the final product move

The result appends `parMove₂ m`. -/
theorem parHist₂_snoc {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :
    parHist₂ (h ++ [m]) = parHist₂ h ++ (parMove₂ m).toList := by
  obtain ⟨src, e, y, a, dst⟩ := m
  cases e <;> cases a <;> simp [parHist₂, parMove₂, List.filterMap_append]

end Waypoint

end SafeAgents
