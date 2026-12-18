import SafeAgents.Power.Axioms.SMFirstTEv

/-!
# The realisation per event with the race products read at their fresh pairs of start states

A repair of the realisation per event `SMEvRealisation`
(`SafeAgents/Power/Axioms/SMFirstTEv.lean`). There the race product `σ₁.par σ₂ μ κ` must realise
the shifted list as an admissible situation, with weak coverage at every state of the phases
`fresh`, `pend₁` and `pend₂` (`parStart`). A state `(x₁, x₂, pend₁ p)` with a draw `p` that `x₁`
does not charge has no move when the second component is static, so weak coverage there asks
`x₁` to lie in a target of the counted human; a start state where no target holds then charges
every draw, also a draw whose event time lies before its own time, which an admissible model
excludes. The realisation is false for this reason (`not_smEvRealisationClaim`,
`Trial/Power/SMFirstTEv.lean`).

Here the race product is read with the fresh pairs of start states (`TimedSit.parFresh`), as for
the static multiples (`SMIPC01.raceFresh`); its values of P and T are those of `σ₁.par σ₂ μ κ`,
since neither depends on the start states, so (T8-S) applies unchanged.

* `SMEvRealisationFresh`: the realisation with `TimedSit.parFresh` in the last clause.
* `smFirstTEvHypFresh`, `smTEv_forms_of_realisationFresh`: the hypotheses of the core and the
  forms per event, as `smFirstTEvHyp` and `smTEv_forms_of_realisation`.
-/

namespace SafeAgents

/-- **the race product read with the fresh pairs of start states**: `σ₁.par σ₂ μ κ` with
`parFreshStart σ₁.start σ₂.start` in place of `parStart`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `σ₁`, `σ₂`: the two timed situations
* `μ`, `κ`: the matching of movers and its way back

The result is the timed situation. -/
@[reducible] def TimedSit.parFresh {K : Type} [Field K] [LinearOrder K] (σ₁ σ₂ : TimedSit K)
    (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) : TimedSit K :=
  { σ₁.par σ₂ μ κ with start := parFreshStart σ₁.start σ₂.start }

/-- **The realisation per event with the race products read at their fresh pairs of start
states**: as `SMEvRealisation`, with `TimedSit.parFresh` in place of `σ₁.par σ₂ μ κ` in the
realisation of the shifted list.

* `P`: the aggregate object (level P) over ℝ

The result is that proposition. -/
def SMEvRealisationFresh (P : PPObject ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (ps : List (ℝ × ℝ)) (j : ℕ), EvValid ps → 1 ≤ j →
    ∃ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M)
      (x₁ : σ₁.X) (x₂ : σ₂.X) (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)),
      StaticPairSM σ₁ σ₂ μ κ x₁ x₂ ∧ σ₁.Unit ∧ σ₂.Unit ∧ σ₁.humans = [h] ∧
      WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
        ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) ∧
      (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist ∧
      SMEvRealises P σ₁ x₁ (parHist₁ hist) ps ∧
      SMEvRealises P σ₂ x₂ [] [(c₀ * Real.logb 2 j, 1)] ∧
      SMEvRealises P (σ₁.parFresh σ₂ μ κ) (x₁, x₂, .fresh) hist
        (ps.map fun p => (p.1 + c₀ * Real.logb 2 j, p.2))

/-- **Under the fresh realisation every list of a play is realised with the value `smEvΦ`.**

* `P`, `T`: the aggregate and the trajectory-specific object (implicit)
* `hT1`: (T1-w) per event
* `hR`: the fresh realisation
* `ps`: the pairs (implicit)
* `hps`: `EvValid ps`

The result is `SMTPAtEv P T ps (smEvΦ P T ps)`. -/
theorem smEvΦ_at_fresh {P : PPObject ℝ} {T : TPObject ℝ} (hT1 : AxiomT1wEv P T)
    (hR : SMEvRealisationFresh P) {ps : List (ℝ × ℝ)} (hps : EvValid ps) :
    SMTPAtEv P T ps (smEvΦ P T ps) := by
  obtain ⟨c₀, -, hR⟩ := hR
  obtain ⟨σ₁, _, _, _, _, x₁, _, hist, -, -, -, -, -, -, h₁, -, -⟩ := hR ps 1 hps le_rfl
  have h := h₁.tpAt (T := T)
  rwa [smEvΦ_eq hT1 h]

/-- **The per-event readings and the fresh realisation give the hypotheses of the core**, with
the coefficient `c₀` of the realisation (`smFirstTEvHyp` with `TimedSit.parFresh`).

* `P`, `T`: the aggregate and the trajectory-specific object (implicit)
* `hT1`, `hT0`, `hTM`, `hT2`, `hT3`, `hT5`, `hT6`: (T1-w), (T0-w), the merge, (T2-w), (T3-w),
  (T5-w) and (T6-w) per event
* `hT8`: (T8-S) per event
* `hR`: the fresh realisation

The result is the existence of `c₀` with `FirstTEvHyp (smEvΦ P T) c₀`. -/
theorem smFirstTEvHypFresh {P : PPObject ℝ} {T : TPObject ℝ} (hT1 : AxiomT1wEv P T)
    (hT0 : AxiomT0wEv P T) (hTM : AxiomTMergeEv P T) (hT2 : AxiomT2wEv P T)
    (hT3 : AxiomT3wEv P T) (hT5 : AxiomT5wEv P T) (hT6 : AxiomT6wEv P T) (hT8 : AxiomT8SEv T)
    (hR : SMEvRealisationFresh P) : ∃ c₀ : ℝ, FirstTEvHyp (smEvΦ P T) c₀ := by
  have hA : ∀ {ps : List (ℝ × ℝ)}, EvValid ps → SMTPAtEv P T ps (smEvΦ P T ps) :=
    fun hps => smEvΦ_at_fresh hT1 hR hps
  obtain ⟨c₀, hc, hR⟩ := hR
  refine ⟨c₀, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ps j hps hj
    obtain ⟨σ₁, σ₂, μ, κ, h, x₁, x₂, hist, hst, hU₁, hU₂, hh, hW, hP, r₁, r₂, r⟩ :=
      hR ps j hps hj
    rw [smEvΦ_eq hT1 r.tpAt, smEvΦ_eq hT1 r₁.tpAt, smEvΦ_eq hT1 r₂.tpAt]
    exact hT8 σ₁ σ₂ μ κ h x₁ x₂ hist hst hU₁ hU₂ hh hW hP
  · intro a b x h₁ h₂
    exact hT0 a b x _ _ (hA h₁) (hA h₂)
  · intro a b x d d' hd hd' h₁ h₂
    exact hTM a b x d d' _ _ hd hd' (hA h₁) (hA h₂)
  · intro a b x y d hd h₁ h₂ hxy
    exact hT2.1 a b x y d _ _ hd (hA h₁) (hA h₂) hxy
  · intro ps hps ε hε
    obtain ⟨δ, hδ, h⟩ := hT2.2 ps _ (hA hps) ε hε
    exact ⟨δ, hδ, fun qs hqs h₁ h₂ => h qs _ (hA hqs) h₁ h₂⟩
  · intro a b a' b' z z' d hs h₁ h₂ h₃ h₄
    exact hT3 a b a' b' z z' d _ _ _ _ hs (hA h₁) (hA h₂) (hA h₃) (hA h₄)
  · intro ps qs z d h₁ h₂ h₃ h₄
    exact hT5 ps qs z d _ _ _ _ (hA h₁) (hA h₂) (hA h₃) (hA h₄)
  · intro zs x y d hxy hd h₁ h₂
    exact hT6 zs x y d _ _ hxy hd (hA h₁) (hA h₂)

/-- **The forms per event from the fresh realisation**: under Q1, (T1-w), (T0-w), the merge,
(T2-w), (T3-w), (T5-w), (T6-w), (T8-S) per event and the fresh realisation, T has the second or
the third form of Proposition 5 per event, and the third under (T4a) per event
(`smTEv_forms_of_realisation` with `smFirstTEvHypFresh`).

* `hQ1`: the named hypothesis Q1 for sequences
* `P`, `T`: the aggregate and the trajectory-specific object over ℝ (implicit)
* `hT1`, `hT0`, `hTM`, `hT2`, `hT3`, `hT5`, `hT6`: (T1-w), (T0-w), the merge, (T2-w), (T3-w),
  (T5-w) and (T6-w) per event
* `hT8`: (T8-S) per event
* `hR`: the fresh realisation `SMEvRealisationFresh P`

The result is `(SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧
(AxiomT4aEv P T → SMTPThirdFormEv P T)`. -/
theorem smTEv_forms_of_realisationFresh (hQ1 : QuasiArithRepSeq) {P : PPObject ℝ}
    {T : TPObject ℝ} (hT1 : AxiomT1wEv P T) (hT0 : AxiomT0wEv P T) (hTM : AxiomTMergeEv P T)
    (hT2 : AxiomT2wEv P T) (hT3 : AxiomT3wEv P T) (hT5 : AxiomT5wEv P T) (hT6 : AxiomT6wEv P T)
    (hT8 : AxiomT8SEv T) (hR : SMEvRealisationFresh P) :
    (SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧ (AxiomT4aEv P T → SMTPThirdFormEv P T) := by
  obtain ⟨c₀, H⟩ := smFirstTEvHypFresh hT1 hT0 hTM hT2 hT3 hT5 hT6 hT8 hR
  have hA : ∀ {ps : List (ℝ × ℝ)}, EvValid ps → SMTPAtEv P T ps (smEvΦ P T ps) :=
    fun hps => smEvΦ_at_fresh hT1 hR hps
  have hv : ∀ {s γ η : ℝ}, (∀ ps, EvValid ps → smEvΦ P T ps = s * evCE γ η ps) →
      ∀ (ps : List (ℝ × ℝ)) (v : ℝ), SMTPAtEv P T ps v → v = s * evCE γ η ps :=
    fun hF ps v h => by rw [← smEvΦ_eq hT1 h, hF ps (smTPAtEv_valid h)]
  have third : ∀ {s γ η : ℝ}, 0 < s → 0 < γ → γ < 1 → 0 < η →
      (∀ ps, EvValid ps → smEvΦ P T ps = s * evCE γ η ps) → SMTPThirdFormEv P T :=
    fun {s γ η} hs hγ0 hγ1 hη hF => ⟨s / η, γ, η, div_pos hs hη, hγ0, hγ1, hη, fun ps v h => by
      rw [hv hF ps v h, evCE, evG, evW]
      field_simp⟩
  refine ⟨?_, fun hT4 => ?_⟩
  · obtain ⟨s, γ, η, hs, hγ0, hγ1, hη, hF⟩ := firstTEv_core H hQ1
    rcases lt_or_gt_of_ne hη with hneg | hpos
    · refine Or.inl ⟨s / -η, γ, η, div_pos hs (neg_pos.2 hneg), hγ0, hγ1, hneg,
        fun ps v h => ?_⟩
      rw [hv hF ps v h, evCE, evG, evW]
      field_simp
    · exact Or.inr (third hs hγ0 hγ1 hpos hF)
  · have hT4' : ∀ ps, EvValid ps → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ y : ℝ, B < y →
        |smEvΦ P T (ps ++ [(y, 1)]) - smEvΦ P T ps| < ε := by
      intro ps hps ε hε
      obtain ⟨B, hB⟩ := hT4 ps _ (hA hps) ε hε
      exact ⟨B, fun y hy => hB y _ (hA (hps.append_single y)) hy⟩
    obtain ⟨s, γ, η, hs, hγ0, hγ1, hη, hF⟩ := firstTEv_core_T4a H hQ1 hT4'
    exact third hs hγ0 hγ1 hη hF

end SafeAgents
