import SafeAgents.Power.Axioms.SMFirstTEvCore

/-!
# The first theorem of the level T per event on the SemiMarkov domain, from a realisation

Step Y9 of `notes/phase-a-g-semimarkov.md`, Section 6: the per-event readings of the level T on
the SemiMarkov domain (`SMTPAtEv`) give the hypotheses of the analytic core `firstTEv_core`
(`SafeAgents/Power/Axioms/SMFirstTEvCore.lean`) once the domain realises every list of a play
with one counted human, together with its shifts by the values `c₀ ld j` of static components
(`SMEvRealisation`). Then T has the second or the third form of Proposition 5 per event, and the
third under (T4a) per event (`smTEv_forms_of_realisation`).

* **The lists of the plays** (`smTPAtEv_valid`): along a history of an admissible timed situation
  the time does not fall (`startSeq_timeMono`, from `EventGameForm.Timed`), so the event pairs of
  a play are a list of a play in the sense of `EvValid`: durations not negative, the last 1.
* **The realisation** (`SMEvRealisation`): for every list `ps` of a play and `j ≥ 1`, a static
  pair (`StaticPairSM`) with one counted human whose first component realises `ps`, whose
  static component realises `[(c₀ ld j, 1)]` and whose race product realises the shift of `ps`
  by `c₀ ld j`. (T8-S) turns it into the shift law of the core (`smFirstTEvHyp`).
* **The function of the pairs** (`smEvΦ`): the value of T at a realised list, which (T1-w)
  makes one function.

The hypotheses (T7-w) and (T8-SC) per event and the level P beyond the realisation are not used.
Whether the hypotheses of `SMFirstTheoremPOne` give `SMEvRealisation` is open: it needs a gadget
of the SemiMarkov domain with chains of events of prescribed durations and prescribed values of
the aggregate at every start state.
-/

namespace SafeAgents

/-! ### The lists of the plays -/

/-- **the time does not fall along a list of states**.

* `X`: the states (implicit)
* `t`: the time at the states
* `l`: the list of states

The result is the proposition that `t` does not fall from each state of `l` to the next. -/
def EvTimeMono {X : Type} (t : X → ℝ) : List X → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => t x ≤ t y ∧ EvTimeMono t (y :: l)

/-- **The event pairs of a list of states along which the time does not fall** are a list of a
play.

* `X`: the states (implicit)
* `v`, `t`: the value and the time at the states
* `l`: the list of states
* `hl`: `l ≠ []`
* `ht`: `EvTimeMono t l`

The result is `EvValid (eventPairs v t l)`. -/
theorem evValid_eventPairs {X : Type} (v t : X → ℝ) :
    ∀ l : List X, l ≠ [] → EvTimeMono t l → EvValid (eventPairs v t l)
  | [], h, _ => absurd rfl h
  | [x], _, _ => evValid_single (v x)
  | x :: y :: l, _, ht => by
    rw [eventPairs]
    exact evValid_cons (sub_nonneg.2 ht.1) (evValid_eventPairs v t (y :: l) (by simp) ht.2)

/-- **The time does not fall along the start states of a history** of a timed event game form:
a move that ends an event does not lower the time (`EventGameForm.Timed.time_le`), and a move
inside an event keeps it.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form (implicit)
* `fixed`, `t`, `τ`: the law of a fixed duration, the time and the event times (implicit)
* `hT`: `G.Timed fixed t τ`
* `x`: the start of the history
* `hist`: the history
* `hh`: `G.IsHistory x hist`

The result is `EvTimeMono t (G.startSeq x hist)`. -/
theorem startSeq_timeMono {S : GameSig} {X D : Type} {G : EventGameForm S X ℝ D}
    {fixed : ℝ → D} {t τ : X → ℝ} (hT : G.Timed fixed t τ) :
    ∀ (x : X) (hist : List (Move S X)), G.IsHistory x hist → EvTimeMono t (G.startSeq x hist)
  | x, [], _ => by simp [EventGameForm.startSeq, EvTimeMono]
  | x, m :: h, hh => by
    obtain ⟨hsrc, hm, hh'⟩ := hh
    have ih := startSeq_timeMono hT m.dst h hh'
    simp only [EventGameForm.startSeq] at ih ⊢
    cases hw : G.wp m.e m.y
    · have ht : t m.dst = t m.src := (hT.time m hm).2 hw
      simp only [List.filter_cons, hw, Bool.false_eq_true, ↓reduceIte]
      generalize (h.filter fun m => G.wp m.e m.y).map Move.dst = rest at ih ⊢
      rcases rest with _ | ⟨b, l⟩
      · simp [EvTimeMono]
      · simp only [EvTimeMono] at ih ⊢
        exact ⟨by rw [← hsrc, ← ht]; exact ih.1, ih.2⟩
    · simp only [List.filter_cons, hw, ↓reduceIte, List.map_cons]
      simp only [EvTimeMono]
      exact ⟨by rw [← hsrc]; exact hT.time_le hm hw, ih⟩

/-- **The event pairs of a realised play are a list of a play** (`EvValid`).

* `P`, `T`: the aggregate and the trajectory-specific object (implicit)
* `ps`: the pairs (implicit)
* `v`: the value of T (implicit)
* `h`: `SMTPAtEv P T ps v`

The result is `EvValid ps`. -/
theorem smTPAtEv_valid {P : PPObject ℝ} {T : TPObject ℝ} {ps : List (ℝ × ℝ)} {v : ℝ}
    (h : SMTPAtEv P T ps v) : EvValid ps := by
  obtain ⟨σ, x, hist, hA, -, -, hP, rfl, -⟩ := h
  exact evValid_eventPairs _ _ _ (by simp [EventGameForm.startSeq])
    (startSeq_timeMono hA.2 x hist hP.2.1)

/-- **A list of a play followed by a pair of duration 1 is a list of a play.**

* `ps`: the list (implicit)
* `h`: `EvValid ps`
* `y`: the value of the new last pair

The result is `EvValid (ps ++ [(y, 1)])`. -/
theorem EvValid.append_single {ps : List (ℝ × ℝ)} (h : EvValid ps) (y : ℝ) :
    EvValid (ps ++ [(y, 1)]) := by
  obtain ⟨qs, x, rfl, hq⟩ := h
  refine ⟨qs ++ [(x, 1)], y, rfl, fun p hp => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hq p hp
  · rw [List.mem_singleton.1 hp]; exact zero_le_one

/-! ### The realisation -/

/-- **a play that realises a list of pairs**: an admissible timed situation with unit weights
and counted humans, and a play from `x` with the event pairs `ps`.

* `P`: the aggregate object (level P)
* `σ`: the timed situation
* `x`: the start state
* `hist`: the history
* `ps`: the pairs (value of P, duration)

The result is that proposition. -/
def SMEvRealises (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (ps : List (ℝ × ℝ)) : Prop :=
  σ.Adm ∧ σ.Unit ∧ σ.humans ≠ [] ∧ σ.IsPlay x hist ∧
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = ps

/-- **A realising play gives a realised value of T.**

* `P`, `T`: the aggregate and the trajectory-specific object (implicit)
* `σ`, `x`, `hist`, `ps`: the situation, the start, the history and the pairs (implicit)
* `h`: `SMEvRealises P σ x hist ps`

The result is `SMTPAtEv P T ps (σ.tpv T x hist)`. -/
theorem SMEvRealises.tpAt {P : PPObject ℝ} {T : TPObject ℝ} {σ : TimedSit ℝ} {x : σ.X}
    {hist : List (Move σ.S σ.X)} {ps : List (ℝ × ℝ)} (h : SMEvRealises P σ x hist ps) :
    SMTPAtEv P T ps (σ.tpv T x hist) :=
  ⟨σ, x, hist, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩

/-- **The realisation per event with static components**: for some `c₀ > 0` (the coefficient of
the aggregate of one counted human in a static situation with `j` goals at its state), every list
of a play `ps` and every `j ≥ 1` have a static pair with one counted human, an admissible race
product with weak coverage at the start states of its plays and a play of it, such that the
first component realises `ps` along its part of the play, the static component realises
`[(c₀ ld j, 1)]` with the empty history, and the product realises the shift of `ps` by
`c₀ ld j`.

* `P`: the aggregate object (level P) over ℝ

The result is that proposition. -/
def SMEvRealisation (P : PPObject ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (ps : List (ℝ × ℝ)) (j : ℕ), EvValid ps → 1 ≤ j →
    ∃ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M)
      (x₁ : σ₁.X) (x₂ : σ₂.X) (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)),
      StaticPairSM σ₁ σ₂ μ κ x₁ x₂ ∧ σ₁.Unit ∧ σ₂.Unit ∧ σ₁.humans = [h] ∧
      WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
        ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) ∧
      (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist ∧
      SMEvRealises P σ₁ x₁ (parHist₁ hist) ps ∧
      SMEvRealises P σ₂ x₂ [] [(c₀ * Real.logb 2 j, 1)] ∧
      SMEvRealises P (σ₁.par σ₂ μ κ) (x₁, x₂, .fresh) hist
        (ps.map fun p => (p.1 + c₀ * Real.logb 2 j, p.2))

/-! ### The function of the pairs -/

open Classical in
/-- **the value of T at a list of pairs**: the value at a realisation if there is one, else 0.

* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T)
* `ps`: the pairs

The result is that real number. -/
noncomputable def smEvΦ (P : PPObject ℝ) (T : TPObject ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  if h : ∃ v, SMTPAtEv P T ps v then h.choose else 0

/-- **At a realised list `smEvΦ` is the value of T**, by (T1-w).

* `P`, `T`: the aggregate and the trajectory-specific object (implicit)
* `hT1`: (T1-w) per event
* `ps`, `v`: the pairs and the value (implicit)
* `h`: `SMTPAtEv P T ps v`

The result is `smEvΦ P T ps = v`. -/
theorem smEvΦ_eq {P : PPObject ℝ} {T : TPObject ℝ} (hT1 : AxiomT1wEv P T) {ps : List (ℝ × ℝ)}
    {v : ℝ} (h : SMTPAtEv P T ps v) : smEvΦ P T ps = v := by
  have hex : ∃ v, SMTPAtEv P T ps v := ⟨v, h⟩
  unfold smEvΦ
  split
  · rename_i hex'
    exact hT1 ps _ v hex'.choose_spec h
  · exact absurd hex ‹_›

/-- **Under the realisation every list of a play is realised with the value `smEvΦ`.**

* `P`, `T`: the aggregate and the trajectory-specific object (implicit)
* `hT1`: (T1-w) per event
* `hR`: the realisation
* `ps`: the pairs (implicit)
* `hps`: `EvValid ps`

The result is `SMTPAtEv P T ps (smEvΦ P T ps)`. -/
theorem smEvΦ_at {P : PPObject ℝ} {T : TPObject ℝ} (hT1 : AxiomT1wEv P T)
    (hR : SMEvRealisation P) {ps : List (ℝ × ℝ)} (hps : EvValid ps) :
    SMTPAtEv P T ps (smEvΦ P T ps) := by
  obtain ⟨c₀, -, hR⟩ := hR
  obtain ⟨σ₁, _, _, _, _, x₁, _, hist, -, -, -, -, -, -, h₁, -, -⟩ := hR ps 1 hps le_rfl
  have h := h₁.tpAt (T := T)
  rwa [smEvΦ_eq hT1 h]

/-- **The per-event readings and the realisation give the hypotheses of the core**, with the
coefficient `c₀` of the realisation.

* `P`, `T`: the aggregate and the trajectory-specific object (implicit)
* `hT1`, `hT0`, `hTM`, `hT2`, `hT3`, `hT5`, `hT6`: (T1-w), (T0-w), the merge, (T2-w), (T3-w),
  (T5-w) and (T6-w) per event
* `hT8`: (T8-S) per event
* `c₀`: the coefficient of the static components (implicit)
* `hc`: `0 < c₀`
* `hR`: the realisation with the coefficient `c₀`

The result is `FirstTEvHyp (smEvΦ P T) c₀`. -/
theorem smFirstTEvHyp {P : PPObject ℝ} {T : TPObject ℝ} (hT1 : AxiomT1wEv P T)
    (hT0 : AxiomT0wEv P T) (hTM : AxiomTMergeEv P T) (hT2 : AxiomT2wEv P T)
    (hT3 : AxiomT3wEv P T) (hT5 : AxiomT5wEv P T) (hT6 : AxiomT6wEv P T) (hT8 : AxiomT8SEv T)
    {c₀ : ℝ} (hc : 0 < c₀)
    (hR : ∀ (ps : List (ℝ × ℝ)) (j : ℕ), EvValid ps → 1 ≤ j →
      ∃ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M)
        (x₁ : σ₁.X) (x₂ : σ₂.X) (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)),
        StaticPairSM σ₁ σ₂ μ κ x₁ x₂ ∧ σ₁.Unit ∧ σ₂.Unit ∧ σ₁.humans = [h] ∧
        WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
          ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) ∧
        (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist ∧
        SMEvRealises P σ₁ x₁ (parHist₁ hist) ps ∧
        SMEvRealises P σ₂ x₂ [] [(c₀ * Real.logb 2 j, 1)] ∧
        SMEvRealises P (σ₁.par σ₂ μ κ) (x₁, x₂, .fresh) hist
          (ps.map fun p => (p.1 + c₀ * Real.logb 2 j, p.2))) :
    FirstTEvHyp (smEvΦ P T) c₀ := by
  have hA : ∀ {ps : List (ℝ × ℝ)}, EvValid ps → SMTPAtEv P T ps (smEvΦ P T ps) :=
    fun hps => smEvΦ_at hT1 ⟨c₀, hc, hR⟩ hps
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-! ### The forms -/

/-- **The forms per event from the realisation**: under Q1, (T1-w), (T0-w), the merge, (T2-w),
(T3-w), (T5-w), (T6-w), (T8-S) per event and the realisation, T has the second or the third form
of Proposition 5 per event, and the third under (T4a) per event.

* `hQ1`: the named hypothesis Q1 for sequences
* `P`, `T`: the aggregate and the trajectory-specific object over ℝ (implicit)
* `hT1`, `hT0`, `hTM`, `hT2`, `hT3`, `hT5`, `hT6`: (T1-w), (T0-w), the merge, (T2-w), (T3-w),
  (T5-w) and (T6-w) per event
* `hT8`: (T8-S) per event
* `hR`: the realisation `SMEvRealisation P`

The result is `(SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧
(AxiomT4aEv P T → SMTPThirdFormEv P T)`. -/
theorem smTEv_forms_of_realisation (hQ1 : QuasiArithRepSeq) {P : PPObject ℝ} {T : TPObject ℝ}
    (hT1 : AxiomT1wEv P T) (hT0 : AxiomT0wEv P T) (hTM : AxiomTMergeEv P T)
    (hT2 : AxiomT2wEv P T) (hT3 : AxiomT3wEv P T) (hT5 : AxiomT5wEv P T) (hT6 : AxiomT6wEv P T)
    (hT8 : AxiomT8SEv T) (hR : SMEvRealisation P) :
    (SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧ (AxiomT4aEv P T → SMTPThirdFormEv P T) := by
  obtain ⟨c₀, hc, hR'⟩ := hR
  have H := smFirstTEvHyp hT1 hT0 hTM hT2 hT3 hT5 hT6 hT8 hc hR'
  have hA : ∀ {ps : List (ℝ × ℝ)}, EvValid ps → SMTPAtEv P T ps (smEvΦ P T ps) :=
    fun hps => smEvΦ_at hT1 ⟨c₀, hc, hR'⟩ hps
  -- the value of T at a realised list is the core's form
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
