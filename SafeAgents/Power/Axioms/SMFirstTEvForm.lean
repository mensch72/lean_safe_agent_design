import SafeAgents.Power.Axioms.SMFirstTEvCore

/-!
# The third form per event meets the hypotheses of the core

The hypotheses of the analytic core per event (`FirstTEvHyp`,
`SafeAgents/Power/Axioms/SMFirstTEvCore.lean`) are met: the certainty equivalent per event
`evCE γ η` with `γ ∈ (0, 1)` and `η > 0` (the third form with `λ = 1 / η`, up to the factor `λ η`)
meets every field, for every coefficient `c₀ > 0` (`firstTEvHyp_evCE`). So `firstTEv_core` does
not hold emptily.

* **The weight of a joined list** (`evW_append`): `W(a ++ l) = W(a) + γ^(Σ d) W(l)`, with the
  total duration `Σ d` of `a`; with it (T3-w) compares two lists with a common pair after the
  same total duration through terms that do not contain the pair.
* **The shift** (`evW_shift`): a shift of every value by `c` multiplies `W` by `2^(−η c)`.
* **The continuity** (`evW_cont`): `W` is continuous in the values and the durations, entry by
  entry, by induction on the list.
-/

namespace SafeAgents
open Set Filter Topology

variable {γ η : ℝ}

/-- **The weight of a joined list**: `W(a ++ l) = W(a) + γ^(Σ d) W(l)` for `γ > 0`, with the
total duration `Σ d` of `a`.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ`: `0 < γ`
* `a`, `l`: the two lists

The result is that equation. -/
theorem evW_append (hγ : 0 < γ) (a l : List (ℝ × ℝ)) :
    evW γ η (a ++ l) = evW γ η a + γ ^ (a.map Prod.snd).sum * evW γ η l := by
  induction a with
  | nil => simp [evW_nil]
  | cons p a ih =>
    obtain ⟨z, d⟩ := p
    rw [List.cons_append, evW_cons, evW_cons, ih, List.map_cons, List.sum_cons,
      Real.rpow_add hγ]
    ring

/-- **The weight of a shifted list**: `W(ps + c) = 2^(−η c) W(ps)`.

* `γ`, `η`: the discount factor and the rate (implicit)
* `ps`: the list
* `c`: the shift

The result is that equation. -/
theorem evW_shift (ps : List (ℝ × ℝ)) (c : ℝ) :
    evW γ η (ps.map fun p => (p.1 + c, p.2)) = (2 : ℝ) ^ (-(η * c)) * evW γ η ps := by
  induction ps with
  | nil => simp [evW_nil]
  | cons p ps ih =>
    obtain ⟨z, d⟩ := p
    rw [List.map_cons, evW_cons, evW_cons, ih, mul_add, neg_add, Real.rpow_add two_pos]
    ring

/-- **The certainty equivalent decreases in the weight** for `η > 0`.

* `η`: the rate (implicit)
* `hη`: `0 < η`
* `w`, `w'`: the weights (implicit)
* `hw`, `hw'`: `0 < w`, `0 < w'`

The result is `g(w) < g(w') ↔ w' < w`. -/
theorem evG_lt_iff (hη : 0 < η) {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') :
    evG η w < evG η w' ↔ w' < w := by
  unfold evG
  rw [div_lt_div_iff_of_pos_right hη, neg_lt_neg_iff, Real.logb_lt_logb_iff one_lt_two hw' hw]

/-- **`W` is continuous in the values and the durations**, entry by entry.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ`: `0 < γ`
* `ps`: the list
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is the existence of `δ > 0` with `|W(qs) − W(ps)| < ε` for every list `qs` whose
values and durations are within `δ` of those of `ps`. -/
theorem evW_cont (hγ : 0 < γ) (ps : List (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ qs : List (ℝ × ℝ), NearList δ (ps.map Prod.fst) (qs.map Prod.fst) →
      NearList δ (ps.map Prod.snd) (qs.map Prod.snd) → |evW γ η qs - evW γ η ps| < ε := by
  induction ps generalizing ε with
  | nil =>
    refine ⟨1, one_pos, fun qs h₁ _ => ?_⟩
    cases qs with
    | nil => simpa [evW_nil] using hε
    | cons q qs => exact absurd h₁ (by simp [NearList])
  | cons p ps ih =>
    obtain ⟨z, d⟩ := p
    -- the step map `(z, d, w) ↦ [d] 2^(−η z) + γ^d w` is continuous
    have hγc : Continuous fun x : ℝ => γ ^ x :=
      continuous_const.rpow continuous_id fun _ => Or.inl hγ.ne'
    have hF : Continuous fun q : ℝ × ℝ × ℝ =>
        evBr γ q.2.1 * (2 : ℝ) ^ (-(η * q.1)) + γ ^ q.2.1 * q.2.2 := by
      unfold evBr
      refine ((((continuous_const.sub (hγc.comp continuous_snd.fst)).div_const _).mul
        (continuous_const.rpow (continuous_const.mul continuous_fst).neg
          fun _ => Or.inl two_ne_zero))).add ((hγc.comp continuous_snd.fst).mul
          continuous_snd.snd)
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := (z, d, evW γ η ps)))
      ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun qs hq₁ hq₂ => ?_⟩
    cases qs with
    | nil => exact absurd hq₁ (by simp [NearList])
    | cons q qs =>
      obtain ⟨z', d'⟩ := q
      simp only [NearList, List.map_cons, List.forall₂_cons] at hq₁ hq₂
      have hw := h₂ qs (hq₁.2.imp fun _ _ h => h.trans_le (min_le_right _ _))
        (hq₂.2.imp fun _ _ h => h.trans_le (min_le_right _ _))
      have hd := h₁ (x := (z', d', evW γ η qs)) (by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_lt ?_ (max_lt ?_ hw)
        · rw [abs_sub_comm]; exact hq₁.1.trans_le (min_le_left _ _)
        · rw [abs_sub_comm]; exact hq₂.1.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at hd
      rw [evW_cons, evW_cons]
      exact hd

/-- **The third form per event meets the hypotheses of the core**: `evCE γ η` with
`γ ∈ (0, 1)` and `η > 0` meets `FirstTEvHyp` for every `c₀ > 0`.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ0`, `hγ1`: `0 < γ`, `γ < 1`
* `hη`: `0 < η`
* `c₀`: the coefficient (implicit)
* `hc`: `0 < c₀`

The result is `FirstTEvHyp (evCE γ η) c₀`. -/
theorem firstTEvHyp_evCE (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) {c₀ : ℝ} (hc : 0 < c₀) :
    FirstTEvHyp (evCE γ η) c₀ := by
  have hpos : ∀ {ps}, EvValid ps → 0 < evW γ η ps := fun h => evW_pos hγ0 hγ1 h
  have hf : ∀ x, 0 < (2 : ℝ) ^ (-(η * x)) := fun x => Real.rpow_pos_of_pos two_pos _
  have hlt : ∀ {ps qs}, EvValid ps → EvValid qs →
      (evCE γ η ps < evCE γ η qs ↔ evW γ η qs < evW γ η ps) :=
    fun h h' => evG_lt_iff hη (hpos h) (hpos h')
  have hγd : ∀ d : ℝ, 0 < γ ^ d := fun d => Real.rpow_pos_of_pos hγ0 d
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the shift
    intro ps j hps _
    have e1 : evG η (evW γ η [(c₀ * Real.logb 2 j, 1)]) = c₀ * Real.logb 2 j := by
      rw [evW_cons, evW_nil, evBr_one hγ1.ne, Real.rpow_one, mul_zero, add_zero, one_mul,
        evG_rpow hη.ne']
    unfold evCE
    rw [evW_shift, evG_mul (hf _) (hpos hps), evG_rpow hη.ne', e1]
  · -- (T0-w)
    intro a b x _ _
    unfold evCE
    rw [evW_append hγ0, evW_append hγ0, evW_cons]
    simp [evBr]
  · -- the merge
    intro a b x d d' _ _ _ _
    unfold evCE
    simp only [evW_append hγ0, evW_cons, evBr_add hγ0 hγ1.ne, Real.rpow_add hγ0]
    congr 1
    ring
  · -- (T2-w), the order
    intro a b x y d hd h₁ h₂ hxy
    rw [hlt h₁ h₂, evW_append hγ0, evW_append hγ0, evW_cons, evW_cons]
    have : (2 : ℝ) ^ (-(η * y)) < (2 : ℝ) ^ (-(η * x)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (neg_lt_neg (mul_lt_mul_of_pos_left hxy hη))
    have hb := evBr_pos hγ0 hγ1 hd
    have h1 := mul_lt_mul_of_pos_left this hb
    have h2 := mul_lt_mul_of_pos_left (add_lt_add_right h1 (γ ^ d * evW γ η b))
      (hγd (a.map Prod.snd).sum)
    linarith
  · -- (T2-w), the continuity
    intro ps hps ε hε
    have hg : ContinuousAt (fun w => evG η w) (evW γ η ps) := by
      unfold evG
      exact ((Real.continuousAt_logb (hpos hps).ne').neg).div_const _
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 hg ε hε
    obtain ⟨δ, hδ, h⟩ := evW_cont (η := η) hγ0 ps hδ₁
    refine ⟨δ, hδ, fun qs _ hq₁ hq₂ => ?_⟩
    have := h₁ (x := evW γ η qs) (by rw [Real.dist_eq]; exact h qs hq₁ hq₂)
    rw [Real.dist_eq] at this
    unfold evCE
    exact this
  · -- (T3-w)
    intro a b a' b' z z' d hs h₁ h₂ h₃ h₄
    rw [hlt h₁ h₂, hlt h₃ h₄]
    simp only [evW_append hγ0, evW_cons, hs]
    constructor <;> intro h <;> linarith
  · -- (T5-w)
    intro ps qs z d h₁ h₂ h₃ h₄
    rw [hlt h₁ h₂, hlt h₃ h₄, evW_cons, evW_cons]
    constructor <;> intro h <;> nlinarith [hγd d]
  · -- (T6-w)
    intro zs x y d hxy hd h₁ h₂
    rw [hlt h₁ h₂, evW_cons, evW_cons, evW_cons, evW_cons]
    have hfx : (2 : ℝ) ^ (-(η * y)) < (2 : ℝ) ^ (-(η * x)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (neg_lt_neg (mul_lt_mul_of_pos_left hxy hη))
    have hb := evBr_pos hγ0 hγ1 hd
    have h1 : γ ^ d < 1 := Real.rpow_lt_one hγ0.le hγ1 hd
    nlinarith [mul_pos hb (sub_pos.2 hfx), mul_pos (mul_pos hb (sub_pos.2 hfx)) (sub_pos.2 h1)]

/-- **The hypotheses of the core are met by some function**: `evCE (1/2) 1` with `c₀ = 1`.

It has no parameters; the result is `∃ Φ c₀, FirstTEvHyp Φ c₀`. -/
theorem exists_firstTEvHyp : ∃ (Φ : List (ℝ × ℝ) → ℝ) (c₀ : ℝ), FirstTEvHyp Φ c₀ :=
  ⟨evCE (1 / 2) 1, 1, firstTEvHyp_evCE (by norm_num) (by norm_num) one_pos one_pos⟩

end SafeAgents
