import Trial.Power.RefineTimeSpread
import Trial.Power.LackHarmonic
import Trial.Power.PoissonEvents

/-!
# Long-term power if events come as in a Poisson process

`RefineTimeMean.lean` shows that the formula with the mean count at every moment (`rateL`) finds at
least as much long-term power as the mean over all models that record the events.
`RefineTimeSpread.lean` bounds the difference for a given number of events in every stay. Here the
numbers may be random, too. All that is asked of the events of a stay is `ComesRegularly`: the mean
of one over the number of the events that are still to come, counted from 1, is at most one over its
mean. This holds for the Poisson process and for a given number of independent times
(`PoissonEvents.lean`). Nothing is asked of the events of different stays together. The exponents
have to satisfy `ξ ≤ ζ` and `η ≤ ζ`.

* **`rateL_le_mean_regular`**: let every stay be at least `ℓ₀` and at most `ℓ'` long, and let at
  least the count `R` lie beyond every stay. Then the formula is above the mean by at most
  `(1/ζ) log₂(1 + 1/(λ ℓ₀) + 2/R) + 2 ω_H ℓ'/ln 2` bits.
* **`rateL_le_mean_always`**: so it is never above the mean by more than
  `(1/ζ) log₂(3 + 1/(λ ℓ₀)) + 2 ω_H ℓ'/ln 2` bits.
* **`rateL_le_mean_share`**: if the events of every stay are at most the share `δ < 1` of what lies
  ahead, the first part is at most `(1/ζ) log₂(1 + (1 + δ)/((1 − δ) λ ℓ₀))` bits, so it falls like
  `1/λ`.

The reason: the mean lack of power is at most the lack of power of the harmonic means of the counts
(`mean_lowWeight_le_harmonic`), and one over a count is convex. So for the mean of one over the
whole count it is enough to know each stay by itself (`mean_inv_left_le`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

namespace Hierarchy

variable {H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar}

/-- A count does not fall if no stay counts less.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `u`, `u'`, `h`: values of the stays; where one can stay, the second is not less than the first
  (the first two implicit)
* `W`, `W'`, `hW`: counts at the edge, where the second are not less than the first (the first two
  implicit)
* `k`: the player
* `s`: the situation

The result is an inequality. -/
theorem stayCount_mono (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) {u u' : (i : ι) → St i → ℝ}
    (h : ∀ i x, (Hy.model i).terminal x = false → u i x ≤ u' i x) {W W' : H → Sit ι St → ℝ}
    (hW : ∀ k s, W k s ≤ W' k s) (k : H) (s : Sit ι St) :
    Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W k s ≤
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u' W' k s :=
  (ae_stayCount_mono (μ := Measure.dirac ()) (u := fun _ => u) (u' := fun _ => u') hl hs hu
    (fun i x hx => Eventually.of_forall fun _ => h i x hx) hW k s).exists.choose_spec

/-- **The square of a count over another count is convex**, in the form of a tangent.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `u`, `v`, `hv`: two ways to value the stays, the second one positive (the first two implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `c`: any number
* `h`: the player
* `s`: the situation

The result is an inequality. -/
theorem tangent_le_stayCount (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    {u v : (i : ι) → St i → ℝ} (hv : ∀ i x, 0 < v i x) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) (c : ℝ) (h : H) (s : Sit ι St) :
    2 * c * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h s -
        c ^ 2 * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) v W h s ≤
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => u i x ^ 2 * (v i x)⁻¹) W h
        s := by
  have e : 2 * c * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h s -
      c ^ 2 * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) v W h s =
        Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
          (fun i x => 2 * c * u i x + -c ^ 2 * v i x)
          (fun h s => 2 * c * W h s + -c ^ 2 * W h s) h s := by
    rw [stayCount_add hl]
    simp only [stayCount_smul]
    ring
  rw [e]
  refine stayCount_mono hl hs hu (fun i x _ => ?_) (fun h s => ?_) h s
  · have h1 : 0 ≤ (u i x - c * v i x) ^ 2 * (v i x)⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_pos.2 (hv i x)).le
    have h2 : (u i x - c * v i x) ^ 2 * (v i x)⁻¹ =
        u i x ^ 2 * (v i x)⁻¹ - (2 * c * u i x + -c ^ 2 * v i x) := by
      have := (hv i x).ne'
      field_simp
      ring
    linarith
  · have h1 := mul_nonneg (hW h s) (sq_nonneg (1 - c))
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : (i : ι) → St i → Ω → ℕ} {τ : (i : ι) → St i → ℕ → Ω → ℝ} {ℓ : (i : ι) → St i → ℝ} {lam : ℝ}

/-- **The mean of one over what lies ahead**, if the events of every stay come regularly enough.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `ℓ`, `ℓ₀`, `hpos`, `hmin`: the lengths of the stays, at least `ℓ₀`, which is positive (the first
  two implicit)
* `lam`, `hlam`: the rate, positive (the first one implicit)
* `n`, `τ`, `hr`: the numbers and the times of the events, which come regularly enough (the first
  two implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `h`: the player
* `σ`, `hσ`: a time of the stay (the first one implicit)
* `R`, `hR`, `hrest`: at least the count `R`, positive, lies ahead at this time on the mean (the
  first one implicit)

The result has two parts: one over the count has a mean, and the inequality. -/
theorem mean_inv_left_le (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) {ℓ₀ : ℝ} (hpos : 0 < ℓ₀)
    (hmin : ∀ i x, (Hy.model i).terminal x = false → ℓ₀ ≤ ℓ i x) (hlam : 0 < lam)
    (hr : ∀ i x, ComesRegularly μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) (h : H) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (ℓ i x)) {R : ℝ} (hR : 0 < R)
    (hrest : R ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + lam * ℓ i x) W h
      (⟨i, x⟩ :: up) - lam * σ) :
    Integrable (fun ω => (Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
      (fun i x => 1 + (n i x ω : ℝ)) W h (⟨i, x⟩ :: up) -
        ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0)⁻¹) μ ∧
    ∫ ω, (Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + (n i x ω : ℝ)) W h
      (⟨i, x⟩ :: up) - ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0)⁻¹ ∂μ ≤
        (1 + 1 / (lam * ℓ₀) + 2 / R) * (Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
          (fun i x => 1 + lam * ℓ i x) W h (⟨i, x⟩ :: up) - lam * σ)⁻¹ := by
  -- one over a number of events
  have hinv : ∀ {B : Ω → ℕ}, Measurable B → Integrable (fun ω => (1 + (B ω : ℝ))⁻¹) μ ∧
      ∫ ω, (1 + (B ω : ℝ))⁻¹ ∂μ ≤ 1 := fun {B} hB => by
    have h1 : ∀ ω, (1 + (B ω : ℝ))⁻¹ ≤ 1 := fun ω =>
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h2 : Integrable (fun ω => (1 + (B ω : ℝ))⁻¹) μ :=
      Integrable.of_bound (measurable_const.add ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp
        hB)).inv.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact h1 ω)
    refine ⟨h2, (integral_mono h2 (integrable_const 1) h1).trans_eq ?_⟩
    rw [integral_const, probReal_univ, one_smul]
  have hterm : ∀ y, 0 ≤ (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) h x y :=
    fun y => mul_nonneg
      (Real.rpow_nonneg (div_nonneg (WayModel.wayW_pos (hs.model i) h y).le hu.hp.le) _)
      (Real.rpow_nonneg (Meas.expect_nonneg ((hs.model i).aim_sub h x y).1
        fun d _ => (expFactor_pos _ d).le) _)
  set B : Ω → ℕ := fun ω => eventsAfter (n i x ω) (fun k => τ i x k ω) σ with hBdef
  have hBm : Measurable B := measurable_eventsAfter (hr i x).number (hr i x).time σ
  obtain ⟨hI1, hI2⟩ := hinv hBm
  set a := lam * (ℓ i x - σ) with ha
  have ha0 : 0 ≤ a := mul_nonneg hlam.le (sub_nonneg.2 hσ.2)
  have hI3 : a * ∫ ω, (1 + (B ω : ℝ))⁻¹ ∂μ ≤ 1 := (hr i x).inv σ hσ
  -- the counts after the stay
  set u₀ : (i : ι) → St i → ℝ := fun i x => 1 + lam * ℓ i x with hu0
  set v : Ω → (i : ι) → St i → ℝ := fun ω i x => 1 + (n i x ω : ℝ) with hv
  have hvpos : ∀ ω i x, 0 < v ω i x := fun ω i x => by positivity
  set T := fun y => (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) h x y with hT
  set c₀ := 1 + 1 / (lam * ℓ₀) with hc0
  have hq : 0 < lam * ℓ₀ := mul_pos hlam hpos
  have hc1 : 1 ≤ c₀ := le_add_of_nonneg_right (one_div_pos.2 hq).le
  set M := Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u₀ W h (⟨i, x⟩ :: up) - lam * σ with hM
  have hM0 : 0 < M := hR.trans_le hrest
  have eM : M = 1 + a + ∑ y ∈ (Hy.model i).ways h x, T y *
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u₀ W h ((⟨i, y.2⟩ : Σ i, St i) :: up) := by
    rw [hM, stayCount_move hl _ _ _ _ _ _ hh hx, hu0, ha]
    ring
  set V : Ω → ℝ := fun ω => Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (v ω) W h
    (⟨i, x⟩ :: up) - ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0 with hVdef
  have eV : ∀ ω, V ω = 1 + (B ω : ℝ) + ∑ y ∈ (Hy.model i).ways h x, T y *
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (v ω) W h ((⟨i, y.2⟩ : Σ i, St i) :: up) :=
    fun ω => by
      have h1 : (B ω : ℝ) = (n i x ω : ℝ) -
          ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0 := by
        have h2 : (n i x ω : ℝ) = ∑ _k ∈ Finset.range (n i x ω), (1 : ℝ) := by simp
        rw [h2, ← Finset.sum_sub_distrib, hBdef]
        simp only [eventsAfter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h3 : τ i x k ω ≤ σ
        · simp [h3]
        · simp [h3, not_le.1 h3]
      show Hy.stayCount _ _ _ (v ω) W h (⟨i, x⟩ :: up) - _ = _
      rw [stayCount_move hl _ _ _ _ _ _ hh hx, h1]
      ring
  have hnext : ∀ ω y, 0 ≤ T y * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (v ω) W h
      ((⟨i, y.2⟩ : Σ i, St i) :: up) := fun ω y => mul_nonneg (hterm y)
    ((le_stayCount hl hs hu (fun i x => (hvpos ω i x).le) hW h).1 _)
  have hV1 : ∀ ω, 1 ≤ V ω := fun ω => by
    rw [eV ω]
    have h1 := Finset.sum_nonneg fun y (_ : y ∈ (Hy.model i).ways h x) => hnext ω y
    have h2 : (0 : ℝ) ≤ B ω := Nat.cast_nonneg _
    linarith
  -- values of the stays whose count bounds the square of the mean count over the count of a draw
  set w : Ω → (i : ι) → St i → ℝ := fun ω i x => u₀ i x ^ 2 * (v ω i x)⁻¹ with hw
  have hstay := fun s' => integral_stayCount hl (termReal m.ζ) m.p₀ (expFactor m.ωH) W h (μ := μ)
    (u := w) (fun i x => (hinv (hr i x).number).1.const_mul _) s'
  have hw1 : ∀ i' x', (Hy.model i').terminal x' = false →
      ∫ ω, w ω i' x' ∂μ ≤ c₀ * u₀ i' x' := fun i' x' hx' => by
    have hb : lam * ℓ₀ ≤ lam * ℓ i' x' := mul_le_mul_of_nonneg_left (hmin i' x' hx') hlam.le
    have hb0 : 0 < lam * ℓ i' x' := hq.trans_le hb
    have h1 := (hr i' x').inv 0 ⟨le_rfl, (hpos.trans_le (hmin i' x' hx')).le⟩
    rw [sub_zero] at h1
    have h2 := (hinv (hr i' x').number).1
    have h4 : ∫ ω, (1 + (n i' x' ω : ℝ))⁻¹ ∂μ ≤
        ∫ ω, (1 + (eventsAfter (n i' x' ω) (fun k => τ i' x' k ω) 0 : ℝ))⁻¹ ∂μ :=
      integral_mono h2 (hinv (measurable_eventsAfter (hr i' x').number (hr i' x').time 0)).1
        fun ω => inv_anti₀ (by positivity)
          (add_le_add le_rfl (Nat.cast_le.2 (eventsAfter_le _ _ _)))
    have h5 : ∫ ω, (1 + (n i' x' ω : ℝ))⁻¹ ∂μ ≤ 1 / (lam * ℓ i' x') := by
      rw [le_div_iff₀ hb0, mul_comm]
      exact (mul_le_mul_of_nonneg_left h4 hb0.le).trans h1
    calc ∫ ω, w ω i' x' ∂μ = (1 + lam * ℓ i' x') ^ 2 * ∫ ω, (1 + (n i' x' ω : ℝ))⁻¹ ∂μ :=
          integral_const_mul _ _
      _ ≤ (1 + lam * ℓ i' x') ^ 2 * (1 / (lam * ℓ i' x')) :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = (1 + 1 / (lam * ℓ i' x')) * (1 + lam * ℓ i' x') := by
          generalize lam * ℓ i' x' = b at hb0
          field_simp
          ring
      _ ≤ c₀ * (1 + lam * ℓ i' x') :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl (one_div_le_one_div_of_le hq hb))
            (add_pos one_pos hb0).le
  have hafter : ∀ s', ∫ ω, Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (w ω) W h s' ∂μ ≤
      c₀ * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u₀ W h s' := fun s' => by
    rw [(hstay s').2, ← stayCount_smul]
    exact stayCount_mono hl hs hu hw1 (fun k s => le_mul_of_one_le_left (hW k s) hc1) h s'
  -- the bound for one draw
  have hpoint : ∀ ω, M ^ 2 * (V ω)⁻¹ ≤ (1 + a) ^ 2 * (1 + (B ω : ℝ))⁻¹ +
      ∑ y ∈ (Hy.model i).ways h x, T y * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (w ω) W h
        ((⟨i, y.2⟩ : Σ i, St i) :: up) := fun ω => by
    have hV0 := one_pos.trans_le (hV1 ω)
    have hB0 : (0 : ℝ) < 1 + B ω := by positivity
    set c := M * (V ω)⁻¹ with hc
    have h1 : M ^ 2 * (V ω)⁻¹ = 2 * c * M - c ^ 2 * V ω := by
      have h0 : c * V ω = M := by rw [hc, mul_assoc, inv_mul_cancel₀ hV0.ne', mul_one]
      rw [sq c, mul_assoc c c, h0, hc]
      ring
    have h2 : 2 * c * (1 + a) - c ^ 2 * (1 + B ω) ≤ (1 + a) ^ 2 * (1 + (B ω : ℝ))⁻¹ := by
      have h3 : 0 ≤ ((1 + a) - c * (1 + B ω)) ^ 2 * (1 + (B ω : ℝ))⁻¹ :=
        mul_nonneg (sq_nonneg _) (inv_pos.2 hB0).le
      have h4 : ((1 + a) - c * (1 + B ω)) ^ 2 * (1 + (B ω : ℝ))⁻¹ =
          (1 + a) ^ 2 * (1 + (B ω : ℝ))⁻¹ - (2 * c * (1 + a) - c ^ 2 * (1 + B ω)) := by
        have := hB0.ne'
        field_simp
        ring
      linarith
    have h5 := Finset.sum_le_sum fun y (_ : y ∈ (Hy.model i).ways h x) =>
      mul_le_mul_of_nonneg_left (tangent_le_stayCount (u := u₀) hl hs hu (hvpos ω) hW c h
        ((⟨i, y.2⟩ : Σ i, St i) :: up)) (hterm y)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (2 * c),
      mul_left_comm _ (c ^ 2)] at h5
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h5
    rw [h1, eM, eV ω]
    linarith
  -- the mean
  have hVm : Measurable V := (measurable_stayCount hl _ _ _ (fun i x => measurable_const.add
    ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp (hr i x).number)) W h _).sub
      (measurable_sum_events (hr i x).number fun k => Measurable.ite
        (measurableSet_le ((hr i x).time k) measurable_const) measurable_const measurable_const)
  have hVi : Integrable (fun ω => (V ω)⁻¹) μ :=
    Integrable.of_bound hVm.inv.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (inv_pos.2 (one_pos.trans_le (hV1 ω))).le]
      exact inv_le_one_of_one_le₀ (hV1 ω))
  refine ⟨hVi, ?_⟩
  have hsum : Integrable (fun ω => ∑ y ∈ (Hy.model i).ways h x, T y *
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (w ω) W h
        ((⟨i, y.2⟩ : Σ i, St i) :: up)) μ :=
    integrable_finsetSum _ fun y _ => (hstay _).1.const_mul _
  have h6 := integral_mono (hVi.const_mul (M ^ 2)) ((hI1.const_mul ((1 + a) ^ 2)).add hsum) hpoint
  have h6' : M ^ 2 * ∫ ω, (V ω)⁻¹ ∂μ ≤ (1 + a) ^ 2 * ∫ ω, (1 + (B ω : ℝ))⁻¹ ∂μ +
      ∑ y ∈ (Hy.model i).ways h x, T y * ∫ ω, Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
        (w ω) W h ((⟨i, y.2⟩ : Σ i, St i) :: up) ∂μ := by
    rw [integral_const_mul] at h6
    refine h6.trans_eq ?_
    show ∫ ω, ((1 + a) ^ 2 * (1 + (B ω : ℝ))⁻¹ + _) ∂μ = _
    rw [integral_add (hI1.const_mul _) hsum, integral_const_mul,
      integral_finsetSum _ fun y _ => (hstay _).1.const_mul _]
    simp only [integral_const_mul]
  have h7 : ∑ y ∈ (Hy.model i).ways h x, T y * ∫ ω, Hy.stayCount (termReal m.ζ) m.p₀
      (expFactor m.ωH) (w ω) W h ((⟨i, y.2⟩ : Σ i, St i) :: up) ∂μ ≤
        c₀ * ∑ y ∈ (Hy.model i).ways h x, T y *
          Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u₀ W h
            ((⟨i, y.2⟩ : Σ i, St i) :: up) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hafter _) (hterm y)
  have h8 : (1 + a) ^ 2 * ∫ ω, (1 + (B ω : ℝ))⁻¹ ∂μ ≤ 1 + a + 2 := by
    have h9 := mul_le_mul_of_nonneg_left hI3 ha0
    linarith
  have h9 : M ^ 2 * ∫ ω, (V ω)⁻¹ ∂μ ≤ c₀ * M + 2 := by
    have h10 : 1 + a ≤ c₀ * (1 + a) := le_mul_of_one_le_left (by linarith) hc1
    have h11 : c₀ * M = c₀ * (1 + a) + c₀ * ∑ y ∈ (Hy.model i).ways h x, T y *
        Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u₀ W h
          ((⟨i, y.2⟩ : Σ i, St i) :: up) := by
      rw [← mul_add, ← eM]
    linarith
  have h12 : ∫ ω, (V ω)⁻¹ ∂μ ≤ (c₀ * M + 2) / M ^ 2 := by
    rw [le_div_iff₀ (pow_pos hM0 2), mul_comm]
    exact h9
  refine h12.trans ?_
  have h13 : (c₀ * M + 2) / M ^ 2 = (c₀ + 2 / M) * M⁻¹ := by
    have := hM0.ne'
    field_simp
  rw [h13]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_left zero_le_two hR hrest)) (inv_pos.2 hM0).le

variable [Fintype H] [Nonempty H]

/-- **At every time of a stay the mean lack of power is at most by a small share above the lack of
power of the mean count**, if the events of every stay come regularly enough.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `hξζ`, `hηζ`: the exponents `ξ` and `η` are at most `ζ`
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `ℓ`, `ℓ₀`, `ℓ'`, `hℓ`, `hpos`, `hmin`, `hℓ0`, `hℓ'`: the lengths of the stays, not negative, at
  least `ℓ₀`, which is positive, and at most `ℓ'`, which is not negative (the first three implicit)
* `lam`, `hlam`: the rate, positive (the first one implicit)
* `n`, `τ`, `hr`: the numbers and the times of the events, which come regularly enough (the first
  two implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `R`, `hR`, `hrest`: at least the count `R`, positive, lies beyond the stay (the first one
  implicit)
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result is an inequality; its first factor is 1 without a discount, `ω_H = 0`. -/
theorem meanLow_le_regular (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) (hξζ : m.ξ ≤ m.ζ)
    (hηζ : m.η ≤ m.ζ) (hℓ : ∀ i x, 0 ≤ ℓ i x) {ℓ₀ ℓ' : ℝ} (hpos : 0 < ℓ₀)
    (hmin : ∀ i x, (Hy.model i).terminal x = false → ℓ₀ ≤ ℓ i x) (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ') (hlam : 0 < lam)
    (hr : ∀ i x, ComesRegularly μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) {R : ℝ} (hR : 0 < R)
    (hrest : ∀ h, lam * stayLen (m.ζ * m.ωH) (ℓ i x) + R ≤
      Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (ℓ i x)) :
    Hy.meanLow m μ n τ W ⟨i, x⟩ up σ ≤ (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ ^ (m.η / m.ζ) *
      ((1 + 1 / (lam * ℓ₀) + 2 / R) ^ (m.η / m.ζ) *
        Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ) := by
  have hω : ∀ h, 0 ≤ Hy.humans h := fun h => (hs.humans_pos h).le
  have hE2 : expFactor (m.ζ * m.ωH) (2 * ℓ') =
      expFactor (m.ζ * m.ωH) ℓ' * expFactor (m.ζ * m.ωH) ℓ' := by rw [two_mul, expFactor_add]
  have hEi : 0 < (expFactor (m.ζ * m.ωH) ℓ')⁻¹ := inv_pos.2 (expFactor_pos _ _)
  obtain ⟨hint, h3⟩ := meanLow_le_full hl hs hu hℓ0 hℓ'
    (fun i x => (hr i x).toComesAtRate) hW hh hx σ
  obtain ⟨hge, h6⟩ := full_le_rateLow hl hs hu hℓ hℓ' hlam.le hW hh hx hσ
  set c := 1 + 1 / (lam * ℓ₀) + 2 / R with hc
  have hc0 : 0 < c := add_pos (add_pos one_pos (one_div_pos.2 (mul_pos hlam hpos)))
    (div_pos two_pos hR)
  set M : H → ℝ := fun h => Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
    (fun i x => 1 + lam * ℓ i x) W h (⟨i, x⟩ :: up) - lam * σ with hM
  have hM0 : ∀ h, 0 < M h := fun h => one_pos.trans_le (hge h)
  have hRM : ∀ h, R ≤ M h := fun h => by
    have h7 := (rate_le_full (m := m) hl hs hu hℓ hlam.le W hh hx h hσ).2
    have h8 := mul_le_mul_of_nonneg_left (stayLen_mono (m.ζ * m.ωH) hσ.2) hlam.le
    show R ≤ _ - lam * σ
    linarith [hrest h]
  have hinv := fun h => mean_inv_left_le hl hs hu hpos hmin hlam hr hW hh hx h hσ hR (hRM h)
  have h2 := mean_lowWeight_le_harmonic (m := fun h => c⁻¹ * M h) hu.hζ hu.hξ hu.hη hξζ hηζ
    hs.humans_pos (Eventually.of_forall fun ω h => ?_) (fun h => (hinv h).1)
    (fun h => mul_pos (inv_pos.2 hc0) (hM0 h))
    (fun h => (hinv h).2.trans_eq (by rw [mul_inv, inv_inv])) hint
  · rw [lowWeight_mul hu.hξ.ne' (inv_pos.2 hc0) hω fun h => (hM0 h).le,
      Real.rpow_neg (inv_pos.2 hc0).le, ← Real.inv_rpow (inv_pos.2 hc0).le, inv_inv] at h2
    have hF : 0 ≤ c ^ (m.η / m.ζ) := Real.rpow_nonneg hc0.le _
    refine h3.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h6 hF))
      (Real.rpow_nonneg hEi.le _)).trans_eq ?_)
    rw [hE2, mul_inv, Real.mul_rpow hEi.le hEi.le]
    ring
  · -- what lies ahead in a draw is positive
    have h7 := (le_stayCount hl hs hu (u := fun i x => 1 + (n i x ω : ℝ))
      (fun i x => by positivity) hW h).2 i x up hh hx
    have h8 : (∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) ≤ n i x ω := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => by split_ifs <;> simp).trans_eq ?_
      simp
    linarith

/-- **How far the formula with the mean count is above the mean over all models that record the
events**, if the events of every stay come regularly enough, as in a Poisson process: at most
`(1/ζ) log₂(1 + 1/(λ ℓ₀) + 2/R) + 2 ω_H ℓ'/ln 2` bits.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `hξζ`, `hηζ`: the exponents `ξ` and `η` are at most `ζ`
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`: the numbers of the events of the stays, in every draw at most `N`, and their
  times (the first three implicit)
* `ℓ`, `ℓ₀`, `ℓ'`, `hℓ`, `hpos`, `hmin`, `hℓ0`, `hℓ'`, `hm`: the lengths of the stays, not negative,
  at least `ℓ₀`, which is positive, and at most `ℓ'`, which is not negative (the first three
  implicit)
* `lam`, `hlam`, `hr`: the rate, positive, at which the events of every stay come, regularly enough
  (the first one implicit)
* `W`, `hW`: the counts at the edge, at least 1 (the first one implicit)
* `R`, `hR`, `hrest`: at least the count `R`, positive, lies beyond every stay (the first one
  implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem rateL_le_mean_regular (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hξζ : m.ξ ≤ m.ζ) (hηζ : m.η ≤ m.ζ) {N : Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω)
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {ℓ₀ ℓ' : ℝ} (hpos : 0 < ℓ₀)
    (hmin : ∀ i x, (Hy.model i).terminal x = false → ℓ₀ ≤ ℓ i x) (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ')
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 < lam)
    (hr : ∀ i x, ComesRegularly μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {R : ℝ} (hR : 0 < R)
    (hrest : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, lam * stayLen (m.ζ * m.ωH) (ℓ i x) + R ≤ Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up))
    {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.rateL m ℓ 1 lam W VLbar s ≤ levelL m.η (∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ) +
      1 / m.ζ * Real.logb 2 (1 + 1 / (lam * ℓ₀) + 2 / R) + 2 * m.ωH * ℓ' / Real.log 2 := by
  have hc : 1 ≤ 1 + 1 / (lam * ℓ₀) + 2 / R := by
    have h1 := (one_div_pos.2 (mul_pos hlam hpos)).le
    have h2 := (div_pos two_pos hR).le
    linarith
  have h1 := rateL_le_mean_of hl hs hf hu hN hℓ hm hlam.le (fun i x => (hr i x).toComesAtRate) hW
    hℓ0 (Real.one_le_rpow hc (div_pos hu.hη hu.hζ).le)
    (fun i x up hh hx σ hσ => meanLow_le_regular hl hs hu hξζ hηζ hℓ hpos hmin hℓ0 hℓ' hlam hr
      (fun h s => zero_le_one.trans (hW h s)) hh hx hR (hrest i x up hh hx) hσ) hb s
  have e : 1 / m.η * Real.logb 2 ((1 + 1 / (lam * ℓ₀) + 2 / R) ^ (m.η / m.ζ)) =
      1 / m.ζ * Real.logb 2 (1 + 1 / (lam * ℓ₀) + 2 / R) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos (one_pos.trans_le hc)]
    have := hu.hη.ne'
    have := hu.hζ.ne'
    field_simp
  rwa [e] at h1

/-- **The formula is never far off**: whatever lies beyond the stays, it is above the mean by at
most `(1/ζ) log₂(3 + 1/(λ ℓ₀)) + 2 ω_H ℓ'/ln 2` bits.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `hl`, `hs`, `hf`, `hu`,
  `hξζ`, `hηζ`, `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`, `N`, `n`, `τ`, `hN`,
  `ℓ`, `ℓ₀`, `ℓ'`, `hℓ`, `hpos`, `hmin`, `hℓ0`, `hℓ'`, `hm`, `lam`, `hlam`, `hr`, `W`, `hW`,
  `VLbar`, `hb`, `s`: as in `rateL_le_mean_regular` (those without `h` implicit, but `s`)

The result is an inequality. -/
theorem rateL_le_mean_always (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hξζ : m.ξ ≤ m.ζ) (hηζ : m.η ≤ m.ζ) {N : Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω)
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {ℓ₀ ℓ' : ℝ} (hpos : 0 < ℓ₀)
    (hmin : ∀ i x, (Hy.model i).terminal x = false → ℓ₀ ≤ ℓ i x) (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ')
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 < lam)
    (hr : ∀ i x, ComesRegularly μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.rateL m ℓ 1 lam W VLbar s ≤ levelL m.η (∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ) +
      1 / m.ζ * Real.logb 2 (3 + 1 / (lam * ℓ₀)) + 2 * m.ωH * ℓ' / Real.log 2 := by
  have h1 := rateL_le_mean_regular hl hs hf hu hξζ hηζ hN hℓ hpos hmin hℓ0 hℓ' hm hlam hr hW one_pos
    (fun i x up hh hx h => (add_comm _ _).trans_le ((le_rateCount (m := m) hl hs hu hℓ zero_le_one
      hlam.le (fun h s => zero_le_one.trans (hW h s)) h).2 i x up hh hx)) hb s
  have e : 1 + 1 / (lam * ℓ₀) + 2 / 1 = 3 + 1 / (lam * ℓ₀) := by ring
  rwa [e] at h1

/-- **The error falls like one over the rate**: if the events of every stay are at most the share
`δ` of what lies ahead, the formula is above the mean by at most
`(1/ζ) log₂(1 + (1 + δ)/((1 − δ) λ ℓ₀)) + 2 ω_H ℓ'/ln 2` bits.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `hl`, `hs`, `hf`, `hu`,
  `hξζ`, `hηζ`, `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`, `N`, `n`, `τ`, `hN`,
  `ℓ`, `ℓ₀`, `ℓ'`, `hℓ`, `hpos`, `hmin`, `hℓ0`, `hℓ'`, `hm`, `lam`, `hlam`, `hr`, `W`, `hW`,
  `VLbar`, `hb`, `s`: as in `rateL_le_mean_regular` (those without `h` implicit, but `s`)
* `δ`, `hδ0`, `hδ`, `hshare`: the mean number of the events of a stay is at most the share `δ`,
  positive and below 1, of what lies ahead at its beginning (the first one implicit)

The result is an inequality. -/
theorem rateL_le_mean_share (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hξζ : m.ξ ≤ m.ζ) (hηζ : m.η ≤ m.ζ) {N : Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω)
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {ℓ₀ ℓ' : ℝ} (hpos : 0 < ℓ₀)
    (hmin : ∀ i x, (Hy.model i).terminal x = false → ℓ₀ ≤ ℓ i x) (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ')
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 < lam)
    (hr : ∀ i x, ComesRegularly μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1)
    (hshare : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, lam * ℓ i x ≤ δ * Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up))
    {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.rateL m ℓ 1 lam W VLbar s ≤ levelL m.η (∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ) +
      1 / m.ζ * Real.logb 2 (1 + (1 + δ) / ((1 - δ) * (lam * ℓ₀))) +
        2 * m.ωH * ℓ' / Real.log 2 := by
  have hd : 0 < 1 - δ := sub_pos.2 hδ
  have hq : 0 < lam * ℓ₀ := mul_pos hlam hpos
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  have h1 := rateL_le_mean_regular hl hs hf hu hξζ hηζ hN hℓ hpos hmin hℓ0 hℓ' hm hlam hr hW
    (div_pos (mul_pos hd hq) hδ0) (fun i x up hh hx h => ?_) hb s
  · have e : 1 + 1 / (lam * ℓ₀) + 2 / ((1 - δ) * (lam * ℓ₀) / δ) =
        1 + (1 + δ) / ((1 - δ) * (lam * ℓ₀)) := by
      have := hd.ne'
      have := hq.ne'
      have := hδ0.ne'
      field_simp
      ring
    rwa [e] at h1
  · set C := Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) with hC
    have h2 : lam * ℓ i x ≤ δ * C := hshare i x up hh hx h
    have h3 : lam * ℓ₀ ≤ δ * C :=
      (mul_le_mul_of_nonneg_left (hmin i x hx) hlam.le).trans h2
    have h4 : lam * stayLen (m.ζ * m.ωH) (ℓ i x) ≤ lam * ℓ i x :=
      mul_le_mul_of_nonneg_left (stayLen_le_self hρ (hℓ i x)) hlam.le
    have h5 : (1 - δ) * (lam * ℓ₀) / δ ≤ (1 - δ) * C := by
      rw [div_le_iff₀ hδ0]
      have := mul_le_mul_of_nonneg_left h3 hd.le
      linarith
    linarith

end Hierarchy

end SafeAgents
