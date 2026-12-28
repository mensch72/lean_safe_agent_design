import Trial.Power.RefineTimePoisson

/-!
# Many missing events: the way to continuous time

The formula with the rate `λ` of the events that a model does not record (`rateL`,
`RefineTimeHeld.lean`) gives a stay of the length `d` the value `α + λ ∫₀^d e^(−ζ ω_H t) dt`. For
ever denser records the metric tends to one in continuous time, which needs no `λ` (`timeL`,
`tendsto_metricL_dense`, `RefineTimeDense.lean`). This file compares the two for each `λ`.

* **Another unit of the counts** (`rateCount_scale`, `rateVL_scale`): if the counts at the edge are
  measured in units of `λ`, too, then the formula with `(α, λ)` is that with `(α/λ, 1)`, up to the
  summand `(1/ζ) log₂ λ`, which is the same in all situations.
* **`rateL_mem_time`**: less this summand, the formula is never below the metric in continuous time,
  and above it by at most `(1/ζ) log₂(1 + α/((1 − δ) λ d₀))` bits. Here `d₀` is the least discounted
  length of a stay, and the discounted length of every stay is at most the share `δ` of what lies
  ahead at its beginning in continuous time.

So the difference falls like one over the rate. If events come as in a Poisson process, the mean
over the records is near to the formula, too (`rateL_le_mean_share`, `RefineTimePoisson.lean`).
-/

open MeasureTheory Filter Topology

namespace SafeAgents

variable {H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar} {ℓ : (i : ι) → St i → ℝ}

/-- **The counts in units of the rate**: with the counts at the edge in these units, the rate can be
put to 1.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`: the hierarchy, the parameters of the metric and the
  lengths of the stays (implicit)
* `α`: the value of a stay
* `lam`, `hlam`: the rate, positive (the first one implicit)
* `W`, `h`, `s`: the counts at the edge, the person, the situation

The result is an equality. -/
theorem rateCount_scale (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (W : H → Sit ι St → ℝ) (h : H)
    (s : Sit ι St) : Hy.rateCount m ℓ α lam (fun h s => lam * W h s) h s =
      lam * Hy.rateCount m ℓ (α / lam) 1 W h s := by
  rw [rateCount, rateCount, ← stayCount_smul]
  have e : (fun (i : ι) (x : St i) => α + lam * stayLen (m.ζ * m.ωH) (ℓ i x)) =
      fun i x => lam * (α / lam + 1 * stayLen (m.ζ * m.ωH) (ℓ i x)) := by
    funext i x
    rw [mul_add, mul_div_cancel₀ _ hlam.ne', one_mul]
  rw [e]

variable [Fintype H]

/-- **The count of powerlessness in units of the rate.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`: the hierarchy, with finitely many
  players, the parameters of the metric and the lengths of the stays (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `hℓ`: no length is negative
* `α`, `hα`: the value of a stay, not negative (the first one implicit)
* `lam`, `hlam`: the rate, positive (the first one implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `VL`, `s`: the values of `V_L` at the edge, and the situation

The result is an equality. -/
theorem rateVL_scale (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {α : ℝ} (hα : 0 ≤ α) {lam : ℝ} (hlam : 0 < lam)
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) (VL : Sit ι St → ℝ) (s : Sit ι St) :
    Hy.rateVL m ℓ α lam (fun h s => lam * W h s) (fun s => lam ^ (-(m.η / m.ζ)) * VL s) s =
      lam ^ (-(m.η / m.ζ)) * Hy.rateVL m ℓ (α / lam) 1 W VL s := by
  rw [rateVL, rateVL, ← stayLow_smul hl hf]
  refine congrFun (stayLow_congr hl hf (fun s hh he => ?_) _ _) s
  rcases s with _ | ⟨⟨i, x⟩, up⟩
  · exact absurd he (by simp [atEdge])
  · show ∫ τ in (0 : ℝ)..ℓ i x, _ = lam ^ (-(m.η / m.ζ)) * ∫ τ in (0 : ℝ)..ℓ i x, _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le (hℓ i x)] at hτ
    have h1 : ∀ h, 0 ≤ α / lam + expFactor (m.ζ * m.ωH) (-τ) *
        (Hy.rateCount m ℓ (α / lam) 1 W h (⟨i, x⟩ :: up) - α / lam -
          1 * stayLen (m.ζ * m.ωH) τ) := fun h => by
      have h2 := (le_rateCount (m := m) hl hs hu hℓ (div_nonneg hα hlam.le) zero_le_one hW h).2
        i x up hh he
      have h3 := stayLen_mono (m.ζ * m.ωH) hτ.2
      exact add_nonneg (div_nonneg hα hlam.le) (mul_nonneg (expFactor_pos _ _).le (by linarith))
    show expFactor m.ωr τ * Hy.rateLow m ℓ α lam (fun h s => lam * W h s) (⟨i, x⟩ :: up) τ =
      lam ^ (-(m.η / m.ζ)) * (expFactor m.ωr τ * Hy.rateLow m ℓ (α / lam) 1 W (⟨i, x⟩ :: up) τ)
    rw [mul_left_comm, rateLow, rateLow,
      ← lowWeight_mul hu.hξ.ne' hlam (fun h => (hs.humans_pos h).le) h1]
    congr 2
    funext h
    rw [rateCount_scale α hlam]
    field_simp

/-- **At every time of a stay the formula is near to continuous time**: with the value `α` of a stay
and the rate 1 the lack of power is at most that in continuous time, and at least the share
`(1 + α/((1 − δ) d₀))^(−η/ζ)` of it.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`: the hierarchy, with
  finitely many players, at least one, the parameters of the metric and the lengths (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `hℓ`: no length is negative
* `α`, `hα`: the value of a stay, not negative (the first one implicit)
* `d₀`, `hd0`, `hmin`: a positive number, at most the discounted length of every stay (the first one
  implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `δ`, `hδ`: a share below 1 (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `hshare`: the discounted length of the stay is at most the share `δ` of the count in continuous
  time
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result has two parts, one inequality each. -/
theorem rateLow_mem_time [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {α : ℝ} (hα : 0 ≤ α) {d₀ : ℝ} (hd0 : 0 < d₀)
    (hmin : ∀ i x, (Hy.model i).terminal x = false → d₀ ≤ stayLen (m.ζ * m.ωH) (ℓ i x))
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) {δ : ℝ} (hδ : δ < 1) {i : ι} {x : St i}
    {up : Sit ι St} (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false)
    (hshare : ∀ h, stayLen (m.ζ * m.ωH) (ℓ i x) ≤ δ * Hy.timeCount m ℓ W h (⟨i, x⟩ :: up)) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (ℓ i x)) :
    Hy.rateLow m ℓ α 1 W (⟨i, x⟩ :: up) σ ≤ Hy.rateLow m ℓ 0 1 W (⟨i, x⟩ :: up) σ ∧
      Hy.rateLow m ℓ 0 1 W (⟨i, x⟩ :: up) σ ≤ (1 + α / ((1 - δ) * d₀)) ^ (m.η / m.ζ) *
        Hy.rateLow m ℓ α 1 W (⟨i, x⟩ :: up) σ := by
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  have hω : ∀ h, 0 ≤ Hy.humans h := fun h => (hs.humans_pos h).le
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  set c := 1 + α / ((1 - δ) * d₀) with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (div_nonneg hα (mul_pos h1δ hd0).le)
  have hc0 : 0 < c := one_pos.trans_le hc1
  set E := expFactor (m.ζ * m.ωH) (-σ) with hE
  have hE1 : 1 ≤ E := by
    rw [hE, expFactor, mul_neg, neg_neg]
    exact Real.one_le_exp (mul_nonneg hρ hσ.1)
  have hE0 : 0 < E := one_pos.trans_le hE1
  -- the counts at the beginning of the stay
  set T : H → ℝ := fun h => Hy.timeCount m ℓ W h (⟨i, x⟩ :: up) with hT
  have e0 : ∀ h, Hy.rateCount m ℓ 0 1 W h (⟨i, x⟩ :: up) = T h := fun h => by
    simp only [rateCount, hT, timeCount, zero_add, one_mul]
  set C : H → ℝ := fun h => Hy.rateCount m ℓ α 1 W h (⟨i, x⟩ :: up) with hC
  have hS := stayLen_mono (m.ζ * m.ωH) hσ.2
  have hT0 : ∀ h, stayLen (m.ζ * m.ωH) (ℓ i x) ≤ T h := fun h =>
    (le_stayCount hl hs hu (fun i x => stayLen_nonneg _ (hℓ i x)) hW h).2 i x up hh hx
  have hTp : ∀ h, 0 < T h := fun h => (hd0.trans_le (hmin i x hx)).trans_le (hT0 h)
  have hge : ∀ h, T h + α ≤ C h := fun h => by
    have h1 := (add_le_stayCount hl hs hu (fun i x => stayLen (m.ζ * m.ωH) (ℓ i x))
      (v := fun _ _ => α) (fun _ _ => hα) W h).2 i x up hh hx
    refine h1.trans_eq ?_
    simp only [hC, rateCount, one_mul, add_comm]
  have hle : ∀ h, C h ≤ (1 + α / d₀) * T h := fun h => by
    have hq : 0 ≤ α / d₀ := div_nonneg hα hd0.le
    show Hy.stayCount _ _ _ _ _ _ _ ≤ (1 + α / d₀) * Hy.stayCount _ _ _ _ _ _ _
    rw [← stayCount_smul]
    refine stayCount_mono hl hs hu (fun i' x' hx' => ?_)
      (fun k s => le_mul_of_one_le_left (hW k s) (le_add_of_nonneg_right hq)) h _
    have h1 : α ≤ α / d₀ * stayLen (m.ζ * m.ωH) (ℓ i' x') := by
      calc α = α / d₀ * d₀ := (div_mul_cancel₀ α hd0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmin i' x' hx') hq
    linarith
  -- what lies ahead at the time `σ`
  have hB : ∀ h, 0 < E * (T h - stayLen (m.ζ * m.ωH) σ) := fun h => mul_pos hE0 (by
    have h1 := hshare h
    have h2 := mul_pos h1δ (hTp h)
    show 0 < T h - _
    linarith)
  have hBA : ∀ h, E * (T h - stayLen (m.ζ * m.ωH) σ) ≤
      α + E * (C h - α - 1 * stayLen (m.ζ * m.ωH) σ) := fun h => by
    have h1 : E * (T h - stayLen (m.ζ * m.ωH) σ) ≤ E * (C h - α - 1 * stayLen (m.ζ * m.ωH) σ) :=
      mul_le_mul_of_nonneg_left (by linarith [hge h]) hE0.le
    linarith
  have hAB : ∀ h, α + E * (C h - α - 1 * stayLen (m.ζ * m.ωH) σ) ≤
      c * (E * (T h - stayLen (m.ζ * m.ωH) σ)) := fun h => by
    have h1 : α ≤ E * α := le_mul_of_one_le_left hα hE1
    have h2 : (1 - δ) * T h ≤ T h - stayLen (m.ζ * m.ωH) σ := by linarith [hshare h]
    have h3 : α / d₀ * T h ≤ α / ((1 - δ) * d₀) * (T h - stayLen (m.ζ * m.ωH) σ) := by
      have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg hα (mul_pos h1δ hd0).le)
      refine le_trans (le_of_eq ?_) h4
      have := h1δ.ne'
      field_simp
    have h5 : E * (C h - stayLen (m.ζ * m.ωH) σ) ≤ E * (c * (T h - stayLen (m.ζ * m.ωH) σ)) :=
      mul_le_mul_of_nonneg_left (by rw [hc]; linarith [hle h]) hE0.le
    linarith
  have e1 : Hy.rateLow m ℓ 0 1 W (⟨i, x⟩ :: up) σ = lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
      E * (T h - stayLen (m.ζ * m.ωH) σ) := by
    rw [rateLow]
    congr 1
    funext h
    rw [e0, zero_add, sub_zero, one_mul]
  rw [e1]
  refine ⟨lowWeight_anti hu.hζ hu.hξ hu.hη hω hB hBA, ?_⟩
  have h6 := lowWeight_anti hu.hζ hu.hξ hu.hη hω (fun h => (hB h).trans_le (hBA h)) hAB
  rw [lowWeight_mul hu.hξ.ne' hc0 hω fun h => (hB h).le, Real.rpow_neg hc0.le] at h6
  have h7 : 0 < c ^ (m.η / m.ζ) := Real.rpow_pos_of_pos hc0 _
  rwa [inv_mul_le_iff₀ h7] at h6

/-- **The count of powerlessness is near to that in continuous time**: at most as great, and at
least the share `(1 + α/((1 − δ) d₀))^(−η/ζ)` of it.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`: the hierarchy, with
  finitely many players, at least one, the parameters of the metric and the lengths (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `hℓ`: no length is negative
* `α`, `hα`: the value of a stay, positive (the first one implicit)
* `d₀`, `hd0`, `hmin`: a positive number, at most the discounted length of every stay (the first one
  implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `δ`, `hδ`, `hshare`: a share below 1; the discounted length of every stay is at most this share of
  the count in continuous time (the first one implicit)
* `VL`, `hb`: the values of `V_L` at the edge, not negative (the first one implicit)
* `s`: the situation

The result has two parts, one inequality each. -/
theorem rateVL_mem_time [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hu : m.Usual) (hℓ : ∀ i x, 0 ≤ ℓ i x) {α : ℝ} (hα : 0 < α) {d₀ : ℝ} (hd0 : 0 < d₀)
    (hmin : ∀ i x, (Hy.model i).terminal x = false → d₀ ≤ stayLen (m.ζ * m.ωH) (ℓ i x))
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) {δ : ℝ} (hδ : δ < 1)
    (hshare : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, stayLen (m.ζ * m.ωH) (ℓ i x) ≤ δ * Hy.timeCount m ℓ W h (⟨i, x⟩ :: up))
    {VL : Sit ι St → ℝ} (hb : ∀ s, 0 ≤ VL s) (s : Sit ι St) :
    Hy.rateVL m ℓ α 1 W VL s ≤ Hy.timeVL m ℓ W VL s ∧
      Hy.timeVL m ℓ W VL s ≤
        (1 + α / ((1 - δ) * d₀)) ^ (m.η / m.ζ) * Hy.rateVL m ℓ α 1 W VL s := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  have hc1 : 1 ≤ 1 + α / ((1 - δ) * d₀) :=
    le_add_of_nonneg_right (div_nonneg hα.le (mul_pos h1δ hd0).le)
  have hF : 1 ≤ (1 + α / ((1 - δ) * d₀)) ^ (m.η / m.ζ) :=
    Real.one_le_rpow hc1 (div_pos hu.hη hu.hζ).le
  have hd : ∀ d, 0 ≤ expFactor m.ωr d := fun d => (expFactor_pos _ d).le
  -- both integrands are integrable over a stay
  have hint : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      IntervalIntegrable (fun σ => expFactor m.ωr σ * Hy.rateLow m ℓ 0 1 W (⟨i, x⟩ :: up) σ)
        volume 0 (ℓ i x) := fun i x up hh hx => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (hℓ i x)]
    refine (continuous_expFactor _).continuousOn.mul
      (continuousOn_rateLow hs hu le_rfl zero_le_one hδ ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩)
    · have h1 := (le_rateCount (m := m) hl hs hu hℓ le_rfl zero_le_one hW h).2 i x up hh hx
      have h2 := hd0.trans_le (hmin i x hx)
      linarith
    · exact (le_rateCount (m := m) hl hs hu hℓ le_rfl zero_le_one hW h).2 i x up hh hx
    · have h1 := hshare i x up hh hx h
      simpa only [rateCount, timeCount, zero_add, one_mul] using h1
  rw [← rateVL_time]
  constructor
  · refine stayLow_mono hl hs hf (fun s hh he => ?_) hd (fun _ => le_rfl) s
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    · exact intervalIntegral.integral_mono_on (hℓ i x)
        (intervalIntegrable_rateLow hl hs hu hℓ hα zero_le_one hW hh he).1 (hint i x up hh he)
        fun σ hσ => mul_le_mul_of_nonneg_left (rateLow_mem_time hl hs hu hℓ hα.le hd0 hmin hW hδ hh
          he (hshare i x up hh he) hσ).1 (hd σ)
  · rw [rateVL, rateVL, ← stayLow_smul hl hf]
    refine stayLow_mono hl hs hf (fun s hh he => ?_) hd
      (fun s => le_mul_of_one_le_left (hb s) hF) s
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    · show ∫ σ in (0 : ℝ)..ℓ i x, _ ≤ _ * ∫ σ in (0 : ℝ)..ℓ i x, _
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (hℓ i x) (hint i x up hh he)
        ((intervalIntegrable_rateLow hl hs hu hℓ hα zero_le_one hW hh he).1.const_mul _)
        fun σ hσ => ?_
      show expFactor m.ωr σ * _ ≤ _ * (expFactor m.ωr σ * _)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (rateLow_mem_time hl hs hu hℓ hα.le hd0 hmin hW hδ hh
        he (hshare i x up hh he) hσ).2 (hd σ)

/-- **With many missing events the formula is near to the metric in continuous time**: less the
summand `(1/ζ) log₂ λ`, which is the same in all situations, it is never below it, and above it by
at most `(1/ζ) log₂(1 + α/((1 − δ) λ d₀))` bits.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`: the hierarchy, with
  finitely many players, at least one, the parameters of the metric and the lengths (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `hℓ`: no length is negative
* `α`, `hα`: the value of a stay, positive (the first one implicit)
* `lam`, `hlam`: the rate, positive (the first one implicit)
* `d₀`, `hd0`, `hmin`: a positive number, at most the discounted length of every stay (the first one
  implicit)
* `W`, `hW`: the counts at the edge in continuous time, not negative (the first one implicit); the
  formula gets `λ` times these counts
* `δ`, `hδ`, `hshare`: a share below 1; the discounted length of every stay is at most this share of
  the count in continuous time (the first one implicit)
* `VL`, `hb`: the values of `V_L` at the edge in continuous time, positive (the first one implicit);
  the formula gets `λ^(−η/ζ)` times these values
* `s`: the situation

The result has two parts, one inequality each. -/
theorem rateL_mem_time [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hu : m.Usual) (hℓ : ∀ i x, 0 ≤ ℓ i x) {α : ℝ} (hα : 0 < α) {lam : ℝ} (hlam : 0 < lam) {d₀ : ℝ}
    (hd0 : 0 < d₀) (hmin : ∀ i x, (Hy.model i).terminal x = false →
      d₀ ≤ stayLen (m.ζ * m.ωH) (ℓ i x)) {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) {δ : ℝ}
    (hδ : δ < 1)
    (hshare : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, stayLen (m.ζ * m.ωH) (ℓ i x) ≤ δ * Hy.timeCount m ℓ W h (⟨i, x⟩ :: up))
    {VL : Sit ι St → ℝ} (hb : ∀ s, 0 < VL s) (s : Sit ι St) :
    Hy.timeL m ℓ W VL s ≤ Hy.rateL m ℓ α lam (fun h s => lam * W h s)
        (fun s => lam ^ (-(m.η / m.ζ)) * VL s) s - 1 / m.ζ * Real.logb 2 lam ∧
      Hy.rateL m ℓ α lam (fun h s => lam * W h s)
        (fun s => lam ^ (-(m.η / m.ζ)) * VL s) s - 1 / m.ζ * Real.logb 2 lam ≤
          Hy.timeL m ℓ W VL s + 1 / m.ζ * Real.logb 2 (1 + α / ((1 - δ) * (lam * d₀))) := by
  have hα' : 0 < α / lam := div_pos hα hlam
  have hV := rateVL_pos hl hs hf hu hℓ hα' zero_le_one hW hb s
  have hli : 0 < lam⁻¹ := inv_pos.2 hlam
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  obtain ⟨h1, h2⟩ := rateVL_mem_time hl hs hf hu hℓ hα' hd0 hmin hW hδ hshare (fun s => (hb s).le) s
  have e : Hy.rateL m ℓ α lam (fun h s => lam * W h s) (fun s => lam ^ (-(m.η / m.ζ)) * VL s) s -
      1 / m.ζ * Real.logb 2 lam = levelL m.η (Hy.rateVL m ℓ (α / lam) 1 W VL s) := by
    rw [rateL, rateVL_scale hl hs hf hu hℓ hα.le hlam hW, Real.rpow_neg hlam.le,
      ← Real.inv_rpow hlam.le, levelL_scaled hu.hη.ne' m.ζ hli hV, Real.logb_inv]
    ring
  rw [e]
  refine ⟨levelL_anti hu.hη hV h1, ?_⟩
  have hc : 0 < 1 + α / ((1 - δ) * (lam * d₀)) := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg hα.le (mul_pos h1δ (mul_pos hlam hd0)).le)
  have ec : 1 + α / lam / ((1 - δ) * d₀) = 1 + α / ((1 - δ) * (lam * d₀)) := by
    have := h1δ.ne'
    field_simp
  rw [ec] at h2
  have h3 := levelL_anti hu.hη (hV.trans_le h1) h2
  rw [levelL_scaled hu.hη.ne' m.ζ hc hV] at h3
  rw [timeL]
  linarith

end Hierarchy

end SafeAgents
