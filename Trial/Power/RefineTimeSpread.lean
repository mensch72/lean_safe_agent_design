import Trial.Power.RefineTimeMean

/-!
# How far the formula with the mean count is off if many events are missing

`RefineTimeMean.lean` shows that the formula with the mean count at every moment (`rateL`) finds at
least as much long-term power as the mean over all models that record the events. This file bounds
the difference from the other side, for a given number of events in every stay, at independent
times.

* **`mean_drawVL_le`**, **`rateL_le_mean`**: let `δ < 1` be the greatest share of what lies ahead
  that belongs to the present stay, let at least the count `R` lie beyond every stay, and let no
  stay be longer than `ℓ'`. Then the difference is at most
  `(θ + 1) (1 − δ)^(−(θ+2)) / (ζ R ln 2) + 2 ω_H ℓ'/ln 2` bits, with `θ = max(ξ, η)/ζ`.
* **`rateL_le_mean_rate`**: for stays of at least the length `ℓ₀` and events at the rate `λ` the
  first part is at most `(θ + 1) (1 − δ)^(−(θ+3)) / (ζ λ ℓ₀ ln 2)` bits. So it falls like `1/λ`.
  Without a discount of what persons can do later, `ω_H = 0`, there is no second part.

The reason: what lies ahead at a moment of a stay is a sum over independent events, so the square of
its relative error is at most one over what is expected (`ComesAtRate.var_upTo_le`), and the lack of
power depends smoothly on counts that cannot come near 0 (`mean_lowWeight_le`). The second part
stands for the discount within a stay (`le_left_draw`, `rate_le_full`).

The steps that do not need a given number of events are proved for random numbers
(`meanLow_le_full`, `full_le_rateLow`, `mean_drawVL_le_of`, `rateL_le_mean_of`);
`RefineTimePoisson.lean` uses them, too.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

/-! ### How much the number of events up to a time varies -/

section Count

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {τ : ℕ → Ω → ℝ} {lam ℓ : ℝ}

/-- A given number of events that come at a rate is the rate times the length of the stay.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`, `lam`, `ℓ`: the number of the events, their times, the rate and the length of the stay
  (implicit)
* `h`: they come at this rate
* `hlam`, `hℓ`: the rate and the length are not negative

The result is an equality. -/
theorem ComesAtRate.number_eq (h : ComesAtRate μ (fun _ => n) τ lam ℓ) (hlam : 0 ≤ lam)
    (hℓ : 0 ≤ ℓ) : (n : ℝ) = lam * ℓ := by
  have h1 := (h.integral hlam hℓ 0).2
  rw [stayLen_rate_zero] at h1
  rw [← h1]
  simp [expFactor]

/-- **The number of independent events up to a time varies by at most the number of those that are
expected after it.**

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`, `lam`, `ℓ`: the number of the events, their times, the rate and the length of the stay
  (implicit)
* `h`: they come at this rate
* `hlam`: the rate is not negative
* `hind`: the times of any two events are independent
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result has two parts: the square of the deviation has a mean, and the inequality. -/
theorem ComesAtRate.var_upTo_le (h : ComesAtRate μ (fun _ => n) τ lam ℓ) (hlam : 0 ≤ lam)
    (hind : Pairwise fun j k => IndepFun (τ j) (τ k) μ) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 ℓ) :
    Integrable (fun ω => ((∑ k ∈ Finset.range n, if τ k ω ≤ σ then (1 : ℝ) else 0) -
        lam * σ) ^ 2) μ ∧
      ∫ ω, ((∑ k ∈ Finset.range n, if τ k ω ≤ σ then (1 : ℝ) else 0) - lam * σ) ^ 2 ∂μ ≤
        n - lam * σ := by
  set F : ℝ → ℝ := fun x => if x ≤ σ then (1 : ℝ) else 0 with hF
  have hFm : Measurable F := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hF1 : ∀ x, ‖F x‖ ≤ 1 := fun x => by
    simp only [hF]
    split_ifs <;> simp
  set X : ℕ → Ω → ℝ := fun k ω => F (τ k ω) with hX
  have hXm : ∀ k, Measurable (X k) := fun k => hFm.comp (h.time k)
  have hX2 : ∀ k, MemLp (X k) 2 μ := fun k =>
    MemLp.of_bound (hXm k).aestronglyMeasurable 1 (Eventually.of_forall fun ω => hF1 _)
  have hXi : ∀ k, Integrable (X k) μ := fun k => (hX2 k).integrable one_le_two
  -- the mean
  have hmean : ∑ k ∈ Finset.range n, ∫ ω, X k ω ∂μ = lam * σ := by
    have h1 := (h.integral_upTo hlam 0 hσ).2
    rw [stayLen_rate_zero, integral_finsetSum _ fun k _ => ?_] at h1
    · rw [← h1]
      refine Finset.sum_congr rfl fun k _ => integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp [hX, hF, expFactor]
    · simpa [hX, hF, expFactor] using hXi k
  have hS2 : MemLp (∑ k ∈ Finset.range n, X k) 2 μ := memLp_finsetSum' _ fun k _ => hX2 k
  have hES : ∫ ω, (∑ k ∈ Finset.range n, X k) ω ∂μ = lam * σ := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => hXi k, hmean]
  -- the variance of a sum
  have hvar := IndepFun.variance_sum (s := Finset.range n) (fun k _ => hX2 k)
    fun j _ k _ hjk => (hind hjk).comp hFm hFm
  have hone : ∀ k, variance (X k) μ ≤ 1 - ∫ ω, X k ω ∂μ := fun k => by
    rw [variance_eq_sub (hX2 k)]
    have e : ∫ ω, (X k ^ 2) ω ∂μ = ∫ ω, X k ω ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [hX, hF, Pi.pow_apply]
        split_ifs <;> simp)
    rw [e]
    nlinarith [sq_nonneg (1 - ∫ ω, X k ω ∂μ)]
  have hle : variance (∑ k ∈ Finset.range n, X k) μ ≤ n - lam * σ := by
    rw [hvar, ← hmean]
    refine (Finset.sum_le_sum fun k _ => hone k).trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [variance_eq_integral hS2.aestronglyMeasurable.aemeasurable, hES] at hle
  have hi := (hS2.sub (memLp_const (lam * σ))).integrable_sq
  simp only [Finset.sum_apply, Pi.sub_apply] at hle hi
  exact ⟨hi, hle⟩

omit [IsProbabilityMeasure μ] in
/-- **Independent times that are spread evenly over a stay** are events of the kind that the
theorems below are about.

* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `U`, `hU`, `hUm`: numbers drawn independently and evenly between 0 and 1, measurable (`U`
  implicit)
* `n`, `lam`, `ℓ`, `hℓ`, `hn`: the number of the events is the rate `lam` times the length `ℓ` of
  the stay, which is not negative (the first three implicit)

The result has two parts: the times `ℓ U` come at the rate `lam`, and any two of them are
independent. -/
theorem comesAtRate_of_split {U : ℕ → Ω → ℝ} (hU : IsSplit μ (volume.restrict (Set.Icc 0 1)) U)
    (hUm : ∀ k, Measurable (U k)) (hℓ : 0 ≤ ℓ) (hn : (n : ℝ) = lam * ℓ) :
    ComesAtRate μ (fun _ => n) (fun k ω => ℓ * U k ω) lam ℓ ∧
      Pairwise fun j k => IndepFun (fun ω => ℓ * U j ω) (fun ω => ℓ * U k ω) μ := by
  have hmul : Measurable fun x : ℝ => ℓ * x := measurable_const_mul ℓ
  refine ⟨⟨measurable_const, fun k => (hUm k).const_mul ℓ, fun B hB => ?_⟩, fun j k hjk =>
    (hU.indep hjk).comp hmul hmul⟩
  -- the chance that one event lies in a set of times
  have h1 : ∀ k, μ {ω | ℓ * U k ω ∈ B} =
      volume ((fun x => ℓ * x) ⁻¹' B ∩ Set.Icc (0 : ℝ) 1) := fun k => by
    rw [← Measure.restrict_apply (hmul hB), ← hU.law k, Measure.map_apply (hUm k) (hmul hB)]
    rfl
  have h2 : ∑' k, μ {ω | k < n ∧ ℓ * U k ω ∈ B} =
      n * volume ((fun x => ℓ * x) ⁻¹' B ∩ Set.Icc (0 : ℝ) 1) := by
    rw [tsum_eq_sum (s := Finset.range n) fun k hk => ?_]
    · rw [Finset.sum_congr rfl fun k hk => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← h1 k]
      congr 1
      ext ω
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.1 hk, h⟩⟩
    · refine measure_mono_null (fun ω hω => ?_) measure_empty
      exact absurd (Finset.mem_range.2 hω.1) hk
  rw [h2]
  rcases hℓ.eq_or_lt with h0 | h0
  · -- a stay of no length has no events
    have hn0 : n = 0 := by
      rw [← h0, mul_zero] at hn
      exact_mod_cast hn
    rw [hn0, ← h0, Set.Icc_self, Nat.cast_zero, zero_mul,
      measure_mono_null Set.inter_subset_right Real.volume_singleton, mul_zero]
  · have h3 : (fun x => ℓ * x) ⁻¹' B ∩ Set.Icc (0 : ℝ) 1 =
        (fun x => ℓ * x) ⁻¹' (B ∩ Set.Icc 0 ℓ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · exact ⟨fun h => mul_nonneg h0.le h, fun h => nonneg_of_mul_nonneg_right h h0⟩
      · exact ⟨fun h => mul_le_of_le_one_right h0.le h, fun h => by
          by_contra hx
          exact absurd h (not_le.2 (lt_mul_of_one_lt_right h0 (not_le.1 hx)))⟩
    rw [h3, Real.volume_preimage_mul_left h0.ne', abs_of_pos (inv_pos.2 h0), ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), hn]
    congr 1
    field_simp

/-- **The mean lack of power against the lack of power of the mean**, if a given number of
independent events is taken away from every count as they come.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`, `lam`, `ℓ`: the number of the events, their times, the rate and the length of the stay
  (implicit)
* `hr`: they come at this rate
* `hlam`, `hℓ`: the rate and the length are not negative
* `hind`: the times of any two events are independent
* `H`, `[Fintype H]`, `[Nonempty H]`: finitely many persons, at least one (implicit)
* `ζ`, `ξ`, `η`, `hζ`, `hξ`, `hη`: the exponents, all positive (the first three implicit)
* `w`, `hw`: the weights of the persons, positive (`w` implicit)
* `C`: the counts at the beginning of the stay (implicit)
* `δ`, `hδ0`, `hδ`, `hshare`: the events are at most the share `δ`, not negative and below 1, of
  every count (the first one implicit)
* `R`, `hR`, `hrest`: at least the count `R`, positive, is not taken away (the first one implicit)
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result has two parts: the lack of power has a mean, and the inequality. -/
theorem ComesAtRate.mean_low_le (hr : ComesAtRate μ (fun _ => n) τ lam ℓ) (hlam : 0 ≤ lam)
    (hℓ : 0 ≤ ℓ) (hind : Pairwise fun j k => IndepFun (τ j) (τ k) μ) {H : Type} [Fintype H]
    [Nonempty H] {ζ ξ η : ℝ} (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) {w : H → ℝ}
    (hw : ∀ h, 0 < w h) {C : H → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hshare : ∀ h, (n : ℝ) ≤ δ * C h) {R : ℝ} (hR : 0 < R) (hrest : ∀ h, n + R ≤ C h) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 ℓ) :
    Integrable (fun x => lowWeight ζ ξ η w fun h =>
        C h - ∑ k ∈ Finset.range n, if τ k x ≤ σ then (1 : ℝ) else 0) μ ∧
      ∫ x, (lowWeight ζ ξ η w fun h =>
        C h - ∑ k ∈ Finset.range n, if τ k x ≤ σ then (1 : ℝ) else 0) ∂μ ≤
          meanFactor ζ ξ η (1 - δ) (1 / R) * lowWeight ζ ξ η w fun h => C h - lam * σ := by
  set S : Ω → ℝ := fun x => ∑ k ∈ Finset.range n, if τ k x ≤ σ then (1 : ℝ) else 0 with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun k _ => by split_ifs <;> simp
  have hSn : ∀ x, S x ≤ n := fun x => by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => by split_ifs <;> simp).trans_eq ?_
    simp
  have hσn : lam * σ ≤ n :=
    (mul_le_mul_of_nonneg_left hσ.2 hlam).trans_eq (hr.number_eq hlam hℓ).symm
  have hσ0 : 0 ≤ lam * σ := mul_nonneg hlam hσ.1
  have hSm : Measurable S := Finset.measurable_sum _ fun k _ => Measurable.ite
    (measurableSet_le (hr.time k) measurable_const) measurable_const measurable_const
  have hSi : Integrable S μ := Integrable.of_bound hSm.aestronglyMeasurable n
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hS0 x)]; exact hSn x)
  have hES : ∫ x, S x ∂μ = lam * σ := by
    have h1 := (hr.integral_upTo hlam 0 hσ).2
    rw [stayLen_rate_zero] at h1
    rw [← h1]
    simp [hS, expFactor]
  obtain ⟨hv1, hv2⟩ := hr.var_upTo_le hlam hind hσ
  have hpos : ∀ h, R ≤ C h - lam * σ := fun h => by linarith [hrest h]
  have hsq : ∀ x h, (C h - S x - (C h - lam * σ)) ^ 2 = (S x - lam * σ) ^ 2 := fun x h => by ring
  have hge1 : ∀ x h, R ≤ C h - S x := fun x h => by linarith [hrest h, hSn x]
  have hint : Integrable (fun x => lowWeight ζ ξ η w fun h => C h - S x) μ := by
    refine Integrable.of_bound (measurable_lowWeight fun h =>
      measurable_const.sub hSm).aestronglyMeasurable (lowWeight ζ ξ η w fun _ => R)
        (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (lowWeight_pos _ _ _ hw fun h => hR.trans_le (hge1 x h)).le]
    exact lowWeight_anti hζ hξ hη (fun h => (hw h).le) (fun _ => hR) (hge1 x)
  refine ⟨hint, mean_lowWeight_le (V := fun x h => C h - S x) hζ hξ hη hw
    (fun h => hR.trans_le (hpos h)) (sub_pos.2 hδ) (sub_le_self _ hδ0)
    (Eventually.of_forall fun x h => ?_) (fun h => (integrable_const _).sub hSi) (fun h => ?_)
    (fun h => ?_) (fun h => ?_) hint⟩
  · have h1 := hshare h
    have h2 := mul_nonneg (sub_nonneg.2 hδ.le) hσ0
    have h3 := hSn x
    show (1 - δ) * (C h - lam * σ) ≤ C h - S x
    linarith
  · rw [integral_sub (integrable_const _) hSi, hES, integral_const, probReal_univ, one_smul]
  · simp only [hsq]
    exact hv1
  · simp only [hsq]
    refine hv2.trans ?_
    have h1 := hpos h
    have h2 : n - lam * σ ≤ C h - lam * σ := by linarith [hrest h]
    refine h2.trans ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hR, sq]
    exact mul_le_mul_of_nonneg_left h1 (hR.le.trans h1)

end Count

/-- The factor of the bound is at least 1.

* `m`, `hu`: the parameters of the metric, with the usual signs (the first one implicit)
* `δ`, `hδ`: a number below 1 (the first one implicit)
* `R`, `hR`: a positive number (the first one implicit)

The result is an inequality. -/
theorem one_le_meanFactor {m : MetricPar} (hu : m.Usual) {δ : ℝ} (hδ : δ < 1) {R : ℝ} (hR : 0 < R) :
    1 ≤ meanFactor m.ζ m.ξ m.η (1 - δ) (1 / R) := by
  refine le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (div_pos hu.hη hu.hζ).le ?_)
    (Real.rpow_nonneg (sub_pos.2 hδ).le _)) (one_div_pos.2 hR).le)
  exact add_nonneg ((div_pos hu.hξ hu.hζ).le.trans (le_max_left _ _)) zero_le_one

/-- A discounted length is at most the length.

* `ρ`, `hρ`: the rate, not negative (the first one implicit)
* `d`, `hd`: the length, not negative (the first one implicit)

The result is an inequality. -/
theorem stayLen_le_self {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℝ} (hd : 0 ≤ d) : stayLen ρ d ≤ d := by
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hd
    ((continuous_expFactor ρ).intervalIntegrable 0 d)
    (continuous_const (y := (1 : ℝ)).intervalIntegrable 0 d)
    fun y hy => expFactor_le_one hρ hy.1
  simpa [stayLen] using h1

namespace Hierarchy

variable {H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A count does not fall if, almost surely, no stay counts less.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `u`, `u'`, `h`: random values of the stays, where for each stay almost surely the second is not
  less than the first (the first two implicit)
* `W`, `W'`, `hW`: counts at the edge, where the second are not less than the first (the first two
  implicit)
* `k`: the player
* `s`: the situation

The result holds for almost every draw. -/
theorem ae_stayCount_mono (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    {u u' : Ω → (i : ι) → St i → ℝ}
    (h : ∀ i x, (Hy.model i).terminal x = false → ∀ᵐ ω ∂μ, u ω i x ≤ u' ω i x)
    {W W' : H → Sit ι St → ℝ} (hW : ∀ k s, W k s ≤ W' k s) (k : H) (s : Sit ι St) :
    ∀ᵐ ω ∂μ, Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (u ω) W k s ≤
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (u' ω) W' k s := by
  have hterm : ∀ i x y, 0 ≤ (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) k x y :=
    fun i x y => mul_nonneg
      (Real.rpow_nonneg (div_nonneg (WayModel.wayW_pos (hs.model i) k y).le hu.hp.le) _)
      (Real.rpow_nonneg (Meas.expect_nonneg ((hs.model i).aim_sub k x y).1
        fun d _ => (expFactor_pos _ d).le) _)
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ' =>
      have h1 := (Filter.eventually_all_finset μ'.support).2 fun s' hs' =>
        ih _ (hn ▸ hl.hand s μ' hμ s' hs') s' rfl
      filter_upwards [h1] with ω hω
      rw [stayCount_hand hl _ _ _ _ _ _ hμ, stayCount_hand hl _ _ _ _ _ _ hμ]
      exact Meas.expect_mono (hs.hand_prob hμ).1 hω
    | none =>
      cases ha : Hy.atEdge s with
      | true =>
        refine Eventually.of_forall fun ω => ?_
        rw [stayCount_edge hl _ _ _ _ _ _ hμ ha, stayCount_edge hl _ _ _ _ _ _ hμ ha]
        exact hW k s
      | false =>
        rcases s with _ | ⟨⟨i, x⟩, up⟩
        · exact absurd ha (by simp [atEdge])
        · have h1 := (Filter.eventually_all_finset ((Hy.model i).ways k x)).2 fun y hy =>
            ih _ (hn ▸ hl.way i x up hμ ha k y hy) (⟨i, y.2⟩ :: up) rfl
          filter_upwards [h1, h i x ha] with ω hω hω'
          rw [stayCount_move hl _ _ _ _ _ _ hμ ha, stayCount_move hl _ _ _ _ _ _ hμ ha]
          exact add_le_add hω' (Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (hω y hy) (hterm i x y))

variable [IsProbabilityMeasure μ] {n : (i : ι) → St i → ℕ} {τ : (i : ι) → St i → ℕ → Ω → ℝ}
  {ℓ : (i : ι) → St i → ℝ} {lam : ℝ}

omit [IsProbabilityMeasure μ] in
/-- **What lies ahead in a record, against the count in which every event counts fully**: at every
time of a stay it is at least the share `e^(−ζ ω_H ℓ')` of it, for stays up to the length `ℓ'`.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `n`, `τ`: the numbers of the events of the stays and their times (implicit)
* `ℓ`, `ℓ'`, `hℓ'`: the lengths of the stays, at most `ℓ'` (the first two implicit)
* `hℓ0`: `ℓ'` is not negative
* `lam`, `hr`: the events come at the rate `lam` during every stay (the first one implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `h`: the player
* `σ`: a time of the stay

The result holds for almost every draw. -/
theorem le_left_draw (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ') {n : (i : ι) → St i → Ω → ℕ}
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) (h : H) (σ : ℝ) :
    ∀ᵐ ω ∂μ, expFactor (m.ζ * m.ωH) ℓ' * (Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
        (fun i x => 1 + (n i x ω : ℝ)) W h (⟨i, x⟩ :: up) -
          ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) ≤
      leftAfter (m.ζ * m.ωH) (sortedTimes (n i x ω) fun k => τ i x k ω)
        (Hy.recordCount m (fun i x => n i x ω)
          (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W h (⟨i, x⟩ :: up))
        (min (upTo (n i x ω) (sortedTimes (n i x ω) fun k => τ i x k ω) σ) (n i x ω)) := by
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  set E := expFactor (m.ζ * m.ωH) ℓ' with hE
  have hE0 : 0 < E := expFactor_pos _ _
  have hE1 : E ≤ 1 := expFactor_le_one hρ hℓ0
  -- every event counts at least `E`
  have hev : ∀ i x, ∀ᵐ ω ∂μ, ∀ k < n i x ω, E ≤ expFactor (m.ζ * m.ωH) (τ i x k ω) := fun i x => by
    filter_upwards [(hr i x).mem] with ω hω k hk
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      ((hω k hk).2.trans (hℓ' i x)) hρ))
  -- so what comes after the stay counts at least the share `E`
  have hrec : ∀ ω s, Hy.recordCount m (fun i x => n i x ω)
      (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W h s =
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x =>
        1 + ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω)) W h s := fun ω s => by
    unfold recordCount
    simp only [sum_sortedTimes _ _ (expFactor (m.ζ * m.ωH))]
  have hlater : ∀ s, ∀ᵐ ω ∂μ, E * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
      (fun i x => 1 + (n i x ω : ℝ)) W h s ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
        (fun i x => 1 + ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω)) W h s :=
    fun s => by
      have h1 := ae_stayCount_mono (μ := μ) hl hs hu (u := fun ω i x => E * (1 + (n i x ω : ℝ)))
        (u' := fun ω i x => 1 + ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω))
        (fun i x _ => by
          filter_upwards [hev i x] with ω hω
          have h2 := Finset.card_nsmul_le_sum (Finset.range (n i x ω))
            (fun k => expFactor (m.ζ * m.ωH) (τ i x k ω)) E fun k hk => hω k (Finset.mem_range.1 hk)
          rw [Finset.card_range, nsmul_eq_mul] at h2
          linarith)
        (W := fun h s => E * W h s) (W' := W) (fun h s => mul_le_of_le_one_left (hW h s) hE1) h s
      simp only [stayCount_smul] at h1
      exact h1
  have hterm : ∀ y, 0 ≤ (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) h x y :=
    fun y => mul_nonneg
      (Real.rpow_nonneg (div_nonneg (WayModel.wayW_pos (hs.model i) h y).le hu.hp.le) _)
      (Real.rpow_nonneg (Meas.expect_nonneg ((hs.model i).aim_sub h x y).1
        fun d _ => (expFactor_pos _ d).le) _)
  have hways := (Filter.eventually_all_finset ((Hy.model i).ways h x)).2 fun y _ =>
    hlater (⟨i, y.2⟩ :: up)
  filter_upwards [hways, hev i x, (hr i x).mem] with ω h1 h2 h3
  have h0 : ∀ k < n i x ω, 0 ≤ τ i x k ω := fun k hk => (h3 k hk).1
  rw [min_eq_left (upTo_le _ _ _), leftAfter_eq _ rfl, sum_upTo_sortedTimes h0, hrec,
    stayCount_move hl _ _ _ _ _ _ hh hx, stayCount_move hl _ _ _ _ _ _ hh hx]
  set A₁ := ∑ y ∈ (Hy.model i).ways h x, (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH)
    h x y * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + (n i x ω : ℝ)) W h
      ((⟨i, y.2⟩ : Σ i, St i) :: up) with hA1
  set A₂ := ∑ y ∈ (Hy.model i).ways h x, (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH)
    h x y * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x =>
      1 + ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω)) W h
        ((⟨i, y.2⟩ : Σ i, St i) :: up) with hA2
  have hA : E * A₁ ≤ A₂ := by
    rw [hA1, hA2, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1 y hy) (hterm y)
  have hA1' : 0 ≤ A₁ := Finset.sum_nonneg fun y _ => mul_nonneg (hterm y)
    ((le_stayCount hl hs hu (fun i x => by positivity) hW h).1 _)
  -- the events of the stay that are still to come
  have hown : E * ((n i x ω : ℝ) -
        ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) ≤
      ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω) -
        ∑ k ∈ Finset.range (n i x ω),
          if τ i x k ω ≤ σ then expFactor (m.ζ * m.ωH) (τ i x k ω) else 0 := by
    have e : (n i x ω : ℝ) = ∑ _k ∈ Finset.range (n i x ω), (1 : ℝ) := by simp
    rw [e, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs
    · simp
    · rw [sub_zero, sub_zero, mul_one]
      exact h2 k (Finset.mem_range.1 hk)
  have hS1 : (∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) ≤ n i x ω := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => by split_ifs <;> simp).trans_eq ?_
    simp
  have hT : 1 ≤ expFactor (m.ζ * m.ωH) (-sortedTimes (n i x ω) (fun k => τ i x k ω)
      (upTo (n i x ω) (sortedTimes (n i x ω) fun k => τ i x k ω) σ)) := by
    unfold expFactor
    rw [mul_neg, neg_neg]
    refine Real.one_le_exp (mul_nonneg hρ ?_)
    cases hk : upTo (n i x ω) (sortedTimes (n i x ω) fun k => τ i x k ω) σ with
    | zero => exact le_rfl
    | succ k =>
      have hk' : k < n i x ω := by
        have := upTo_le (n i x ω) (sortedTimes (n i x ω) fun k => τ i x k ω) σ
        omega
      obtain ⟨j, hj, e⟩ := sortedTimes_mem (τ := fun k => τ i x k ω) hk'
      rw [e]
      exact h0 j hj
  have hX : 0 ≤ E * ((n i x ω : ℝ) -
      ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) + E * A₁ :=
    add_nonneg (mul_nonneg hE0.le (sub_nonneg.2 hS1)) (mul_nonneg hE0.le hA1')
  have hY := mul_le_mul hT (add_le_add hown hA) hX (zero_le_one.trans hT)
  linarith

/-- **What lies ahead in the formula with the mean count, against the count in which every event
counts fully.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `ℓ`, `lam`, `hℓ`, `hlam`: the lengths of the stays and the rate, not negative (the first two
  implicit)
* `W`: the counts at the edge
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `h`: the player
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result has two parts: at the beginning the formula is at most the full count, and at the time
`σ` what lies ahead is at most `e^(ζ ω_H σ)` times what lies ahead there. -/
theorem rate_le_full (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hlam : 0 ≤ lam) (W : H → Sit ι St → ℝ) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) (h : H) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (ℓ i x)) :
    Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
        (fun i x => 1 + lam * ℓ i x) W h (⟨i, x⟩ :: up) ∧
      Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) - 1 - lam * stayLen (m.ζ * m.ωH) σ ≤
        Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + lam * ℓ i x) W h
          (⟨i, x⟩ :: up) - 1 - lam * σ := by
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  have hlen : ∀ d, 0 ≤ d → stayLen (m.ζ * m.ωH) d ≤ d := fun d hd => stayLen_le_self hρ hd
  have hv : ∀ i x, 0 ≤ lam * ℓ i x - lam * stayLen (m.ζ * m.ωH) (ℓ i x) := fun i x =>
    sub_nonneg.2 (mul_le_mul_of_nonneg_left (hlen _ (hℓ i x)) hlam)
  have h1 := (add_le_stayCount hl hs hu
    (fun i x => 1 + lam * stayLen (m.ζ * m.ωH) (ℓ i x)) hv W h).2 i x up hh hx
  have e : (fun i x => 1 + lam * stayLen (m.ζ * m.ωH) (ℓ i x) +
      (lam * ℓ i x - lam * stayLen (m.ζ * m.ωH) (ℓ i x))) = fun i x => 1 + lam * ℓ i x := by
    funext i x
    ring
  rw [e] at h1
  have h2 : Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) +
      (lam * ℓ i x - lam * stayLen (m.ζ * m.ωH) (ℓ i x)) ≤ Hy.stayCount (termReal m.ζ) m.p₀
        (expFactor m.ωH) (fun i x => 1 + lam * ℓ i x) W h (⟨i, x⟩ :: up) := h1
  have h3 := hv i x
  -- the part of the stay after the time
  have h4 := stayLen_add (m.ζ * m.ωH) σ (ℓ i x - σ)
  rw [add_sub_cancel] at h4
  have h5 : lam * stayLen (m.ζ * m.ωH) (ℓ i x) - lam * stayLen (m.ζ * m.ωH) σ ≤
      lam * (ℓ i x - σ) := by
    rw [← mul_sub, h4, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
      (stayLen_nonneg _ (sub_nonneg.2 hσ.2)) (expFactor_le_one hρ hσ.1)).trans
        (hlen _ (sub_nonneg.2 hσ.2))) hlam
  exact ⟨by linarith, by linarith⟩

variable [Fintype H] [Nonempty H]

/-- **The mean lack of power in the records, against the counts in which every event counts fully**,
for any numbers of events.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `ℓ`, `ℓ'`, `hℓ0`, `hℓ'`: the lengths of the stays, at most `ℓ'`, which is not negative (the first
  two implicit)
* `lam`, `n`, `τ`, `hr`: the rate, the numbers of the events, which may depend on the draw, and
  their times; they come at this rate during every stay (the first three implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `σ`: a time of the stay

The result has two parts: the lack of power for the full counts has a mean, and the inequality. -/
theorem meanLow_le_full (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ') {n : (i : ι) → St i → Ω → ℕ}
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) (σ : ℝ) :
    Integrable (fun ω => lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + (n i x ω : ℝ)) W h
        (⟨i, x⟩ :: up) - ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) μ ∧
    Hy.meanLow m μ n τ W ⟨i, x⟩ up σ ≤ (expFactor (m.ζ * m.ωH) ℓ')⁻¹ ^ (m.η / m.ζ) *
      ∫ ω, (lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
        Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + (n i x ω : ℝ)) W h
          (⟨i, x⟩ :: up) -
            ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) ∂μ := by
  have hω : ∀ h, 0 ≤ Hy.humans h := fun h => (hs.humans_pos h).le
  set E := expFactor (m.ζ * m.ωH) ℓ' with hE
  have hE0 : 0 < E := expFactor_pos _ _
  set V : Ω → H → ℝ := fun ω h =>
    Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + (n i x ω : ℝ)) W h
      (⟨i, x⟩ :: up) - ∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0 with hV
  -- what lies ahead is at least 1
  have hge : ∀ ω h, 1 ≤ V ω h := fun ω h => by
    have h1 := (le_stayCount hl hs hu (u := fun i x => 1 + (n i x ω : ℝ))
      (fun i x => by positivity) hW h).2 i x up hh hx
    have h2 : (∑ k ∈ Finset.range (n i x ω), if τ i x k ω ≤ σ then (1 : ℝ) else 0) ≤ n i x ω := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => by split_ifs <;> simp).trans_eq ?_
      simp
    show 1 ≤ _ - _
    linarith
  have hm : ∀ h, Measurable fun ω => V ω h := fun h =>
    (measurable_stayCount hl _ _ _ (fun i x => measurable_const.add
      ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp (hr i x).number)) W h _).sub
        (measurable_sum_events (hr i x).number fun k => Measurable.ite
          (measurableSet_le ((hr i x).time k) measurable_const) measurable_const measurable_const)
  obtain ⟨h1, h2⟩ := lowWeight_mem (V := V) hu.hζ hu.hξ hu.hη hs.humans_pos hm hge
  have hint : Integrable (fun ω => lowWeight m.ζ m.ξ m.η Hy.humans (V ω)) μ :=
    Integrable.of_bound h1.aestronglyMeasurable _ (Eventually.of_forall h2)
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  have hD := drawLow_mem (n := n) (τ := τ) (up := up) hl hs hu
    (fun i x => (hr i x).number) (fun i x => (hr i x).time) hW hh hx
  refine integral_mono_ae (Integrable.of_bound (hD.1.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => hD.2 (ω, σ))) (hint.const_mul _) ?_
  have h4 := ae_all_iff.2 fun h => le_left_draw (μ := μ) hl hs hu hℓ0 hℓ' hr hW hh hx h σ
  filter_upwards [h4] with ω hω'
  have hp : ∀ h, 0 < V ω h := fun h => one_pos.trans_le (hge ω h)
  have h5 := lowWeight_mul (ζ := m.ζ) (η := m.η) (ω := Hy.humans) hu.hξ.ne' hE0 hω
    fun h => (hp h).le
  rw [Real.rpow_neg hE0.le, ← Real.inv_rpow hE0.le] at h5
  show _ ≤ E⁻¹ ^ (m.η / m.ζ) * lowWeight m.ζ m.ξ m.η Hy.humans (V ω)
  rw [← h5]
  exact lowWeight_anti hu.hζ hu.hξ hu.hη hω (fun h => mul_pos hE0 (hp h)) hω'

omit [IsProbabilityMeasure μ] [Nonempty H] in
/-- **The lack of power for the mean of the full counts, against the formula.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely many players,
  and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `ℓ`, `ℓ'`, `hℓ`, `hℓ'`: the lengths of the stays, not negative and at most `ℓ'` (the first two
  implicit)
* `lam`, `hlam`: the rate, not negative (the first one implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result has two parts: the full counts that lie ahead are at least 1, and the inequality. -/
theorem full_le_rateLow (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    {ℓ' : ℝ} (hℓ' : ∀ i x, ℓ i x ≤ ℓ') (hlam : 0 ≤ lam) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (ℓ i x)) :
    (∀ h, 1 ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => 1 + lam * ℓ i x) W h
      (⟨i, x⟩ :: up) - lam * σ) ∧
    (lowWeight m.ζ m.ξ m.η Hy.humans fun h => Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
        (fun i x => 1 + lam * ℓ i x) W h (⟨i, x⟩ :: up) - lam * σ) ≤
      (expFactor (m.ζ * m.ωH) ℓ')⁻¹ ^ (m.η / m.ζ) * Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ := by
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  have hω : ∀ h, 0 ≤ Hy.humans h := fun h => (hs.humans_pos h).le
  set E := expFactor (m.ζ * m.ωH) ℓ' with hE
  have hE0 : 0 < E := expFactor_pos _ _
  have hEi : 1 ≤ E⁻¹ := (one_le_inv₀ hE0).2
    (expFactor_le_one hρ ((hℓ i x).trans (hℓ' i x)))
  set C : H → ℝ := fun h => Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
    (fun i x => 1 + lam * ℓ i x) W h (⟨i, x⟩ :: up) with hC
  have hfull := fun h => rate_le_full (m := m) hl hs hu hℓ hlam W hh hx h hσ
  have hge : ∀ h, 1 ≤ Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) -
      lam * stayLen (m.ζ * m.ωH) σ := fun h => by
    have h9 := (le_rateCount (m := m) hl hs hu hℓ zero_le_one hlam hW h).2 i x up hh hx
    have := mul_le_mul_of_nonneg_left (stayLen_mono (m.ζ * m.ωH) hσ.2) hlam
    linarith
  have hge1 : ∀ h, 1 ≤ C h - lam * σ := fun h => by linarith [(hfull h).2, hge h]
  refine ⟨hge1, ?_⟩
  have hp : ∀ h, 0 < C h - lam * σ := fun h => one_pos.trans_le (hge1 h)
  have h7 := lowWeight_mul (ζ := m.ζ) (η := m.η) (ω := Hy.humans) hu.hξ.ne' (inv_pos.2 hE0) hω
    fun h => (hp h).le
  rw [Real.rpow_neg (inv_pos.2 hE0).le] at h7
  rw [← inv_mul_le_iff₀ (Real.rpow_pos_of_pos (inv_pos.2 hE0) _), ← h7]
  refine lowWeight_anti hu.hζ hu.hξ hu.hη hω (fun h => add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (expFactor_pos _ _).le (by linarith [hge h]))) fun h => ?_
  have h10 : expFactor (m.ζ * m.ωH) (-σ) ≤ E⁻¹ := by
    rw [hE, expFactor, expFactor, ← Real.exp_neg, mul_neg, neg_neg, neg_neg]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hσ.2.trans (hℓ' i x)) hρ)
  have h11 := mul_le_mul h10 (hfull h).2 (by linarith [hge h]) (inv_pos.2 hE0).le
  show 1 + _ ≤ E⁻¹ * (C h - lam * σ)
  linarith

/-- **At every time of a stay the mean lack of power is at most by a small share above the lack of
power of the mean count.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`: the number of the events of each stay, the same in every draw, and their times
  (implicit)
* `ℓ`, `ℓ'`, `hℓ`, `hℓ0`, `hℓ'`: the lengths of the stays, not negative and at most `ℓ'` (the first
  two implicit)
* `lam`, `hlam`, `hr`: the events come at the rate `lam`, not negative, during every stay (the first
  one implicit)
* `hind`: the times of any two events of a stay are independent
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `δ`, `hδ0`, `hδ`, `hshare`: the events of the stay are at most the share `δ`, not negative and
  below 1, of what lies ahead (the first one implicit)
* `R`, `hR`, `hrest`: at least the count `R`, positive, lies beyond the stay (the first one
  implicit)
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result is an inequality; its first factor is 1 without a discount, `ω_H = 0`. -/
theorem meanLow_le (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ') (hℓ' : ∀ i x, ℓ i x ≤ ℓ') (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (fun _ => n i x) (τ i x) lam (ℓ i x))
    (hind : ∀ i x, Pairwise fun j k => IndepFun (τ i x j) (τ i x k) μ) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hshare : ∀ h, (n i x : ℝ) ≤ δ * Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {R : ℝ} (hR : 0 < R)
    (hrest : ∀ h, n i x + R ≤ Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (ℓ i x)) :
    Hy.meanLow m μ (fun i x _ => n i x) τ W ⟨i, x⟩ up σ ≤
      (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ ^ (m.η / m.ζ) *
        (meanFactor m.ζ m.ξ m.η (1 - δ) (1 / R) * Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ) := by
  have hE2 : expFactor (m.ζ * m.ωH) (2 * ℓ') =
      expFactor (m.ζ * m.ωH) ℓ' * expFactor (m.ζ * m.ωH) ℓ' := by rw [two_mul, expFactor_add]
  have hEi : 0 < (expFactor (m.ζ * m.ωH) ℓ')⁻¹ := inv_pos.2 (expFactor_pos _ _)
  have hnum := fun i x => (hr i x).number_eq hlam (hℓ i x)
  have hfull := fun h => rate_le_full (m := m) hl hs hu hℓ hlam W hh hx h hσ
  have h3 := (meanLow_le_full hl hs hu hℓ0 hℓ' hr hW hh hx σ).2
  simp only [hnum] at h3
  have h2 := ((hr i x).mean_low_le hlam (hℓ i x) (hind i x) hu.hζ hu.hξ hu.hη hs.humans_pos hδ0 hδ
    (fun h => (hshare h).trans (mul_le_mul_of_nonneg_left (hfull h).1 hδ0)) hR
    (fun h => (hrest h).trans (hfull h).1) hσ).2
  have h6 := (full_le_rateLow hl hs hu hℓ hℓ' hlam hW hh hx hσ).2
  have hF := zero_le_one.trans (one_le_meanFactor hu hδ hR)
  have hEp : 0 ≤ (expFactor (m.ζ * m.ωH) ℓ')⁻¹ ^ (m.η / m.ζ) := Real.rpow_nonneg hEi.le _
  refine h3.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h6 hF))
    hEp).trans_eq ?_)
  rw [hE2, mul_inv, Real.mul_rpow hEi.le hEi.le]
  ring

/-- **From the lack of power at every time to the mean count of powerlessness.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`: the numbers of the events of the stays, in every draw at most `N`, and their
  times (the first three implicit)
* `ℓ`, `hℓ`, `hm`: the lengths of the stays, not negative (the first one implicit)
* `lam`, `hlam`, `hr`: the events come at the rate `lam`, not negative, during every stay (the first
  one implicit)
* `W`, `hW`: the counts at the edge, at least 1 (the first one implicit)
* `F`, `hF`, `hlow`: a number that is at least 1, and at every time of every stay the mean lack of
  power is at most `F` times that of the formula (the first one implicit)
* `VLbar`, `hb`: the powerlessness at the edge, not negative (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem mean_drawVL_le_of (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : Ω → ℕ} {n : (i : ι) → St i → Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {F : ℝ} (hF : 1 ≤ F)
    (hlow : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ σ ∈ Set.Icc 0 (ℓ i x),
        Hy.meanLow m μ n τ W ⟨i, x⟩ up σ ≤ F * Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ)
    {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 ≤ VLbar s) (s : Sit ι St) :
    ∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ ≤ F * Hy.rateVL m ℓ 1 lam W VLbar s := by
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  rw [(integral_drawVL hl hs hf hu hN hℓ hm hr hW VLbar s).2, rateVL, ← stayLow_smul hl hf]
  refine stayLow_mono hl hs hf (fun s hh he => ?_) (fun d => (expFactor_pos _ d).le)
    (fun s => le_mul_of_one_le_left (hb s) hF) s
  rcases s with _ | ⟨⟨i, x⟩, up⟩
  · exact absurd he (by simp [atEdge])
  · show ∫ σ in (0 : ℝ)..ℓ i x, expFactor m.ωr σ * Hy.meanLow m μ n τ W ⟨i, x⟩ up σ ≤
      F * ∫ σ in (0 : ℝ)..ℓ i x, expFactor m.ωr σ * Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (hℓ i x)
      (integral_tickStay hl hs hu hℓ hm hr hW0 hh he).2.2
      ((intervalIntegrable_rateLow hl hs hu hℓ one_pos hlam hW0 hh he).1.const_mul _) fun σ hσ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hlow i x up hh he σ hσ) (expFactor_pos _ _).le

/-- **From the lack of power at every time to the long-term power in bits.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`, `ℓ`, `hℓ`, `hm`, `lam`, `hlam`, `hr`, `W`, `hW`: the events, the lengths of
  the stays, the rate and the counts at the edge, as in `mean_drawVL_le_of` (those without `h`
  implicit)
* `ℓ'`, `hℓ0`: a length, not negative (the first one implicit)
* `F`, `hF`, `hlow`: a number that is at least 1, and at every time of every stay the mean lack of
  power is at most `e^(2 η ω_H ℓ') F` times that of the formula (the first one implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem rateL_le_mean_of (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : Ω → ℕ} {n : (i : ι) → St i → Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ') {F : ℝ} (hF : 1 ≤ F)
    (hlow : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ σ ∈ Set.Icc 0 (ℓ i x), Hy.meanLow m μ n τ W ⟨i, x⟩ up σ ≤
        (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ ^ (m.η / m.ζ) *
          (F * Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ))
    {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.rateL m ℓ 1 lam W VLbar s ≤ levelL m.η (∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ) +
      1 / m.η * Real.logb 2 F + 2 * m.ωH * ℓ' / Real.log 2 := by
  have hη := hu.hη
  have hζ := hu.hζ
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  have hpos := rateVL_pos hl hs hf hu hℓ one_pos hlam hW0 hb s
  have hmean := hpos.trans_le (rateVL_le_mean hl hs hf hu hN hℓ hm hlam hr hW VLbar s).2
  have hEp : 0 < (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ := inv_pos.2 (expFactor_pos _ _)
  have hB : 1 ≤ (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ ^ (m.η / m.ζ) :=
    Real.one_le_rpow ((one_le_inv₀ (expFactor_pos _ _)).2 (expFactor_le_one
      (mul_nonneg hu.hζ.le hu.hH) (mul_nonneg zero_le_two hℓ0))) (div_pos hu.hη hu.hζ).le
  have h1 := mean_drawVL_le_of hl hs hf hu hN hℓ hm hlam hr hW
    (one_le_mul_of_one_le_of_one_le hB hF)
    (fun i x up hh hx σ hσ => (hlow i x up hh hx σ hσ).trans_eq (mul_assoc _ _ _).symm)
      (fun s => (hb s).le) s
  have hF0 : 0 < F := one_pos.trans_le hF
  have h2 := levelL_anti hη hmean h1
  rw [mul_assoc, levelL_scaled hη.ne' m.ζ hEp (mul_pos hF0 hpos)] at h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e1 : 1 / m.ζ * Real.logb 2 (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ =
      2 * m.ωH * ℓ' / Real.log 2 := by
    rw [Real.logb, Real.log_inv, expFactor, Real.log_exp]
    field_simp
  have e2 : levelL m.η (F * Hy.rateVL m ℓ 1 lam W VLbar s) =
      Hy.rateL m ℓ 1 lam W VLbar s - 1 / m.η * Real.logb 2 F := by
    rw [rateL, levelL, levelL, Real.logb_mul hF0.ne' hpos.ne']
    ring
  rw [e1, e2] at h2
  linarith

/-- **The mean count of powerlessness is at most by a small share above that of the formula with the
mean count.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`: the number of the events of each stay, the same in every draw and at most
  `N`, and their times (the first three implicit)
* `ℓ`, `ℓ'`, `hℓ`, `hℓ0`, `hℓ'`, `hm`: the lengths of the stays, not negative and at most `ℓ'` (the
  first two implicit)
* `lam`, `hlam`, `hr`: the events come at the rate `lam`, not negative, during every stay (the first
  one implicit)
* `hind`: the times of any two events of a stay are independent
* `W`, `hW`: the counts at the edge, at least 1 (the first one implicit)
* `δ`, `hδ0`, `hδ`, `hshare`: the events of a stay are at most the share `δ`, not negative and below
  1, of what lies ahead at its beginning (the first one implicit)
* `R`, `hR`, `hrest`: at least the count `R`, positive, lies beyond every stay (the first one
  implicit)
* `VLbar`, `hb`: the powerlessness at the edge, not negative (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem mean_drawVL_le (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : ℕ} (hN : ∀ i x, n i x ≤ N) (hℓ : ∀ i x, 0 ≤ ℓ i x) {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ')
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (fun _ => n i x) (τ i x) lam (ℓ i x))
    (hind : ∀ i x, Pairwise fun j k => IndepFun (τ i x j) (τ i x k) μ) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hshare : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, (n i x : ℝ) ≤ δ * Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {R : ℝ} (hR : 0 < R)
    (hrest : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, n i x + R ≤ Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 ≤ VLbar s) (s : Sit ι St) :
    ∫ ω, Hy.drawVL m (fun _ => N) (fun i x _ => n i x) τ W VLbar s ω ∂μ ≤
      (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ ^ (m.η / m.ζ) *
        (meanFactor m.ζ m.ξ m.η (1 - δ) (1 / R) * Hy.rateVL m ℓ 1 lam W VLbar s) := by
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  have hB : 1 ≤ (expFactor (m.ζ * m.ωH) (2 * ℓ'))⁻¹ ^ (m.η / m.ζ) :=
    Real.one_le_rpow ((one_le_inv₀ (expFactor_pos _ _)).2 (expFactor_le_one
      (mul_nonneg hu.hζ.le hu.hH) (mul_nonneg zero_le_two hℓ0))) (div_pos hu.hη hu.hζ).le
  rw [← mul_assoc]
  exact mean_drawVL_le_of hl hs hf hu (N := fun _ => N) (n := fun i x _ => n i x)
    (fun i x _ => hN i x) hℓ hm hlam hr hW
    (one_le_mul_of_one_le_of_one_le hB (one_le_meanFactor hu hδ hR))
    (fun i x up hh hx σ hσ => (meanLow_le hl hs hu hℓ hℓ0 hℓ' hlam hr hind hW0 hh hx hδ0 hδ
      (hshare i x up hh hx) hR (hrest i x up hh hx) hσ).trans_eq (mul_assoc _ _ _).symm) hb s

/-- **How far the formula with the mean count is above the mean over all models that record the
events**: at most `(θ + 1) (1 − δ)^(−(θ+2)) / (ζ R ln 2) + 2 ω_H ℓ'/ln 2` bits, with
`θ = max(ξ, η)/ζ`.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`, `ℓ`, `ℓ'`, `hℓ`, `hℓ0`, `hℓ'`, `hm`, `lam`, `hlam`, `hr`, `hind`, `W`, `hW`:
  the events, the lengths of the stays, the rate and the counts at the edge, as in `mean_drawVL_le`
  (those without `h` implicit)
* `δ`, `hδ0`, `hδ`, `hshare`: the events of a stay are at most the share `δ`, not negative and below
  1, of what lies ahead at its beginning (the first one implicit)
* `R`, `hR`, `hrest`: at least the count `R`, positive, lies beyond every stay (the first one
  implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem rateL_le_mean (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : ℕ} (hN : ∀ i x, n i x ≤ N) (hℓ : ∀ i x, 0 ≤ ℓ i x) {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ')
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (fun _ => n i x) (τ i x) lam (ℓ i x))
    (hind : ∀ i x, Pairwise fun j k => IndepFun (τ i x j) (τ i x k) μ) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hshare : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, (n i x : ℝ) ≤ δ * Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {R : ℝ} (hR : 0 < R)
    (hrest : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, n i x + R ≤ Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.rateL m ℓ 1 lam W VLbar s ≤
      levelL m.η (∫ ω, Hy.drawVL m (fun _ => N) (fun i x _ => n i x) τ W VLbar s ω ∂μ) +
        (max (m.ξ / m.ζ) (m.η / m.ζ) + 1) *
          (1 - δ) ^ (-(max (m.ξ / m.ζ) (m.η / m.ζ) + 2)) / (m.ζ * R * Real.log 2) +
        2 * m.ωH * ℓ' / Real.log 2 := by
  have hη := hu.hη
  have hζ := hu.hζ
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  have hF := one_le_meanFactor hu hδ hR
  have h1 := rateL_le_mean_of hl hs hf hu (N := fun _ => N) (n := fun i x _ => n i x)
    (fun i x _ => hN i x) hℓ hm hlam hr hW hℓ0 hF
    (fun i x up hh hx σ hσ => meanLow_le hl hs hu hℓ hℓ0 hℓ' hlam hr hind hW0 hh hx hδ0 hδ
      (hshare i x up hh hx) hR (hrest i x up hh hx) hσ) hb s
  suffices h : 1 / m.η * Real.logb 2 (meanFactor m.ζ m.ξ m.η (1 - δ) (1 / R)) ≤
      (max (m.ξ / m.ζ) (m.η / m.ζ) + 1) * (1 - δ) ^ (-(max (m.ξ / m.ζ) (m.η / m.ζ) + 2)) /
        (m.ζ * R * Real.log 2) by linarith
  -- the logarithm of the factor
  set θ := max (m.ξ / m.ζ) (m.η / m.ζ) with hθ
  have eF : meanFactor m.ζ m.ξ m.η (1 - δ) (1 / R) =
      1 + m.η / m.ζ * ((θ + 1) * (1 - δ) ^ (-(θ + 2))) * (1 / R) := by
    rw [meanFactor, ← hθ]
    ring
  have h4 := Real.log_le_sub_one_of_pos (one_pos.trans_le hF)
  rw [eF] at h4 ⊢
  have h5 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4
    (Real.log_pos one_lt_two).le) (one_div_pos.2 hη).le
  refine h5.trans_eq ?_
  have := (Real.log_pos one_lt_two).ne'
  field_simp
  ring

/-- **The error falls like one over the rate**: if every stay is at least `ℓ₀` long, the formula
with the mean count is above the mean over all models that record the events by at most
`(θ + 1) (1 − δ)^(−(θ+3)) / (ζ λ ℓ₀ ln 2) + 2 ω_H ℓ'/ln 2` bits, with `θ = max(ξ, η)/ζ`.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`, `ℓ`, `ℓ'`, `hℓ`, `hℓ0`, `hℓ'`, `hm`, `lam`, `hr`, `hind`, `W`, `hW`: the
  events, the lengths of the stays, the rate and the counts at the edge, as in `mean_drawVL_le`
  (those without `h` implicit)
* `hlam`: the rate is positive
* `ℓ₀`, `hpos`, `hmin`: every stay is at least as long as `ℓ₀`, which is positive (the first one
  implicit)
* `δ`, `hδ0`, `hδ`, `hshare`: the events of a stay are at most the share `δ`, not negative and below
  1, of what lies ahead at its beginning (the first one implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem rateL_le_mean_rate (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : ℕ} (hN : ∀ i x, n i x ≤ N) (hℓ : ∀ i x, 0 ≤ ℓ i x) {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ')
    (hℓ' : ∀ i x, ℓ i x ≤ ℓ')
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) (hlam : 0 < lam) {ℓ₀ : ℝ}
    (hpos : 0 < ℓ₀) (hmin : ∀ i x, (Hy.model i).terminal x = false → ℓ₀ ≤ ℓ i x)
    (hr : ∀ i x, ComesAtRate μ (fun _ => n i x) (τ i x) lam (ℓ i x))
    (hind : ∀ i x, Pairwise fun j k => IndepFun (τ i x j) (τ i x k) μ) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hshare : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, (n i x : ℝ) ≤ δ * Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up)) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.rateL m ℓ 1 lam W VLbar s ≤
      levelL m.η (∫ ω, Hy.drawVL m (fun _ => N) (fun i x _ => n i x) τ W VLbar s ω ∂μ) +
        (max (m.ξ / m.ζ) (m.η / m.ζ) + 1) *
          (1 - δ) ^ (-(max (m.ξ / m.ζ) (m.η / m.ζ) + 3)) / (m.ζ * (lam * ℓ₀) * Real.log 2) +
        2 * m.ωH * ℓ' / Real.log 2 := by
  have hd : 0 < 1 - δ := sub_pos.2 hδ
  have hR : 0 < (1 - δ) * (lam * ℓ₀) := mul_pos hd (mul_pos hlam hpos)
  refine (rateL_le_mean hl hs hf hu hN hℓ hℓ0 hℓ' hm hlam.le hr hind hW hδ0 hδ hshare hR
    (fun i x up hh hx h => ?_) hb s).trans_eq ?_
  · have h1 := hshare i x up hh hx h
    have h2 := (hr i x).number_eq hlam.le (hℓ i x)
    have h3 := mul_le_mul_of_nonneg_left (hmin i x hx) hlam.le
    have h4 := (le_rateCount (m := m) hl hs hu hℓ zero_le_one hlam.le
      (fun h s => zero_le_one.trans (hW h s)) h).1 (⟨i, x⟩ :: up)
    -- the whole count is at least the number of events of the stay
    have h5 : lam * ℓ₀ ≤ Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) := by
      have := mul_le_of_le_one_left h4 hδ.le
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hd.le
    linarith
  · have e : (1 - δ) ^ (-(max (m.ξ / m.ζ) (m.η / m.ζ) + 3)) =
        (1 - δ) ^ (-(max (m.ξ / m.ζ) (m.η / m.ζ) + 2)) / (1 - δ) := by
      rw [← Real.rpow_sub_one hd.ne']
      congr 1
      ring
    rw [e]
    have := hd.ne'
    have := hu.hζ.ne'
    have := (mul_pos hlam hpos).ne'
    have := (Real.log_pos one_lt_two).ne'
    congr 2
    field_simp

end Hierarchy

end SafeAgents
