import Trial.Power.RefineTimeMetric
import Trial.Power.RefineTimeRandom

/-!
# Independent events at evenly spread times are evenly spread in the limit

Events of a stay of the length `ℓ` come at the times `ℓ U₀, ℓ U₁, …` with pairwise independent
numbers `Uₖ`, each with the uniform law on `[0, 1]`. A record of the rate `λ` keeps the first `m` of
them, with `m/λ` near `ℓ`, and puts them in order (`sortedTimes`).

* `evenlySpread_random`: for almost every draw these records are evenly spread in the limit
  (`EvenlySpread`): by the strong law of large numbers for the events before each rational time, and
  between rational times because the number of events grows with the time.
* **`denseRecords_random`**: in a hierarchy with countably many states almost every draw gives ever
  denser records (`Hierarchy.DenseRecords`). So everything that `RefineTimeDense.lean` and
  `RefineTimeRule.lean` show for such records holds for almost every draw, for all situations at
  once.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

/-- The number of events up to a time, for events put in order.

* `m`: the number of events
* `τ`: their times
* `s`: the time

The result is an equality of real numbers. -/
theorem upTo_sortedTimes (m : ℕ) (τ : ℕ → ℝ) (s : ℝ) :
    (upTo m (sortedTimes m τ) s : ℝ) = ∑ k ∈ Finset.range m, if τ k ≤ s then (1 : ℝ) else 0 := by
  rw [upTo_eq_sum, sum_sortedTimes m τ fun x => if x ≤ s then (1 : ℝ) else 0]

/-- A function that grows and that has the right limits at all rational times has them at all times.

* `J`, `l`: the indices and the filter that says "in the limit" (implicit)
* `F`, `hF`, `h0`: functions of the time that grow and are not negative (the first one implicit)
* `ℓ`: the length of the stay (implicit)
* `hq`: at every rational time from 0 to `ℓ` the limit is this time, and at `ℓ` it is at least `ℓ`
* `hℓ`: at `ℓ` the limit is `ℓ`
* `s`, `hs`, `hs'`: a time from 0 to `ℓ` (the first one implicit)

The result is a limit. -/
theorem tendsto_of_rat {J : Type*} {l : Filter J} {F : J → ℝ → ℝ} (hF : ∀ᶠ j in l, Monotone (F j))
    (h0 : ∀ᶠ j in l, ∀ s, 0 ≤ F j s) {ℓ : ℝ}
    (hq : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ ℓ → Tendsto (fun j => F j q) l (𝓝 q))
    (hℓ : Tendsto (fun j => F j ℓ) l (𝓝 ℓ)) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ ℓ) :
    Tendsto (fun j => F j s) l (𝓝 s) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact h0.mono fun j hj => ha0.trans_le (hj s)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
      filter_upwards [hF, (hq q (ha0.trans hq1.le) (hq2.le.trans hs')).eventually
        (lt_mem_nhds hq1)] with j h1 h2
      exact h2.trans_le (h1 hq2.le)
  · rcases hs'.eq_or_lt with rfl | hlt
    · exact hℓ.eventually (gt_mem_nhds ha)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min ha hlt)
      filter_upwards [hF, (hq q (hs.trans hq1.le) (hq2.le.trans (min_le_right _ _))).eventually
        (gt_mem_nhds (hq2.trans_le (min_le_left _ _)))] with j h1 h2
      exact (h1 hq1.le).trans_lt h2

/-- **Independent events at uniformly spread times are evenly spread in the limit**, for almost
every draw.

* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `U`, `hU`: pairwise independent numbers with the uniform law on `[0, 1]` (the first one implicit)
* `ℓ`, `hℓ`: the length of the stay, not negative (the first one implicit)
* `I`, `l`, `lam`, `hlam`: the records and their rates, which grow without bound (the first three
  implicit)
* `m`, `hm`: the numbers of the events of each record; divided by the rate they tend to `ℓ` (the
  first one implicit)

The result is a statement for almost every draw. -/
theorem evenlySpread_random {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : ℕ → Ω → ℝ}
    (hU : IsSplit μ (volume.restrict (Set.Icc 0 1)) U) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {I : Type*}
    {l : Filter I} {lam : I → ℝ} (hlam : Tendsto lam l atTop) {m : I → ℕ}
    (hm : Tendsto (fun j => (m j : ℝ) / lam j) l (𝓝 ℓ)) :
    ∀ᵐ ω ∂μ, EvenlySpread l lam m (fun j => sortedTimes (m j) fun k => ℓ * U k ω) ℓ := by
  -- almost surely all numbers lie between 0 and 1
  have hmem : ∀ᵐ ω ∂μ, ∀ k, U k ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.2 fun k => by
    have h1 : ∀ᵐ x ∂(μ.map (U k)), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hU.law k]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (hU.meas k) h1
  -- the numbers of events before all rational times
  have hrat : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ ℓ → Tendsto (fun j =>
      (upTo (m j) (sortedTimes (m j) fun k => ℓ * U k ω) q : ℝ) / lam j) l (𝓝 q) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ ℓ
    swap
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hq
    rcases hℓ.eq_or_lt with rfl | hpos
    · have hq0 : (q : ℝ) = 0 := le_antisymm hq.2 hq.1
      refine Eventually.of_forall fun ω _ _ => ?_
      rw [hq0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
      · filter_upwards [hlam.eventually_gt_atTop 0] with j hj
        positivity
      · filter_upwards [hlam.eventually_gt_atTop 0] with j hj
        exact div_le_div_of_nonneg_right (Nat.cast_le.2 (upTo_le _ _ _)) hj.le
    · set f : ℝ → ℝ := fun x => if ℓ * x ≤ q then 1 else 0 with hf
      have hS : MeasurableSet {x : ℝ | ℓ * x ≤ q} :=
        measurableSet_le (measurable_const.mul measurable_id) measurable_const
      have hfm : Measurable f := Measurable.ite hS measurable_const measurable_const
      have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => by
        rw [hf]
        dsimp only
        split_ifs <;> simp
      have hi : Integrable (fun ω => f (U 0 ω)) μ := by
        have h1 : Integrable f (volume.restrict (Set.Icc 0 1)) :=
          Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall hfb)
        rw [← hU.law 0] at h1
        exact h1.comp_aemeasurable (hU.meas 0)
      have hid : ∀ k, IdentDistrib (U k) (U 0) μ μ := fun k =>
        ⟨hU.meas k, hU.meas 0, by rw [hU.law k, hU.law 0]⟩
      have h2 := strong_law_ae_real (fun k ω => f (U k ω)) hi
        (fun k l hkl => (hU.indep hkl).comp hfm hfm) fun k => (hid k).comp hfm
      have e : ∫ ω, f (U 0 ω) ∂μ = q / ℓ := by
        have e1 : ∫ ω, f (U 0 ω) ∂μ = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
          rw [← hU.law 0, integral_map (hU.meas 0) hfm.aestronglyMeasurable]
        have e2 : f = Set.indicator {x : ℝ | ℓ * x ≤ q} 1 := by
          funext x
          simp [hf, Set.indicator_apply]
        have hq1 : (q : ℝ) / ℓ ≤ 1 := (div_le_one hpos).2 hq.2
        have e3 : {x : ℝ | ℓ * x ≤ q} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (q / ℓ) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, le_div_iff₀ hpos]
          constructor
          · rintro ⟨h1, h2, _⟩
            exact ⟨h2, by linarith⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by linarith, h1, ((le_div_iff₀ hpos).2 h2).trans hq1⟩
        rw [e1, e2, integral_indicator_one hS, measureReal_restrict_apply hS, e3,
          Real.volume_real_Icc_of_le (div_nonneg hq.1 hpos.le), sub_zero]
      rw [e] at h2
      have hmR : Tendsto (fun j => (m j : ℝ)) l atTop := by
        refine (hm.pos_mul_atTop hpos hlam).congr' ?_
        filter_upwards [hlam.eventually_gt_atTop 0] with j hj
        exact div_mul_cancel₀ _ hj.ne'
      have hmN : Tendsto m l atTop := tendsto_natCast_atTop_iff.1 hmR
      filter_upwards [h2] with ω h3 _ _
      have h4 := (h3.comp hmN).mul hm
      rw [div_mul_cancel₀ _ hpos.ne'] at h4
      refine h4.congr' ?_
      filter_upwards [hmN.eventually_gt_atTop 0] with j hj
      have hj' : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj.ne'
      rw [upTo_sortedTimes]
      exact div_mul_div_cancel₀ hj'
  filter_upwards [hmem, hrat] with ω h1 h2
  have h3 : ∀ k, 0 ≤ ℓ * U k ω := fun k => mul_nonneg hℓ (h1 k).1
  have h4 : ∀ k, ℓ * U k ω ≤ ℓ := fun k => mul_le_of_le_one_right hℓ (h1 k).2
  refine ⟨fun j => rfl, fun j k hk => sortedTimes_le_succ (fun k _ => h3 k) hk, fun j =>
    sortedTimes_le hℓ (fun k _ => h4 k) _ le_rfl, fun s hs hs' => ?_⟩
  refine tendsto_of_rat (F := fun j s => (upTo (m j) (sortedTimes (m j) fun k => ℓ * U k ω) s : ℝ) /
    lam j) ?_ ?_ h2 ?_ hs hs'
  · filter_upwards [hlam.eventually_gt_atTop 0] with j hj a b hab
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (upTo_mono _ _ hab)) hj.le
  · filter_upwards [hlam.eventually_gt_atTop 0] with j hj a
    positivity
  · refine hm.congr fun j => ?_
    rw [upTo_sortedTimes, Finset.sum_congr rfl fun k _ => ite_eq_left (h4 k), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]

/-- **Almost every draw of independent events gives ever denser records**, in all states of a
hierarchy at once.

* `ι`, `St`, `[Countable ι]`, `[∀ i, Countable (St i)]`: countably many models with countably many
  states each (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `U`, `hU`: for each state pairwise independent numbers with the uniform law on `[0, 1]` (the first
  one implicit)
* `ℓ`, `hℓ`: the lengths of the stays, not negative (the first one implicit)
* `I`, `l`, `lam`, `hlam`: the records and their rates, which grow without bound (the first three
  implicit)
* `m`, `N`, `hN`, `hm`: the numbers of the events and bounds on them; divided by the rate the
  numbers tend to the length of the stay (the first two implicit)

The result is a statement for almost every draw. -/
theorem denseRecords_random {ι : Type} {St : ι → Type} [Countable ι] [∀ i, Countable (St i)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : (i : ι) → St i → ℕ → Ω → ℝ}
    (hU : ∀ i x, IsSplit μ (volume.restrict (Set.Icc 0 1)) (U i x)) {ℓ : (i : ι) → St i → ℝ}
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {I : Type*} {l : Filter I} {lam : I → ℝ} (hlam : Tendsto lam l atTop)
    {m : I → (i : ι) → St i → ℕ} {N : I → ℕ} (hN : ∀ j i x, m j i x ≤ N j)
    (hm : ∀ i x, Tendsto (fun j => (m j i x : ℝ) / lam j) l (𝓝 (ℓ i x))) :
    ∀ᵐ ω ∂μ, Hierarchy.DenseRecords l lam N m
      (fun j i x => sortedTimes (m j i x) fun k => ℓ i x * U i x k ω) ℓ := by
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun x =>
    evenlySpread_random (hU i x) (hℓ i x) hlam (hm i x)] with ω h
  exact ⟨h, hN, hlam, hℓ⟩

end SafeAgents
