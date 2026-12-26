import Trial.GoalFree.WideNow

/-!
# Power without goals: random times split off the outcome (trial, for review)

In a wide prospect the time may depend on the outcome. The upper bound of `WideUpper.lean` compares
such a prospect with two unrelated steps: first the outcome comes by itself and at once, then a wait
is chosen among all random waits that have a given discounted chance. Here is the wait that has to
be chosen after each outcome.

* `clamp K s`: the time `s`, cut off below 0 and above `K`. For a high `K` this changes the
  discount by at most `ε` (`exists_clamp`).
* `cutDisc μ r K y`: the mean discount of the cut time, given the outcome `y`.
* `pace μ v r K d y`: the law of the wait after the outcome `y`: the law of the cut time given `y`,
  times a chance at most 1, so that its mean discount is at most `exp (-(r * K))`.
* `pace_law`: if the density `d` leaves a little room above the discounted law of `μ`, then an
  outcome of the density `d` with this wait does at least as well as `μ`, thinned by the factor
  `exp (-(r * K))`, for every set of outcomes and every time.

**Status**: no definition for review, only means of proof; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory Pool

open scoped ENNReal NNReal

namespace GoalFree

/-! ### Times that are cut off -/

/-- **A time that is cut off** below 0 and above `K`.

* `K`: the latest time
* `s`: the time

The result is a time between 0 and `K`. -/
noncomputable def clamp (K s : ℝ) : ℝ := max 0 (min s K)

/-- Cutting off a time is measurable.

* `K`: the latest time

The result is this fact. -/
theorem measurable_clamp (K : ℝ) : Measurable (clamp K) := by
  unfold clamp
  fun_prop

/-- A cut time is not negative.

* `K`: the latest time
* `s`: the time

The result is the inequality. -/
theorem clamp_nonneg (K s : ℝ) : 0 ≤ clamp K s := le_max_left _ _

/-- A cut time is not later than the latest one.

* `hK`: `0 ≤ K`
* `K`: the latest time (implicit), with `hK`: it is not negative
* `s`: the time

The result is the inequality. -/
theorem clamp_le {K : ℝ} (hK : 0 ≤ K) (s : ℝ) : clamp K s ≤ K := max_le hK (min_le_right _ _)

/-- Cutting off does not make a time later than a later time.

* `h`, `ht`: `s ≤ t`; `0 ≤ t`
* `K`: the latest time
* `s`, `t`: the two times (implicit), with `h`: the first is not later, and `ht`: the second is not
  negative

The result is the inequality. -/
theorem clamp_le_of_le (K : ℝ) {s t : ℝ} (h : s ≤ t) (ht : 0 ≤ t) : clamp K s ≤ t :=
  max_le ht ((min_le_left _ _).trans h)

/-- **A high latest time changes the discount by little.**

* `hr`, `hε`: `0 ≤ r`; `0 < ε`
* `r`: the rate (implicit), with `hr`: it is not negative
* `ε`: the change allowed (implicit), with `hε`: it is positive

The result is such a latest time. -/
theorem exists_clamp {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∃ K, 0 ≤ K ∧
    ∀ s, Real.exp (-(r * clamp K s)) ≤ Real.exp (-(r * s)) + ε := by
  rcases hr.eq_or_lt with rfl | hr'
  · exact ⟨0, le_rfl, fun s => by simp [hε.le]⟩
  · refine ⟨|Real.log ε| / r, by positivity, fun s => ?_⟩
    rcases le_total s 0 with h | h
    · have : clamp (|Real.log ε| / r) s = 0 := max_eq_left ((min_le_left _ _).trans h)
      rw [this, mul_zero, neg_zero, Real.exp_zero]
      have : 1 ≤ Real.exp (-(r * s)) := Real.one_le_exp (by nlinarith)
      linarith
    · rcases le_total s (|Real.log ε| / r) with h' | h'
      · have : clamp (|Real.log ε| / r) s = s := by
          unfold clamp
          rw [min_eq_left h', max_eq_right h]
        rw [this]
        linarith
      · have : clamp (|Real.log ε| / r) s = |Real.log ε| / r := by
          unfold clamp
          rw [min_eq_right h', max_eq_right (by positivity)]
        rw [this, mul_div_cancel₀ _ hr'.ne']
        have h2 : Real.exp (-|Real.log ε|) ≤ ε := by
          calc Real.exp (-|Real.log ε|) ≤ Real.exp (Real.log ε) :=
                Real.exp_le_exp.2 (neg_abs_le _)
            _ = ε := Real.exp_log hε
        have := Real.exp_pos (-(r * s))
        linarith

/-- The discount of a cut time is measurable.

* `r`, `K`: the rate and the latest time

The result is this fact. -/
theorem measurable_cut (r K : ℝ) :
    Measurable fun s => ENNReal.ofReal (Real.exp (-(r * clamp K s))) := by
  have := measurable_clamp K
  fun_prop

/-! ### The time after each outcome -/

section Split

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure (Ω × ℝ)) [IsFiniteMeasure μ] (v : Measure Ω)

/-- **The outcome first, then the time**: an integral over both, by the density of the outcome and
the law of the time given the outcome.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`, `[MeasureTheory.SigmaFinite v]`: the
  measurable sets of `Ω`; the measure is finite; the measure is σ-finite
* `hac`, `hG`, `hE`: `μ.fst.AbsolutelyContinuous v`; `Measurable G`; `MeasurableSet E`
* `μ`: the measure of the outcome and the time, with `hac`: outcomes without volume are not reached
* `v`: the volume
* `G`: the integrand (implicit), with `hG`: it is measurable
* `E`: the set of outcomes (implicit), with `hE`: it is measurable

The result is the equation. -/
theorem lintegral_split [SigmaFinite v] (hac : μ.fst ≪ v) {G : Ω × ℝ → ℝ≥0∞} (hG : Measurable G)
    {E : Set Ω} (hE : MeasurableSet E) : ∫⁻ p in E ×ˢ univ, G p ∂μ =
      ∫⁻ y in E, μ.fst.rnDeriv v y * ∫⁻ s, G (y, s) ∂μ.condKernel y ∂v := by
  have hm : Measurable fun y => ∫⁻ s, G (y, s) ∂μ.condKernel y := hG.lintegral_kernel_prod_right'
  conv_lhs => rw [← μ.disintegrate μ.condKernel]
  rw [Measure.setLIntegral_compProd hG hE MeasurableSet.univ]
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (Measure.measurable_rnDeriv _ _) _ hE]
  · refine setLIntegral_congr_fun hE fun y _ => ?_
    simp
  · simpa using hm

/-- **The mean discount of the cut time, given the outcome.**

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `μ`: the measure of the outcome and the time
* `r`, `K`: the rate and the latest time
* `y`: the outcome

The result is a number, between 0 and 1 if the rate is not negative. -/
noncomputable def cutDisc (r K : ℝ) (y : Ω) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (Real.exp (-(r * clamp K s))) ∂μ.condKernel y

/-- This mean discount is measurable in the outcome.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `μ`: the measure of the outcome and the time
* `r`, `K`: the rate and the latest time

The result is this fact. -/
theorem measurable_cutDisc (r K : ℝ) : Measurable (cutDisc μ r K) := by
  have hm : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (-(r * clamp K p.2))) :=
    (measurable_cut r K).comp measurable_snd
  exact hm.lintegral_kernel_prod_right'

/-- It is at least the discount of the latest time.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `hr`, `hK`: `0 ≤ r`; `0 ≤ K`
* `μ`: the measure of the outcome and the time
* `r`, `K`: the rate and the latest time (implicit), with `hr`, `hK`: they are not negative
* `y`: the outcome

The result is the inequality. -/
theorem cutDisc_ge {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (y : Ω) :
    ENNReal.ofReal (Real.exp (-(r * K))) ≤ cutDisc μ r K y := by
  calc ENNReal.ofReal (Real.exp (-(r * K)))
      = ∫⁻ _, ENNReal.ofReal (Real.exp (-(r * K))) ∂μ.condKernel y := by simp
    _ ≤ _ := lintegral_mono fun s => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left (clamp_le hK s) hr)))

/-- **With the cut time the discounted density stays below `d`**, if `d` leaves room above the
discounted law.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`, `[MeasureTheory.SigmaFinite v]`: the
  measurable sets of `Ω`; the measure is finite; the measure is σ-finite
* `hac`, `hε`, `hC`: `μ.fst.AbsolutelyContinuous v`; `0 ≤ ε`; `∀ (B : Set Ω), MeasurableSet B → μ (B
  ×ˢ Set.univ) ≤ C * v B`
* `hK`: `∀ (s : ℝ), Real.exp (-(r * GoalFree.clamp K s)) ≤ Real.exp (-(r * s)) + ε`
* `hd`: `∀ (B : Set Ω), MeasurableSet B → (GoalFree.discLaw r μ) B + ENNReal.ofReal ε * (C * v B) ≤
  ∫⁻ (y : Ω) in B, d y ∂v`
* `μ`: the measure of the outcome and the time, with `hac`: outcomes without volume are not reached
* `v`: the volume
* `r`, `K`, `ε`: the rate, the latest time and the change of the discount (implicit), with `hε`: the
  change is not negative, and `hK`: cutting off changes the discount by no more
* `C`: the bound of the density (implicit), with `hC`: it is one
* `d`: the density with room (implicit), with `hd`: on each set it is at least the discounted law
  and `ε C` times the volume

The result is the inequality for almost all outcomes. -/
theorem density_cut_le [SigmaFinite v] {r K ε : ℝ} (hac : μ.fst ≪ v) {C : ℝ≥0∞} {d : Ω → ℝ≥0∞} (hε : 0 ≤ ε)
    (hK : ∀ s, Real.exp (-(r * clamp K s)) ≤ Real.exp (-(r * s)) + ε)
    (hC : ∀ B, MeasurableSet B → μ (B ×ˢ univ) ≤ C * v B)
    (hd : ∀ B, MeasurableSet B →
      discLaw r μ B + ENNReal.ofReal ε * (C * v B) ≤ ∫⁻ y in B, d y ∂v) :
    (fun y => μ.fst.rnDeriv v y * cutDisc μ r K y) ≤ᵐ[v] d := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    ((Measure.measurable_rnDeriv _ _).mul (measurable_cutDisc μ r K)) fun B hB _ => ?_
  have hm : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (-(r * clamp K p.2))) :=
    (measurable_cut r K).comp measurable_snd
  have he : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (-(r * p.2))) := by fun_prop
  calc ∫⁻ y in B, μ.fst.rnDeriv v y * cutDisc μ r K y ∂v
      = ∫⁻ p in B ×ˢ univ, ENNReal.ofReal (Real.exp (-(r * clamp K p.2))) ∂μ :=
        (lintegral_split μ v hac hm hB).symm
    _ ≤ ∫⁻ p in B ×ˢ univ, (ENNReal.ofReal (Real.exp (-(r * p.2))) + ENNReal.ofReal ε) ∂μ :=
        lintegral_mono fun p => by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le hε]
          exact ENNReal.ofReal_le_ofReal (hK p.2)
    _ = discLaw r μ B + ENNReal.ofReal ε * μ (B ×ˢ univ) := by
        rw [lintegral_add_left he, setLIntegral_const, discLaw_apply r μ hB,
          ← lintegral_indicator (hB.prod MeasurableSet.univ)]
        congr 1
        refine lintegral_congr fun p => ?_
        by_cases h : p.1 ∈ B <;> simp [h]
    _ ≤ discLaw r μ B + ENNReal.ofReal ε * (C * v B) := by
        gcongr
        exact hC B hB
    _ ≤ _ := hd B hB

/-- **The chance of the wait after an outcome**: so small that the mean discount of the wait is at
most `exp (-(r * K))` (`paceWeight_mul_le`).

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `μ`: the measure of the outcome and the time
* `v`: the volume
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect
* `y`: the outcome

The result is a number, at most 1 if the rate and the latest time are not negative. -/
noncomputable def paceWeight (r K : ℝ) (d : Ω → ℝ≥0∞) (y : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(r * K))) * μ.fst.rnDeriv v y /
    max (d y) (μ.fst.rnDeriv v y * cutDisc μ r K y)

/-- **The law of the wait after an outcome**: the law of the cut time given this outcome, times the
chance `paceWeight`.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `μ`: the measure of the outcome and the time
* `v`: the volume
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect
* `y`: the outcome

The result is a measure on the times. -/
noncomputable def pace (r K : ℝ) (d : Ω → ℝ≥0∞) (y : Ω) : Measure ℝ :=
  paceWeight μ v r K d y • (μ.condKernel y).map (clamp K)

variable {μ v}

/-- The mean discount of the wait is at most the discount of the latest time.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect
* `y`: the outcome

The result is the inequality. -/
theorem paceWeight_mul_le (r K : ℝ) (d : Ω → ℝ≥0∞) (y : Ω) :
    paceWeight μ v r K d y * cutDisc μ r K y ≤ ENNReal.ofReal (Real.exp (-(r * K))) := by
  unfold paceWeight
  set c := ENNReal.ofReal (Real.exp (-(r * K)))
  set ρ := μ.fst.rnDeriv v y
  set D := cutDisc μ r K y
  calc c * ρ / max (d y) (ρ * D) * D = c * (ρ * D / max (d y) (ρ * D)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ ≤ c * 1 := by
        gcongr
        exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_max_right _ _)
    _ = c := mul_one c

/-- This chance is at most 1.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `hr`, `hK`: `0 ≤ r`; `0 ≤ K`
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time (implicit), with `hr`, `hK`: they are not negative
* `d`: the density of the other prospect
* `y`: the outcome

The result is the inequality. -/
theorem paceWeight_le_one {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (d : Ω → ℝ≥0∞) (y : Ω) :
    paceWeight μ v r K d y ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, mul_comm]
  exact (mul_le_mul_right (cutDisc_ge μ hr hK y) _).trans (le_max_right _ _)

/-- Where the density `d` leaves room, this chance times `d` is the density of the outcome times the
discount of the latest time.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `h0`, `h1`, `h`: `d y ≠ 0`; `d y ≠ ⊤`; `μ.fst.rnDeriv v y * GoalFree.cutDisc μ r K y ≤ d y`
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time (implicit)
* `d`, `y`: the density and the outcome (implicit), with `h0`, `h1`: the density is neither 0 nor
  infinite there, and `h`: it leaves room

The result is the equation. -/
theorem paceWeight_mul {r K : ℝ} {d : Ω → ℝ≥0∞} {y : Ω} (h0 : d y ≠ 0) (h1 : d y ≠ ∞)
    (h : μ.fst.rnDeriv v y * cutDisc μ r K y ≤ d y) :
    paceWeight μ v r K d y * d y = ENNReal.ofReal (Real.exp (-(r * K))) * μ.fst.rnDeriv v y := by
  unfold paceWeight
  rw [max_eq_left h, ENNReal.div_mul_cancel h0 h1]

/-- This chance is measurable in the outcome.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `hd`: `Measurable d`
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect (implicit), with `hd`: it is measurable

The result is this fact. -/
theorem measurable_paceWeight (r K : ℝ) {d : Ω → ℝ≥0∞} (hd : Measurable d) :
    Measurable (paceWeight μ v r K d) := by
  have h1 := Measure.measurable_rnDeriv μ.fst v
  exact (h1.const_mul _).div (hd.max (h1.mul (measurable_cutDisc μ r K)))

/-- The chance that the wait lies in a set of times.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `hE`: `MeasurableSet E`
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect
* `y`: the outcome
* `E`: the set of times (implicit), with `hE`: it is measurable

The result is the equation. -/
theorem pace_apply (r K : ℝ) (d : Ω → ℝ≥0∞) (y : Ω) {E : Set ℝ} (hE : MeasurableSet E) :
    pace μ v r K d y E = paceWeight μ v r K d y * μ.condKernel y (clamp K ⁻¹' E) := by
  unfold pace
  rw [_root_.smul_apply, Measure.map_apply (measurable_clamp K) hE]
  rfl

/-- The mean discount of the wait.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect
* `y`: the outcome

The result is the equation. -/
theorem meanDisc_pace (r K : ℝ) (d : Ω → ℝ≥0∞) (y : Ω) :
    meanDisc r (pace μ v r K d y) = paceWeight μ v r K d y * cutDisc μ r K y := by
  unfold pace
  have he : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(r * s))) := by fun_prop
  rw [meanDisc_smul]
  congr 1
  exact lintegral_map he (measurable_clamp K)

/-- The wait ends with a chance of at most 1.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `hr`, `hK`: `0 ≤ r`; `0 ≤ K`
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time (implicit), with `hr`, `hK`: they are not negative
* `d`: the density of the other prospect
* `y`: the outcome

The result is the inequality. -/
theorem pace_univ {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (d : Ω → ℝ≥0∞) (y : Ω) :
    pace μ v r K d y univ ≤ 1 := by
  rw [pace_apply r K d y MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
  exact paceWeight_le_one hr hK d y

/-- The wait does not end before the time 0.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect
* `y`: the outcome

The result is the equation. -/
theorem pace_later (r K : ℝ) (d : Ω → ℝ≥0∞) (y : Ω) : pace μ v r K d y (Iio 0) = 0 := by
  rw [pace_apply r K d y measurableSet_Iio]
  have : clamp K ⁻¹' Iio 0 = ∅ := by
    ext s
    simp [clamp_nonneg]
  rw [this, measure_empty, mul_zero]

/-- The law of the wait is measurable in the outcome.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`: the measurable sets of `Ω`; the
  measure is finite
* `hd`: `Measurable d`
* `μ`, `v`: the measure and the volume (implicit)
* `r`, `K`: the rate and the latest time
* `d`: the density of the other prospect (implicit), with `hd`: it is measurable

The result is this fact. -/
theorem measurable_pace (r K : ℝ) {d : Ω → ℝ≥0∞} (hd : Measurable d) :
    Measurable (pace μ v r K d) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp only [pace_apply r K d _ hE]
  exact (measurable_paceWeight r K hd).mul
    (μ.condKernel.measurable_coe (measurable_clamp K hE))

/-- **An outcome of the density `d`, and then this wait, does at least as well as `μ`, thinned**,
for every set of outcomes and every time.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.IsFiniteMeasure μ]`, `[MeasureTheory.SigmaFinite v]`: the
  measurable sets of `Ω`; the measure is finite; the measure is σ-finite
* `hac`, `hd0`, `hd1`, `hε`: `μ.fst.AbsolutelyContinuous v`; `∀ (y : Ω), d y ≠ 0`; `∀ (y : Ω), d y ≠
  ⊤`; `0 ≤ ε`
* `hC`, `hB`: `∀ (B : Set Ω), MeasurableSet B → μ (B ×ˢ Set.univ) ≤ C * v B`; `MeasurableSet B`
* `hK`: `∀ (s : ℝ), Real.exp (-(r * GoalFree.clamp K s)) ≤ Real.exp (-(r * s)) + ε`
* `hdC`: `∀ (B : Set Ω), MeasurableSet B → (GoalFree.discLaw r μ) B + ENNReal.ofReal ε * (C * v B) ≤
  ∫⁻ (y : Ω) in B, d y ∂v`
* `μ`: the measure of the outcome and the time (implicit), with `hac`: outcomes without volume are
  not reached
* `v`: the volume (implicit)
* `r`, `K`, `ε`: the rate, the latest time and the change of the discount (implicit), with `hε`: the
  change is not negative, and `hK`: cutting off changes the discount by no more
* `hlater`: nothing comes before the time 0
* `C`: the bound of the density (implicit), with `hC`: it is one
* `d`: the density with room (implicit), with `hd0`, `hd1`: it is neither 0 nor infinite, and `hdC`:
  on each set it is at least the discounted law and `ε C` times the volume
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `t`: the time

The result is the inequality. -/
theorem pace_law [SigmaFinite v] {r K ε : ℝ} (hac : μ.fst ≪ v)
    (hlater : μ (univ ×ˢ Iio 0) = 0) {C : ℝ≥0∞} {d : Ω → ℝ≥0∞} (hd0 : ∀ y, d y ≠ 0)
    (hd1 : ∀ y, d y ≠ ∞) (hε : 0 ≤ ε)
    (hK : ∀ s, Real.exp (-(r * clamp K s)) ≤ Real.exp (-(r * s)) + ε)
    (hC : ∀ B, MeasurableSet B → μ (B ×ˢ univ) ≤ C * v B)
    (hdC : ∀ B, MeasurableSet B →
      discLaw r μ B + ENNReal.ofReal ε * (C * v B) ≤ ∫⁻ y in B, d y ∂v)
    {B : Set Ω} (hB : MeasurableSet B) (t : ℝ) :
    ENNReal.ofReal (Real.exp (-(r * K))) * μ (B ×ˢ Iic t) ≤
      ∫⁻ y in B, pace μ v r K d y (Iic t) * d y ∂v := by
  rcases lt_or_ge t 0 with ht | ht
  · have h0 : μ (B ×ˢ Iic t) = 0 := measure_mono_null
      (prod_mono (subset_univ _) fun s hs => lt_of_le_of_lt hs ht) hlater
    rw [h0, mul_zero]
    exact zero_le
  · have hm : Measurable fun p : Ω × ℝ => (univ ×ˢ Iic t).indicator (1 : Ω × ℝ → ℝ≥0∞) p :=
      measurable_one.indicator (MeasurableSet.univ.prod measurableSet_Iic)
    have h1 : μ (B ×ˢ Iic t) =
        ∫⁻ y in B, μ.fst.rnDeriv v y * μ.condKernel y (Iic t) ∂v := by
      have h2 := lintegral_split μ v hac hm hB
      rw [lintegral_indicator_one (MeasurableSet.univ.prod measurableSet_Iic),
        Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Iic), prod_inter_prod,
        univ_inter, inter_univ] at h2
      rw [h2]
      refine lintegral_congr fun y => ?_
      congr 1
      rw [← lintegral_indicator_one measurableSet_Iic]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Iic t <;> simp [indicator, hs]
    have hq : Measurable fun y => μ.fst.rnDeriv v y * μ.condKernel y (Iic t) :=
      (Measure.measurable_rnDeriv _ _).mul (μ.condKernel.measurable_coe measurableSet_Iic)
    rw [h1, ← lintegral_const_mul _ hq]
    refine lintegral_mono_ae ((ae_restrict_of_ae (density_cut_le μ v hac hε hK hC hdC)).mono
      fun y hy => ?_)
    rw [pace_apply r K d y measurableSet_Iic, mul_right_comm, paceWeight_mul (hd0 y) (hd1 y) hy,
      ← mul_assoc]
    gcongr
    exact fun s hs => clamp_le_of_le K hs ht

end Split

end GoalFree

end SafeAgents
