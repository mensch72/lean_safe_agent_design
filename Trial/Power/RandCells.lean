import Trial.Power.RandCount

/-!
# Trial: a random time between two times with finitely many values

Every law of a time on `[0, ∞)` with at most the mass 1 is between two laws with finitely many
values, one that is sooner (`le_soonLaw`) and one that is later (`lateLaw_le`), whose discounted
probabilities converge to its own (`tendsto_soonLaw`, `tendsto_lateLaw`). The sooner law rounds a
time down to a multiple of `1/(n+1)` and stops at `n + 1`; the later law rounds up and drops the
times from `n + 1` on.

With this a statement on laws with finitely many values passes to all laws, if a function of the
law is monotone in it (`RandCountIff.lean`).

**Status**: technical; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set Filter WholeCount
open scoped ENNReal Topology

/-! ### Rounding to finitely many values -/

section Cells

variable {n : ℕ} {g : ℝ → Fin n} {c : Fin n → ℝ} {m : Measure ℝ}

/-- **The law of a time after sorting it into finitely many cells.**

* `n`: the grid (implicit)
* `g`: the cell of a time
* `c`: the value that stands for a cell
* `m`: the law of the time

The result is the law of `c (g t)`, a finite combination of times. -/
noncomputable def cellLaw (g : ℝ → Fin n) (c : Fin n → ℝ) (m : Measure ℝ) : Meas ℝ ℝ :=
  ∑ i, (m (g ⁻¹' {i})).toReal • Meas.pure (c i)

/-- a weight of the law of the cells is not negative.

* `n`: the grid (implicit)
* `g`: the cell of a time (implicit)
* `c`: the value that stands for a cell (implicit)
* `m`: the law of the time (implicit)
* `d`: a time

The result is `0 ≤ cellLaw g c m d`. -/
theorem cellLaw_nonneg (d : ℝ) : 0 ≤ cellLaw g c m d := by
  rw [cellLaw, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Meas.pure, Finsupp.single_apply]
  split
  · exact mul_nonneg ENNReal.toReal_nonneg zero_le_one
  · rw [mul_zero]

/-- the expectation under the law of the cells.

* `n`: the grid (implicit)
* `g`: the cell of a time (implicit)
* `c`: the value that stands for a cell (implicit)
* `m`: the law of the time (implicit)
* `f`: the function of the time

The result is the sum over the cells. -/
theorem expect_cellLaw (f : ℝ → ℝ) :
    Meas.expect (cellLaw g c m) f = ∑ i, (m (g ⁻¹' {i})).toReal * f (c i) := by
  classical
  have key : ∀ s : Finset (Fin n),
      Meas.expect (∑ i ∈ s, (m (g ⁻¹' {i})).toReal • Meas.pure (c i) : Meas ℝ ℝ) f =
        ∑ i ∈ s, (m (g ⁻¹' {i})).toReal * f (c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, Meas.expect_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Meas.expect_add, ih, Meas.expect_smul,
        Meas.expect_pure, smul_eq_mul]
  exact key Finset.univ

/-- **The law of the cells is the law of `c (g t)`.**

* `n`: the grid (implicit)
* `[MeasureTheory.IsFiniteMeasure m]`: the measure is finite
* `g`: the cell of a time (implicit)
* `c`: the value that stands for a cell (implicit)
* `m`: the law of the time (implicit)
* `hg`: `g` is measurable

The result is `lawMeasure (cellLaw g c m) = m.map (c ∘ g)`. -/
theorem lawMeasure_cellLaw [IsFiniteMeasure m] (hg : Measurable g) :
    lawMeasure (cellLaw g c m) = m.map (c ∘ g) := measure_ext_indicator fun B hB => by
  have hc : Measurable c := measurable_of_finite c
  have hi : Measurable (B.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hB
  rw [integral_lawMeasure cellLaw_nonneg, expect_cellLaw,
    integral_map (hc.comp hg).aemeasurable hi.aestronglyMeasurable]
  have e : ∫ t, B.indicator (1 : ℝ → ℝ) ((c ∘ g) t) ∂m =
      ∫ i, B.indicator (1 : ℝ → ℝ) (c i) ∂m.map g :=
    (integral_map hg.aemeasurable (hi.comp hc).aestronglyMeasurable).symm
  rw [e, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, Measure.real, Measure.map_apply hg (measurableSet_singleton i)]

/-- the law of the cells is the law of a wait.

* `n`: the grid (implicit)
* `g`: the cell of a time (implicit)
* `c`: the value that stands for a cell (implicit)
* `m`: the law of the time (implicit)
* `h`: the law of the time is one
* `hg`: `g` is measurable
* `hc`: no cell stands for a negative time

The result is `IsWaitLaw (cellLaw g c m)`. -/
theorem isWaitLaw_cellLaw (h : IsTimeLaw m) (hg : Measurable g) (hc : ∀ i, 0 ≤ c i) :
    IsWaitLaw (cellLaw g c m) := by
  classical
  have := h.finite
  refine ⟨⟨(Meas.nonNeg_iff _).2 cellLaw_nonneg, ?_⟩, fun d hd => ?_⟩
  · rw [Meas.mass_eq_expect, expect_cellLaw]
    simp only [mul_one]
    have e : ∑ i, (m (g ⁻¹' {i})).toReal = (m univ).toReal := by
      have h2 := integral_fintype (μ := m.map g) (f := fun _ => (1 : ℝ)) Integrable.of_finite
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at h2
      rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Measure.map_apply hg (measurableSet_singleton i)]
    rw [e]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h.le_one)
  · have hs := Finsupp.support_finsetSum hd
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hs
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))]
    exact hc i

/-- the expectation under the law of the cells as an integral.

* `n`: the grid (implicit)
* `g`: the cell of a time (implicit)
* `c`: the value that stands for a cell (implicit)
* `m`: the law of the time (implicit)
* `h`: the law of the time is a law of a wait
* `hg`: `g` is measurable
* `f`: the function of the time

The result is `E[f] = ∫ f (c (g t)) dm(t)`. -/
theorem expect_cellLaw_eq (h : IsTimeLaw m) (hg : Measurable g) (f : ℝ → ℝ) :
    Meas.expect (cellLaw g c m) f = ∫ t, f (c (g t)) ∂m := by
  have := h.finite
  have h2 := integral_fintype (μ := m.map g) (f := fun i => f (c i)) Integrable.of_finite
  rw [integral_map hg.aemeasurable (measurable_of_finite _).aestronglyMeasurable] at h2
  rw [expect_cellLaw, h2]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.real, Measure.map_apply hg (measurableSet_singleton i), smul_eq_mul]

end Cells

/-! ### The grid with the step `1/(n+1)` -/

/-- **The cell of a time on the grid** with the step `1/(n+1)`; the last cell is all times from
`n + 1` on.

* `n`: the number of the grid
* `t`: the time

The result is the number of the cell. -/
noncomputable def gridCell (n : ℕ) (t : ℝ) : Fin ((n + 1) * (n + 1) + 1) :=
  ⟨min ⌊t * (n + 1)⌋₊ ((n + 1) * (n + 1)), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- **The first time of a cell** of the grid.

* `n`: the number of the grid
* `i`: the cell

The result is `i/(n+1)`. -/
noncomputable def gridDown (n : ℕ) (i : Fin ((n + 1) * (n + 1) + 1)) : ℝ := i.val / (n + 1)

/-- the cell of a time is a measurable function.

* `n`: the number of the grid

The result is that measurability. -/
theorem measurable_gridCell (n : ℕ) : Measurable (gridCell n) :=
  (measurable_from_top (f := fun k : ℕ => (⟨min k ((n + 1) * (n + 1)),
    Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin ((n + 1) * (n + 1) + 1)))).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const _))

/-- the first time of a cell is not negative.

* `n`, `i`: the grid and the cell (implicit)

The result is `0 ≤ gridDown n i`. -/
theorem gridDown_nonneg {n : ℕ} (i : Fin ((n + 1) * (n + 1) + 1)) : 0 ≤ gridDown n i := by
  unfold gridDown
  positivity

/-- rounding down.

* `n`: the grid (implicit)
* `t`: the time (implicit)
* `ht`: it is not negative

The result is that the first time of the cell of `t` is at most `t`. -/
theorem gridDown_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) : gridDown n (gridCell n t) ≤ t := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [gridDown, div_le_iff₀ hn]
  have h : (gridCell n t).val ≤ ⌊t * ((n : ℝ) + 1)⌋₊ := min_le_left _ _
  exact (Nat.cast_le.2 h).trans (Nat.floor_le (mul_nonneg ht hn.le))

/-- the error of rounding.

* `n`: the grid (implicit)
* `t`: the time (implicit)
* `h`: it is before `n + 1`

The result is that `t` is before the end of its cell. -/
theorem lt_gridDown_add {n : ℕ} {t : ℝ} (h : t < n + 1) :
    t < gridDown n (gridCell n t) + 1 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hf : ⌊t * (n + 1)⌋₊ ≤ (n + 1) * (n + 1) := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_mul_of_nonneg_right h.le hn.le
  have e : (gridCell n t).val = ⌊t * ((n : ℝ) + 1)⌋₊ := min_eq_left hf
  rw [gridDown, e, ← add_div, lt_div_iff₀ hn]
  exact Nat.lt_floor_add_one _

/-- the rounded times converge.

* `t`: the time (implicit)
* `ht`: it is not negative

The result is that limit. -/
theorem tendsto_gridDown {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => gridDown n (gridCell n t)) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun n => gridDown_le ht)
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
  have h : t < (n : ℝ) + 1 := lt_of_le_of_lt ((Nat.le_ceil t).trans (by exact_mod_cast hn))
    (lt_add_one _)
  exact (sub_lt_iff_lt_add.2 (lt_gridDown_add h)).le

/-! ### The squeeze -/

section Squeeze

variable {m : Measure ℝ} {ω : ℝ}

/-- **The sooner law**: every time is rounded down to the grid, and stops at `n + 1`.

* `n`: the grid
* `m`: the law of the time

The result is a law with finitely many values. -/
noncomputable def soonLaw (n : ℕ) (m : Measure ℝ) : Meas ℝ ℝ :=
  cellLaw (gridCell n) (gridDown n) m

/-- **The later law**: every time before `n + 1` is rounded up to the grid, later times are dropped.

* `n`: the grid
* `m`: the law of the time

The result is a law with finitely many values. -/
noncomputable def lateLaw (n : ℕ) (m : Measure ℝ) : Meas ℝ ℝ :=
  cellLaw (gridCell n) (fun i => gridDown n i + 1 / (n + 1)) (m.restrict (Iio (n + 1)))

/-- the sooner law is a law of a wait.

* `m`: the law of the time (implicit)
* `h`: `m` is one
* `n`: the grid

The result is `IsWaitLaw (soonLaw n m)`. -/
theorem isWaitLaw_soonLaw (h : IsTimeLaw m) (n : ℕ) : IsWaitLaw (soonLaw n m) :=
  isWaitLaw_cellLaw h (measurable_gridCell n) gridDown_nonneg

/-- the later law is a law of a wait.

* `m`: the law of the time (implicit)
* `h`: `m` is one
* `n`: the grid

The result is `IsWaitLaw (lateLaw n m)`. -/
theorem isWaitLaw_lateLaw (h : IsTimeLaw m) (n : ℕ) : IsWaitLaw (lateLaw n m) :=
  isWaitLaw_cellLaw (h.mono Measure.restrict_le_self) (measurable_gridCell n) fun i =>
    add_nonneg (gridDown_nonneg i) (by positivity)

/-- the sooner law is sooner.

* `m`: the law of the time (implicit)
* `h`: `m` is a law of a wait
* `n`: the grid
* `t`: a time

The result is that by `t` the arrival is at least as likely under it. -/
theorem le_soonLaw (h : IsTimeLaw m) (n : ℕ) (t : ℝ) :
    m (Iic t) ≤ lawMeasure (soonLaw n m) (Iic t) := by
  have := h.finite
  rw [soonLaw, lawMeasure_cellLaw (measurable_gridCell n),
    Measure.map_apply ((measurable_of_finite _).comp (measurable_gridCell n)) measurableSet_Iic]
  refine measure_mono_ae ?_
  filter_upwards [h.ae_nonneg] with x hx hxt
  exact (gridDown_le hx).trans hxt

/-- the later law is later.

* `m`: the law of the time (implicit)
* `h`: `m` is a law of a wait
* `n`: the grid
* `t`: a time

The result is that by `t` the arrival is at most as likely under it. -/
theorem lateLaw_le (h : IsTimeLaw m) (n : ℕ) (t : ℝ) :
    lawMeasure (lateLaw n m) (Iic t) ≤ m (Iic t) := by
  have := h.finite
  have hm : Measurable ((fun i => gridDown n i + 1 / ((n : ℝ) + 1)) ∘ gridCell n) :=
    (measurable_of_finite _).comp (measurable_gridCell n)
  rw [lateLaw, lawMeasure_cellLaw (measurable_gridCell n), Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply (hm measurableSet_Iic)]
  exact measure_mono fun x hx => (lt_gridDown_add hx.2).le.trans hx.1

/-- the discount is a continuous function of the time.

* `ω`: the discount rate

The result is that continuity. -/
theorem continuous_expFactor (ω : ℝ) : Continuous (expFactor ω) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id).neg

/-- the discounted probabilities of the sooner laws converge.

* `m`: the law of the time (implicit)
* `ω`: the discount rate (implicit)
* `h`: `m` is a law of a wait
* `hω`: the discount rate `ω` is not negative

The result is that limit. -/
theorem tendsto_soonLaw (h : IsTimeLaw m) (hω : 0 ≤ ω) :
    Tendsto (fun n => Meas.expect (soonLaw n m) (expFactor ω)) atTop (𝓝 (laplace ω m)) := by
  have := h.finite
  simp only [soonLaw, expect_cellLaw_eq h (measurable_gridCell _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n =>
    ((measurable_of_finite fun i => expFactor ω (gridDown n i)).comp
      (measurable_gridCell n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun t => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_pos (show 0 < expFactor ω _ from Real.exp_pos _)]
    exact expFactor_le_one hω (gridDown_nonneg _)
  · filter_upwards [h.ae_nonneg] with t ht
    exact ((continuous_expFactor ω).tendsto t).comp (tendsto_gridDown ht)

/-- the discounted probabilities of the later laws converge.

* `m`: the law of the time (implicit)
* `ω`: the discount rate (implicit)
* `h`: `m` is a law of a wait
* `hω`: the discount rate `ω` is not negative

The result is that limit. -/
theorem tendsto_lateLaw (h : IsTimeLaw m) (hω : 0 ≤ ω) :
    Tendsto (fun n => Meas.expect (lateLaw n m) (expFactor ω)) atTop (𝓝 (laplace ω m)) := by
  have := h.finite
  have e : ∀ n : ℕ, Meas.expect (lateLaw n m) (expFactor ω) =
      ∫ t, (Iio ((n : ℝ) + 1)).indicator
        (fun t => expFactor ω (gridDown n (gridCell n t) + 1 / (n + 1))) t ∂m := fun n => by
    rw [lateLaw, expect_cellLaw_eq (h.mono Measure.restrict_le_self) (measurable_gridCell n),
      integral_indicator measurableSet_Iio]
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n =>
    (((measurable_of_finite fun i => expFactor ω (gridDown n i + 1 / ((n : ℝ) + 1))).comp
      (measurable_gridCell n)).indicator measurableSet_Iio).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun t => ?_) ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < expFactor ω _ from Real.exp_pos _)]
    exact expFactor_le_one hω (add_nonneg (gridDown_nonneg _) (by positivity))
  · filter_upwards [h.ae_nonneg] with t ht
    have h1 : Tendsto (fun n : ℕ => gridDown n (gridCell n t) + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_gridDown ht).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine Tendsto.congr' ?_ (((continuous_expFactor ω).tendsto t).comp h1)
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
    have h3 : t < (n : ℝ) + 1 := lt_of_le_of_lt ((Nat.le_ceil t).trans (by exact_mod_cast hn))
      (lt_add_one _)
    rw [indicator_of_mem (show t ∈ Iio ((n : ℝ) + 1) from h3)]
    rfl

end Squeeze

end SafeAgents
