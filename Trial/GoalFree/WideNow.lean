import Trial.GoalFree.WideFinite

/-!
# Power without goals: prospects with one plan and without a wait (trial, for review)

The upper bound of `WideUpper.lean` compares a prospect with one in which the outcome comes by
itself, now, with a density that has finitely many values. Here the power of such a prospect is
bounded.

* `nowAlone v d`: one plan; the outcome has the density `d` for the volume `v`, and it is there at
  once.
* `strata v g x`: the same with finitely many outcomes: only the level `g y` of the outcome is
  told, and `x` gives the density on each level.
* `FiveOn.nowAlone_le`: a metric that meets the five axioms gives the first no more power than the
  second. For the first comes from the second by a change that nobody steers: within a level the
  outcome is drawn according to the volume.

**Status**: no definition for review, only means of proof; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory Pool

open scoped ENNReal NNReal

namespace GoalFree

variable {D : WideProspect → Prop} {Y : WideProspect → EReal}

/-- **One plan and no wait**: the outcome has the density `d` for the volume `v`, and it is there at
once.

* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `Ω`: the outcomes (implicit)
* `v`: the volume
* `d`: the density of the outcome

The result is a wide prospect with one plan. -/
noncomputable def nowAlone {Ω : Type} [MeasurableSpace Ω] (v : Measure Ω) (d : Ω → ℝ≥0∞) :
    WideProspect where
  Out := Ω
  Opt := Unit
  law := fun _ => (v.withDensity d).map fun y => (y, 0)
  vol := v

section Now

variable {Ω : Type} [MeasurableSpace Ω] {v : Measure Ω} {d : Ω → ℝ≥0∞}

/-- The law of this prospect: the integral of the density, if the time 0 is asked for.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hB`, `hE`: `MeasurableSet B`; `MeasurableSet E`
* `v`: the volume (implicit)
* `d`: the density (implicit)
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `E`: the set of times (implicit), with `hE`: it is measurable

The result is the equation. -/
theorem nowAlone_apply {B : Set Ω} (hB : MeasurableSet B) {E : Set ℝ} (hE : MeasurableSet E) :
    (nowAlone v d).law () (B ×ˢ E) = E.indicator (fun _ => ∫⁻ y in B, d y ∂v) 0 := by
  classical
  have hm : Measurable fun y : Ω => (y, (0 : ℝ)) := by fun_prop
  refine (Measure.map_apply hm (hB.prod hE)).trans ?_
  by_cases h : (0 : ℝ) ∈ E
  · rw [indicator_of_mem h, mk_preimage_prod_left h, withDensity_apply _ hB]
  · rw [indicator_of_notMem h, mk_preimage_prod_left_eq_empty h, measure_empty]

/-- The chance to reach anything is the integral of the density.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `v`: the volume (implicit)
* `d`: the density (implicit)

The result is the equation. -/
theorem nowAlone_univ : (nowAlone v d).law () univ = ∫⁻ y, d y ∂v := by
  refine ((congrArg _ univ_prod_univ.symm).trans
    (nowAlone_apply MeasurableSet.univ MeasurableSet.univ)).trans ?_
  rw [indicator_of_mem (mem_univ _), Measure.restrict_univ]

/-- The laws of a wide prospect hold for a σ-finite volume.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.SigmaFinite v]`: the measurable sets of `Ω`; the measure is
  σ-finite
* `v`: the volume (implicit)
* `d`: the density (implicit)
* `h1`, `h0`: the chances add up to at most 1, and not to 0

The result is the laws of a wide prospect. -/
theorem nowAlone_ok [SigmaFinite v] (h1 : ∫⁻ y, d y ∂v ≤ 1) (h0 : ∫⁻ y, d y ∂v ≠ 0) :
    (nowAlone v d).Ok where
  mass := fun _ => nowAlone_univ.trans_le h1
  later := fun _ => by
    refine (nowAlone_apply MeasurableSet.univ measurableSet_Iio).trans ?_
    simp
  sigma := inferInstanceAs (SigmaFinite v)
  null := fun _ B hB h => by
    refine (nowAlone_apply hB MeasurableSet.univ).trans ?_
    rw [indicator_of_mem (mem_univ _)]
    exact setLIntegral_measure_zero _ _ h
  some := ⟨(), fun h => h0 (by rw [← nowAlone_univ, h]; rfl)⟩

/-- It is bounded for a finite volume and a bounded density.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hv`, `hC`: `v Set.univ ≠ ⊤`; `∀ (y : Ω), d y ≤ ↑C`
* `v`: the volume (implicit), with `hv`: it is finite
* `d`: the density (implicit)
* `h1`, `h0`: the chances add up to at most 1, and not to 0
* `C`: the bound (implicit), with `hC`: the density stays below it

The result is the conditions of a bounded prospect. -/
theorem nowAlone_bounded (hv : v univ ≠ ∞) (h1 : ∫⁻ y, d y ∂v ≤ 1) (h0 : ∫⁻ y, d y ∂v ≠ 0)
    {C : ℝ≥0} (hC : ∀ y, d y ≤ C) : (nowAlone v d).Bounded :=
  have : IsFiniteMeasure v := ⟨hv.lt_top⟩
  { toOk := nowAlone_ok h1 h0
    finite := hv
    dense := ⟨C, fun _ B hB => by
      refine (nowAlone_apply hB MeasurableSet.univ).trans_le ?_
      rw [indicator_of_mem (mem_univ _)]
      exact (lintegral_mono hC).trans (le_of_eq (setLIntegral_const _ _))⟩ }

/-- **The value of this prospect** is the integral of the power `ζ` of the density.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.SigmaFinite v]`: the measurable sets of `Ω`; the measure is
  σ-finite
* `hd`: `Measurable d`
* `v`: the volume (implicit)
* `d`: the density (implicit), with `hd`: it is measurable
* `ζ`: the exponent
* `r`: the rate

The result is the equation. -/
theorem nowAlone_value (hd : Measurable d) [SigmaFinite v] (ζ r : ℝ) :
    wideValue ζ r (nowAlone v d) = ∫⁻ y, d y ^ ζ ∂v := by
  refine WideProspect.value_of_density (S := nowAlone v d) (inferInstanceAs (SigmaFinite v)) hd ?_ ζ
  refine le_antisymm (iSup_le fun _ => le_of_eq ?_) ((le_of_eq ?_).trans
    (le_iSup (fun a => (nowAlone v d).disc r a) ())) <;>
  · refine Measure.ext fun B hB => ?_
    have hm : Measurable fun y : Ω => (y, (0 : ℝ)) := by fun_prop
    have h2 : discLaw r ((nowAlone v d).law ()) B = v.withDensity d B := by
      refine (discLaw_apply r _ hB).trans ?_
      refine (lintegral_map ?_ hm).trans ?_
      · exact (by fun_prop : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (-(r * p.2)))).mul
          ((measurable_one.indicator hB).comp measurable_fst)
      · simp only [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        exact lintegral_indicator_one hB
    first
    | exact h2
    | exact h2.symm

end Now

/-! ### Densities with finitely many values -/

section Strata

variable {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] (v : Measure Ω) (g : Ω → ι) (x : ι → ℝ≥0∞)

/-- **The levels of a density**, as a prospect with finitely many outcomes: the outcome is one of
the levels with a positive volume; it is there at once, with the chance that the density gives this
level, and it has the volume of the level.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`: the measurable sets of `Ω`; `ι` is finite
* `v`: the volume of the outcomes
* `g`: the level of each outcome
* `x`: the density on each level

The result is a prospect with one plan. -/
noncomputable def strata : Prospect where
  Out := {j : ι // v (g ⁻¹' {j}) ≠ 0}
  fin := by classical infer_instance
  Opt := Unit
  law := fun _ j => (x j.1 * v (g ⁻¹' {j.1})) • Measure.dirac 0
  vol := fun j => (v (g ⁻¹' {j.1})).toReal

variable {v g x}

/-- A sum over the levels is an integral over the outcomes.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: the
  measurable sets of `Ω`; `ι` is finite; the measurable sets of `ι`; every set in `ι` is measurable
* `x`: an element of `ι → ENNReal`
* `hg`, `hμ`: `Measurable g`; `μ.AbsolutelyContinuous v`
* `v`: the volume (implicit)
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `μ`: a measure (implicit), with `hμ`: it has the null sets of the volume
* `f`: a number for each level

The result is the equation. -/
theorem sum_strata (hg : Measurable g) {μ : Measure Ω} (hμ : μ ≪ v) (f : ι → ℝ≥0∞) :
    ∑ j : (strata v g x).Out, f j.1 * μ (g ⁻¹' {j.1}) = ∫⁻ y, f (g y) ∂μ := by
  classical
  have hf : Measurable f := Measurable.of_discrete
  rw [← lintegral_map hf hg, lintegral_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => v (g ⁻¹' {j}) ≠ 0)]
  have h0 : ∑ j : {j // ¬v (g ⁻¹' {j}) ≠ 0}, f j.1 * μ.map g {j.1} = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [Measure.map_apply hg (MeasurableSet.of_discrete), hμ (not_not.1 j.2), mul_zero]
  rw [h0, add_zero]
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun j _ => ?_
  · exact ⟨fun _ => Finset.mem_univ _, fun _ => (strata v g x).fin.complete j⟩
  · rw [Measure.map_apply hg (MeasurableSet.of_discrete)]

/-- The laws of a prospect hold for the levels.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: the
  measurable sets of `Ω`; `ι` is finite; the measurable sets of `ι`; every set in `ι` is measurable
* `hg`, `hv`: `Measurable g`; `v Set.univ ≠ ⊤`
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `v`: the volume (implicit), with `hv`: it is finite
* `x`: the density on each level (implicit)
* `h1`, `h0`: the chances add up to at most 1, and not to 0

The result is the laws of a prospect with finitely many outcomes. -/
theorem strata_ok (hg : Measurable g) (hv : v univ ≠ ∞) (h1 : ∫⁻ y, x (g y) ∂v ≤ 1)
    (h0 : ∫⁻ y, x (g y) ∂v ≠ 0) : (strata v g x).Ok where
  mass := fun a => by
    refine le_trans (le_of_eq ?_) ((sum_strata (x := x) hg Measure.AbsolutelyContinuous.rfl
      x).trans_le h1)
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((x j.1 * v (g ⁻¹' {j.1})) • Measure.dirac (0 : ℝ)) univ = _
    simp
  later := fun a j => by
    change ((x j.1 * v (g ⁻¹' {j.1})) • Measure.dirac (0 : ℝ)) (Iio 0) = _
    simp
  vol := fun j => ENNReal.toReal_pos j.2 ((measure_mono (subset_univ _)).trans_lt hv.lt_top).ne
  some := by
    by_contra h
    push Not at h
    refine h0 ?_
    rw [← sum_strata (x := x) hg Measure.AbsolutelyContinuous.rfl x]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrArg (fun μ : Measure ℝ => μ univ) (h () j)
    simpa [strata] using this

/-- **Drawing an outcome within its level**, according to the volume.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`: the measurable sets of `Ω`; `ι` is finite
* `v`: the volume of the outcomes
* `g`: the level of each outcome
* `x`: the density on each level; it only names the prospect of the levels

The result is a kernel from the levels to the outcomes. -/
noncomputable def withinStratum (v : Measure Ω) (g : Ω → ι) (x : ι → ℝ≥0∞) :
    Kernel (strata v g x).wide.Out Ω :=
  Kernel.ofFunOfCountable fun j => ProbabilityTheory.cond v (g ⁻¹' {j.1})

/-- The chance of a set within a level is its share of the volume of this level.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: the
  measurable sets of `Ω`; `ι` is finite; the measurable sets of `ι`; every set in `ι` is measurable
* `v`: an element of `MeasureTheory.Measure Ω`
* `x`: an element of `ι → ENNReal`
* `hg`: `Measurable g`
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `j`: the level
* `B`: the set of outcomes

The result is the equation. -/
theorem withinStratum_apply (hg : Measurable g) (j : (strata v g x).wide.Out) (B : Set Ω) :
    withinStratum v g x j B = (v (g ⁻¹' {j.1}))⁻¹ * v (g ⁻¹' {j.1} ∩ B) :=
  ProbabilityTheory.cond_apply (hg MeasurableSet.of_discrete) v B

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- The volume of a level cancels, since it is neither 0 nor infinite.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`: the measurable sets of `Ω`; `ι` is finite
* `g`: an element of `Ω → ι`
* `x`: an element of `ι → ENNReal`
* `hv`: `v Set.univ ≠ ⊤`
* `v`: the volume (implicit), with `hv`: it is finite
* `j`: the level
* `y`: the other factor

The result is the equation. -/
theorem cancel_volume (hv : v univ ≠ ∞) (j : (strata v g x).Out) (y : ℝ≥0∞) :
    v (g ⁻¹' {j.1}) * ((v (g ⁻¹' {j.1}))⁻¹ * y) = y := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel j.2
    ((measure_mono (subset_univ _)).trans_lt hv.lt_top).ne, one_mul]

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- The chances within a level add up to 1.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`: the measurable sets of `Ω`; `ι` is finite
* `hv`: `v Set.univ ≠ ⊤`
* `v`: the volume (implicit), with `hv`: it is finite
* `g`, `x`: the levels and the density on them (implicit)

The result is this fact. -/
theorem withinStratum_markov (hv : v univ ≠ ∞) : IsMarkovKernel (withinStratum v g x) := by
  have : IsFiniteMeasure v := ⟨hv.lt_top⟩
  exact ⟨fun j => ProbabilityTheory.cond_isProbabilityMeasure j.2⟩

/-- Drawing within the levels gives back the volume.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: the
  measurable sets of `Ω`; `ι` is finite; the measurable sets of `ι`; every set in `ι` is measurable
* `hg`, `hv`: `Measurable g`; `v Set.univ ≠ ⊤`
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `v`: the volume (implicit), with `hv`: it is finite
* `x`: the density on each level (implicit)

The result is the equation. -/
theorem strata_vol (hg : Measurable g) (hv : v univ ≠ ∞) :
    (strata v g x).wide.vol.bind (withinStratum v g x) = v := by
  ext B hB
  rw [Measure.bind_apply hB (withinStratum v g x).measurable.aemeasurable,
    Prospect.lintegral_wide_vol]
  have h1 := sum_strata (x := x) hg
    (Measure.restrict_le_self (μ := v) (s := B)).absolutelyContinuous
    fun _ => 1
  rw [lintegral_one, Measure.restrict_apply_univ] at h1
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
  rw [withinStratum_apply hg, one_mul, Measure.restrict_apply (hg MeasurableSet.of_discrete)]
  have h2 : ENNReal.ofReal ((strata v g x).vol j) = v (g ⁻¹' {j.1}) :=
    ENNReal.ofReal_toReal ((measure_mono (subset_univ _)).trans_lt hv.lt_top).ne
  rw [h2]
  exact cancel_volume (x := x) hv j _

/-- Drawing within the levels gives back the law of the outcome and the time.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: the
  measurable sets of `Ω`; `ι` is finite; the measurable sets of `ι`; every set in `ι` is measurable
* `hg`, `hv`, `hB`, `hE`: `Measurable g`; `v Set.univ ≠ ⊤`; `MeasurableSet B`; `MeasurableSet E`
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `v`: the volume (implicit), with `hv`: it is finite
* `x`: the density on each level (implicit)
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `E`: the set of times (implicit), with `hE`: it is measurable

The result is the equation. -/
theorem strata_law (hg : Measurable g) (hv : v univ ≠ ∞) {B : Set Ω} (hB : MeasurableSet B)
    {E : Set ℝ} (hE : MeasurableSet E) :
    noiseLaw (withinStratum v g x) ((strata v g x).wide.law ()) (B ×ˢ E) =
      (nowAlone v fun y => x (g y)).law () (B ×ˢ E) := by
  have := withinStratum_markov (g := g) (x := x) hv
  refine (law_noise_wide (withinStratum v g x) () hB hE).trans ?_
  refine Eq.trans ?_ (nowAlone_apply hB hE).symm
  have h2 : ∀ j : (strata v g x).Out, (strata v g x).law () j E =
      E.indicator (fun _ => x j.1 * v (g ⁻¹' {j.1})) 0 := fun j => by
    change ((x j.1 * v (g ⁻¹' {j.1})) • Measure.dirac (0 : ℝ)) E = _
    rw [_root_.smul_apply, Measure.dirac_apply' _ hE]
    by_cases h : (0 : ℝ) ∈ E <;> simp [indicator, h]
  by_cases h : (0 : ℝ) ∈ E
  · rw [indicator_of_mem h, ← sum_strata (x := x) hg
      (Measure.restrict_le_self (μ := v) (s := B)).absolutelyContinuous x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [withinStratum_apply hg, h2 j, indicator_of_mem h,
      Measure.restrict_apply (hg MeasurableSet.of_discrete)]
    refine Eq.trans ?_ (congrArg (x j.1 * ·) (cancel_volume (x := x) hv j (v (g ⁻¹' {j.1} ∩ B))))
    ring
  · rw [indicator_of_notMem h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h2 j, indicator_of_notMem h, mul_zero]

/-- The value of the levels.

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: the
  measurable sets of `Ω`; `ι` is finite; the measurable sets of `ι`; every set in `ι` is measurable
* `hg`, `hv`: `Measurable g`; `v Set.univ ≠ ⊤`
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `v`: the volume (implicit), with `hv`: it is finite
* `x`: the density on each level (implicit)
* `h1`, `h0`: the chances add up to at most 1, and not to 0
* `ζ`: the exponent
* `r`: the rate

The result is the equation. -/
theorem strata_value (hg : Measurable g) (hv : v univ ≠ ∞) (h1 : ∫⁻ y, x (g y) ∂v ≤ 1)
    (h0 : ∫⁻ y, x (g y) ∂v ≠ 0) (ζ r : ℝ) :
    wideValue ζ r (strata v g x).wide = ∫⁻ y, x (g y) ^ ζ ∂v := by
  have hS := (strata_ok hg hv h1 h0).wide_bounded
  have fin : ∀ j : (strata v g x).Out, ENNReal.ofReal ((strata v g x).vol j) =
      v (g ⁻¹' {j.1}) := fun j =>
    ENNReal.ofReal_toReal ((measure_mono (subset_univ _)).trans_lt hv.lt_top).ne
  have ht : (strata v g x).wide.top r =
      (strata v g x).wide.vol.withDensity fun j => x j.1 := by
    refine Measure.ext_of_singleton fun j => ?_
    rw [withDensity_apply _ MeasurableSet.of_discrete, lintegral_singleton]
    have h2 : (strata v g x).wide.top r = (strata v g x).wide.disc r () :=
      iSup_unique (ι := Unit) (f := fun a => (strata v g x).wide.disc r a)
    rw [h2]
    classical
    refine ((strata v g x).disc_wide r () {j}).trans ?_
    refine (Finset.sum_eq_single j (fun j' _ hne => by simp [hne]) fun h =>
      (h (Finset.mem_univ j)).elim).trans ?_
    rw [indicator_of_mem (mem_singleton j)]
    refine Eq.trans ?_ (congrArg (x j.1 * ·) (((strata v g x).wide_vol_single j).trans
      (fin j)).symm)
    change meanDisc r ((x j.1 * v (g ⁻¹' {j.1})) • Measure.dirac (0 : ℝ)) = _
    rw [meanDisc_smul, meanDisc_dirac]
    simp
  rw [WideProspect.value_of_density hS.sigma Measurable.of_discrete ht ζ,
    Prospect.lintegral_wide_vol, ← sum_strata (x := x) hg Measure.AbsolutelyContinuous.rfl
      fun j => x j ^ ζ]
  exact Finset.sum_congr rfl fun j _ => (congrArg (· * _) (fin j)).trans (mul_comm _ _)

/-- **What comes by itself, now, has no more power than its levels show.**

* `Ω`, `ι`: the outcomes, the levels (implicit)
* `[MeasurableSpace Ω]`, `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: the
  measurable sets of `Ω`; `ι` is finite; the measurable sets of `ι`; every set in `ι` is measurable
* `hY`, `hζ`, `hg`, `hv`: `GoalFree.FiveOn D Y`; `0 < ζ`; `Measurable g`; `v Set.univ ≠ ⊤`
* `hx`: `∀ (j : ι), x j ≠ ⊤`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit)
* `h`: on prospects with finitely many outcomes `Y` is the metric with these numbers
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `v`: the volume (implicit), with `hv`: it is finite
* `x`: the density on each level (implicit), with `hx`: it is finite
* `h1`, `h0`: the chances add up to at most 1, and not to 0

The result is the inequality. -/
theorem FiveOn.nowAlone_le (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {ζ r : ℝ} (hζ : 0 < ζ)
    (h : ∀ S : Prospect, S.Ok → Y S.wide = widePower ζ r S.wide) (hg : Measurable g)
    (hv : v univ ≠ ∞) (h1 : ∫⁻ y, x (g y) ∂v ≤ 1) (h0 : ∫⁻ y, x (g y) ∂v ≠ 0)
    (hx : ∀ j, x j ≠ ∞) :
    Y (nowAlone v fun y => x (g y)) ≤ bitsIso hζ (∫⁻ y, x (g y) ^ ζ ∂v) := by
  have hS := strata_ok hg hv h1 h0
  have := withinStratum_markov (g := g) (x := x) hv
  have hb : (nowAlone v fun y => x (g y)).Bounded :=
    nowAlone_bounded hv h1 h0 (C := ∑ j, (x j).toNNReal) fun y => by
      rw [← ENNReal.coe_toNNReal (hx (g y))]
      exact_mod_cast Finset.single_le_sum (f := fun j => (x j).toNNReal) (fun _ _ => zero_le)
        (Finset.mem_univ (g y))
  refine (@FiveOn.le_of_noise D Y hY (strata v g x).wide (nowAlone v fun y => x (g y)) hD
    hS.wide_bounded hb (withinStratum v g x) this (strata_vol hg hv) fun _ =>
      ⟨(), fun E hE t => (strata_law hg hv hE measurableSet_Iic).ge⟩).trans (le_of_eq ?_)
  rw [h _ hS, widePower_eq_bitsIso hζ, strata_value hg hv h1 h0]

end Strata

end GoalFree

end SafeAgents
