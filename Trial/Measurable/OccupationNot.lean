import Trial.Measurable.Occupation

/-!
# Two motions that lack a named property (plan task 7.1)

* `fixedWaitMotion`: one state and one type of event; the wait is exactly 1, and the state does not
  hold the age. The kernels are measurable and agree (properties 1 and 2), but no family `M_s`
  belongs to them (`fixedWait_not_consistent`): after a cut at the time 1/2 the wait would start
  anew. With the age in the state the wait is time consistent (a flow with a guard) [by hand].
* `atOnceMotion`: every event comes at once. The probability of at least `n` events within a time
  `T ≥ 0` is 1 for every `n` (`atOnce_reach`), so events accumulate (`atOnce_accumulates`); no bound
  on the rate holds. Properties 1 to 3 hold, with `M_0 = δ` and `M_s = 0` for `s > 0` [by hand].

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Motion

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open KernelForm (lebNN)

/-- the motion with one state whose next event comes after exactly the time 1. The result is a
motion. -/
noncomputable def fixedWaitMotion : Motion Unit Unit where
  event _ := Measure.dirac (((), ()), 1)
  occ _ := (lebNN.restrict (Iio 1)).map fun s => (s, ())

/-- properties 1 and 2 hold: near a time `s < 1` the time spent is 1, afterwards 0 -/
theorem fixedWait_meas_agrees : fixedWaitMotion.Meas ∧ fixedWaitMotion.Agrees := by
  refine ⟨⟨measurable_const, measurable_const⟩, fun x => ?_⟩
  have h1 : (fun s : ℝ≥0 => fixedWaitMotion.event x {p | s < p.2}) = (Iio 1).indicator 1 := by
    funext s
    show Measure.dirac (((), ()), (1 : ℝ≥0)) {p : (Unit × Unit) × ℝ≥0 | s < p.2} = _
    rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_snd)]
    by_cases hs : s < 1 <;> simp [indicator, hs]
  rw [h1, withDensity_indicator_one measurableSet_Iio]
  show ((lebNN.restrict (Iio 1)).map fun s => (s, ())).map Prod.fst = _
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact Measure.map_id

/-- **a fixed wait without its age in the state is not time consistent** -/
theorem fixedWait_not_consistent : ¬ fixedWaitMotion.TimeConsistent := by
  rintro ⟨m, hm⟩
  have hd : ∀ (A : Set ((Unit × Unit) × ℝ≥0)), MeasurableSet A → ∀ x,
      fixedWaitMotion.event x A = A.indicator 1 (((), ()), (1 : ℝ≥0)) :=
    fun A hA _ => Measure.dirac_apply' _ hA
  have half : (2⁻¹ : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have h1 := hm.cut 2⁻¹ () univ MeasurableSet.univ
  have h2 := hm.cut 2⁻¹ () {p | p.2 = 1} (measurable_snd (measurableSet_singleton 1))
  have hS : MeasurableSet
      {p : (Unit × Unit) × ℝ≥0 | (2⁻¹ : ℝ≥0) ≤ p.2 ∧ (p.1, p.2 - 2⁻¹) ∈ univ} :=
    (measurableSet_le measurable_const measurable_snd).inter MeasurableSet.univ
  have hA : MeasurableSet {p : (Unit × Unit) × ℝ≥0 | p.2 = 1} :=
    measurable_snd (measurableSet_singleton 1)
  have hS' : MeasurableSet
      {p : (Unit × Unit) × ℝ≥0 | (2⁻¹ : ℝ≥0) ≤ p.2 ∧ (p.1, p.2 - 2⁻¹) ∈ {p | p.2 = 1}} :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurable_snd.sub_const _) (measurableSet_singleton 1))
  have hne : (1 : ℝ≥0) - 2⁻¹ ≠ 1 := (tsub_lt_self one_pos (by positivity)).ne
  rw [hd _ hS] at h1
  rw [hd _ hS'] at h2
  simp only [hd _ MeasurableSet.univ] at h1
  simp only [hd _ hA] at h2
  simp only [indicator, mem_univ, mem_ofPred_eq, half, hne] at h1 h2
  simp at h1 h2
  rw [← h1] at h2
  exact zero_ne_one h2

/-- the motion with one state whose events come at once. The result is a motion. -/
noncomputable def atOnceMotion : Motion Unit Unit where
  event _ := Measure.dirac (((), ()), 0)
  occ _ := 0

/-- at least `n` events come within every time `T ≥ 0`, almost surely. `n`: the number; `T`, `hT`:
the time, not negative.

* `n`: the number of events
* `T`: a number (implicit)
* `hT`: `0 ≤ T` -/
theorem atOnce_reach (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Truncate.reach (Truncate.horizonStep (atOnceMotion.next (Kernel.const _ (Measure.dirac ()))))
      n (T, ()) = 1 := by
  have h1 : atOnceMotion.next (Kernel.const _ (Measure.dirac ())) ()
      = Measure.dirac ((0 : ℝ), ()) := by
    have hc : (Kernel.const (Unit × Unit) (Measure.dirac ())).comap Prod.fst measurable_fst
        = Kernel.const ((Unit × Unit) × ℝ≥0) (Measure.dirac ()) := Kernel.ext fun _ => rfl
    have : SFinite (atOnceMotion.event ()) := by
      unfold atOnceMotion
      infer_instance
    rw [next, hc, Measure.compProd_const]
    show ((Measure.dirac (((), ()), (0 : ℝ≥0))).prod (Measure.dirac ())).map _ = _
    rw [Measure.dirac_prod_dirac]
    rw [Measure.map_dirac]
    simp
  have h2 : ∀ᵐ p ∂(Measure.dirac ((0 : ℝ), ())), p ∈ {p : ℝ × Unit | p.1 ≤ T} :=
    (ae_dirac_iff (measurableSet_le measurable_fst measurable_const)).2 hT
  have h3 : Truncate.horizonStep (atOnceMotion.next (Kernel.const _ (Measure.dirac ()))) (T, ())
      = Measure.dirac (T, ()) := by
    rw [Truncate.horizonStep, h1, Measure.restrict_eq_self_of_ae_mem h2]
    rw [Measure.map_dirac]
    simp
  induction n with
  | zero => rfl
  | succ n ih => rw [Truncate.reach, h3, lintegral_dirac, ih]

/-- **events that come at once accumulate** -/
theorem atOnce_accumulates :
    ¬ atOnceMotion.NoAccumulation (Kernel.const _ (Measure.dirac ())) := fun h => by
  have h1 := h () 1 zero_le_one
  simp only [atOnce_reach _ zero_le_one] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end SafeAgents.Motion
