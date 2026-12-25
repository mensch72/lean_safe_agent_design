import Trial.Measurable.Clock

/-!
# The race of the measurable layer: memorylessness and the race of the rests (task 2.11)

Proofs of two statements of `Trial/Measurable/Stated.lean` (specification
`notes/measurable-layer.md`, Section 6.5), under their names:

* `restLaw_expWait`: the rest of an exponential wait is the exponential wait;
* `raceKernel_eq_race`: the kernel of (S2) is the race of the rests of the two waits.

The auxiliary `expWait_Ici` is the survival function of the exponential wait.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- the survival function of the exponential wait: the wait lasts at least `c` with the
probability e^(−Λc)

* `Λ`: the rate of the clock
* `hΛ`: the rate is positive
* `c`: the time

The result is `expWait Λ (Ici c) = ofReal (e^(−Λ c))`. -/
theorem expWait_Ici {Λ : ℝ} (hΛ : 0 < Λ) (c : ℝ≥0) :
    expWait Λ (Set.Ici c) = ENNReal.ofReal (Real.exp (-(Λ * (c : ℝ)))) := by
  have := isProbabilityMeasure_expMeasure hΛ
  rw [expWait, Measure.map_apply measurable_real_toNNReal measurableSet_Ici]
  rcases eq_zero_or_pos c with hc | hc
  · rw [hc]
    simp
  · have hpre : Real.toNNReal ⁻¹' Set.Ici c = Set.Ici (c : ℝ) := by
      ext x
      simp [Real.le_toNNReal_iff_coe_le' hc]
    rw [hpre, measure_congr (Ioi_ae_eq_Ici' (expMeasure_singleton Λ c)).symm, ← Set.compl_Iic,
      prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq hΛ]
    simp only [NNReal.coe_nonneg, ↓reduceIte]
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [c.2]))),
      sub_sub_cancel]

/-- **memorylessness**: the rest of an exponential wait is the exponential wait

* `Λ`: the rate of the clock
* `hΛ`: the rate is positive
* `a`: the age, the time the wait has lasted

The result is `restLaw (expWait Λ) a = expWait Λ`. -/
theorem restLaw_expWait {Λ : ℝ} (hΛ : 0 < Λ) (a : ℝ≥0) : restLaw (expWait Λ) a = expWait Λ := by
  have := isProbabilityMeasure_expWait hΛ
  have hm : Measurable fun u : ℝ≥0 => u - a := by fun_prop
  have hfin : IsFiniteMeasure (restLaw (expWait Λ) a) := by
    rw [restLaw]
    infer_instance
  refine Measure.ext_of_Ici _ _ fun c => ?_
  rw [restLaw, Measure.map_apply hm measurableSet_Ici, cond_apply measurableSet_Ici]
  have hset : Set.Ici a ∩ (fun u : ℝ≥0 => u - a) ⁻¹' Set.Ici c = Set.Ici (a + c) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      rw [add_comm]
      exact (le_tsub_iff_right h1).1 h2
    · intro h
      have h1 : a ≤ u := le_trans le_self_add h
      exact ⟨h1, (le_tsub_iff_right h1).2 (by rwa [add_comm])⟩
  rw [hset, expWait_Ici hΛ, expWait_Ici hΛ, expWait_Ici hΛ]
  have he : Real.exp (-(Λ * ((a + c : ℝ≥0) : ℝ)))
      = Real.exp (-(Λ * (a : ℝ))) * Real.exp (-(Λ * (c : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top, one_mul]

/-- the kernel of (S2) is the race of the two rests, as ruling 48 (b) says

* `Λ`: the rate of the clock
* `hΛ`: the rate is positive
* `d`: the fixed duration
* `a`: the age
* `h`: `a ≤ d`

The result is `raceKernel d Λ a = race (restLaw (dirac d) a) (restLaw (expWait Λ) a)`: the
race of the rests of the two waits at the age `a`. -/
theorem raceKernel_eq_race {Λ : ℝ} (hΛ : 0 < Λ) {d a : ℝ≥0} (h : a ≤ d) :
    raceKernel d Λ a = race (restLaw (Measure.dirac d) a) (restLaw (expWait Λ) a) := by
  have := isProbabilityMeasure_expWait hΛ
  rw [restLaw_dirac h, restLaw_expWait hΛ, race, raceKernel,
    Kernel.map_apply _ measurable_raceOutcome, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply]

end SafeAgents

section
open SafeAgents
#print axioms restLaw_expWait
#print axioms raceKernel_eq_race
end
