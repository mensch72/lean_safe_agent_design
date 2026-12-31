import Trial.Power.Axioms.TwoRatesContinuousOptimality
import Trial.Power.Axioms.TwoRatesContinuousOptimalityAnalytic

/-!
# An independent scaling audit for continuous-stock least loss

The total-use constraint does not imply pointwise domination of tail values:
scaling the explicit plan by `c < 1` gives a counterexample to that stronger
claim.  This file proves the missing infinite-horizon integral identity for
`use` and verifies the least-loss inequality directly on this scaled family.
-/

namespace SafeAgents.TwoRates.ContinuousLeastLoss.Audit

open Set Filter MeasureTheory intervalIntegral
open SafeAgents.TwoRates.ContinuousStock
open SafeAgents.TwoRates.ContinuousOptimality
open scoped Interval

/-- The explicit continuous-stock plan is admissible. -/
theorem isPlan_use {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IsPlan (use A ωr θ) := by
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hB : 0 ≤ ban A ωr θ := (ban_pos hA hωr hθ).le
  constructor
  · intro t _
    unfold use
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (add_pos hA hr).le (count_pos A ωr θ t).le
  · have hprefix : IntegrableOn (use A ωr θ) (Ioc 0 (ban A ωr θ)) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 (ban A ωr θ)) := by
        simp
      refine IntegrableOn.congr_fun hzero ?_ measurableSet_Ioo
      intro s hs
      exact (use_eq_zero_of_lt_ban hs.2).symm
    have htail : IntegrableOn (use A ωr θ) (Ioi (ban A ωr θ)) := by
      have h := (integrableOn_exp_mul_Ioi (a := -tailRate ωr θ)
        (neg_lt_zero.mpr hr) (ban A ωr θ)).const_mul
        ((A + tailRate ωr θ) * Real.exp (tailRate ωr θ * ban A ωr θ))
      refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
      intro s hs
      rw [use_eq_of_ban_le hs.le, count_eq_after_exp hs.le]
      ring
    have h := hprefix.union htail
    rwa [Ioc_union_Ioi_eq_Ioi hB] at h

/-- The defining constant `totalUseIntegral` is literally the total integral of
the explicit plan. -/
theorem integral_use_eq_totalUseIntegral {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ s in Ioi 0, use A ωr θ s) = totalUseIntegral A ωr θ := by
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi (f := use A ωr θ) 0
      (isPlan_use hA hωr hθ).2 tendsto_id)
    (tendsto_integral_use_to_atTop hA hωr hθ)

/-- Tail value of a scaled explicit plan. -/
theorem value_scaled_use {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (c t : ℝ) :
    value A (fun s => c * use A ωr θ s) t = c * count A ωr θ t := by
  rw [value_const_mul]
  change c * planValue A (use A ωr θ) t = _
  rw [planValue_use hA hωr hθ]

/-- Scaling a plan scales its loss integrand by the corresponding negative
real power. -/
theorem lossIntegrand_const_mul {A ωr θ c : ℝ} {n : ℝ → ℝ}
    (hn : IsPlan n) (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ Ioi 0) :
    lossIntegrand A ωr θ (fun s => c * n s) t =
      c ^ (-θ) * lossIntegrand A ωr θ n t := by
  unfold lossIntegrand
  rw [value_const_mul, Real.mul_rpow hc (value_nonneg hn ht.le)]
  ring

/-- Scaling a plan scales its loss by the corresponding negative real power. -/
theorem loss_const_mul {A ωr θ c : ℝ} {n : ℝ → ℝ}
    (hn : IsPlan n) (hc : 0 ≤ c) :
    loss A ωr θ (fun s => c * n s) = c ^ (-θ) * loss A ωr θ n := by
  unfold loss
  rw [← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact lossIntegrand_const_mul hn hc ht

/-- Scaling by at most one respects the explicit total-use bound. -/
theorem integral_scaled_use_le_totalUseIntegral {A ωr θ c : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hc1 : c ≤ 1) :
    (∫ s in Ioi 0, c * use A ωr θ s) ≤ totalUseIntegral A ωr θ := by
  have hU : 0 ≤ totalUseIntegral A ωr θ := by
    rw [totalUseIntegral_eq_one_add hωr hθ]
    positivity
  calc
    (∫ s in Ioi 0, c * use A ωr θ s) = c * ∫ s in Ioi 0, use A ωr θ s := by
      rw [MeasureTheory.integral_const_mul]
    _ = c * totalUseIntegral A ωr θ := by
      rw [integral_use_eq_totalUseIntegral hA hωr hθ]
    _ ≤ totalUseIntegral A ωr θ := by
      simpa using mul_le_mul_of_nonneg_right hc1 hU

/-- Scaling by `c < 1` strictly decreases every tail value, so the mass bound
does not imply the pointwise value domination needed by a direct comparison. -/
theorem value_scaled_use_lt_count {A ωr θ c : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (hc1 : c < 1) (t : ℝ) :
    value A (fun s => c * use A ωr θ s) t < count A ωr θ t := by
  rw [value_scaled_use hA hωr hθ]
  simpa using mul_lt_mul_of_pos_right hc1 (count_pos A ωr θ t)

/-- The scaled explicit plan has integrable loss whenever `c > 0`. -/
theorem integrableOn_lossIntegrand_scaled_use {A ωr θ c : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hc : 0 < c) :
    IntegrableOn (lossIntegrand A ωr θ (fun s => c * use A ωr θ s)) (Ioi 0) := by
  have hbase : IntegrableOn (lossIntegrand A ωr θ (use A ωr θ)) (Ioi 0) :=
    integrableOn_planLossIntegrand_use hA hωr hθ
  have h := hbase.const_mul (c ^ (-θ))
  refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
  intro t ht
  exact (lossIntegrand_const_mul (isPlan_use hA hωr hθ) hc.le ht).symm

/-- Every positive down-scaling satisfies all the analytic hypotheses of the
requested least-loss theorem. -/
theorem scaled_use_satisfies_leastLoss_hypotheses {A ωr θ c : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hc : 0 < c) (hc1 : c < 1) :
    IsPlan (fun s => c * use A ωr θ s) ∧
      (∫ s in Ioi 0, c * use A ωr θ s) ≤ totalUseIntegral A ωr θ ∧
      (∀ t ∈ Ioi 0, 0 < value A (fun s => c * use A ωr θ s) t) ∧
      IntegrableOn (lossIntegrand A ωr θ (fun s => c * use A ωr θ s)) (Ioi 0) := by
  refine ⟨(isPlan_use hA hωr hθ).const_mul hc.le,
    integral_scaled_use_le_totalUseIntegral hA hωr hθ hc1.le, ?_,
    integrableOn_lossIntegrand_scaled_use hA hωr hθ hc⟩
  intro t _
  rw [value_scaled_use hA hωr hθ]
  exact mul_pos hc (count_pos A ωr θ t)

/-- Independent least-loss check on the scaled family: every nontrivial
 down-scaling of the explicit plan has strictly larger loss. -/
theorem loss_use_lt_loss_scaled_use {A ωr θ c : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hc : 0 < c) (hc1 : c < 1) :
    loss A ωr θ (use A ωr θ) < loss A ωr θ (fun s => c * use A ωr θ s) := by
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hL : 0 < loss A ωr θ (use A ωr θ) := by
    change 0 < planLoss A ωr θ (use A ωr θ)
    rw [planLoss_use_eq hA hωr hθ]
    positivity
  have hpow : 1 < c ^ (-θ) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := c) (y := 0) (z := -θ)
      hc hc1 (neg_lt_zero.mpr hθ)
    simpa using h
  rw [loss_const_mul (isPlan_use hA hωr hθ) hc.le]
  simpa using mul_lt_mul_of_pos_right hpow hL

/-- The same strict scaled-family comparison in the `planLoss` spelling. -/
theorem planLoss_use_lt_planLoss_scaled_use {A ωr θ c : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hc : 0 < c) (hc1 : c < 1) :
    planLoss A ωr θ (use A ωr θ) <
      planLoss A ωr θ (fun s => c * use A ωr θ s) := by
  exact loss_use_lt_loss_scaled_use hA hωr hθ hc hc1

/-- The requested non-strict least-loss inequality on the scaled family. -/
theorem planLoss_use_le_planLoss_scaled_use {A ωr θ c : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hc : 0 < c) (hc1 : c < 1) :
    planLoss A ωr θ (use A ωr θ) ≤
      planLoss A ωr θ (fun s => c * use A ωr θ s) :=
  (planLoss_use_lt_planLoss_scaled_use hA hωr hθ hc hc1).le

end SafeAgents.TwoRates.ContinuousLeastLoss.Audit
