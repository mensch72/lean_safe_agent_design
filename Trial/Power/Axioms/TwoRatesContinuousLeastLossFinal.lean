import Trial.Power.Axioms.TwoRatesContinuousLeastLossAux
import Trial.Power.Axioms.TwoRatesContinuousLeastLoss
import Trial.Power.Axioms.TwoRatesContinuousCertificate

/-!
# Final least-loss comparison for the continuous-stock plan

The proof integrates the convex tangent inequality.  Product integrability of
the triangular variation kernel supplies both the integrability needed for that
integration and the integrability of the marginal-value integral.
-/

namespace SafeAgents.TwoRates.ContinuousLeastLossFinal

open Set Filter MeasureTheory intervalIntegral
open SafeAgents.TwoRates.ContinuousStock
open SafeAgents.TwoRates.ContinuousOptimality
open SafeAgents.TwoRates.ContinuousLeastLoss
open scoped Interval

/-- The inner tail integral in the first variation. -/
theorem integral_variationKernel_left {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hn' : IsPlan n')
    (t : ℝ) (ht : t ∈ Ioi 0) :
    (∫ s in Ioi t, variationKernel A ωr θ (count A ωr θ)
      (fun s => use A ωr θ s - n' s) t s) =
    variationWeight ωr θ (count A ωr θ) t *
      (planValue A (use A ωr θ) t - planValue A n' t) := by
  have huse : IntegrableOn
      (fun s => Real.exp (-A * (s - t)) * use A ωr θ s) (Ioi t) volume :=
    integrableOn_use_tailIntegrand hA hωr hθ ht.le
  have hn : IntegrableOn
      (fun s => Real.exp (-A * (s - t)) * n' s) (Ioi t) volume :=
    integrableOn_plan_tailIntegrand hA hn' ht.le
  calc
    (∫ s in Ioi t, variationKernel A ωr θ (count A ωr θ)
        (fun s => use A ωr θ s - n' s) t s) =
        variationWeight ωr θ (count A ωr θ) t *
          ∫ s in Ioi t, Real.exp (-A * (s - t)) * (use A ωr θ s - n' s) := by
      simp only [variationKernel]
      rw [MeasureTheory.integral_const_mul]
    _ = variationWeight ωr θ (count A ωr θ) t *
          ((∫ s in Ioi t, Real.exp (-A * (s - t)) * use A ωr θ s) -
            ∫ s in Ioi t, Real.exp (-A * (s - t)) * n' s) := by
      congr 1
      calc
        (∫ s in Ioi t, Real.exp (-A * (s - t)) * (use A ωr θ s - n' s)) =
            ∫ s in Ioi t, (Real.exp (-A * (s - t)) * use A ωr θ s -
              Real.exp (-A * (s - t)) * n' s) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro s hs
          ring
        _ = _ := MeasureTheory.integral_sub huse hn
    _ = _ := by rfl

/-- The inner interval integral in the first variation. -/
theorem integral_variationKernel_right {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (s : ℝ) (hs : s ∈ Ioi 0) :
    (∫ t in Ioo 0 s, variationKernel A ωr θ (count A ωr θ)
      (fun s => use A ωr θ s - n' s) t s) =
    (use A ωr θ s - n' s) * marginal A ωr θ s := by
  calc
    (∫ t in Ioo 0 s, variationKernel A ωr θ (count A ωr θ)
        (fun s => use A ωr θ s - n' s) t s) =
        (use A ωr θ s - n' s) * ∫ t in Ioo 0 s, integrand A ωr θ s t := by
      rw [← MeasureTheory.integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      unfold variationKernel variationWeight integrand
      ring
    _ = _ := by
      rw [marginal, intervalIntegral.integral_of_le hs.le,
        integral_Ioc_eq_integral_Ioo]

/-- The weighted value difference is integrable on the positive half-line.
This follows by taking the left iterated integral of the integrable triangular
variation kernel. -/
theorem integrableOn_variationWeight_value_sub {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hn' : IsPlan n') :
    IntegrableOn (fun t => variationWeight ωr θ (count A ωr θ) t *
      (value A (use A ωr θ) t - value A n' t)) (Ioi 0) volume := by
  have hf := integrable_triangular_variationKernel hA hωr hθ hn'
  have h := hf.integral_prod_left
  change Integrable (fun t => ∫ s, triangular
    (variationKernel A ωr θ (count A ωr θ)
      (fun s => use A ωr θ s - n' s)) t s) volume at h
  have heq : (fun t => ∫ s, triangular
      (variationKernel A ωr θ (count A ωr θ)
        (fun s => use A ωr θ s - n' s)) t s) =
      (Ioi 0).indicator (fun t => variationWeight ωr θ (count A ωr θ) t *
        (planValue A (use A ωr θ) t - planValue A n' t)) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht0 : 0 < t := ht
      rw [Set.indicator_of_mem ht, integral_triangular_left, if_pos ht0]
      exact integral_variationKernel_left hA hωr hθ hn' t ht
    · have ht0 : ¬0 < t := ht
      rw [Set.indicator_of_notMem ht, integral_triangular_left, if_neg ht0]
  have h' : Integrable ((Ioi 0).indicator (fun t =>
      variationWeight ωr θ (count A ωr θ) t *
        (planValue A (use A ωr θ) t - planValue A n' t))) volume := by
    rwa [← heq]
  have h'' := (integrable_indicator_iff measurableSet_Ioi).mp h'
  simpa only [value_eq_planValue] using h''

/-- The marginal-value integrand is integrable on the positive half-line.
This follows by taking the right iterated integral of the same triangular
kernel. -/
theorem integrableOn_use_sub_mul_marginal {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hn' : IsPlan n') :
    IntegrableOn (fun s => (use A ωr θ s - n' s) * marginal A ωr θ s)
      (Ioi 0) volume := by
  have hf := integrable_triangular_variationKernel hA hωr hθ hn'
  have h := hf.integral_prod_right
  change Integrable (fun s => ∫ t, triangular
    (variationKernel A ωr θ (count A ωr θ)
      (fun s => use A ωr θ s - n' s)) t s) volume at h
  have heq : (fun s => ∫ t, triangular
      (variationKernel A ωr θ (count A ωr θ)
        (fun s => use A ωr θ s - n' s)) t s) =
      (Ioi 0).indicator (fun s => (use A ωr θ s - n' s) * marginal A ωr θ s) := by
    funext s
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · have hs0 : 0 < s := hs
      rw [Set.indicator_of_mem hs, integral_triangular_right, if_pos hs0]
      exact integral_variationKernel_right s hs
    · have hs0 : ¬0 < s := hs
      rw [Set.indicator_of_notMem hs, integral_triangular_right, if_neg hs0]
  have h' : Integrable ((Ioi 0).indicator (fun s =>
      (use A ωr θ s - n' s) * marginal A ωr θ s)) volume := by
    rwa [← heq]
  exact (integrable_indicator_iff measurableSet_Ioi).mp h'

/-- The marginal certificate and the total-use bound make the first variation
nonnegative. -/
theorem integral_use_sub_mul_marginal_nonneg {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hn' : IsPlan n')
    (htotal : (∫ s in Ioi 0, n' s) ≤ totalUseIntegral A ωr θ) :
    0 ≤ ∫ s in Ioi 0, (use A ωr θ s - n' s) * marginal A ωr θ s := by
  have huse : IntegrableOn (use A ωr θ) (Ioi 0) volume :=
    integrableOn_use hA hωr hθ
  have hprice : 0 ≤ price A ωr θ := by
    unfold price
    positivity
  have hlower : IntegrableOn
      (fun s => price A ωr θ * (use A ωr θ s - n' s)) (Ioi 0) volume :=
    (huse.sub hn'.2).const_mul _
  have hupper : IntegrableOn
      (fun s => (use A ωr θ s - n' s) * marginal A ωr θ s) (Ioi 0) volume :=
    integrableOn_use_sub_mul_marginal hA hωr hθ hn'
  have hpoint : ∀ s ∈ Ioi (0 : ℝ),
      price A ωr θ * (use A ωr θ s - n' s) ≤
        (use A ωr θ s - n' s) * marginal A ωr θ s := by
    intro s hs
    have huseprice : use A ωr θ s * marginal A ωr θ s =
        use A ωr θ s * price A ωr θ := by
      by_cases hsb : s < ban A ωr θ
      · rw [use_eq_zero_of_lt_ban hsb]
        ring
      · rw [marginal_eq_price_after hA hωr hθ (le_of_not_gt hsb)]
    have hnprice : n' s * marginal A ωr θ s ≤ n' s * price A ωr θ :=
      mul_le_mul_of_nonneg_left (marginal_le_price hA hωr hθ hs.le) (hn'.1 s hs)
    calc
      price A ωr θ * (use A ωr θ s - n' s) =
          use A ωr θ s * price A ωr θ - n' s * price A ωr θ := by ring
      _ = use A ωr θ s * marginal A ωr θ s - n' s * price A ωr θ := by
        rw [huseprice]
      _ ≤ use A ωr θ s * marginal A ωr θ s - n' s * marginal A ωr θ s :=
        sub_le_sub_left hnprice _
      _ = (use A ωr θ s - n' s) * marginal A ωr θ s := by ring
  have hlower_nonneg : 0 ≤ ∫ s in Ioi 0,
      price A ωr θ * (use A ωr θ s - n' s) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub huse hn'.2,
      integral_use_eq_totalUseIntegral hA hωr hθ]
    exact mul_nonneg hprice (sub_nonneg.mpr htotal)
  exact hlower_nonneg.trans
    (setIntegral_mono_on hlower hupper measurableSet_Ioi hpoint)

/-- Pointwise convex tangent inequality, arranged so that its integrated
first-variation term has the orientation of `first_variation_identity`. -/
theorem lossIntegrand_use_add_variation_le {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {t : ℝ} (hpos : 0 < value A n' t) :
    lossIntegrand A ωr θ (use A ωr θ) t +
        variationWeight ωr θ (count A ωr θ) t *
          (value A (use A ωr θ) t - value A n' t) ≤
      lossIntegrand A ωr θ n' t := by
  have h := rpow_neg_tangent (v := count A ωr θ t) (w := value A n' t)
    hθ (count_pos A ωr θ t) hpos
  have h' : (count A ωr θ t) ^ (-θ) +
      (-θ * (count A ωr θ t) ^ (-θ - 1) * (value A n' t - count A ωr θ t)) ≤
      (value A n' t) ^ (-θ) := by
    linarith
  unfold lossIntegrand variationWeight
  rw [value_use_eq_count hA hωr hθ t]
  calc
    Real.exp (-ωr * t) * (count A ωr θ t) ^ (-θ) +
        (Real.exp (-ωr * t) * θ * (count A ωr θ t) ^ (-θ - 1)) *
          (count A ωr θ t - value A n' t) =
        Real.exp (-ωr * t) * ((count A ωr θ t) ^ (-θ) +
          (-θ * (count A ωr θ t) ^ (-θ - 1) *
            (value A n' t - count A ωr θ t))) := by ring
    _ ≤ Real.exp (-ωr * t) * (value A n' t) ^ (-θ) :=
      mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le

/-- The explicit continuous-stock plan minimizes loss among admissible plans
with no greater total use, positive tail values, and integrable loss. -/
theorem loss_use_le_loss {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hn' : IsPlan n')
    (htotal : (∫ s in Ioi 0, n' s) ≤ totalUseIntegral A ωr θ)
    (hpos : ∀ t ∈ Ioi 0, 0 < value A n' t)
    (hnLoss : IntegrableOn (lossIntegrand A ωr θ n') (Ioi 0) volume) :
    loss A ωr θ (use A ωr θ) ≤ loss A ωr θ n' := by
  have hf := integrable_triangular_variationKernel hA hωr hθ hn'
  have hvarInt : IntegrableOn (fun t =>
      variationWeight ωr θ (count A ωr θ) t *
        (value A (use A ωr θ) t - value A n' t)) (Ioi 0) volume :=
    integrableOn_variationWeight_value_sub hA hωr hθ hn'
  have huseLoss : IntegrableOn (lossIntegrand A ωr θ (use A ωr θ))
      (Ioi 0) volume := integrableOn_lossIntegrand_use hA hωr hθ
  have hmono := setIntegral_mono_on (huseLoss.add hvarInt) hnLoss measurableSet_Ioi
    (fun t ht => lossIntegrand_use_add_variation_le hA hωr hθ (hpos t ht))
  simp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add huseLoss hvarInt] at hmono
  have hvar := first_variation_identity
    (fun t ht => integrableOn_use_tailIntegrand hA hωr hθ ht.le)
    (fun t ht => integrableOn_plan_tailIntegrand hA hn' ht.le) hf
  have hvar' : (∫ t in Ioi 0, variationWeight ωr θ (count A ωr θ) t *
      (value A (use A ωr θ) t - value A n' t)) =
      ∫ s in Ioi 0, (use A ωr θ s - n' s) * marginal A ωr θ s := by
    simpa only [value_eq_planValue] using hvar
  rw [hvar'] at hmono
  have hnonneg := integral_use_sub_mul_marginal_nonneg hA hωr hθ hn' htotal
  change (∫ t in Ioi 0, lossIntegrand A ωr θ (use A ωr θ) t) ≤
    ∫ t in Ioi 0, lossIntegrand A ωr θ n' t
  linarith

/-- The same least-loss theorem in the quadrature `planLoss` spelling. -/
theorem planLoss_use_le_planLoss {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hn' : IsPlan n')
    (htotal : (∫ s in Ioi 0, n' s) ≤ totalUseIntegral A ωr θ)
    (hpos : ∀ t ∈ Ioi 0, 0 < planValue A n' t)
    (hnLoss : IntegrableOn
      (fun t => Real.exp (-ωr * t) * (planValue A n' t) ^ (-θ))
      (Ioi 0) volume) :
    planLoss A ωr θ (use A ωr θ) ≤ planLoss A ωr θ n' := by
  exact loss_use_le_loss hA hωr hθ hn' htotal hpos hnLoss

end SafeAgents.TwoRates.ContinuousLeastLossFinal
