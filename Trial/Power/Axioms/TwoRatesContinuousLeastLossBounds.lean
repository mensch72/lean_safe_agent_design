import Trial.Power.Axioms.TwoRatesContinuousOptimality
import Trial.Power.Axioms.TwoRatesContinuousOptimalityAnalytic
import Trial.Power.Axioms.TwoRatesContinuousCertificate

/-!
# Least-loss optimality of the continuous-stock plan

This file assembles the convex tangent inequality, the first-variation identity,
and the marginal-price certificate into a global optimality theorem.
-/

namespace SafeAgents.TwoRates.ContinuousLeastLoss

open Set Filter MeasureTheory intervalIntegral
open SafeAgents.TwoRates.ContinuousStock
open SafeAgents.TwoRates.ContinuousOptimality
open scoped Interval

/-- The explicit stock-use rate is an admissible plan. -/
theorem isPlan_use_aux {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IsPlan (use A ωr θ) := by
  constructor
  · intro t ht
    by_cases h : t < ban A ωr θ
    · rw [use_eq_zero_of_lt_ban h]
    · exact (use_pos_of_ban_le hA hωr hθ (le_of_not_gt h)).le
  · have htail : IntegrableOn (use A ωr θ) (Ioi (ban A ωr θ)) volume := by
      have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
      have h := (integrableOn_exp_mul_Ioi (a := -tailRate ωr θ)
        (neg_lt_zero.mpr hr) (ban A ωr θ)).const_mul
        ((A + tailRate ωr θ) * Real.exp (tailRate ωr θ * ban A ωr θ))
      refine IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
      rw [use_eq_of_ban_le hs.le, count_eq_after hs.le]
      rw [show -tailRate ωr θ * (s - ban A ωr θ) =
        tailRate ωr θ * ban A ωr θ + -tailRate ωr θ * s by ring, Real.exp_add]
      ring
    have hprefix : IntegrableOn (use A ωr θ) (Ioc 0 (ban A ωr θ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (ban_pos hA hωr hθ).le).mp
        (intervalIntegrable_use_before (u := ban A ωr θ)
          (ban_pos hA hωr hθ).le le_rfl)
    have h := hprefix.union htail
    rwa [Ioc_union_Ioi_eq_Ioi (ban_pos hA hωr hθ).le] at h

/-- The infinite-horizon integral of the explicit use rate is its conserved total. -/
theorem integral_use_eq_totalUseIntegral_aux {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ s in Ioi 0, use A ωr θ s) = totalUseIntegral A ωr θ := by
  have h₁ := intervalIntegral_tendsto_integral_Ioi (f := use A ωr θ) 0
    (isPlan_use_aux hA hωr hθ).2 tendsto_id
  have h₂ := tendsto_integral_use_to_atTop hA hωr hθ
  exact tendsto_nhds_unique h₁ h₂

/-- The capability count is measurable. -/
theorem measurable_count (A ωr θ : ℝ) : Measurable (count A ωr θ) := by
  unfold count
  exact Measurable.ite (by measurability) (by fun_prop) (by fun_prop)

/-- The variation weight is measurable; positivity of `count` lets us write its
negative real power as an exponential of a logarithm. -/
theorem measurable_variationWeight (A ωr θ : ℝ) :
    Measurable (variationWeight ωr θ (count A ωr θ)) := by
  have hcount := measurable_count A ωr θ
  have hpow : Measurable (fun t => (count A ωr θ t) ^ (-θ - 1)) := by
    have h := (Real.measurable_log.comp hcount).mul_const (-θ - 1) |>.exp
    have heq : (fun t => Real.exp (Real.log (count A ωr θ t) * (-θ - 1))) =
        (fun t => (count A ωr θ t) ^ (-θ - 1)) := by
      funext t
      exact (Real.rpow_def_of_pos (count_pos A ωr θ t) (-θ - 1)).symm
    rw [← heq]
    exact h
  unfold variationWeight
  exact ((by fun_prop : Measurable (fun t : ℝ => Real.exp (-ωr * t))).mul
    measurable_const).mul hpow

/-- The variation weight is nonnegative. -/
theorem variationWeight_nonneg {A ωr θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    0 ≤ variationWeight ωr θ (count A ωr θ) t := by
  unfold variationWeight
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hθ)
    (Real.rpow_pos_of_pos (count_pos A ωr θ t) _).le

/-- On the active tail the variation weight is constant. -/
theorem variationWeight_eq_after {A ωr θ t : ℝ} (hθ : 0 < θ)
    (ht : ban A ωr θ ≤ t) :
    variationWeight ωr θ (count A ωr θ) t =
      θ * Real.exp (-ωr * ban A ωr θ) := by
  unfold variationWeight
  rw [count_rpow_after hθ ht]
  have h : Real.exp (-ωr * t) * Real.exp (ωr * (t - ban A ωr θ)) =
      Real.exp (-ωr * ban A ωr θ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-ωr * t) * θ * Real.exp (ωr * (t - ban A ωr θ)) =
        θ * (Real.exp (-ωr * t) * Real.exp (ωr * (t - ban A ωr θ))) := by ring
    _ = _ := by rw [h]

/-- A uniform bound for the variation weight on the positive half-line. -/
theorem variationWeight_le {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht : 0 ≤ t) :
    variationWeight ωr θ (count A ωr θ) t ≤
      θ * Real.exp (A * (θ + 1) * ban A ωr θ) +
        θ * Real.exp (-ωr * ban A ωr θ) := by
  by_cases h : t < ban A ωr θ
  · unfold variationWeight
    rw [count_rpow_before h.le]
    have he₁ : Real.exp (-ωr * t) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hωr.le) ht
    have he₂ : Real.exp (-A * (θ + 1) * (t - ban A ωr θ)) ≤
        Real.exp (A * (θ + 1) * ban A ωr θ) := by
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ A * (θ + 1) := by positivity
      nlinarith [mul_nonneg hcoef ht]
    calc
      Real.exp (-ωr * t) * θ * Real.exp (-A * (θ + 1) * (t - ban A ωr θ)) ≤
          1 * θ * Real.exp (A * (θ + 1) * ban A ωr θ) := by gcongr
      _ ≤ _ := by
        have := Real.exp_pos (-ωr * ban A ωr θ)
        nlinarith [mul_pos hθ this]
  · rw [variationWeight_eq_after hθ (le_of_not_gt h)]
    have := Real.exp_pos (A * (θ + 1) * ban A ωr θ)
    nlinarith [mul_pos hθ this]

/-- The exponential integral over the triangle's vertical section. -/
theorem integral_exp_neg_mul_sub {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    (∫ t in Ioo 0 s, Real.exp (-A * (s - t))) =
      (1 - Real.exp (-A * s)) / A := by
  calc
    (∫ t in Ioo 0 s, Real.exp (-A * (s - t))) =
        ∫ t in (0 : ℝ)..s, Real.exp (-A * (s - t)) := by
      rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in (0 : ℝ)..s, Real.exp (-A * s) * Real.exp (A * t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change Real.exp (-A * (s - t)) = Real.exp (-A * s) * Real.exp (A * t)
      rw [show -A * (s - t) = -A * s + A * t by ring, Real.exp_add]
    _ = (1 - Real.exp (-A * s)) / A := by
      rw [intervalIntegral.integral_const_mul,
        SafeAgents.TwoRates.ContinuousStock.integral_exp_mul A 0 s hA.ne']
      simp only [mul_zero, Real.exp_zero]
      have hcancel : Real.exp (-A * s) * Real.exp (A * s) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        Real.exp (-A * s) * ((Real.exp (A * s) - 1) / A) =
            (Real.exp (-A * s) * Real.exp (A * s) - Real.exp (-A * s)) / A := by ring
        _ = _ := by rw [hcancel]

/-- The vertical exponential integral is uniformly bounded by `1 / A`. -/
theorem integral_exp_neg_mul_sub_le {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    (∫ t in Ioo 0 s, Real.exp (-A * (s - t))) ≤ 1 / A := by
  rw [integral_exp_neg_mul_sub hA hs.le]
  have he : Real.exp (-A * s) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) hs.le
  have hepos := Real.exp_pos (-A * s)
  gcongr
  linarith

/-- A bounded measurable weight times an exponential convolution kernel is
integrable on the triangle `0 < t < s` whenever `d` is integrable. -/
theorem integrable_triangular_mul_exp_of_bounded {A C : ℝ} {W d : ℝ → ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hWmeas : Measurable W)
    (hWnonneg : ∀ t, 0 ≤ W t) (hWbound : ∀ t ∈ Ioi 0, W t ≤ C)
    (hd : Integrable d volume) :
    Integrable (Function.uncurry (triangular
      (fun t s => W t * (Real.exp (-A * (s - t)) * d s)))) (volume.prod volume) := by
  let f : ℝ → ℝ → ℝ := fun t s => W t * (Real.exp (-A * (s - t)) * d s)
  change Integrable (Function.uncurry (triangular f)) (volume.prod volume)
  have htri_meas : AEStronglyMeasurable (Function.uncurry (triangular f))
      (volume.prod volume) := by
    have hfmeas : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) := by
      have hexp : AEStronglyMeasurable
          (fun z : ℝ × ℝ => Real.exp (-A * (z.2 - z.1))) (volume.prod volume) := by
        fun_prop
      dsimp [f, Function.uncurry]
      exact (hWmeas.aestronglyMeasurable.comp_fst).mul (hexp.mul hd.1.comp_snd)
    have hs : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} := by measurability
    have hi := hfmeas.indicator hs
    apply hi.congr
    filter_upwards [] with z
    rcases z with ⟨t, s⟩
    by_cases h : 0 < t ∧ t < s <;>
      simp [Function.uncurry, triangular, Set.indicator, h]
  have hsection (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t => W t * Real.exp (-A * (s - t))) (Ioo 0 s) volume := by
    have hexp : IntegrableOn (fun t => Real.exp (-A * (s - t))) (Ioo 0 s) volume := by
      have hc : Continuous (fun t : ℝ => Real.exp (-A * (s - t))) := by fun_prop
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    apply hexp.bdd_mul hWmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (hWnonneg t)]
    exact hWbound t ht.1
  have hsection_d (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t => f t s) (Ioo 0 s) volume := by
    have h := (hsection s hs).mul_const (d s)
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioo
    dsimp [f]
    ring
  rw [integrable_prod_iff' htri_meas]
  constructor
  · filter_upwards [] with s
    change Integrable (fun t => triangular f t s) volume
    by_cases hs : 0 < s
    · have hi := (integrable_indicator_iff measurableSet_Ioo).2 (hsection_d s hs)
      apply hi.congr
      filter_upwards [] with t
      by_cases h : 0 < t ∧ t < s <;>
        simp [triangular, Set.indicator, mem_Ioo, h]
    · have hzero : (fun t => triangular f t s) = fun _ => (0 : ℝ) := by
        funext t
        simp only [triangular]
        split_ifs with h
        · exfalso
          linarith [h.1, h.2]
        · rfl
      rw [hzero]
      simp
  · let F : ℝ → ℝ := fun s => ∫ t, ‖triangular f t s‖
    let G : ℝ → ℝ := fun s => if 0 < s then (C / A) * ‖d s‖ else 0
    have hFmeas : AEStronglyMeasurable F volume := by
      simpa [F, Function.uncurry, Function.comp_def] using
        htri_meas.prod_swap.norm.integral_prod_right'
    have hG : Integrable G volume := by
      have h : Integrable ((Ioi (0 : ℝ)).indicator (fun s => (C / A) * ‖d s‖)) volume :=
        (hd.norm.const_mul (C / A)).indicator measurableSet_Ioi
      apply h.congr
      filter_upwards [] with s
      by_cases hs : 0 < s <;> simp [G, Set.indicator, hs]
    have hnorm_tri (t s : ℝ) : ‖triangular f t s‖ =
        triangular (fun t s => ‖f t s‖) t s := by
      by_cases h : 0 < t ∧ t < s <;> simp [triangular, h]
    have hF_eq (s : ℝ) : F s = if 0 < s then (∫ t in Ioo 0 s, ‖f t s‖) else 0 := by
      dsimp [F]
      calc
        (∫ t, ‖triangular f t s‖) =
            ∫ t, triangular (fun t s => ‖f t s‖) t s := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          exact hnorm_tri t s
        _ = _ := integral_triangular_right _ _
    have hF_nonneg (s : ℝ) : 0 ≤ F s := by
      dsimp [F]
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [] with t
      exact norm_nonneg (triangular f t s)
    change Integrable F volume
    apply hG.mono' hFmeas
    filter_upwards [] with s
    rw [Real.norm_of_nonneg (hF_nonneg s), hF_eq]
    by_cases hs : 0 < s
    · rw [if_pos hs]
      have hnorm_f (t : ℝ) : ‖f t s‖ =
          (W t * Real.exp (-A * (s - t))) * ‖d s‖ := by
        dsimp [f]
        rw [abs_mul, abs_mul, abs_of_nonneg (hWnonneg t),
          abs_of_pos (Real.exp_pos (-A * (s - t)))]
        ring
      simp_rw [hnorm_f]
      rw [MeasureTheory.integral_mul_const]
      simp only [G, if_pos hs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hright : IntegrableOn (fun t => C * Real.exp (-A * (s - t)))
          (Ioo 0 s) volume := by
        have hc : Continuous (fun t : ℝ => C * Real.exp (-A * (s - t))) := by fun_prop
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hmono : (∫ t in Ioo 0 s, W t * Real.exp (-A * (s - t))) ≤
          ∫ t in Ioo 0 s, C * Real.exp (-A * (s - t)) := by
        apply setIntegral_mono_on (hsection s hs) hright measurableSet_Ioo
        intro t ht
        exact mul_le_mul_of_nonneg_right (hWbound t ht.1) (Real.exp_pos _).le
      rw [MeasureTheory.integral_const_mul] at hmono
      have hJ := integral_exp_neg_mul_sub_le hA hs
      have hCJ := mul_le_mul_of_nonneg_left hJ hC
      exact hmono.trans (by simpa [div_eq_mul_inv, mul_assoc] using hCJ)
    · rw [if_neg hs]
      simp [G, hs]

end SafeAgents.TwoRates.ContinuousLeastLoss
