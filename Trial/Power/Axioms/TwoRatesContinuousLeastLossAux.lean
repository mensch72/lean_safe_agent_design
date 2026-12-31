import Trial.Power.Axioms.TwoRatesContinuousOptimality
import Trial.Power.Axioms.TwoRatesContinuousOptimalityAnalytic

/-!
# Analytic lemmas for the continuous-stock least-loss comparison
-/

namespace SafeAgents.TwoRates.ContinuousLeastLoss

open Set Filter MeasureTheory intervalIntegral
open SafeAgents.TwoRates.ContinuousStock
open SafeAgents.TwoRates.ContinuousOptimality
open scoped Interval

/-- On the active tail, the discounted variation weight is constant. -/
theorem variationWeight_count_eq_after {A ωr θ t : ℝ} (hθ : 0 < θ)
    (ht : ban A ωr θ ≤ t) :
    variationWeight ωr θ (count A ωr θ) t =
      θ * Real.exp (-ωr * ban A ωr θ) := by
  unfold variationWeight
  rw [count_rpow_after hθ ht]
  calc
    Real.exp (-ωr * t) * θ * Real.exp (ωr * (t - ban A ωr θ)) =
        θ * (Real.exp (-ωr * t) * Real.exp (ωr * (t - ban A ωr θ))) := by ring
    _ = θ * Real.exp ((-ωr * t) + ωr * (t - ban A ωr θ)) := by rw [Real.exp_add]
    _ = _ := by congr 2; ring

/-- The variation weight at the explicit plan is uniformly bounded on the
nonnegative half-line. -/
theorem variationWeight_count_le {A ωr θ t : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (ht : 0 ≤ t) :
    variationWeight ωr θ (count A ωr θ) t ≤
      θ * Real.exp (A * (θ + 1) * ban A ωr θ) := by
  by_cases htb : t < ban A ωr θ
  · unfold variationWeight
    rw [count_rpow_before htb.le]
    have hdisc : Real.exp (-ωr * t) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hωr.le) ht
    have hB : 0 ≤ A * (θ + 1) := mul_nonneg hA.le (by linarith)
    have hBt : 0 ≤ A * (θ + 1) * t := mul_nonneg hB ht
    have hpow : Real.exp (-A * (θ + 1) * (t - ban A ωr θ)) ≤
        Real.exp (A * (θ + 1) * ban A ωr θ) := by
      apply Real.exp_le_exp.mpr
      rw [show -A * (θ + 1) * (t - ban A ωr θ) =
        A * (θ + 1) * ban A ωr θ - A * (θ + 1) * t by ring]
      exact sub_le_self _ hBt
    calc
      Real.exp (-ωr * t) * θ * Real.exp (-A * (θ + 1) * (t - ban A ωr θ)) =
          θ * (Real.exp (-ωr * t) *
            Real.exp (-A * (θ + 1) * (t - ban A ωr θ))) := by ring
      _ ≤ θ * (1 * Real.exp (A * (θ + 1) * ban A ωr θ)) := by
        apply mul_le_mul_of_nonneg_left _ hθ.le
        exact mul_le_mul hdisc hpow (Real.exp_pos _).le zero_le_one
      _ = _ := by ring
  · rw [variationWeight_count_eq_after hθ (le_of_not_gt htb)]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    apply Real.exp_le_exp.mpr
    have hneg : -ωr * ban A ωr θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hωr.le) (ban_pos hA hωr hθ).le
    have hnonneg : 0 ≤ A * (θ + 1) * ban A ωr θ :=
      mul_nonneg (mul_nonneg hA.le (by linarith)) (ban_pos hA hωr hθ).le
    exact hneg.trans hnonneg

/-- The explicit stock-use rate is integrable on the positive half-line. -/
theorem integrableOn_use {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntegrableOn (use A ωr θ) (Ioi 0) volume := by
  have hT : 0 ≤ ban A ωr θ := (ban_pos hA hωr hθ).le
  have hprefix : IntegrableOn (use A ωr θ) (Ioc 0 (ban A ωr θ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegrable_use_before hT le_rfl)
  have htail : IntegrableOn (use A ωr θ) (Ioi (ban A ωr θ)) volume := by
    have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
    have h := (integrableOn_exp_mul_Ioi (a := -tailRate ωr θ)
      (neg_lt_zero.mpr hr) (ban A ωr θ)).const_mul
        ((A + tailRate ωr θ) * Real.exp (tailRate ωr θ * ban A ωr θ))
    refine IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
    rw [use_eq_of_ban_le hs.le, count_eq_after_exp hs.le]
    ring
  have h := hprefix.union htail
  rwa [Ioc_union_Ioi_eq_Ioi hT] at h

/-- The explicit stock-use rate is an admissible plan. -/
theorem isPlan_use {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) : IsPlan (use A ωr θ) := by
  constructor
  · intro t _
    by_cases ht : t < ban A ωr θ
    · rw [use_eq_zero_of_lt_ban ht]
    · exact (use_pos_of_ban_le hA hωr hθ (le_of_not_gt ht)).le
  · exact integrableOn_use hA hωr hθ

/-- The infinite-horizon integral of the explicit stock-use rate is its
normalized total use. -/
theorem integral_use_eq_totalUseIntegral {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ s in Ioi 0, use A ωr θ s) = totalUseIntegral A ωr θ := by
  have h₁ : Tendsto (fun u : ℝ => ∫ s in (0 : ℝ)..u, use A ωr θ s) atTop
      (nhds (∫ s in Ioi 0, use A ωr θ s)) := by
    simpa only [id_eq] using
      (intervalIntegral_tendsto_integral_Ioi (f := use A ωr θ) 0
        (integrableOn_use hA hωr hθ) tendsto_id)
  exact tendsto_nhds_unique h₁ (tendsto_integral_use_to_atTop hA hωr hθ)

/-- The weighted tail integrand of the explicit plan is integrable at every
nonnegative date. -/
theorem integrableOn_use_tailIntegrand {A ωr θ t : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (ht : 0 ≤ t) :
    IntegrableOn (fun s => Real.exp (-A * (s - t)) * use A ωr θ s) (Ioi t) volume :=
  integrableOn_valueIntegrand hA.le (integrableOn_use hA hωr hθ) ht

/-- The weighted tail integrand of any admissible plan is integrable at every
nonnegative date. -/
theorem integrableOn_plan_tailIntegrand {A : ℝ} (hA : 0 < A)
    {n : ℝ → ℝ} (hn : IsPlan n) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => Real.exp (-A * (s - t)) * n s) (Ioi t) volume :=
  integrableOn_valueIntegrand hA.le hn.2 ht

/-- The normalized capability count is continuous, including at the ban. -/
theorem continuous_count (A ωr θ : ℝ) : Continuous (count A ωr θ) := by
  unfold count
  apply Continuous.if ?_ (by fun_prop) (by fun_prop)
  intro t ht
  have htb : t = ban A ωr θ := by
    change t ∈ frontier (Iio (ban A ωr θ)) at ht
    simpa using ht
  subst t
  simp

/-- The variation weight at the explicit plan is continuous. -/
theorem continuous_variationWeight_count (A ωr θ : ℝ) :
    Continuous (variationWeight ωr θ (count A ωr θ)) := by
  have hpow : Continuous (fun t => (count A ωr θ t) ^ (-θ - 1)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (count_pos A ωr θ t).ne')).comp
      (continuous_count A ωr θ).continuousAt
  unfold variationWeight
  exact ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-ωr * t))).mul
    continuous_const).mul hpow

/-- The exponential integral over a finite time triangle section. -/
theorem integral_exp_neg_mul_sub_Ioo {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    (∫ t in Ioo 0 s, Real.exp (-A * (s - t))) =
      (1 - Real.exp (-A * s)) / A := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  have hcongr : EqOn (fun t => Real.exp (-A * (s - t)))
      (fun t => Real.exp (-A * s) * Real.exp (A * t)) (Ioo 0 s) := by
    intro t _
    dsimp
    rw [show -A * (s - t) = -A * s + A * t by ring, Real.exp_add]
  rw [intervalIntegral.integral_congr_Ioo_of_le hs.le hcongr,
    intervalIntegral.integral_const_mul, integral_exp_mul A 0 s hA.ne']
  simp only [mul_zero, Real.exp_zero]
  have he : Real.exp (-A * s) * Real.exp (A * s) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    Real.exp (-A * s) * ((Real.exp (A * s) - 1) / A) =
        (Real.exp (-A * s) * Real.exp (A * s) - Real.exp (-A * s)) / A := by ring
    _ = _ := by rw [he]

/-- A nonnegative triangular exponential kernel with integrable outer factor is
product integrable. -/
theorem integrable_triangular_exp_mul_add {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    {u n : ℝ → ℝ} (hu : Integrable u volume) (hn : Integrable n volume)
    (hu0 : ∀ s, 0 ≤ u s) (hn0 : ∀ s, 0 ≤ n s) :
    Integrable (Function.uncurry (triangular
      (fun t s => C * Real.exp (-A * (s - t)) * (u s + n s)))) (volume.prod volume) := by
  let T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  let f : ℝ → ℝ → ℝ := fun t s => C * Real.exp (-A * (s - t)) * (u s + n s)
  let F : ℝ × ℝ → ℝ := Function.uncurry (triangular f)
  have hT : MeasurableSet T := by
    change MeasurableSet ({p : ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p | p.1 < p.2})
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hF_eq : F = T.indicator (Function.uncurry f) := by
    funext p
    by_cases hp : 0 < p.1 ∧ p.1 < p.2
    · have hpT : p ∈ T := hp
      simp [F, triangular, Function.uncurry, Set.indicator_apply, hp, hpT]
    · have hpT : p ∉ T := hp
      simp [F, triangular, Function.uncurry, Set.indicator_apply, hp, hpT]
  have hfmeas : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) := by
    have hexp : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Real.exp (-A * (p.2 - p.1))) (volume.prod volume) := by
      apply Continuous.aestronglyMeasurable
      fun_prop
    have hsum : AEStronglyMeasurable
        (fun p : ℝ × ℝ => u p.2 + n p.2) (volume.prod volume) :=
      hu.aestronglyMeasurable.comp_snd.add hn.aestronglyMeasurable.comp_snd
    exact (hexp.const_mul C).mul hsum
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) := by
    rw [hF_eq]
    exact hfmeas.indicator hT
  have hFnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
    by_cases hp : 0 < p.1 ∧ p.1 < p.2
    · simp only [F, Function.uncurry, triangular, if_pos hp]
      dsimp [f]
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (add_nonneg (hu0 _) (hn0 _))
    · simp [F, Function.uncurry, triangular, hp]
  have hsection (s t : ℝ) : F (t, s) =
      (Ioo 0 s).indicator (fun t => f t s) t := by
    simp [F, T, f, triangular, Function.uncurry, Set.indicator_apply, mem_Ioo]
  have hinner (s : ℝ) : Integrable (fun t => F (t, s)) volume := by
    rw [show (fun t => F (t, s)) = (Ioo 0 s).indicator (fun t => f t s) by
      funext t; exact hsection s t]
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact (by fun_prop : Continuous (fun t => f t s)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hintegral (s : ℝ) : (∫ t, ‖F (t, s)‖) =
      (C * (u s + n s)) * (if 0 < s then (1 - Real.exp (-A * s)) / A else 0) := by
    calc
      (∫ t, ‖F (t, s)‖) = ∫ t, F (t, s) := by
        apply MeasureTheory.integral_congr_ae
        exact ae_of_all volume (fun t => Real.norm_of_nonneg (hFnonneg (t, s)))
      _ = ∫ t in Ioo 0 s, f t s := by
        rw [show (fun t => F (t, s)) = (Ioo 0 s).indicator (fun t => f t s) by
          funext t; exact hsection s t]
        exact integral_indicator measurableSet_Ioo
      _ = ∫ t in Ioo 0 s, (C * (u s + n s)) * Real.exp (-A * (s - t)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t _
        dsimp [f]
        ring
      _ = (C * (u s + n s)) * ∫ t in Ioo 0 s, Real.exp (-A * (s - t)) := by
        rw [MeasureTheory.integral_const_mul]
      _ = _ := by
        by_cases hs : 0 < s
        · rw [if_pos hs, integral_exp_neg_mul_sub_Ioo hA hs]
        · rw [if_neg hs, Ioo_eq_empty hs]
          simp
  have hGmeas : AEStronglyMeasurable (fun s => ∫ t, ‖F (t, s)‖) volume := by
    simpa [Function.comp_def] using hFmeas.norm.prod_swap.integral_prod_right'
  have hGint : Integrable (fun s => ∫ t, ‖F (t, s)‖) volume := by
    have hH : Integrable (fun s => (C / A) * (u s + n s)) volume :=
      (hu.add hn).const_mul (C / A)
    apply hH.mono' hGmeas
    filter_upwards [] with s
    have hGnonneg : 0 ≤ ∫ t, ‖F (t, s)‖ :=
      integral_nonneg (fun t => norm_nonneg _)
    rw [Real.norm_of_nonneg hGnonneg, hintegral]
    by_cases hs : 0 < s
    · rw [if_pos hs]
      have hK : 0 ≤ C * (u s + n s) :=
        mul_nonneg hC (add_nonneg (hu0 s) (hn0 s))
      have hE : (1 - Real.exp (-A * s)) / A ≤ 1 / A := by
        apply div_le_div_of_nonneg_right _ hA.le
        linarith [Real.exp_pos (-A * s)]
      calc
        C * (u s + n s) * ((1 - Real.exp (-A * s)) / A) ≤
            C * (u s + n s) * (1 / A) := mul_le_mul_of_nonneg_left hE hK
        _ = (C / A) * (u s + n s) := by ring
    · rw [if_neg hs, mul_zero]
      exact mul_nonneg (div_nonneg hC hA.le) (add_nonneg (hu0 s) (hn0 s))
  exact (integrable_prod_iff' hFmeas).mpr ⟨ae_of_all volume hinner, hGint⟩

/-- The product-integrability hypothesis of `first_variation_identity` follows
from admissibility of the competitor; no mass or loss-integrability assumption is
needed for this analytic step. -/
theorem integrable_triangular_variationKernel {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {n' : ℝ → ℝ} (hn' : IsPlan n') :
    Integrable (Function.uncurry (triangular
      (variationKernel A ωr θ (count A ωr θ)
        (fun s => use A ωr θ s - n' s)))) (volume.prod volume) := by
  let u₀ : ℝ → ℝ := (Ioi 0).indicator (use A ωr θ)
  let n₀ : ℝ → ℝ := (Ioi 0).indicator n'
  let C : ℝ := θ * Real.exp (A * (θ + 1) * ban A ωr θ)
  have hu₀ : Integrable u₀ volume := by
    dsimp [u₀]
    exact (integrableOn_use hA hωr hθ).integrable_indicator measurableSet_Ioi
  have hn₀ : Integrable n₀ volume := by
    dsimp [n₀]
    exact hn'.2.integrable_indicator measurableSet_Ioi
  have hu₀0 (s : ℝ) : 0 ≤ u₀ s := by
    by_cases hs : s ∈ Ioi 0
    · dsimp [u₀]
      rw [Set.indicator_of_mem hs]
      exact (isPlan_use hA hωr hθ).1 s hs
    · dsimp [u₀]
      rw [Set.indicator_of_notMem hs]
  have hn₀0 (s : ℝ) : 0 ≤ n₀ s := by
    by_cases hs : s ∈ Ioi 0
    · dsimp [n₀]
      rw [Set.indicator_of_mem hs]
      exact hn'.1 s hs
    · dsimp [n₀]
      rw [Set.indicator_of_notMem hs]
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  let D : ℝ × ℝ → ℝ := Function.uncurry (triangular
    (fun t s => C * Real.exp (-A * (s - t)) * (u₀ s + n₀ s)))
  have hdom : Integrable D (volume.prod volume) := by
    dsimp [D]
    exact integrable_triangular_exp_mul_add hA hC hu₀ hn₀ hu₀0 hn₀0
  let T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  let F : ℝ × ℝ → ℝ := Function.uncurry (triangular
    (variationKernel A ωr θ (count A ωr θ) (fun s => use A ωr θ s - n' s)))
  let B : ℝ × ℝ → ℝ := fun p => variationWeight ωr θ (count A ωr θ) p.1 *
    (Real.exp (-A * (p.2 - p.1)) * (u₀ p.2 - n₀ p.2))
  have hT : MeasurableSet T := by
    change MeasurableSet ({p : ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p | p.1 < p.2})
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hF_eq : F = T.indicator B := by
    funext p
    by_cases hp : 0 < p.1 ∧ p.1 < p.2
    · have hpT : p ∈ T := hp
      have hs : p.2 ∈ Ioi 0 := hp.1.trans hp.2
      rw [Set.indicator_of_mem hpT]
      simp only [F, Function.uncurry, triangular, if_pos hp]
      dsimp [B, u₀, n₀]
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      rfl
    · have hpT : p ∉ T := hp
      rw [Set.indicator_of_notMem hpT]
      simp [F, triangular, Function.uncurry, hp]
  have hBmeas : AEStronglyMeasurable B (volume.prod volume) := by
    have hw : AEStronglyMeasurable
        (fun p : ℝ × ℝ => variationWeight ωr θ (count A ωr θ) p.1)
        (volume.prod volume) :=
      (continuous_variationWeight_count A ωr θ).aestronglyMeasurable.comp_fst
    have hexp : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Real.exp (-A * (p.2 - p.1))) (volume.prod volume) := by
      apply Continuous.aestronglyMeasurable
      fun_prop
    have hdiff : AEStronglyMeasurable (fun p : ℝ × ℝ => u₀ p.2 - n₀ p.2)
        (volume.prod volume) :=
      hu₀.aestronglyMeasurable.comp_snd.sub hn₀.aestronglyMeasurable.comp_snd
    dsimp [B]
    exact hw.mul (hexp.mul hdiff)
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) := by
    rw [hF_eq]
    exact hBmeas.indicator hT
  change Integrable F (volume.prod volume)
  apply hdom.mono' hFmeas
  filter_upwards [] with p
  by_cases hp : 0 < p.1 ∧ p.1 < p.2
  · have hs : p.2 ∈ Ioi 0 := hp.1.trans hp.2
    have hupos : 0 ≤ use A ωr θ p.2 := (isPlan_use hA hωr hθ).1 p.2 hs
    have hnpos : 0 ≤ n' p.2 := hn'.1 p.2 hs
    have hw0 : 0 ≤ variationWeight ωr θ (count A ωr θ) p.1 := by
      unfold variationWeight
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hθ.le)
        (Real.rpow_pos_of_pos (count_pos A ωr θ p.1) _).le
    have hwle : variationWeight ωr θ (count A ωr θ) p.1 ≤ C := by
      dsimp [C]
      exact variationWeight_count_le hA hωr hθ hp.1.le
    have hdabs : |use A ωr θ p.2 - n' p.2| ≤ use A ωr θ p.2 + n' p.2 := by
      rw [abs_le]
      constructor <;> linarith
    simp only [F, D, Function.uncurry, triangular, if_pos hp]
    dsimp [u₀, n₀]
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    change ‖variationWeight ωr θ (count A ωr θ) p.1 *
      (Real.exp (-A * (p.2 - p.1)) * (use A ωr θ p.2 - n' p.2))‖ ≤
        C * Real.exp (-A * (p.2 - p.1)) * (use A ωr θ p.2 + n' p.2)
    calc
      ‖variationWeight ωr θ (count A ωr θ) p.1 *
          (Real.exp (-A * (p.2 - p.1)) * (use A ωr θ p.2 - n' p.2))‖ =
          variationWeight ωr θ (count A ωr θ) p.1 * Real.exp (-A * (p.2 - p.1)) *
            |use A ωr θ p.2 - n' p.2| := by
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0,
          abs_of_pos (Real.exp_pos (-A * (p.2 - p.1)))]
        ring
      _ ≤ variationWeight ωr θ (count A ωr θ) p.1 * Real.exp (-A * (p.2 - p.1)) *
            (use A ωr θ p.2 + n' p.2) :=
        mul_le_mul_of_nonneg_left hdabs (mul_nonneg hw0 (Real.exp_pos _).le)
      _ ≤ C * Real.exp (-A * (p.2 - p.1)) * (use A ωr θ p.2 + n' p.2) := by
        have hnonneg : 0 ≤ Real.exp (-A * (p.2 - p.1)) *
            (use A ωr θ p.2 + n' p.2) :=
          mul_nonneg (Real.exp_pos _).le (add_nonneg hupos hnpos)
        have h := mul_le_mul_of_nonneg_right hwle hnonneg
        calc
          variationWeight ωr θ (count A ωr θ) p.1 * Real.exp (-A * (p.2 - p.1)) *
              (use A ωr θ p.2 + n' p.2) =
            variationWeight ωr θ (count A ωr θ) p.1 *
              (Real.exp (-A * (p.2 - p.1)) * (use A ωr θ p.2 + n' p.2)) := by ring
          _ ≤ C * (Real.exp (-A * (p.2 - p.1)) * (use A ωr θ p.2 + n' p.2)) := h
          _ = C * Real.exp (-A * (p.2 - p.1)) * (use A ωr θ p.2 + n' p.2) := by ring
  · simp [F, D, triangular, Function.uncurry, hp]

end SafeAgents.TwoRates.ContinuousLeastLoss
