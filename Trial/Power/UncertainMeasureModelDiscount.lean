import Trial.Power.UncertainMeasure
import Trial.Power.UncertainMeasureMetric

/-!
# Aggregate time rules with model-dependent discounts on a measure space

The prior is an arbitrary probability measure.  Survival and discounted transitions
are Bayesian updates with nonnegative real likelihoods, represented through
`Real.toNNReal` so that the general `posteriorIntegral` API applies.  All weighted
integrability hypotheses follow from integrability of the unweighted powerlessness
functions and the bounds `0 ≤ a, T ≤ 1`.
-/

noncomputable section

namespace SafeAgents.Uncertain.MeasureDiscount

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal
open Finset WholeLow WholeAgg
open SafeAgents.Uncertain.General
open SafeAgents.Uncertain.MeasureMetric

variable {M S : Type} [MeasurableSpace M]

/-- The likelihood of surviving the present wait without a transition. -/
noncomputable def survivalLikelihood (a : M → S → ℝ) (s : S) : M → Unit → ℝ≥0 :=
  fun m _ => Real.toNNReal (1 - a m s)

/-- The likelihood of a discounted transition to a next situation. -/
noncomputable def waitLikelihood (a : M → S → ℝ) (T : M → S → S → ℝ) (s : S) :
    M → S → ℝ≥0 :=
  fun m s' => Real.toNNReal (a m s * T m s s')

/-- The total prior mass surviving the present wait without a transition. -/
noncomputable def survivalMassIntegral (μ : Measure M) (a : M → S → ℝ) (s : S) : ℝ :=
  ∫ m, (1 - a m s) ∂μ

/-- The belief conditional on survival, with the zero-mass convention inherited from
`posteriorIntegral`. -/
noncomputable def survivalPosteriorIntegral (μ : Measure M) (a : M → S → ℝ) (s : S) :
    Measure M :=
  posteriorIntegral μ (survivalLikelihood a s) ()

/-- The probability of a next situation, including the model-dependent discount. -/
noncomputable def waitChanceIntegral (μ : Measure M) (a : M → S → ℝ)
    (T : M → S → S → ℝ) (s s' : S) : ℝ :=
  ∫ m, a m s * T m s s' ∂μ

/-- The posterior after a discounted transition, with the zero-chance convention
inherited from `posteriorIntegral`. -/
noncomputable def waitPosteriorIntegral (μ : Measure M) (a : M → S → ℝ)
    (T : M → S → S → ℝ) (s s' : S) : Measure M :=
  posteriorIntegral μ (waitLikelihood a T s) s'

/-- On a probability space, an integrable strictly positive function has positive
integral.  In particular this applies to every powerlessness function `lowOf η (f m)`. -/
theorem integral_lowOf_pos {μ : Measure M} [IsProbabilityMeasure μ]
    {η : ℝ} {f : M → ℝ} (hf : Integrable (fun m => lowOf η (f m)) μ) :
    0 < ∫ m, lowOf η (f m) ∂μ := by
  have hpos : ∀ᵐ m ∂μ, 0 < lowOf η (f m) :=
    Filter.Eventually.of_forall fun m => lowOf_pos η (f m)
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hpos.mono fun _ hm => hm.le)) fun h => ?_
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (hpos.mono fun _ hm => hm.le) hf).1 h.symm
  obtain ⟨m, hm, hm0⟩ := (hpos.and hzero).exists
  exact hm.ne' hm0

/-- Integrability of a likelihood-weighted powerlessness function under the prior
gives integrability under its Bayesian posterior. -/
theorem integrable_posteriorIntegral_of_weighted {O : Type} {μ : Measure M}
    {l : M → O → ℝ≥0} {o : O} {η : ℝ} {f : M → ℝ}
    (hl : Measurable fun m => l m o)
    (hf : Integrable (fun m => (l m o : ℝ) * lowOf η (f m)) μ) :
    Integrable (fun m => lowOf η (f m)) (posteriorIntegral μ l o) := by
  rw [posteriorIntegral]
  rw [integrable_withDensity_iff_integrable_coe_smul₀ (hl.div_const _).aemeasurable]
  apply (hf.div_const (seenChanceIntegral μ l o : ℝ)).congr
  filter_upwards with m
  simp only [NNReal.coe_div, smul_eq_mul]
  ring

/-- The Bayes identity after taking `lowOf` of an integral models-last level.
Zero seen chance is included: both sides vanish, without requiring a separate
normalization argument. -/
theorem seenChance_mul_lowOf_levelPMeasure_integral {O : Type} {μ : Measure M}
    [IsProbabilityMeasure μ] {l : M → O → ℝ≥0} {o : O} {η : ℝ} (hη : η ≠ 0)
    (hl : Measurable fun m => l m o) (hli : Integrable (fun m => (l m o : ℝ)) μ)
    (f : M → ℝ) (hf : Integrable (fun m => (l m o : ℝ) * lowOf η (f m)) μ) :
    (seenChanceIntegral μ l o : ℝ) *
        lowOf η (levelPMeasure η (posteriorIntegral μ l o) f) =
      ∫ m, (l m o : ℝ) * lowOf η (f m) ∂μ := by
  by_cases ho : seenChanceIntegral μ l o = 0
  · have h := seenChance_mul_integral_posteriorIntegral hl hli
      (fun m => lowOf η (f m))
    rw [ho] at h
    simp only [NNReal.coe_zero, zero_mul] at h
    rw [ho]
    simp only [NNReal.coe_zero, zero_mul]
    exact h
  · have hfi : Integrable (fun m => lowOf η (f m)) (posteriorIntegral μ l o) :=
      integrable_posteriorIntegral_of_weighted hl hf
    have hpos : 0 < ∫ m, lowOf η (f m) ∂posteriorIntegral μ l o :=
      @integral_lowOf_pos M _ (posteriorIntegral μ l o)
        (isProbabilityMeasure_posteriorIntegral hli ho) η f hfi
    rw [lowOf_levelPMeasure hη hpos]
    exact seenChance_mul_integral_posteriorIntegral hl hli _

variable [Fintype S]

/-- **The aggregate belief time rule with model-dependent discounts on an arbitrary
probability space.**  Each model obeys `TimeRule` with its own discount and transition
row.  The present contribution uses the survival posterior, and each transition uses
its discount-weighted posterior.  The only analytic hypotheses are measurability of
the discounts and transition rows and integrability of the present and long-term
powerlessness functions under the prior; all weighted integrability needed in the
proof follows by comparison with `1`. -/
theorem beliefs_timeRule_modelDiscount_integral {η : ℝ} (hη : η ≠ 0) (κ : ℝ)
    (a : M → S → ℝ) (ha₀ : ∀ m s, 0 ≤ a m s) (ha₁ : ∀ m s, a m s ≤ 1)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (P L : M → S → ℝ)
    (h : ∀ m, TimeRule η κ (a m) (T m) (P m) (L m))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (ha_meas : ∀ s, Measurable fun m => a m s)
    (hT_meas : ∀ s s', Measurable fun m => T m s s')
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) μ)
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) μ) (s : S) :
    lowOf η (levelPMeasure η μ (fun m => L m s)) =
      κ * survivalMassIntegral μ a s *
          lowOf η (levelPMeasure η (survivalPosteriorIntegral μ a s) (fun m => P m s)) +
        ∑ s', waitChanceIntegral μ a T s s' *
          lowOf η (levelPMeasure η (waitPosteriorIntegral μ a T s s')
            (fun m => L m s')) := by
  classical
  have hT0 : ∀ m s s', 0 ≤ T m s s' := fun m s s' => (hT m s).1 s'
  have hT1 : ∀ m s s', T m s s' ≤ 1 := by
    intro m s s'
    calc
      T m s s' ≤ ∑ t, T m s t :=
        Finset.single_le_sum (fun t _ => hT0 m s t) (Finset.mem_univ s')
      _ = 1 := (hT m s).2
  have haT0 : ∀ m s', 0 ≤ a m s * T m s s' :=
    fun m s' => mul_nonneg (ha₀ m s) (hT0 m s s')
  have haT1 : ∀ m s', a m s * T m s s' ≤ 1 := by
    intro m s'
    simpa using mul_le_mul (ha₁ m s) (hT1 m s s') (hT0 m s s') zero_le_one
  have hsurvMeas : Measurable (fun m => survivalLikelihood a s m ()) := by
    simpa [survivalLikelihood] using
      (measurable_const.sub (ha_meas s)).real_toNNReal
  have hwaitMeas (s' : S) : Measurable (fun m => waitLikelihood a T s m s') := by
    simpa [waitLikelihood] using
      ((ha_meas s).mul (hT_meas s s')).real_toNNReal
  have hcoeS (m : M) : ((survivalLikelihood a s m ()) : ℝ) = 1 - a m s :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (ha₁ m s))
  have hcoeW (m : M) (s' : S) : ((waitLikelihood a T s m s' : ℝ≥0) : ℝ) =
      a m s * T m s s' :=
    Real.coe_toNNReal _ (haT0 m s')
  have hsurvBound (m : M) : survivalLikelihood a s m () ≤ 1 := by
    change Real.toNNReal (1 - a m s) ≤ 1
    exact Real.toNNReal_le_one.mpr (sub_le_self 1 (ha₀ m s))
  have hwaitBound (m : M) (s' : S) : waitLikelihood a T s m s' ≤ 1 := by
    change Real.toNNReal (a m s * T m s s') ≤ 1
    exact Real.toNNReal_le_one.mpr (haT1 m s')
  have hsurvLike : Integrable (fun m => ((survivalLikelihood a s m ()) : ℝ)) μ :=
    integrable_likelihood_of_le_one hsurvMeas hsurvBound
  have hwaitLike (s' : S) :
      Integrable (fun m => ((waitLikelihood a T s m s' : ℝ≥0) : ℝ)) μ :=
    integrable_likelihood_of_le_one (hwaitMeas s') (hwaitBound · s')
  have hsurvProdReal : Integrable (fun m => (1 - a m s) * lowOf η (P m s)) μ := by
    refine (hP s).bdd_mul (c := 1)
      (measurable_const.sub (ha_meas s)).aestronglyMeasurable ?_
    filter_upwards with m
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ha₁ m s))]
    exact sub_le_self 1 (ha₀ m s)
  have hwaitProdReal (s' : S) :
      Integrable (fun m => (a m s * T m s s') * lowOf η (L m s')) μ := by
    refine (hL s').bdd_mul (c := 1)
      ((ha_meas s).mul (hT_meas s s')).aestronglyMeasurable ?_
    filter_upwards with m
    rw [Real.norm_eq_abs, abs_of_nonneg (haT0 m s')]
    exact haT1 m s'
  have hsurvProd : Integrable
      (fun m => ((survivalLikelihood a s m ()) : ℝ) * lowOf η (P m s)) μ := by
    simpa only [hcoeS] using hsurvProdReal
  have hwaitProd (s' : S) : Integrable
      (fun m => ((waitLikelihood a T s m s' : ℝ≥0) : ℝ) * lowOf η (L m s')) μ := by
    simpa only [hcoeW] using hwaitProdReal s'
  have hsurvBayes :
      survivalMassIntegral μ a s *
          lowOf η (levelPMeasure η (survivalPosteriorIntegral μ a s) (fun m => P m s)) =
        ∫ m, (1 - a m s) * lowOf η (P m s) ∂μ := by
    have hbayes := seenChance_mul_lowOf_levelPMeasure_integral hη
      (μ := μ) (l := survivalLikelihood a s) (o := ()) hsurvMeas hsurvLike
      (fun m => P m s) hsurvProd
    simpa only [survivalMassIntegral, survivalPosteriorIntegral,
      coe_seenChanceIntegral, hcoeS] using hbayes
  have hwaitBayes (s' : S) :
      waitChanceIntegral μ a T s s' *
          lowOf η (levelPMeasure η (waitPosteriorIntegral μ a T s s')
            (fun m => L m s')) =
        ∫ m, (a m s * T m s s') * lowOf η (L m s') ∂μ := by
    have hbayes := seenChance_mul_lowOf_levelPMeasure_integral hη
      (μ := μ) (l := waitLikelihood a T s) (o := s') (hwaitMeas s') (hwaitLike s')
      (fun m => L m s') (hwaitProd s')
    simpa only [waitChanceIntegral, waitPosteriorIntegral,
      coe_seenChanceIntegral, hcoeW] using hbayes
  have hrule (m : M) : lowOf η (L m s) =
      κ * ((1 - a m s) * lowOf η (P m s)) +
        ∑ s', (a m s * T m s s') * lowOf η (L m s') := by
    have hsum : a m s * (∑ s', T m s s' * lowOf η (L m s')) =
        ∑ s', (a m s * T m s s') * lowOf η (L m s') := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      ring
    calc
      lowOf η (L m s) = κ * (1 - a m s) * lowOf η (P m s) +
          a m s * ∑ s', T m s s' * lowOf η (L m s') := h m s
      _ = _ := by rw [hsum]; ring
  have hwaitSum : Integrable
      (fun m => ∑ s', (a m s * T m s s') * lowOf η (L m s')) μ := by
    exact integrable_finsetSum Finset.univ (fun s' _ => hwaitProdReal s')
  rw [lowOf_levelPMeasure hη (integral_lowOf_pos (hL s))]
  calc
    (∫ m, lowOf η (L m s) ∂μ) = ∫ m,
        (κ * ((1 - a m s) * lowOf η (P m s)) +
          ∑ s', (a m s * T m s s') * lowOf η (L m s')) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hrule
    _ = (∫ m, κ * ((1 - a m s) * lowOf η (P m s)) ∂μ) +
        ∫ m, (∑ s', (a m s * T m s s') * lowOf η (L m s')) ∂μ :=
      integral_add (hsurvProdReal.const_mul κ) hwaitSum
    _ = κ * (∫ m, (1 - a m s) * lowOf η (P m s) ∂μ) +
        ∑ s', ∫ m, (a m s * T m s s') * lowOf η (L m s') ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ
        (f := fun s' m => (a m s * T m s s') * lowOf η (L m s'))
        (fun s' _ => hwaitProdReal s')]
    _ = _ := by
      have hsum : (∑ s', ∫ m, (a m s * T m s s') * lowOf η (L m s') ∂μ) =
          ∑ s', waitChanceIntegral μ a T s s' *
            lowOf η (levelPMeasure η (waitPosteriorIntegral μ a T s s')
              (fun m => L m s')) :=
        Finset.sum_congr rfl fun s' _ => (hwaitBayes s').symm
      rw [hsum, mul_assoc, hsurvBayes]

end SafeAgents.Uncertain.MeasureDiscount
