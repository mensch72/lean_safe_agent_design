import Trial.Power.Axioms.ContinuousStockInfiniteHorizon
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Analytic infrastructure for the continuous-stock variational problem

This module defines admissible plans, their discounted tail values, and their
losses.  It proves the integrability and continuity facts needed to make the
variational argument precise, together with exact linearity formulas for tail
values under perturbations.  The marginal-kernel optimality argument itself is
kept separate from these general analytic lemmas.
-/

namespace SafeAgents.TwoRates.ContinuousOptimality

open Set Filter MeasureTheory intervalIntegral
open scoped Interval

/-- A nonnegative stock-use rate with finite total use on the positive half-line. -/
def IsPlan (n : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioi (0 : ℝ), 0 ≤ n t) ∧ IntegrableOn n (Ioi 0) volume

/-- The discounted tail value of a plan at time `t`. -/
noncomputable def value (A : ℝ) (n : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (-A * (s - t)) * n s

/-- The integrand of the variational loss. -/
noncomputable def lossIntegrand (A ωr θ : ℝ) (n : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ωr * t) * (value A n t) ^ (-θ)

/-- The discounted infinite-horizon loss of a plan. -/
noncomputable def loss (A ωr θ : ℝ) (n : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), lossIntegrand A ωr θ n t

/-- The zero rate is a plan. -/
theorem isPlan_zero : IsPlan (fun _ : ℝ => (0 : ℝ)) := by
  constructor
  · intros
    rfl
  · simp

/-- Nonnegative perturbations preserve admissibility. -/
theorem IsPlan.add {n m : ℝ → ℝ} (hn : IsPlan n) (hm : IsPlan m) :
    IsPlan (fun t => n t + m t) := by
  constructor
  · intro t ht
    exact add_nonneg (hn.1 t ht) (hm.1 t ht)
  · exact hn.2.add hm.2

/-- A nonnegative scalar multiple of a plan is a plan. -/
theorem IsPlan.const_mul {n : ℝ → ℝ} (hn : IsPlan n) {c : ℝ} (hc : 0 ≤ c) :
    IsPlan (fun t => c * n t) := by
  constructor
  · intro t ht
    exact mul_nonneg hc (hn.1 t ht)
  · exact hn.2.const_mul c

/-- Adding a nonnegative scalar multiple of a plan preserves admissibility. -/
theorem IsPlan.add_const_mul {n m : ℝ → ℝ} (hn : IsPlan n) (hm : IsPlan m)
    {c : ℝ} (hc : 0 ≤ c) : IsPlan (fun t => n t + c * m t) :=
  hn.add (hm.const_mul hc)

/-- Total use is nonnegative for an admissible plan. -/
theorem IsPlan.integral_nonneg {n : ℝ → ℝ} (hn : IsPlan n) :
    0 ≤ ∫ t in Ioi (0 : ℝ), n t := by
  apply setIntegral_nonneg measurableSet_Ioi
  exact hn.1

/-- Total use is monotone between admissible plans. -/
theorem IsPlan.integral_mono {n m : ℝ → ℝ} (hn : IsPlan n) (hm : IsPlan m)
    (hnm : ∀ t ∈ Ioi (0 : ℝ), n t ≤ m t) :
    (∫ t in Ioi (0 : ℝ), n t) ≤ ∫ t in Ioi (0 : ℝ), m t := by
  exact setIntegral_mono_on hn.2 hm.2 measurableSet_Ioi hnm

/-- On a positive half-line, a nonpositive exponential weight is bounded by one. -/
theorem integrableOn_exp_neg_mul_of_nonneg {A : ℝ} (hA : 0 ≤ A)
    {n : ℝ → ℝ} (hn : IntegrableOn n (Ioi 0) volume) :
    IntegrableOn (fun s => Real.exp (-A * s) * n s) (Ioi 0) volume := by
  apply hn.bdd_mul (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hs.le

/-- The integrand defining a tail value is integrable at every nonnegative time. -/
theorem integrableOn_valueIntegrand {A : ℝ} (hA : 0 ≤ A)
    {n : ℝ → ℝ} (hn : IntegrableOn n (Ioi 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => Real.exp (-A * (s - t)) * n s) (Ioi t) volume := by
  apply (hn.mono_set (Ioi_subset_Ioi ht)).bdd_mul (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (sub_nonneg.mpr hs.le)

/-- Tail value is nonnegative at nonnegative times for an admissible plan. -/
theorem value_nonneg {A : ℝ} {n : ℝ → ℝ} (hn : IsPlan n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ value A n t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  exact mul_nonneg (Real.exp_pos _).le (hn.1 s (ht.trans_lt hs))

/-- Tail value is monotone in the plan, with explicit integrability hypotheses. -/
theorem value_mono {A : ℝ} (hA : 0 ≤ A) {n m : ℝ → ℝ}
    (hn : IntegrableOn n (Ioi 0) volume) (hm : IntegrableOn m (Ioi 0) volume)
    (hnm : ∀ s ∈ Ioi (0 : ℝ), n s ≤ m s) {t : ℝ} (ht : 0 ≤ t) :
    value A n t ≤ value A m t := by
  apply setIntegral_mono_on (integrableOn_valueIntegrand hA hn ht)
    (integrableOn_valueIntegrand hA hm ht) measurableSet_Ioi
  intro s hs
  exact mul_le_mul_of_nonneg_left (hnm s (ht.trans_lt hs)) (Real.exp_pos _).le

/-- Tail value is additive whenever both weighted tail integrands are integrable. -/
theorem value_add {A : ℝ} (hA : 0 ≤ A) {n m : ℝ → ℝ}
    (hn : IntegrableOn n (Ioi 0) volume) (hm : IntegrableOn m (Ioi 0) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    value A (fun s => n s + m s) t = value A n t + value A m t := by
  unfold value
  simp_rw [mul_add]
  exact integral_add (integrableOn_valueIntegrand hA hn ht)
    (integrableOn_valueIntegrand hA hm ht)

/-- Tail value commutes with scalar multiplication of the plan. -/
theorem value_const_mul (A c : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    value A (fun s => c * n s) t = c * value A n t := by
  unfold value
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with s
  ring

/-- Exact first-order variation of tail value along an additive perturbation. -/
theorem value_add_const_mul {A : ℝ} (hA : 0 ≤ A) {n m : ℝ → ℝ}
    (hn : IntegrableOn n (Ioi 0) volume) (hm : IntegrableOn m (Ioi 0) volume)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    value A (fun s => n s + c * m s) t = value A n t + c * value A m t := by
  rw [value_add hA hn (hm.const_mul c) ht, value_const_mul]

/-- Factor the moving exponential discount out of a tail-value integral. -/
theorem value_eq_exp_mul_integral (A : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    value A n t = Real.exp (A * t) * ∫ s in Ioi t, Real.exp (-A * s) * n s := by
  unfold value
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with s
  rw [show -A * (s - t) = A * t + -A * s by ring, Real.exp_add]
  ring

/-- For positive growth rate, tail value is continuous on the nonnegative half-line. -/
theorem continuousOn_value {A : ℝ} (hA : 0 < A) {n : ℝ → ℝ}
    (hn : IntegrableOn n (Ioi 0) volume) :
    ContinuousOn (value A n) (Ici 0) := by
  have hweighted : IntegrableOn (fun s => Real.exp (-A * s) * n s) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_of_nonneg hA.le hn
  have hprimitive : ContinuousOn (fun t => ∫ s in Ioi t, Real.exp (-A * s) * n s)
      (Ici 0) := hweighted.continuousOn_Ici_primitive_Ioi
  have hexp : ContinuousOn (fun t : ℝ => Real.exp (A * t)) (Ici 0) := by
    fun_prop
  refine (hexp.mul hprimitive).congr ?_
  intro t _
  exact value_eq_exp_mul_integral A n t

/-- Tail value is strongly measurable on the positive half-line. -/
theorem aestronglyMeasurable_value {A : ℝ} (hA : 0 < A) {n : ℝ → ℝ}
    (hn : IntegrableOn n (Ioi 0) volume) :
    AEStronglyMeasurable (value A n) (volume.restrict (Ioi 0)) := by
  exact ((continuousOn_value hA hn).mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi

/-- Tail value is positive exactly when the plan has support of positive measure in the tail. -/
theorem value_pos_iff_support_pos {A : ℝ} (hA : 0 ≤ A) {n : ℝ → ℝ} (hn : IsPlan n)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < value A n t ↔ 0 < volume (Function.support n ∩ Ioi t) := by
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi t)]
      (fun s => Real.exp (-A * (s - t)) * n s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (hn.1 s (ht.trans_lt hs))
  have hsupport : Function.support (fun s => Real.exp (-A * (s - t)) * n s) =
      Function.support n := by
    ext s
    simp [Function.support, mul_eq_zero, (Real.exp_pos _).ne']
  rw [value, setIntegral_pos_iff_support_of_nonneg_ae hnon
    (integrableOn_valueIntegrand hA hn.2 ht), hsupport]

/-- Negative real powers of a positive measurable tail value are strongly measurable. -/
theorem aestronglyMeasurable_value_rpow_neg {A θ : ℝ} {n : ℝ → ℝ}
    (hVmeas : AEStronglyMeasurable (value A n) (volume.restrict (Ioi 0)))
    (hVpos : ∀ t ∈ Ioi (0 : ℝ), 0 < value A n t) :
    AEStronglyMeasurable (fun t => (value A n t) ^ (-θ))
      (volume.restrict (Ioi 0)) := by
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < value A n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hVpos t ht
  have hexp : AEStronglyMeasurable
      (fun t => Real.exp (Real.log (value A n t) * (-θ)))
      (volume.restrict (Ioi 0)) :=
    (hVmeas.aemeasurable.log.mul_const (-θ)).exp.aestronglyMeasurable
  apply hexp.congr
  filter_upwards [hpos] with t ht
  rw [Real.rpow_def_of_pos ht]

/-- The loss integrand is strongly measurable when tail value is positive and measurable. -/
theorem aestronglyMeasurable_lossIntegrand {A ωr θ : ℝ} {n : ℝ → ℝ}
    (hVmeas : AEStronglyMeasurable (value A n) (volume.restrict (Ioi 0)))
    (hVpos : ∀ t ∈ Ioi (0 : ℝ), 0 < value A n t) :
    AEStronglyMeasurable (lossIntegrand A ωr θ n) (volume.restrict (Ioi 0)) := by
  unfold lossIntegrand
  exact (by fun_prop : AEStronglyMeasurable (fun t : ℝ => Real.exp (-ωr * t))
    (volume.restrict (Ioi 0))).mul (aestronglyMeasurable_value_rpow_neg hVmeas hVpos)

/-- The loss integrand is nonnegative wherever tail value is positive. -/
theorem lossIntegrand_nonneg {A ωr θ : ℝ} {n : ℝ → ℝ}
    (hVpos : ∀ t ∈ Ioi (0 : ℝ), 0 < value A n t) {t : ℝ} (ht : t ∈ Ioi 0) :
    0 ≤ lossIntegrand A ωr θ n t := by
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (hVpos t ht) _).le

/-- A uniform positive lower bound on tail value makes the loss integrable. -/
theorem integrableOn_lossIntegrand_of_lower_bound {A ωr θ c : ℝ} {n : ℝ → ℝ}
    (hωr : 0 < ωr) (hθ : 0 ≤ θ) (hc : 0 < c)
    (hVmeas : AEStronglyMeasurable (value A n) (volume.restrict (Ioi 0)))
    (hV : ∀ t ∈ Ioi (0 : ℝ), c ≤ value A n t) :
    IntegrableOn (lossIntegrand A ωr θ n) (Ioi 0) volume := by
  have hVpos : ∀ t ∈ Ioi (0 : ℝ), 0 < value A n t :=
    fun t ht => hc.trans_le (hV t ht)
  have hmeas : AEStronglyMeasurable (lossIntegrand A ωr θ n)
      (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_lossIntegrand hVmeas hVpos
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-ωr * t) * c ^ (-θ))
      (Ioi 0) volume := (exp_neg_integrableOn_Ioi 0 hωr).mul_const _
  apply hdom.mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hVt : c ≤ value A n t := hV t ht
  have hVpos : 0 < value A n t := hc.trans_le hVt
  have hpow : (value A n t) ^ (-θ) ≤ c ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos hc hVt (neg_nonpos.mpr hθ)
  change ‖Real.exp (-ωr * t) * (value A n t) ^ (-θ)‖ ≤
    Real.exp (-ωr * t) * c ^ (-θ)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_pos_of_pos hVpos _).le)]
  exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

/-- Loss integrability from a positive lower bound, with measurability proved from continuity. -/
theorem integrableOn_lossIntegrand_of_plan {A ωr θ c : ℝ} {n : ℝ → ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 ≤ θ) (hc : 0 < c)
    (hn : IntegrableOn n (Ioi 0) volume)
    (hV : ∀ t ∈ Ioi (0 : ℝ), c ≤ value A n t) :
    IntegrableOn (lossIntegrand A ωr θ n) (Ioi 0) volume := by
  exact integrableOn_lossIntegrand_of_lower_bound hωr hθ hc
    (aestronglyMeasurable_value hA hn) hV

/-- The loss is nonnegative whenever tail value is positive on the positive half-line. -/
theorem loss_nonneg {A ωr θ : ℝ} {n : ℝ → ℝ}
    (hVpos : ∀ t ∈ Ioi (0 : ℝ), 0 < value A n t) : 0 ≤ loss A ωr θ n := by
  unfold loss
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact lossIntegrand_nonneg hVpos ht

/-- Larger tail values give a smaller loss integrand for nonnegative `θ`. -/
theorem lossIntegrand_le_of_value_le {A ωr θ : ℝ} {n m : ℝ → ℝ} (hθ : 0 ≤ θ)
    {t : ℝ} (hnpos : 0 < value A n t) (hnm : value A n t ≤ value A m t) :
    lossIntegrand A ωr θ m t ≤ lossIntegrand A ωr θ n t := by
  unfold lossIntegrand
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hnpos hnm (neg_nonpos.mpr hθ)) (Real.exp_pos _).le

/-- Loss is antitone in tail value, under explicit integrability and positivity hypotheses. -/
theorem loss_le_loss_of_value_le {A ωr θ : ℝ} {n m : ℝ → ℝ} (hθ : 0 ≤ θ)
    (hn : IntegrableOn (lossIntegrand A ωr θ n) (Ioi 0) volume)
    (hm : IntegrableOn (lossIntegrand A ωr θ m) (Ioi 0) volume)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < value A n t)
    (hnm : ∀ t ∈ Ioi (0 : ℝ), value A n t ≤ value A m t) :
    loss A ωr θ m ≤ loss A ωr θ n := by
  unfold loss
  apply setIntegral_mono_on hm hn measurableSet_Ioi
  intro t ht
  exact lossIntegrand_le_of_value_le hθ (hpos t ht) (hnm t ht)

end SafeAgents.TwoRates.ContinuousOptimality
