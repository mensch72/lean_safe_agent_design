import Trial.Power.Axioms.ContinuousStockInfiniteHorizon
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit value and loss quadrature for the continuous-stock certificate

This module computes the value and loss of the explicit plan from Theorem C.
The main point is that its value function is exactly `ContinuousStock.count`.
All integrals below are Bochner integrals; no additional axioms are used.
-/

namespace SafeAgents.TwoRates.ContinuousOptimality

open Set Filter MeasureTheory intervalIntegral
open SafeAgents.TwoRates.ContinuousStock
open scoped Interval

/-- The discounted future value of a stock-use plan `n` at date `t`. -/
noncomputable def planValue (A : ℝ) (n : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (-A * (s - t)) * n s

/-- The infinite-horizon discounted loss of a stock-use plan. -/
noncomputable def planLoss (A ωr θ : ℝ) (n : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-ωr * t) * (planValue A n t) ^ (-θ)

/-- The finite-horizon discounted loss of a stock-use plan. -/
noncomputable def planLossTo (A ωr θ : ℝ) (n : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, Real.exp (-ωr * t) * (planValue A n t) ^ (-θ)

/-- The loss integrand after identifying the explicit plan's value with `count`. -/
noncomputable def countLossIntegrand (A ωr θ t : ℝ) : ℝ :=
  Real.exp (-ωr * t) * (count A ωr θ t) ^ (-θ)

/-- The negative real power of the count before the ban, written as an exponential. -/
theorem count_rpow_neg_theta_before {A ωr θ s : ℝ} (hs : s ≤ ban A ωr θ) :
    (count A ωr θ s) ^ (-θ) =
      Real.exp (-A * θ * (s - ban A ωr θ)) := by
  rw [count_eq_before hs, ← Real.exp_mul]
  congr 1
  ring

/-- The negative real power of the count after the ban, written as an exponential. -/
theorem count_rpow_neg_theta_after {A ωr θ s : ℝ}
    (hs : ban A ωr θ ≤ s) :
    (count A ωr θ s) ^ (-θ) =
      Real.exp (tailRate ωr θ * θ * (s - ban A ωr θ)) := by
  rw [count_eq_after hs, ← Real.exp_mul]
  congr 1
  ring

/-- Before the ban, the loss integrand is a constant times a decaying exponential. -/
theorem countLossIntegrand_eq_before {A ωr θ t : ℝ} (ht : t ≤ ban A ωr θ) :
    countLossIntegrand A ωr θ t =
      Real.exp (A * θ * ban A ωr θ) *
        Real.exp (-(rateSum A ωr θ) * t) := by
  unfold countLossIntegrand
  rw [count_rpow_neg_theta_before ht]
  calc
    Real.exp (-ωr * t) * Real.exp (-A * θ * (t - ban A ωr θ)) =
        Real.exp ((-ωr * t) + (-A * θ * (t - ban A ωr θ))) := by
      rw [Real.exp_add]
    _ = Real.exp (A * θ * ban A ωr θ + -(rateSum A ωr θ) * t) := by
      congr 1
      unfold rateSum
      ring
    _ = _ := by rw [Real.exp_add]

/-- After the ban, the loss integrand is a constant times a decaying exponential.
The decay rate is `tailRate`, since `tailRate * (θ + 1) = ωr`. -/
theorem countLossIntegrand_eq_after {A ωr θ t : ℝ} (hθ : 0 < θ)
    (ht : ban A ωr θ ≤ t) :
    countLossIntegrand A ωr θ t =
      Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
        Real.exp (-tailRate ωr θ * t) := by
  unfold countLossIntegrand
  rw [count_rpow_neg_theta_after ht]
  calc
    Real.exp (-ωr * t) *
        Real.exp (tailRate ωr θ * θ * (t - ban A ωr θ)) =
        Real.exp ((-ωr * t) +
          (tailRate ωr θ * θ * (t - ban A ωr θ))) := by
      rw [Real.exp_add]
    _ = Real.exp (-(tailRate ωr θ * θ * ban A ωr θ) +
        -tailRate ωr θ * t) := by
      congr 1
      have hr := tailRate_mul_succ (ωr := ωr) hθ
      linear_combination t * hr
    _ = _ := by rw [Real.exp_add]

/-- On the active tail, discounted stock use factors into a constant and an
exponential with decay rate `A + tailRate`. -/
theorem discountedUse_eq_after {A ωr θ t s : ℝ} (hs : ban A ωr θ ≤ s) :
    Real.exp (-A * (s - t)) * use A ωr θ s =
      ((A + tailRate ωr θ) *
        Real.exp (A * t + tailRate ωr θ * ban A ωr θ)) *
        Real.exp (-(A + tailRate ωr θ) * s) := by
  rw [use_eq_of_ban_le hs, count_eq_after hs]
  calc
    Real.exp (-A * (s - t)) *
        ((A + tailRate ωr θ) *
          Real.exp (-tailRate ωr θ * (s - ban A ωr θ))) =
        (A + tailRate ωr θ) * Real.exp
          ((-A * (s - t)) + (-tailRate ωr θ * (s - ban A ωr θ))) := by
      rw [Real.exp_add]
      ring
    _ = (A + tailRate ωr θ) * Real.exp
          ((A * t + tailRate ωr θ * ban A ωr θ) +
            (-(A + tailRate ωr θ) * s)) := by
      congr 2
      ring
    _ = _ := by rw [Real.exp_add]; ring

/-- Discounted stock use is integrable on every active-tail half-line. -/
theorem integrableOn_discountedUse_Ioi_of_ban_le {A ωr θ t a : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (ha : ban A ωr θ ≤ a) :
    IntegrableOn (fun s => Real.exp (-A * (s - t)) * use A ωr θ s) (Ioi a) := by
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hAr : 0 < A + tailRate ωr θ := add_pos hA hr
  have h := (integrableOn_exp_mul_Ioi (a := -(A + tailRate ωr θ))
    (by linarith) a).const_mul
      ((A + tailRate ωr θ) * Real.exp (A * t + tailRate ωr θ * ban A ωr θ))
  refine IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
  exact (discountedUse_eq_after (t := t) (ha.trans hs.le)).symm

/-- Exact discounted stock-use quadrature on an active-tail half-line. -/
theorem integral_discountedUse_Ioi_of_ban_le {A ωr θ t a : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (ha : ban A ωr θ ≤ a) :
    (∫ s in Ioi a, Real.exp (-A * (s - t)) * use A ωr θ s) =
      Real.exp (-A * (a - t)) *
        Real.exp (-tailRate ωr θ * (a - ban A ωr θ)) := by
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hAr : 0 < A + tailRate ωr θ := add_pos hA hr
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun s hs => discountedUse_eq_after (t := t) (ha.trans hs.le))]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (a := -(A + tailRate ωr θ))
    (by linarith) a]
  calc
    ((A + tailRate ωr θ) *
        Real.exp (A * t + tailRate ωr θ * ban A ωr θ)) *
        (-Real.exp (-(A + tailRate ωr θ) * a) / -(A + tailRate ωr θ)) =
        Real.exp (A * t + tailRate ωr θ * ban A ωr θ) *
          Real.exp (-(A + tailRate ωr θ) * a) := by
      field_simp [hAr.ne']
    _ = _ := by
      simp only [← Real.exp_add]
      congr 1
      ring

/-- **The explicit plan's value is its normalized capability count.** -/
theorem planValue_use_eq_count {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    planValue A (use A ωr θ) t = count A ωr θ t := by
  by_cases ht : t < ban A ωr θ
  · have hint : IntervalIntegrable
        (fun s => Real.exp (-A * (s - t)) * use A ωr θ s) volume t (ban A ωr θ) := by
      have hcongr : EqOn (fun s => Real.exp (-A * (s - t)) * use A ωr θ s)
          (fun _ => (0 : ℝ)) (uIoo t (ban A ωr θ)) := by
        intro s hs
        rw [uIoo_of_le ht.le] at hs
        simp [use_eq_zero_of_lt_ban hs.2]
      apply (intervalIntegrable_congr_uIoo hcongr).mpr
      apply Continuous.intervalIntegrable
      fun_prop
    have htail := integrableOn_discountedUse_Ioi_of_ban_le
      (t := t) (a := ban A ωr θ) hA hωr hθ le_rfl
    have hsplit := intervalIntegral.integral_interval_add_Ioi'
      (f := fun s : ℝ => Real.exp (-A * (s - t)) * use A ωr θ s)
      (μ := volume) (a := t) (b := ban A ωr θ) hint htail
    have hzero : (∫ s in t..ban A ωr θ,
        Real.exp (-A * (s - t)) * use A ωr θ s) = 0 := by
      calc
        _ = ∫ _s in t..ban A ωr θ, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le ht.le
          intro s hs
          simp [use_eq_zero_of_lt_ban hs.2]
        _ = 0 := by simp
    rw [planValue, ← hsplit, hzero, zero_add,
      integral_discountedUse_Ioi_of_ban_le (t := t) (a := ban A ωr θ)
        hA hωr hθ le_rfl, count_eq_before ht.le]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    congr 1
    ring
  · have ht' : ban A ωr θ ≤ t := le_of_not_gt ht
    rw [planValue, integral_discountedUse_Ioi_of_ban_le hA hωr hθ ht',
      count_eq_after ht']
    simp

/-- The finite-horizon loss of the explicit plan, rewritten using `count`. -/
theorem planLossTo_use_eq_integral_countLossIntegrand {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (u : ℝ) :
    planLossTo A ωr θ (use A ωr θ) u =
      ∫ t in (0 : ℝ)..u, countLossIntegrand A ωr θ t := by
  unfold planLossTo
  apply intervalIntegral.integral_congr
  intro t _
  simp only [planValue_use_eq_count hA hωr hθ, countLossIntegrand]

/-- The infinite-horizon loss of the explicit plan, rewritten using `count`. -/
theorem planLoss_use_eq_integral_countLossIntegrand {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    planLoss A ωr θ (use A ωr θ) =
      ∫ t in Ioi 0, countLossIntegrand A ωr θ t := by
  unfold planLoss
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [planValue_use_eq_count hA hωr hθ, countLossIntegrand]

/-- Exact finite-horizon loss quadrature on a prefix of the initial ban. -/
theorem integral_countLossIntegrand_before {A ωr θ u : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    (∫ t in (0 : ℝ)..u, countLossIntegrand A ωr θ t) =
      Real.exp (A * θ * ban A ωr θ) *
        (1 - Real.exp (-(rateSum A ωr θ) * u)) / rateSum A ωr θ := by
  have hC : rateSum A ωr θ ≠ 0 := (rateSum_pos hA hωr hθ).ne'
  have hcongr : EqOn (countLossIntegrand A ωr θ)
      (fun t => Real.exp (A * θ * ban A ωr θ) *
        Real.exp (-(rateSum A ωr θ) * t)) (Ioo 0 u) := by
    intro t ht
    exact countLossIntegrand_eq_before (ht.2.le.trans hu)
  rw [intervalIntegral.integral_congr_Ioo_of_le hu0 hcongr]
  rw [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul (-(rateSum A ωr θ)) 0 u (neg_ne_zero.mpr hC)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hC]
  ring

/-- The whole pre-ban contribution simplifies to `exp (-ωr * T₀) / A`. -/
theorem integral_countLossIntegrand_to_ban {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ t in (0 : ℝ)..ban A ωr θ, countLossIntegrand A ωr θ t) =
      Real.exp (-ωr * ban A ωr θ) / A := by
  rw [integral_countLossIntegrand_before hA hωr hθ
    (ban_pos hA hωr hθ).le le_rfl]
  have hC : rateSum A ωr θ ≠ 0 := (rateSum_pos hA hωr hθ).ne'
  have hQ0 : 1 + θ + ωr / A ≠ 0 := by positivity
  have hsplit : Real.exp (A * θ * ban A ωr θ) =
      Real.exp (rateSum A ωr θ * ban A ωr θ) *
        Real.exp (-ωr * ban A ωr θ) := by
    rw [← Real.exp_add]
    congr 1
    unfold rateSum
    ring
  have hinv : Real.exp (-(rateSum A ωr θ) * ban A ωr θ) =
      (Real.exp (rateSum A ωr θ * ban A ωr θ))⁻¹ := by
    rw [show -(rateSum A ωr θ) * ban A ωr θ =
      -(rateSum A ωr θ * ban A ωr θ) by ring, Real.exp_neg]
  rw [hsplit, hinv, ban_exp hA hωr hθ]
  field_simp [hA.ne', hC, hQ0]
  ring

/-- A constant-exponential identity used in both finite and infinite active-tail
loss quadrature. -/
theorem exp_countLoss_tail_const_mul {A ωr θ t : ℝ} (hθ : 0 < θ) :
    Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
        Real.exp (-tailRate ωr θ * t) =
      Real.exp (-ωr * ban A ωr θ) *
        Real.exp (-tailRate ωr θ * (t - ban A ωr θ)) := by
  calc
    Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
        Real.exp (-tailRate ωr θ * t) =
        Real.exp (-(tailRate ωr θ * θ * ban A ωr θ) +
          -tailRate ωr θ * t) := by rw [Real.exp_add]
    _ = Real.exp (-ωr * ban A ωr θ +
        -tailRate ωr θ * (t - ban A ωr θ)) := by
      congr 1
      have hr := tailRate_mul_succ (ωr := ωr) hθ
      linear_combination -ban A ωr θ * hr
    _ = _ := by rw [Real.exp_add]

/-- Exact finite-horizon loss quadrature on an active-tail interval. -/
theorem integral_countLossIntegrand_after {A ωr θ u : ℝ}
    (hωr : 0 < ωr) (hθ : 0 < θ) (hu : ban A ωr θ ≤ u) :
    (∫ t in ban A ωr θ..u, countLossIntegrand A ωr θ t) =
      Real.exp (-ωr * ban A ωr θ) *
        (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) /
          tailRate ωr θ := by
  have hr : tailRate ωr θ ≠ 0 := (tailRate_pos hωr hθ).ne'
  have hcongr : EqOn (countLossIntegrand A ωr θ)
      (fun t => Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
        Real.exp (-tailRate ωr θ * t)) (Ioo (ban A ωr θ) u) := by
    intro t ht
    exact countLossIntegrand_eq_after hθ ht.1.le
  rw [intervalIntegral.integral_congr_Ioo_of_le hu hcongr]
  rw [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul (-tailRate ωr θ) (ban A ωr θ) u (neg_ne_zero.mpr hr)]
  calc
    Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
        ((Real.exp (-tailRate ωr θ * u) -
          Real.exp (-tailRate ωr θ * ban A ωr θ)) / -tailRate ωr θ) =
        (Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
            Real.exp (-tailRate ωr θ * ban A ωr θ) -
          Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
            Real.exp (-tailRate ωr θ * u)) / tailRate ωr θ := by
      field_simp [hr]
      ring
    _ = (Real.exp (-ωr * ban A ωr θ) -
          Real.exp (-ωr * ban A ωr θ) *
            Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) /
          tailRate ωr θ := by
      rw [exp_countLoss_tail_const_mul (t := ban A ωr θ) hθ,
        exp_countLoss_tail_const_mul (t := u) hθ]
      simp
    _ = _ := by ring

/-- Exact infinite-horizon loss quadrature on the active-tail half-line. -/
theorem integral_countLossIntegrand_Ioi_after {A ωr θ : ℝ}
    (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ t in Ioi (ban A ωr θ), countLossIntegrand A ωr θ t) =
      Real.exp (-ωr * ban A ωr θ) / tailRate ωr θ := by
  have hrpos : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hr : tailRate ωr θ ≠ 0 := hrpos.ne'
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => countLossIntegrand_eq_after hθ ht.le)]
  rw [MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (a := -tailRate ωr θ) (neg_lt_zero.mpr hrpos)
      (ban A ωr θ)]
  calc
    Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
        (-Real.exp (-tailRate ωr θ * ban A ωr θ) / -tailRate ωr θ) =
        (Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)) *
          Real.exp (-tailRate ωr θ * ban A ωr θ)) / tailRate ωr θ := by
      field_simp [hr]
    _ = _ := by
      have h := exp_countLoss_tail_const_mul (A := A) (ωr := ωr) (θ := θ)
        (t := ban A ωr θ) hθ
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
      rw [h]

/-- The loss integrand is interval integrable on the whole initial-ban prefix. -/
theorem intervalIntegrable_countLossIntegrand_to_ban {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntervalIntegrable (countLossIntegrand A ωr θ) volume 0 (ban A ωr θ) := by
  have hT : 0 ≤ ban A ωr θ := (ban_pos hA hωr hθ).le
  have hcongr : EqOn (countLossIntegrand A ωr θ)
      (fun t => Real.exp (A * θ * ban A ωr θ) *
        Real.exp (-(rateSum A ωr θ) * t)) (Ι 0 (ban A ωr θ)) := by
    intro t ht
    rw [uIoc_of_le hT] at ht
    exact countLossIntegrand_eq_before ht.2
  apply (intervalIntegrable_congr hcongr).mpr
  apply Continuous.intervalIntegrable
  fun_prop

/-- The loss integrand is integrable on the active-tail half-line. -/
theorem integrableOn_countLossIntegrand_Ioi_after {A ωr θ : ℝ}
    (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntegrableOn (countLossIntegrand A ωr θ) (Ioi (ban A ωr θ)) := by
  have hrpos : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have h := (integrableOn_exp_mul_Ioi (a := -tailRate ωr θ)
    (neg_lt_zero.mpr hrpos) (ban A ωr θ)).const_mul
      (Real.exp (-(tailRate ωr θ * θ * ban A ωr θ)))
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  exact (countLossIntegrand_eq_after hθ ht.le).symm

/-- Finite-horizon loss of the explicit plan before the ban. -/
theorem planLossTo_use_before {A ωr θ u : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    planLossTo A ωr θ (use A ωr θ) u =
      Real.exp (A * θ * ban A ωr θ) *
        (1 - Real.exp (-(rateSum A ωr θ) * u)) / rateSum A ωr θ := by
  rw [planLossTo_use_eq_integral_countLossIntegrand hA hωr hθ,
    integral_countLossIntegrand_before hA hωr hθ hu0 hu]

/-- Finite-horizon loss of the explicit plan after the ban. -/
theorem planLossTo_use_of_ban_le {A ωr θ u : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hu : ban A ωr θ ≤ u) :
    planLossTo A ωr θ (use A ωr θ) u =
      Real.exp (-ωr * ban A ωr θ) *
        (1 / A + (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) /
          tailRate ωr θ) := by
  rw [planLossTo_use_eq_integral_countLossIntegrand hA hωr hθ]
  have hprefix := intervalIntegrable_countLossIntegrand_to_ban hA hωr hθ
  have htail : IntervalIntegrable (countLossIntegrand A ωr θ) volume
      (ban A ωr θ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
    exact (integrableOn_countLossIntegrand_Ioi_after hωr hθ).mono_set
      Ioc_subset_Ioi_self
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hprefix htail
  rw [← hsplit, integral_countLossIntegrand_to_ban hA hωr hθ,
    integral_countLossIntegrand_after hωr hθ hu]
  ring

/-- **Closed form for the infinite-horizon loss of the explicit plan.** -/
theorem planLoss_use_eq {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    planLoss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * (1 / A + 1 / tailRate ωr θ) := by
  rw [planLoss_use_eq_integral_countLossIntegrand hA hωr hθ]
  have hprefix := intervalIntegrable_countLossIntegrand_to_ban hA hωr hθ
  have htail := integrableOn_countLossIntegrand_Ioi_after (A := A) hωr hθ
  have hsplit := intervalIntegral.integral_interval_add_Ioi'
    (f := countLossIntegrand A ωr θ) (μ := volume)
    (a := 0) (b := ban A ωr θ) hprefix htail
  rw [← hsplit, integral_countLossIntegrand_to_ban hA hωr hθ,
    integral_countLossIntegrand_Ioi_after hωr hθ]
  ring

/-- The closed-form loss in the original rates, using
`1 / tailRate ωr θ = (1 + θ) / ωr`. -/
theorem planLoss_use_eq_original_rates {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    planLoss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * (1 / A + (1 + θ) / ωr) := by
  have hr : 1 / tailRate ωr θ = (1 + θ) / ωr := by
    unfold tailRate
    have hθ1 : 1 + θ ≠ 0 := by linarith
    field_simp [hωr.ne', hθ1]
  rw [planLoss_use_eq hA hωr hθ, hr]

/-- The explicit plan has strictly positive value at every date. -/
theorem planValue_use_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    0 < planValue A (use A ωr θ) t := by
  rw [planValue_use_eq_count hA hωr hθ]
  exact count_pos A ωr θ t

/-- The explicit plan's count-loss integrand is integrable on the whole positive
half-line. -/
theorem integrableOn_countLossIntegrand_Ioi_zero {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntegrableOn (countLossIntegrand A ωr θ) (Ioi 0) := by
  have hT : 0 ≤ ban A ωr θ := (ban_pos hA hωr hθ).le
  have hprefix : IntegrableOn (countLossIntegrand A ωr θ) (Ioc 0 (ban A ωr θ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegrable_countLossIntegrand_to_ban hA hωr hθ)
  have htail := integrableOn_countLossIntegrand_Ioi_after (A := A) hωr hθ
  have h := hprefix.union htail
  rwa [Ioc_union_Ioi_eq_Ioi hT] at h

/-- The explicit plan's actual loss integrand is integrable on `Ioi 0`. -/
theorem integrableOn_planLossIntegrand_use {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntegrableOn
      (fun t => Real.exp (-ωr * t) * (planValue A (use A ωr θ) t) ^ (-θ))
      (Ioi 0) := by
  have h := integrableOn_countLossIntegrand_Ioi_zero hA hωr hθ
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  simp only [countLossIntegrand, planValue_use_eq_count hA hωr hθ]

/-- Finite-horizon losses of the explicit plan converge to its infinite-horizon
loss. -/
theorem tendsto_planLossTo_use_atTop {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    Tendsto (fun u => planLossTo A ωr θ (use A ωr θ) u) atTop
      (nhds (planLoss A ωr θ (use A ωr θ))) := by
  simpa only [planLossTo, planLoss, id_eq] using
    (intervalIntegral_tendsto_integral_Ioi
      (f := fun t => Real.exp (-ωr * t) * (planValue A (use A ωr θ) t) ^ (-θ))
      0 (integrableOn_planLossIntegrand_use hA hωr hθ) tendsto_id)

/-- The closed-form loss also equals the discounted total stock integral divided
by `A`. -/
theorem planLoss_use_eq_totalUseIntegral_div {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    planLoss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * totalUseIntegral A ωr θ / A := by
  rw [planLoss_use_eq_original_rates hA hωr hθ, totalUseIntegral_eq_one_add hωr hθ]
  field_simp [hA.ne', hωr.ne']

/-- The weight multiplying a value difference in the first variation. -/
noncomputable def variationWeight (ωr θ : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ωr * t) * θ * (V t) ^ (-θ - 1)

/-- The two-date kernel whose triangular integral is the first variation. -/
noncomputable def variationKernel (A ωr θ : ℝ) (V d : ℝ → ℝ) (t s : ℝ) : ℝ :=
  variationWeight ωr θ V t * (Real.exp (-A * (s - t)) * d s)

/-- Negative real powers are convex on the positive half-line. -/
theorem convexOn_rpow_neg {θ : ℝ} (hθ : 0 < θ) :
    ConvexOn ℝ (Ioi 0) (fun v : ℝ => v ^ (-θ)) := by
  let f' : ℝ → ℝ := fun v => (-θ) * v ^ (-θ - 1)
  let f'' : ℝ → ℝ := fun v => θ * (θ + 1) * v ^ (-θ - 2)
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) (f' := f') (f'' := f'')
  · intro v hv
    exact (Real.continuousAt_rpow_const v (-θ) (Or.inl hv.ne')).continuousWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    exact (Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hv.ne')).hasDerivWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    dsimp [f', f'']
    convert ((Real.hasDerivAt_rpow_const (p := -θ - 1) (Or.inl hv.ne')).const_mul (-θ)).hasDerivWithinAt using 1 <;>
      ring_nf
  · intro v hv
    rw [interior_Ioi] at hv
    dsimp [f'']
    have hpow : 0 ≤ v ^ (-θ - 2) := (Real.rpow_pos_of_pos hv _).le
    have hcoef : 0 ≤ θ * (θ + 1) := by positivity
    exact mul_nonneg hcoef hpow

/-- The tangent (subgradient) inequality for `v ↦ v ^ (-θ)` on `Ioi 0`. -/
theorem rpow_neg_tangent {θ v w : ℝ} (hθ : 0 < θ) (hv : 0 < v) (hw : 0 < w) :
    -θ * v ^ (-θ - 1) * (w - v) ≤ w ^ (-θ) - v ^ (-θ) := by
  have hderiv : HasDerivAt (fun x : ℝ => x ^ (-θ)) (-θ * v ^ (-θ - 1)) v := by
    convert Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hv.ne') using 1 <;> ring_nf
  rcases lt_trichotomy v w with hvw | hvw | hvw
  · have hs := (convexOn_rpow_neg hθ).le_slope_of_hasDerivAt hv hw hvw hderiv
    rw [slope_def_field] at hs
    exact (le_div_iff₀ (sub_pos.mpr hvw)).mp hs
  · subst w
    simp
  · have hs := (convexOn_rpow_neg hθ).slope_le_of_hasDerivAt hw hv hvw hderiv
    rw [slope_def_field] at hs
    have h := (div_le_iff₀ (sub_pos.mpr hvw)).mp hs
    have heq : (-θ * v ^ (-θ - 1)) * (v - w) =
        -((-θ * v ^ (-θ - 1)) * (w - v)) := by ring
    rw [heq] at h
    linarith

/-- The discounted value of the explicit plan on an active tail.  The external
 date `t` and the lower endpoint `u` are separate so that this also computes the
 pre-ban value by discounting the tail back from the ban. -/
theorem integral_exp_mul_use_tail {A ωr θ t u : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (hu : ban A ωr θ ≤ u) :
    (∫ s in Ioi u, Real.exp (-A * (s - t)) * use A ωr θ s) =
      Real.exp (-A * (u - t)) * count A ωr θ u := by
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hsum : 0 < A + tailRate ωr θ := add_pos hA hr
  let C : ℝ := (A + tailRate ωr θ) *
    Real.exp (A * t + tailRate ωr θ * ban A ωr θ)
  have hcongr : EqOn (fun s => Real.exp (-A * (s - t)) * use A ωr θ s)
      (fun s => C * Real.exp (-(A + tailRate ωr θ) * s)) (Ioi u) := by
    intro s hs
    have hbs : ban A ωr θ ≤ s := hu.trans hs.le
    change Real.exp (-A * (s - t)) * use A ωr θ s =
      C * Real.exp (-(A + tailRate ωr θ) * s)
    rw [use_eq_of_ban_le hbs, count_eq_after hbs]
    dsimp [C]
    calc
      Real.exp (-A * (s - t)) *
          ((A + tailRate ωr θ) * Real.exp (-tailRate ωr θ * (s - ban A ωr θ))) =
          (A + tailRate ωr θ) * (Real.exp (-A * (s - t)) *
            Real.exp (-tailRate ωr θ * (s - ban A ωr θ))) := by ring
      _ = (A + tailRate ωr θ) * Real.exp ((-A * (s - t)) +
            (-tailRate ωr θ * (s - ban A ωr θ))) := by rw [Real.exp_add]
      _ = (A + tailRate ωr θ) * Real.exp
            ((A * t + tailRate ωr θ * ban A ωr θ) +
              (-(A + tailRate ωr θ) * s)) := by
        congr 2
        ring
      _ = (A + tailRate ωr θ) * Real.exp (A * t + tailRate ωr θ * ban A ωr θ) *
            Real.exp (-(A + tailRate ωr θ) * s) := by rw [Real.exp_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (a := -(A + tailRate ωr θ)) (by linarith) u]
  have hformula : C * (-Real.exp (-(A + tailRate ωr θ) * u) /
      (-(A + tailRate ωr θ))) =
      Real.exp (A * t + tailRate ωr θ * ban A ωr θ) *
        Real.exp (-(A + tailRate ωr θ) * u) := by
    dsimp [C]
    field_simp [hsum.ne']
    <;> ring
  rw [hformula, count_eq_after hu, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- On the active tail, the value of the explicit plan is its capability count. -/
theorem planValue_use_of_ban_le {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht : ban A ωr θ ≤ t) :
    planValue A (use A ωr θ) t = count A ωr θ t := by
  unfold planValue
  simpa using integral_exp_mul_use_tail (t := t) (u := t) hA hωr hθ ht

/-- Before the ban, the explicit plan has no use; its value is the active-tail
value at the ban discounted back to `t`. -/
theorem planValue_use_of_lt_ban {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht : t < ban A ωr θ) :
    planValue A (use A ωr θ) t = count A ωr θ t := by
  unfold planValue
  have hsub : Ici (ban A ωr θ) ⊆ Ioi t := by
    intro s hs
    exact ht.trans_le hs
  have hzero : ∀ s ∈ Ioi t \ Ici (ban A ωr θ),
      Real.exp (-A * (s - t)) * use A ωr θ s = 0 := by
    intro s hs
    rw [use_eq_zero_of_lt_ban (lt_of_not_ge hs.2), mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hzero,
    integral_Ici_eq_integral_Ioi,
    integral_exp_mul_use_tail (t := t) (u := ban A ωr θ) hA hωr hθ le_rfl,
    count_at_ban, mul_one, count_eq_before ht.le]
  congr 1
  ring

/-- The discounted tail value of the explicit stock-use plan is exactly the
normalised capability count used in the marginal-price certificate. -/
theorem planValue_use {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    (t : ℝ) : planValue A (use A ωr θ) t = count A ωr θ t := by
  by_cases ht : ban A ωr θ ≤ t
  · exact planValue_use_of_ban_le hA hωr hθ ht
  · exact planValue_use_of_lt_ban hA hωr hθ (lt_of_not_ge ht)

/-- The integrand on the triangle `0 < t < s`, extended by zero. -/
noncomputable def triangular (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  if 0 < t ∧ t < s then f t s else 0

/-- Inner integral over `s` of the triangular extension. -/
theorem integral_triangular_left (f : ℝ → ℝ → ℝ) (t : ℝ) :
    (∫ s, triangular f t s) = if 0 < t then (∫ s in Ioi t, f t s) else 0 := by
  split_ifs with ht
  · rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun s => by
      by_cases hts : t < s <;> simp [triangular, ht, hts]
  · have hfun : (fun s => triangular f t s) = fun _ => 0 := by
      funext s
      simp [triangular, ht]
    rw [hfun, MeasureTheory.integral_zero]

/-- Inner integral over `t` of the triangular extension. -/
theorem integral_triangular_right (f : ℝ → ℝ → ℝ) (s : ℝ) :
    (∫ t, triangular f t s) = if 0 < s then (∫ t in Ioo 0 s, f t s) else 0 := by
  split_ifs with hs
  · rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun t => by
      by_cases h : 0 < t ∧ t < s <;> simp [triangular, h]
  · have hfun : (fun t => triangular f t s) = fun _ => 0 := by
      funext t
      have h : ¬ (0 < t ∧ t < s) := by
        intro h
        exact hs (h.1.trans h.2)
      simp [triangular, h]
    rw [hfun, MeasureTheory.integral_zero]

/-- Fubini's theorem on the triangle `0 < t < s`.  The hypothesis is
integrability on the product of the zero extension `triangular f`. -/
theorem integral_triangular_swap (f : ℝ → ℝ → ℝ)
    (hf : Integrable (Function.uncurry (triangular f)) (volume.prod volume)) :
    (∫ t in Ioi 0, ∫ s in Ioi t, f t s) =
      ∫ s in Ioi 0, ∫ t in Ioo 0 s, f t s := by
  have hleft : (∫ t, ∫ s, triangular f t s) =
      ∫ t in Ioi 0, ∫ s in Ioi t, f t s := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun t => by
      dsimp only
      by_cases ht : 0 < t
      · rw [integral_triangular_left, if_pos ht]
        simp [ht]
      · rw [integral_triangular_left, if_neg ht]
        simp [ht]
  have hright : (∫ s, ∫ t, triangular f t s) =
      ∫ s in Ioi 0, ∫ t in Ioo 0 s, f t s := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun s => by
      dsimp only
      by_cases hs : 0 < s
      · rw [integral_triangular_right, if_pos hs]
        simp [hs]
      · rw [integral_triangular_right, if_neg hs]
        simp [hs]
  rw [← hleft, ← hright]
  exact integral_integral_swap hf

/-- The first-variation identity for the explicit plan and a competitor `n'`.
The product-integrability hypothesis is exactly what licenses the triangular
Fubini swap; `huse` and `hn'` identify the inner integrals with value
differences. -/
theorem first_variation_identity {A ωr θ : ℝ} {n' : ℝ → ℝ}
    (huse : ∀ t ∈ Ioi 0, IntegrableOn
      (fun s => Real.exp (-A * (s - t)) * use A ωr θ s) (Ioi t))
    (hn' : ∀ t ∈ Ioi 0, IntegrableOn
      (fun s => Real.exp (-A * (s - t)) * n' s) (Ioi t))
    (hf : Integrable (Function.uncurry (triangular
      (variationKernel A ωr θ (count A ωr θ)
        (fun s => use A ωr θ s - n' s)))) (volume.prod volume)) :
    (∫ t in Ioi 0, variationWeight ωr θ (count A ωr θ) t *
      (planValue A (use A ωr θ) t - planValue A n' t)) =
    ∫ s in Ioi 0, (use A ωr θ s - n' s) * marginal A ωr θ s := by
  have hinner (t : ℝ) (ht : t ∈ Ioi 0) :
      (∫ s in Ioi t, variationKernel A ωr θ (count A ωr θ)
        (fun s => use A ωr θ s - n' s) t s) =
      variationWeight ωr θ (count A ωr θ) t *
        (planValue A (use A ωr θ) t - planValue A n' t) := by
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
          _ = _ := MeasureTheory.integral_sub (huse t ht) (hn' t ht)
      _ = _ := by rfl
  have houter (s : ℝ) (hs : s ∈ Ioi 0) :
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
  calc
    (∫ t in Ioi 0, variationWeight ωr θ (count A ωr θ) t *
        (planValue A (use A ωr θ) t - planValue A n' t)) =
        ∫ t in Ioi 0, ∫ s in Ioi t, variationKernel A ωr θ (count A ωr θ)
          (fun s => use A ωr θ s - n' s) t s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact (hinner t ht).symm
    _ = ∫ s in Ioi 0, ∫ t in Ioo 0 s, variationKernel A ωr θ (count A ωr θ)
          (fun s => use A ωr θ s - n' s) t s :=
      integral_triangular_swap _ hf
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact houter s hs

end SafeAgents.TwoRates.ContinuousOptimality
