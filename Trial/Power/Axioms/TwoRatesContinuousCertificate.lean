import Trial.Power.Axioms.TwoRatesContinuousMarginal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The global marginal-price certificate for the continuous-stock plan

This file completes the marginal calculation in `TwoRatesContinuousMarginal`:
the cumulative marginal value is strictly below the price before the initial
ban and equals the price throughout the active tail.
-/

namespace SafeAgents.TwoRates.ContinuousStock

open Set Filter MeasureTheory intervalIntegral
open scoped Interval

/-- The marginal integrand is interval integrable on a prefix of the initial ban. -/
theorem intervalIntegrable_integrand_before {A ωr θ t u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    IntervalIntegrable (integrand A ωr θ t) volume 0 u := by
  let g : ℝ → ℝ := fun s =>
    (θ * Real.exp (-A * t + A * (θ + 1) * ban A ωr θ)) *
      Real.exp (-(rateSum A ωr θ) * s)
  have hcongr : EqOn (integrand A ωr θ t) g (Ι 0 u) := by
    intro s hs
    rw [uIoc_of_le hu0] at hs
    exact integrand_eq_before (hs.2.trans hu)
  apply (intervalIntegrable_congr hcongr).mpr
  apply Continuous.intervalIntegrable
  dsimp [g]
  fun_prop

/-- The marginal integrand is interval integrable on an active-tail interval. -/
theorem intervalIntegrable_integrand_after {A ωr θ t u : ℝ} (hθ : 0 < θ)
    (hu : ban A ωr θ ≤ u) :
    IntervalIntegrable (integrand A ωr θ t) volume (ban A ωr θ) u := by
  let g : ℝ → ℝ := fun s =>
    (θ * Real.exp (-ωr * ban A ωr θ) * Real.exp (-A * t)) * Real.exp (A * s)
  have hcongr : EqOn (integrand A ωr θ t) g (Ι (ban A ωr θ) u) := by
    intro s hs
    rw [uIoc_of_le hu] at hs
    exact integrand_eq_after hθ hs.1.le
  apply (intervalIntegrable_congr hcongr).mpr
  apply Continuous.intervalIntegrable
  dsimp [g]
  fun_prop

/-- Throughout the active tail, the cumulative marginal value equals the price. -/
theorem marginal_eq_price_after {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht : ban A ωr θ ≤ t) :
    marginal A ωr θ t = price A ωr θ := by
  have hT0 : 0 ≤ ban A ωr θ := (ban_pos hA hωr hθ).le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_integrand_before (t := t) hT0 le_rfl)
    (intervalIntegrable_integrand_after (t := t) hθ ht)
  rw [marginal, ← hsplit, integral_prefix_ban_eq_price_mul hA hωr hθ,
    integral_integrand_after hA hθ ht]
  have h₁ : Real.exp (-A * t) * Real.exp (A * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h₂ : Real.exp (-A * t) * Real.exp (A * ban A ωr θ) =
      Real.exp (-A * (t - ban A ωr θ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htail :
      (θ * Real.exp (-ωr * ban A ωr θ) * Real.exp (-A * t)) *
          (Real.exp (A * t) - Real.exp (A * ban A ωr θ)) / A =
        (θ * Real.exp (-ωr * ban A ωr θ) / A) *
          (1 - Real.exp (-A * (t - ban A ωr θ))) := by
    calc
      (θ * Real.exp (-ωr * ban A ωr θ) * Real.exp (-A * t)) *
          (Real.exp (A * t) - Real.exp (A * ban A ωr θ)) / A =
          (θ * Real.exp (-ωr * ban A ωr θ) / A) *
            (Real.exp (-A * t) * Real.exp (A * t) -
              Real.exp (-A * t) * Real.exp (A * ban A ωr θ)) := by ring
      _ = (θ * Real.exp (-ωr * ban A ωr θ) / A) *
          (1 - Real.exp (-A * (t - ban A ωr θ))) := by rw [h₁, h₂]
  unfold price
  rw [htail]
  ring

/-- The difference of exponentials in the pre-ban marginal formula is strictly
increasing up to a time where `exp (C * T) = (A + C) / A`. -/
theorem strictMonoOn_exp_sub_exp_of_exp_eq {A C T : ℝ} (hA : 0 < A)
    (hC : 0 < C) (hT : Real.exp (C * T) = (A + C) / A) :
    StrictMonoOn (fun t : ℝ => Real.exp (-A * t) - Real.exp (-(A + C) * t))
      (Icc 0 T) := by
  let f : ℝ → ℝ := fun t => Real.exp (-A * t) - Real.exp (-(A + C) * t)
  let d : ℝ → ℝ := fun t =>
    -A * Real.exp (-A * t) + (A + C) * Real.exp (-(A + C) * t)
  have hderiv (t : ℝ) : HasDerivAt f (d t) t := by
    have h₁ : HasDerivAt (fun x : ℝ => Real.exp (-A * x))
        (Real.exp (-A * t) * (-A)) t := by
      convert (Real.hasDerivAt_exp (-A * t)).comp t
        ((hasDerivAt_id t).const_mul (-A)) using 1 <;> simp [Function.comp_def]
    have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-(A + C) * x))
        (Real.exp (-(A + C) * t) * (-(A + C))) t := by
      convert (Real.hasDerivAt_exp (-(A + C) * t)).comp t
        ((hasDerivAt_id t).const_mul (-(A + C))) using 1 <;> simp [Function.comp_def]
    dsimp [f, d]
    convert h₁.sub h₂ using 1
    ring
  have hcont : ContinuousOn f (Icc 0 T) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  change StrictMonoOn f (Icc 0 T)
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T) hcont
  · intro t _
    exact (hderiv t).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hexp : Real.exp (C * t) < (A + C) / A := by
      calc
        Real.exp (C * t) < Real.exp (C * T) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht.2 hC)
        _ = (A + C) / A := hT
    have hscale := mul_lt_mul_of_pos_left hexp hA
    have hcancel : A * ((A + C) / A) = A + C := by
      field_simp [hA.ne']
    rw [hcancel] at hscale
    have hfactor : d t = Real.exp (-(A + C) * t) *
        ((A + C) - A * Real.exp (C * t)) := by
      dsimp [d]
      have he : Real.exp (-A * t) =
          Real.exp (-(A + C) * t) * Real.exp (C * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    rw [hfactor]
    exact mul_pos (Real.exp_pos _) (by linarith)

/-- The cumulative marginal value is strictly increasing on the initial ban. -/
theorem strictMonoOn_marginal_before {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) :
    StrictMonoOn (marginal A ωr θ) (Icc 0 (ban A ωr θ)) := by
  have hcoef : 0 < θ * Real.exp (A * (θ + 1) * ban A ωr θ) /
      rateSum A ωr θ := by
    exact div_pos (mul_pos hθ (Real.exp_pos _)) (rateSum_pos hA hωr hθ)
  intro s hs t ht hst
  rw [marginal_eq_before hA hωr hθ hs.1 hs.2,
    marginal_eq_before hA hωr hθ ht.1 ht.2]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_exp_sub_exp_of_exp_eq (A := A) (C := rateSum A ωr θ)
      (T := ban A ωr θ) hA (rateSum_pos hA hωr hθ) (ban_exp_alt hA hωr hθ)
      hs ht hst) hcoef

/-- Before the initial ban, the cumulative marginal value is strictly below
its constant active-tail price. -/
theorem marginal_lt_price_before {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht0 : 0 ≤ t) (ht : t < ban A ωr θ) :
    marginal A ωr θ t < price A ωr θ := by
  have hT0 : 0 ≤ ban A ωr θ := (ban_pos hA hωr hθ).le
  calc
    marginal A ωr θ t < marginal A ωr θ (ban A ωr θ) :=
      strictMonoOn_marginal_before hA hωr hθ ⟨ht0, ht.le⟩ ⟨hT0, le_rfl⟩ ht
    _ = price A ωr θ := marginal_ban_eq_price hA hωr hθ

/-- The constant price bounds the cumulative marginal value at every
nonnegative date. -/
theorem marginal_le_price {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht0 : 0 ≤ t) :
    marginal A ωr θ t ≤ price A ωr θ := by
  by_cases ht : t < ban A ωr θ
  · exact (marginal_lt_price_before hA hωr hθ ht0 ht).le
  · rw [marginal_eq_price_after hA hωr hθ (le_of_not_gt ht)]

/-- At nonnegative dates, the marginal price is attained exactly from the
initial ban onward. -/
theorem marginal_eq_price_iff {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht0 : 0 ≤ t) :
    marginal A ωr θ t = price A ωr θ ↔ ban A ωr θ ≤ t := by
  constructor
  · intro h
    by_contra hnt
    have ht : t < ban A ωr θ := lt_of_not_ge hnt
    exact (marginal_lt_price_before hA hωr hθ ht0 ht).ne h
  · intro ht
    exact marginal_eq_price_after hA hωr hθ ht

/-- The initial ban is the least nonnegative date at which the cumulative
marginal value attains its price. -/
theorem isLeast_ban_marginal_eq_price {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) :
    IsLeast {t : ℝ | 0 ≤ t ∧ marginal A ωr θ t = price A ωr θ} (ban A ωr θ) := by
  refine ⟨⟨(ban_pos hA hωr hθ).le, marginal_ban_eq_price hA hωr hθ⟩, ?_⟩
  intro t ht
  exact (marginal_eq_price_iff hA hωr hθ ht.1).mp ht.2

/-- No stock is used strictly before the initial ban. -/
theorem use_eq_zero_of_lt_ban {A ωr θ t : ℝ} (ht : t < ban A ωr θ) :
    use A ωr θ t = 0 := by
  simp [use, ht]

/-- Stock use is strictly positive throughout the active tail. -/
theorem use_pos_of_ban_le {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht : ban A ωr θ ≤ t) :
    0 < use A ωr θ t := by
  unfold use
  split_ifs with h
  · exact (not_lt_of_ge ht h).elim
  · apply mul_pos _ (count_pos A ωr θ t)
    have hb : 0 < tailRate ωr θ := div_pos hωr (by linarith)
    linarith

/-- Positive stock use characterises the active tail, including its endpoint. -/
theorem use_pos_iff_ban_le {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) :
    0 < use A ωr θ t ↔ ban A ωr θ ≤ t := by
  constructor
  · intro h
    by_contra hnt
    have ht : t < ban A ωr θ := lt_of_not_ge hnt
    rw [use_eq_zero_of_lt_ban ht] at h
    exact (lt_irrefl 0 h).elim
  · intro ht
    exact use_pos_of_ban_le hA hωr hθ ht

/-- At nonnegative dates, the price is attained exactly where stock use is
positive. -/
theorem marginal_eq_price_iff_use_pos {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht0 : 0 ≤ t) :
    marginal A ωr θ t = price A ωr θ ↔ 0 < use A ωr θ t := by
  rw [marginal_eq_price_iff hA hωr hθ ht0, use_pos_iff_ban_le hA hωr hθ]

/-- The explicit plan and price satisfy the global marginal certificate: the
price bounds every nonnegative-date marginal value and is attained wherever
stock use is positive. -/
theorem marginal_price_certificate {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht0 : 0 ≤ t) :
    marginal A ωr θ t ≤ price A ωr θ ∧
      (0 < use A ωr θ t → marginal A ωr θ t = price A ωr θ) := by
  refine ⟨marginal_le_price hA hωr hθ ht0, ?_⟩
  intro hu
  exact (marginal_eq_price_iff_use_pos hA hωr hθ ht0).mpr hu

end SafeAgents.TwoRates.ContinuousStock
