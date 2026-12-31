import Trial.Power.Axioms.TwoRates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The piecewise-exponential plan of the continuous-stock model

This file sets up the explicit piecewise-exponential plan of Section 6 of
`notes/two-rates.md`: the combined discount rate `rateSum`, the initial ban `ban`,
the tail rate `tailRate`, the count `count` and use rate `use`, the integrand and
cumulative marginal value `marginal`, and the constant price `price`, together with
their elementary properties (`ban_pos`, `ban_exp`, `ban_exp_alt`, `tailRate_mul_succ`,
`count_pos`, `count_eq_before`, `count_eq_after`).  Two calculus lemmas used in the
marginal calculation are proved here: `exp_sub_one_le_mul_exp` and
`integral_exp_mul`.
-/

namespace SafeAgents.TwoRates.ContinuousStock

open Set Filter MeasureTheory intervalIntegral
open scoped Interval

/-- The combined discount rate `ωr + θ * A`. -/
abbrev rateSum (A ωr θ : ℝ) : ℝ := ωr + θ * A

/-- The initial ban `T₀` of the continuous-stock plan. -/
noncomputable def ban (A ωr θ : ℝ) : ℝ :=
  Real.log (1 + θ + ωr / A) / rateSum A ωr θ

/-- The exponential decay rate of the count in the active tail. -/
noncomputable def tailRate (ωr θ : ℝ) : ℝ := ωr / (1 + θ)

/-- The normalised capability count of the explicit plan. -/
noncomputable def count (A ωr θ t : ℝ) : ℝ :=
  if t < ban A ωr θ then Real.exp (A * (t - ban A ωr θ))
  else Real.exp (-tailRate ωr θ * (t - ban A ωr θ))

/-- The stock-use rate of the explicit plan. -/
noncomputable def use (A ωr θ t : ℝ) : ℝ :=
  if t < ban A ωr θ then 0 else (A + tailRate ωr θ) * count A ωr θ t

/-- The integrand defining the cumulative marginal value at date `t`. -/
noncomputable def integrand (A ωr θ t s : ℝ) : ℝ :=
  Real.exp (-A * (t - s)) * Real.exp (-ωr * s) * θ *
    (count A ωr θ s) ^ (-θ - 1)

/-- The cumulative marginal value `M(t)` of the note. -/
noncomputable def marginal (A ωr θ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, integrand A ωr θ t s

/-- The constant marginal price `λ` in the active tail. -/
noncomputable def price (A ωr θ : ℝ) : ℝ :=
  Real.exp (-ωr * ban A ωr θ) * θ / A

theorem rateSum_pos {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < rateSum A ωr θ := by
  unfold rateSum
  positivity

theorem ban_pos {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < ban A ωr θ := by
  apply div_pos _ (rateSum_pos hA hωr hθ)
  apply Real.log_pos
  have h := div_pos hωr hA
  linarith

theorem ban_exp {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    Real.exp (rateSum A ωr θ * ban A ωr θ) = 1 + θ + ωr / A := by
  have hC : rateSum A ωr θ ≠ 0 := (rateSum_pos hA hωr hθ).ne'
  have hQ : 0 < 1 + θ + ωr / A := by positivity
  have harg : rateSum A ωr θ * (Real.log (1 + θ + ωr / A) / rateSum A ωr θ) =
      Real.log (1 + θ + ωr / A) := by
    field_simp
  rw [ban, harg, Real.exp_log hQ]

theorem ban_ratio {A ωr θ : ℝ} (hA : 0 < A) :
    1 + θ + ωr / A = (A + rateSum A ωr θ) / A := by
  unfold rateSum
  field_simp [hA.ne']
  ring

theorem ban_exp_alt {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    Real.exp (rateSum A ωr θ * ban A ωr θ) = (A + rateSum A ωr θ) / A := by
  rw [ban_exp hA hωr hθ, ban_ratio hA]

theorem tailRate_mul_succ {ωr θ : ℝ} (hθ : 0 < θ) :
    tailRate ωr θ * (θ + 1) = ωr := by
  unfold tailRate
  have h : 1 + θ ≠ 0 := by linarith
  field_simp
  ring

theorem count_pos (A ωr θ t : ℝ) : 0 < count A ωr θ t := by
  unfold count
  split_ifs <;> positivity

theorem count_eq_before {A ωr θ s : ℝ} (hs : s ≤ ban A ωr θ) :
    count A ωr θ s = Real.exp (A * (s - ban A ωr θ)) := by
  unfold count
  split_ifs with h
  · rfl
  · have heq : s = ban A ωr θ := le_antisymm hs (le_of_not_gt h)
    subst s
    simp

theorem count_eq_after {A ωr θ s : ℝ} (hs : ban A ωr θ ≤ s) :
    count A ωr θ s = Real.exp (-tailRate ωr θ * (s - ban A ωr θ)) := by
  unfold count
  split_ifs with h
  · exact (not_lt_of_ge hs h).elim
  · rfl

/-- The standard upper bound `exp z - 1 ≤ z * exp z`. -/
theorem exp_sub_one_le_mul_exp (z : ℝ) : Real.exp z - 1 ≤ z * Real.exp z := by
  have h := Real.add_one_le_exp (-z)
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos z).le
  have he : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add]
    simp
  rw [he] at hmul
  nlinarith

/-- The interval integral of `exp (k * s)`. -/
theorem integral_exp_mul (k a b : ℝ) (hk : k ≠ 0) :
    (∫ s in a..b, Real.exp (k * s)) =
      (Real.exp (k * b) - Real.exp (k * a)) / k := by
  have D : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (k * y) / k)
      (Real.exp (k * x)) x := by
    intro x
    convert (((Real.hasDerivAt_exp (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)).div_const k) using 1 <;> simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  field_simp

end SafeAgents.TwoRates.ContinuousStock
