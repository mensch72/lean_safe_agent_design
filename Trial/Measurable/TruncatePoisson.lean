import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Trial: the tail of the Poisson law

`poissonTail a n` is the probability that a Poisson variable with the mean `a` is at least `n`.
With `a = Λ T` it is the probability of at least `n` events up to the time `T`, if events come at
the constant rate `Λ`. It is used for the models cut after `n` events (`TruncateHorizon.lean`) and
for the synchronous models with several clocks (`Trial/Levels/DiscreteClocks.lean`).

* `poissonTail_eq_measure`: it is the tail of Mathlib's Poisson measure.
* `poissonTail_le`: it is at most `a ^ n / n!`.
* `integral_poissonTail`: one more event, `∫_0^t Λ e^(−Λ s) P(N_{t−s} ≥ n) ds = P(N_t ≥ n + 1)`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Truncate

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

/-- **The Poisson tail** `P(N ≥ n)` for a Poisson variable `N` with the mean `a`.

* `a`: the mean
* `n`: the number of events

The result is the real `1 - ∑_{j < n} e^(-a) a ^ j / j!`. -/
noncomputable def poissonTail (a : ℝ) (n : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.range n, Real.exp (-a) * a ^ j / j !

/-- at least 0 events are certain.

* `a`: the mean

The result is `poissonTail a 0 = 1`. -/
theorem poissonTail_zero (a : ℝ) : poissonTail a 0 = 1 := by simp [poissonTail]

/-- the probability of at least 1 event.

* `a`: the mean

The result is `poissonTail a 1 = 1 - e^(-a)`. -/
theorem poissonTail_one (a : ℝ) : poissonTail a 1 = 1 - Real.exp (-a) := by simp [poissonTail]

/-- the probability of at least 2 events.

* `a`: the mean

The result is `poissonTail a 2 = 1 - e^(-a) (1 + a)`. -/
theorem poissonTail_two (a : ℝ) : poissonTail a 2 = 1 - Real.exp (-a) * (1 + a) := by
  simp [poissonTail, Finset.sum_range_succ]
  ring

/-- the tail as an infinite sum.

* `a`: the mean (implicit)
* `ha`: `0 ≤ a`
* `n`: the number of events

The result is that the terms `e^(-a) a ^ (i + n) / (i + n)!` add up to `poissonTail a n`. -/
theorem hasSum_poissonTail {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    HasSum (fun i => Real.exp (-a) * a ^ (i + n) / (i + n)!) (poissonTail a n) := by
  lift a to ℝ≥0 using ha
  have h := hasSum_one_poissonMeasure a
  exact (hasSum_nat_add_iff' n).2 h

/-- the tail is a probability.

* `a`: the mean (implicit)
* `ha`: `0 ≤ a`
* `n`: the number of events

The result is `0 ≤ poissonTail a n`. -/
theorem poissonTail_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ poissonTail a n :=
  (hasSum_poissonTail ha n).nonneg fun i => by positivity

/-- **The size of the tail**: `P(N ≥ n) ≤ a ^ n / n!`.

* `a`: the mean (implicit)
* `ha`: `0 ≤ a`
* `n`: the number of events

The result is `poissonTail a n ≤ a ^ n / n!`. -/
theorem poissonTail_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : poissonTail a n ≤ a ^ n / n ! := by
  have h1 := (hasSum_poissonTail ha 0).mul_left (a ^ n / n !)
  rw [poissonTail_zero, mul_one] at h1
  refine hasSum_le (fun i => ?_) (hasSum_poissonTail ha n) h1
  have hf : (n ! : ℝ) * i ! ≤ (i + n)! := by
    have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i n)
    rw [mul_comm]
    exact_mod_cast this
  have e : a ^ n / n ! * (Real.exp (-a) * a ^ (i + 0) / (i + 0)!)
      = Real.exp (-a) * a ^ (i + n) / (n ! * i !) := by
    rw [add_zero, pow_add]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

/-- the tail is the tail of Mathlib's Poisson measure.

* `a`: the mean
* `n`: the number of events

The result is `(poissonMeasure a).real {n, n + 1, …} = poissonTail a n`. -/
theorem poissonTail_eq_measure (a : ℝ≥0) (n : ℕ) :
    (poissonMeasure a).real (Set.Ici n) = poissonTail a n := by
  have h : (Set.Ici n : Set ℕ) = (↑(Finset.range n))ᶜ := by ext; simp
  rw [h, probReal_compl_eq_one_sub (Finset.measurableSet _), ← sum_measureReal_singleton]
  simp only [poissonMeasure_real_singleton, poissonTail]

/-- **One more event**: the first of `n + 1` events comes at the time `s`, the others within the
rest `t - s` of the time.

* `Λ`: the rate
* `t`: the time
* `n`: the number of the further events

The result is `∫_0^t Λ e^(-Λ s) poissonTail (Λ (t - s)) n ds = poissonTail (Λ t) (n + 1)`. -/
theorem integral_poissonTail (Λ t : ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, Λ * Real.exp (-(Λ * s)) * poissonTail (Λ * (t - s)) n
      = poissonTail (Λ * t) (n + 1) := by
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => -Real.exp (-(Λ * s)) + Real.exp (-(Λ * t)) *
      ∑ j ∈ Finset.range n, (Λ * (t - s)) ^ (j + 1) / (j + 1)!)
      (Λ * Real.exp (-(Λ * s)) * poissonTail (Λ * (t - s)) n) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -Real.exp (-(Λ * s))) (Λ * Real.exp (-(Λ * s))) s := by
      convert (((hasDerivAt_id' s).const_mul Λ).fun_neg.exp).fun_neg using 1
      ring
    have h2 : ∀ j ∈ Finset.range n, HasDerivAt (fun s => (Λ * (t - s)) ^ (j + 1) / (j + 1)!)
        (-(Λ * ((Λ * (t - s)) ^ j / j !))) s := by
      intro j _
      convert (((((hasDerivAt_id' s).const_sub t).const_mul Λ).fun_pow (j + 1)).div_const
        ((j + 1)! : ℝ)) using 1
      have hj : ((j + 1)! : ℝ) = (j + 1) * j ! := by exact_mod_cast Nat.factorial_succ j
      rw [hj, Nat.add_sub_cancel]
      have : (j ! : ℝ) ≠ 0 := by positivity
      have : (j + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    convert h1.add ((HasDerivAt.fun_sum h2).const_mul (Real.exp (-(Λ * t)))) using 1
    have he : Real.exp (-(Λ * s)) * Real.exp (-(Λ * (t - s))) = Real.exp (-(Λ * t)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [poissonTail, mul_sub, mul_one, sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← he]
    ring
  have hc : Continuous fun s => Λ * Real.exp (-(Λ * s)) * poissonTail (Λ * (t - s)) n := by
    unfold poissonTail
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), poissonTail,
    Finset.sum_range_succ']
  simp [Finset.mul_sum, mul_div_assoc]
  ring

end SafeAgents.Truncate
