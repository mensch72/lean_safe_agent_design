import Trial.Measurable.TruncateCut
import Trial.Measurable.TruncatePoisson

/-!
# Trial: a model cut after `n` events, with a time horizon (task 7.4)

A model with states of any kind (a state may contain the whole history) and with the joint law
`κ x` of the wait and of the next state. The horizon is part of the state: `(t, x)` is the state `x`
with the time `t` left, and `horizonStep κ` is one event within the time left.

* `reach_horizon_le`: if from every state the next event comes at a rate of at most `Λ`
  (`RateLE`), then the probability of at least `n` events within the time `t` is at most
  `P(Poisson(Λ t) ≥ n)`. The rate may depend on the state, on the history and on the age of the
  wait. The proof is an induction on `n` with the stochastic order of the waits.
* `reach_horizon_clock`: for clocks of the rate `Λ` it is equal.
* `cut_error_horizon`: so a metric cut after `n` events errs by at most the range times
  `P(Poisson(Λ t) > n) ≤ (Λ t) ^ (n + 1) / (n + 1)!`.
* `MeanWaitBound`, `not_meanWaitBound`: it is not enough that the *mean* wait is at least `1/Λ`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Truncate

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Λ : ℝ}

/-! ### The time until the `n`-th event of a clock -/

/-- the convolution as an integral: the first wait is `s`, the second at most `t - s`.

* `[MeasureTheory.SFinite μ]`, `[MeasureTheory.SFinite ν]`: the measure is a sum of finite ones; the
  measure is a sum of finite ones
* `μ`, `ν`: the laws of two independent waits
* `t`: the time

The result is `P(S + S' ≤ t) = ∫ ν(-∞, t - s] dμ(s)`. -/
theorem conv_Iic (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (t : ℝ) :
    (μ ∗ ν) (Iic t) = ∫⁻ s, ν (Iic (t - s)) ∂μ := by
  rw [← lintegral_indicator_one measurableSet_Iic,
    Measure.lintegral_conv (measurable_one.indicator measurableSet_Iic)]
  refine lintegral_congr fun s => ?_
  have e : (fun y => (Iic t).indicator (1 : ℝ → ℝ≥0∞) (s + y)) = (Iic (t - s)).indicator 1 := by
    ext y
    simp [indicator, le_sub_iff_add_le']
  rw [e, lintegral_indicator_one measurableSet_Iic]

/-- **The stochastic order of waits is kept when an independent wait is added.**

* `[MeasureTheory.SFinite m]`, `[MeasureTheory.SFinite m']`, `[MeasureTheory.SFinite ν]`: the
  measure is a sum of finite ones; the measure is a sum of finite ones; the measure is a sum of
  finite ones
* `m`, `m'`, `ν`: the laws of the waits (implicit)
* `h`: by every time the event is at most as likely under `m` as under `m'`
* `t`: the time

The result is the same for `m ∗ ν` and `m' ∗ ν` at the time `t`. -/
theorem conv_Iic_mono {m m' ν : Measure ℝ} [SFinite m] [SFinite m'] [SFinite ν]
    (h : ∀ t, m (Iic t) ≤ m' (Iic t)) (t : ℝ) : (m ∗ ν) (Iic t) ≤ (m' ∗ ν) (Iic t) := by
  rw [Measure.conv_comm m, Measure.conv_comm m', conv_Iic, conv_Iic]
  exact lintegral_mono fun s => h _

/-- **The time until the `n`-th ringing** of a clock that starts again after each ringing.

* `Λ`: the rate
* the number of the ringings

The result is the law of the sum of `n` independent waits of the clock. -/
noncomputable def ringing (Λ : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => expMeasure Λ ∗ ringing Λ n

/-- the law of the time until the `n`-th ringing is a finite measure.

* `Λ`: the rate; `n`: the number of the ringings

The result is the instance. -/
instance (n : ℕ) : SFinite (ringing Λ n) := by
  have : SFinite (expMeasure Λ) := by
    unfold expMeasure gammaMeasure
    infer_instance
  induction n with
  | zero => unfold ringing; infer_instance
  | succ n ih => unfold ringing; infer_instance

/-- a clock is s-finite at every rate.

* `Λ`: the rate

The result is the instance. -/
instance : SFinite (expMeasure Λ) := by
  unfold expMeasure gammaMeasure
  infer_instance

/-- no ringing comes before the time 0.

* `Λ`: the rate (implicit)
* `n`: the number of the ringings
* `t`: the time (implicit), with `ht`: it is negative

The result is `ringing Λ n (Iic t) = 0`. -/
theorem ringing_Iic_of_neg : ∀ (n : ℕ) {t : ℝ}, t < 0 → ringing Λ n (Iic t) = 0
  | 0, t, ht => by simp [ringing, ht]
  | n + 1, t, ht => by
    rw [ringing, conv_Iic, lintegral_eq_zero_iff (Antitone.measurable fun a b h =>
      measure_mono (Iic_subset_Iic.2 (by linarith)))]
    filter_upwards [ae_nonneg_expMeasure Λ] with s hs
    exact ringing_Iic_of_neg n (by linarith)

/-- **At least `n` ringings by the time `t`**: the Poisson tail.

* `hΛ`: `0 < Λ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `n`: the number of the ringings
* `t`: the time (implicit), with `ht`: `0 ≤ t`

The result is `ringing Λ n (Iic t) = P(Poisson(Λ t) ≥ n)`. -/
theorem ringing_Iic (hΛ : 0 < Λ) : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
    ringing Λ n (Iic t) = ENNReal.ofReal (poissonTail (Λ * t) n)
  | 0, t, ht => by simp [ringing, ht, poissonTail_zero]
  | n + 1, t, ht => by
    have hc : Continuous fun s => Λ * Real.exp (-(Λ * s)) * poissonTail (Λ * (t - s)) n := by
      unfold poissonTail
      fun_prop
    have h0 : ∀ s ∈ Ioc 0 t, 0 ≤ Λ * Real.exp (-(Λ * s)) * poissonTail (Λ * (t - s)) n :=
      fun s hs => mul_nonneg (mul_nonneg hΛ.le (Real.exp_pos _).le)
        (poissonTail_nonneg (mul_nonneg hΛ.le (by linarith [hs.2])) n)
    have hm : Measurable fun s => ringing Λ n (Iic (t - s)) := Antitone.measurable fun a b h =>
      measure_mono (Iic_subset_Iic.2 (by linarith))
    have hpdf : Measurable (gammaPDF 1 Λ) := (measurable_gammaPDFReal 1 Λ).ennreal_ofReal
    rw [ringing, conv_Iic, ← integral_poissonTail, intervalIntegral.integral_of_le ht,
      ofReal_integral_eq_lintegral_ofReal
        ((hc.intervalIntegrable 0 t).1) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h0)),
      expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hpdf hm,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 0))] with s hs0
    have he : gammaPDF 1 Λ s = exponentialPDF Λ s := rfl
    rw [Pi.mul_apply, he]
    by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs, exponentialPDF_of_nonneg hs.1.le,
        ringing_Iic hΛ n (by linarith [hs.2]),
        ← ENNReal.ofReal_mul (mul_nonneg hΛ.le (Real.exp_pos _).le)]
    · rw [indicator_of_notMem hs]
      rcases lt_or_ge s 0 with h | h
      · rw [exponentialPDF_of_neg h, zero_mul]
      · have : t < s := by
          by_contra hle
          exact hs ⟨lt_of_le_of_ne h fun h' => hs0 (by simp [← h']), not_lt.1 hle⟩
        rw [ringing_Iic_of_neg n (by linarith), mul_zero]

/-! ### Events within a time horizon -/

variable {X : Type} [MeasurableSpace X]

/-- **One event within the time left.**

* `[MeasurableSpace X]`: the measurable sets of `X`
* `X`: the states
* `κ`: for each state the joint law of the wait and of the next state; its mass is the probability
  that another event comes at all
* `z`: the time left and the state

The result is the law of the time left and the state after the next event, on the event that the
wait is at most the time left. -/
noncomputable def horizonStep (κ : X → Measure (ℝ × X)) (z : ℝ × X) : Measure (ℝ × X) :=
  ((κ z.2).restrict {p | p.1 ≤ z.1}).map fun p => (z.1 - p.1, p.2)

/-- after an event within the time left, the time left is not negative.

* `X`: the states (implicit)
* `[MeasurableSpace X]`: the measurable sets of `X`
* `z`: the time left and the state
* `κ`: the joint law of the wait and of the next state; `z`: the time left and the state

The result is `0 ≤ z'.1` for almost every next `z'`. -/
theorem ae_horizonStep_nonneg (κ : X → Measure (ℝ × X)) (z : ℝ × X) :
    ∀ᵐ z' ∂(horizonStep κ z), 0 ≤ z'.1 := by
  rw [horizonStep, ae_map_iff (by fun_prop) (measurableSet_le measurable_const measurable_fst)]
  exact ae_restrict_of_forall_mem (measurableSet_le measurable_fst measurable_const)
    fun p hp => sub_nonneg.2 hp

/-- the next event and then `n` ringings of a clock, within the time left.

* `X`: the states (implicit)
* `[MeasurableSpace X]`, `[∀ (x : X), MeasureTheory.SFinite (κ x)]`: the measurable sets of `X`; the
  measure is a sum of finite ones
* `x`: a state
* `Λ`: the rate of the clock; `n`: the number of its ringings
* `κ`: the joint law of the wait and of the next state, with s-finite laws
* `t`: the time left; `x`: the state

The result is the probability that the wait and the `n` ringings after it take at most the time
`t`. -/
theorem lintegral_ringing_horizon (Λ : ℝ) (n : ℕ) (κ : X → Measure (ℝ × X)) [∀ x, SFinite (κ x)]
    (t : ℝ) (x : X) :
    ∫⁻ z', ringing Λ n (Iic z'.1) ∂(horizonStep κ (t, x))
      = ((κ x).map Prod.fst ∗ ringing Λ n) (Iic t) := by
  have hmono : Monotone fun u => ringing Λ n (Iic u) := fun a b h =>
    measure_mono (Iic_subset_Iic.2 h)
  have hm : Measurable fun s => ringing Λ n (Iic (t - s)) := Antitone.measurable fun a b h =>
    hmono (by linarith)
  have hf : Measurable fun z' : ℝ × X => ringing Λ n (Iic z'.1) :=
    hmono.measurable.comp measurable_fst
  have hs : MeasurableSet {p : ℝ × X | p.1 ≤ t} := measurableSet_le measurable_fst measurable_const
  rw [conv_Iic, lintegral_map hm measurable_fst, horizonStep, lintegral_map hf (by fun_prop),
    ← lintegral_indicator hs]
  refine lintegral_congr fun p => ?_
  by_cases hp : p.1 ≤ t
  · rw [indicator_of_mem (by exact hp)]
  · rw [indicator_of_notMem (by exact hp), ringing_Iic_of_neg n (by linarith [not_le.1 hp])]

/-- **At most as many events as a Poisson process**: if from every state the next event comes at a
rate of at most `Λ`, the probability of at least `n` events within the time `t` is at most
`P(Poisson(Λ t) ≥ n)`. The states may contain the history, and the rate may depend on the age of the
wait.

* `[MeasurableSpace X]`, `[∀ (x : X), MeasureTheory.SFinite (κ x)]`: the measurable sets of `X`; the
  measure is a sum of finite ones
* `t`: a number
* `x`: a state
* `hΛ`, `ht`: `0 < Λ`; `0 ≤ t`
* `X`: the states
* `Λ`: the bound of the rate (implicit), with `hΛ`: it is positive
* `κ`: the joint law of the wait and of the next state (implicit), s-finite
* `hκ`: from every state the wait ends at a rate of at most `Λ`
* `n`: the number of events; `t`: the time left, with `ht`: `0 ≤ t`; `x`: the state

The result is `reach (horizonStep κ) n (t, x) ≤ poissonTail (Λ t) n`. -/
theorem reach_horizon_le (hΛ : 0 < Λ) {κ : X → Measure (ℝ × X)} [∀ x, SFinite (κ x)]
    (hκ : ∀ x, RateLE Λ ((κ x).map Prod.fst)) (n : ℕ) (t : ℝ) (x : X) (ht : 0 ≤ t) :
    reach (horizonStep κ) n (t, x) ≤ ENNReal.ofReal (poissonTail (Λ * t) n) := by
  rw [← ringing_Iic hΛ n ht]
  induction n generalizing t x with
  | zero => simp [reach, ringing, ht]
  | succ n ih =>
    calc reach (horizonStep κ) (n + 1) (t, x)
        ≤ ∫⁻ z', ringing Λ n (Iic z'.1) ∂(horizonStep κ (t, x)) := lintegral_mono_ae (by
          filter_upwards [ae_horizonStep_nonneg κ (t, x)] with z' hz
          exact ih z'.1 z'.2 hz)
      _ = ((κ x).map Prod.fst ∗ ringing Λ n) (Iic t) := lintegral_ringing_horizon Λ n κ t x
      _ ≤ (expMeasure Λ ∗ ringing Λ n) (Iic t) := conv_Iic_mono (hκ x) t

/-- **The bound is attained** if from every state the next event comes after the wait of a clock of
the rate `Λ`.

* `[MeasurableSpace X]`, `[∀ (x : X), MeasureTheory.SFinite (κ x)]`: the measurable sets of `X`; the
  measure is a sum of finite ones
* `t`: a number
* `x`: a state
* `hΛ`, `ht`: `0 < Λ`; `0 ≤ t`
* `X`: the states
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `κ`: the joint law of the wait and of the next state (implicit), s-finite
* `hκ`: the law of the wait is that of the clock
* `n`: the number of events; `t`: the time left, with `ht`: `0 ≤ t`; `x`: the state

The result is `reach (horizonStep κ) n (t, x) = poissonTail (Λ t) n`. -/
theorem reach_horizon_clock (hΛ : 0 < Λ) {κ : X → Measure (ℝ × X)} [∀ x, SFinite (κ x)]
    (hκ : ∀ x, (κ x).map Prod.fst = expMeasure Λ) (n : ℕ) (t : ℝ) (x : X) (ht : 0 ≤ t) :
    reach (horizonStep κ) n (t, x) = ENNReal.ofReal (poissonTail (Λ * t) n) := by
  rw [← ringing_Iic hΛ n ht]
  induction n generalizing t x with
  | zero => simp [reach, ringing, ht]
  | succ n ih =>
    calc reach (horizonStep κ) (n + 1) (t, x)
        = ∫⁻ z', ringing Λ n (Iic z'.1) ∂(horizonStep κ (t, x)) := lintegral_congr_ae (by
          filter_upwards [ae_horizonStep_nonneg κ (t, x)] with z' hz
          exact ih z'.1 z'.2 hz)
      _ = ((κ x).map Prod.fst ∗ ringing Λ n) (Iic t) := lintegral_ringing_horizon Λ n κ t x
      _ = (expMeasure Λ ∗ ringing Λ n) (Iic t) := by rw [hκ x]

/-- **The error of a cut under a time horizon.** A metric with a horizon is a function of the time
left and of the state; `V` solves its equation, `W 0` are the continuation values, and the model cut
after `n` events has the value `W (n + 1)`.

* `[MeasurableSpace X]`, `[∀ (x : X), MeasureTheory.SFinite (κ x)]`: the measurable sets of `X`; the
  measure is a sum of finite ones
* `t`: a number
* `x`: a state
* `hΛ`, `hR`, `h0`, `ht`: `0 < Λ`; `0 ≤ R`; `∀ (z : ℝ × X), |V z - W 0 z| ≤ R`; `0 ≤ t`
* `hV`: `∀ (z : ℝ × X), V z = c z + ∫ (z' : ℝ × X), V z' ∂Truncate.horizonStep κ z`
* `hW`: `∀ (n : ℕ) (z : ℝ × X), W (n + 1) z = c z + ∫ (z' : ℝ × X), W n z' ∂Truncate.horizonStep κ
  z`
* `X`: the states
* `Λ`: the bound of the rate (implicit), with `hΛ`: it is positive
* `κ`: the joint law of the wait and of the next state (implicit), s-finite
* `hκ`: from every state the wait ends at a rate of at most `Λ`
* `c`: the payment (implicit): what the metric counts if no further event comes within the time left
* `V`: the metric (implicit), with `hV`: its equation
* `W`: the cut values (implicit), with `hW`: one more event
* `R`: the range (implicit), with `hR`: `0 ≤ R` and `h0`: `|V z - W 0 z| ≤ R`
* `hiV`, `hiW`: `V` and `W n` are integrable (for example measurable and bounded)
* `n`: the number of events; `t`: the time left, with `ht`: `0 ≤ t`; `x`: the state

The result is that the error of the cut after `n` events is at most `R * P(Poisson(Λ t) ≥ n + 1)`,
and this is at most `R (Λ t) ^ (n + 1) / (n + 1)!`. -/
theorem cut_error_horizon (hΛ : 0 < Λ) {κ : X → Measure (ℝ × X)} [∀ x, SFinite (κ x)]
    (hκ : ∀ x, RateLE Λ ((κ x).map Prod.fst)) {c V : ℝ × X → ℝ} {W : ℕ → ℝ × X → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hV : ∀ z, V z = c z + ∫ z', V z' ∂(horizonStep κ z))
    (hW : ∀ n z, W (n + 1) z = c z + ∫ z', W n z' ∂(horizonStep κ z))
    (h0 : ∀ z, |V z - W 0 z| ≤ R) (hiV : ∀ z, Integrable V (horizonStep κ z))
    (hiW : ∀ n z, Integrable (W n) (horizonStep κ z)) (n : ℕ) (t : ℝ) (x : X) (ht : 0 ≤ t) :
    |V (t, x) - W (n + 1) (t, x)| ≤ R * poissonTail (Λ * t) (n + 1) ∧
      R * poissonTail (Λ * t) (n + 1) ≤ R * ((Λ * t) ^ (n + 1) / (n + 1).factorial) := by
  have ha : 0 ≤ Λ * t := mul_nonneg hΛ.le ht
  refine ⟨?_, mul_le_mul_of_nonneg_left (poissonTail_le ha _) hR⟩
  have h1 := cut_error (horizonStep κ) hV hW h0 hiV hiW (n + 1) (t, x)
  have h2 := h1.trans (mul_le_mul_right (reach_horizon_le hΛ hκ (n + 1) t x ht) _)
  rw [← ENNReal.ofReal_mul hR] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR (poissonTail_nonneg ha _))).1 h2

/-! ### The mean is not enough -/

/-- **A false claim**: if the mean wait is at least `1/Λ`, the event comes by the time `t` with
probability at most `1 - e^(-Λ t)`. Here `m` is the law of the wait, a probability on `[0, ∞)`. -/
def MeanWaitBound : Prop :=
  ∀ (m : Measure ℝ) (Λ t : ℝ), IsTimeLaw m → m univ = 1 → 0 < Λ → 0 ≤ t → 1 / Λ ≤ ∫ s, s ∂m →
    m (Iic t) ≤ ENNReal.ofReal (poissonTail (Λ * t) 1)

/-- **The mean is not enough**: a sure wait of 1 has the mean of a clock of the rate 1, but by the
time 1 the event has come for sure, for the clock only with probability `1 - 1/e`.

The result is `¬ MeanWaitBound`. -/
theorem not_meanWaitBound : ¬ MeanWaitBound := by
  intro h
  have h1 := h (Measure.dirac 1) 1 1 ⟨by simp, by simp⟩ (by simp) one_pos zero_le_one (by simp)
  rw [poissonTail_one] at h1
  simp only [measurableSet_Iic, Measure.dirac_apply', mem_Iic, le_refl, indicator_of_mem,
    Pi.one_apply, ENNReal.one_le_ofReal] at h1
  linarith [Real.exp_pos (-(1 * 1 : ℝ))]

end SafeAgents.Truncate
