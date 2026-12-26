import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Trial.Levels.DiscreteWait

/-!
# Trial: a model cut after `n` events, and waits at a bounded rate (task 7.4)

* `reach K n z`: the probability that from `z` at least `n` further events come, where `K z` is the
  law of the next state on the event that there is a next event (its mass is at most 1).
* `cut_error`: **the error of a cut**. A metric solves `V = c + K V`; the model cut after `n` events
  gives `n + 1` steps of this equation from the continuation values `u`. If `V` and `u` differ by at
  most `R`, the error at `z` is at most `R * reach K (n + 1) z`: the range times the probability of
  more than `n` events. The finite layer has the same with a bound for the mass of the rows
  (`cutSolve_abs_error`).
* `reach_le_pow`: if another event comes with probability at most `q`, then `reach K n z ≤ q ^ n`.
* `RateLE Λ m`: the wait with the law `m` ends **at a rate of at most `Λ`**: by every time the event
  is at most as likely to have come as under a clock of the rate `Λ`. Clocks of a rate of at most
  `Λ` satisfy it (`rateLE_exp`), and so does every wait whose rate depends on its age and is at most
  `Λ` (`rateLE_of_hazard`). A forced event, one that comes for sure by some time, does not
  (`not_rateLE_of_forced`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Truncate

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### The error of a cut -/

section Cut

variable {Z : Type} [MeasurableSpace Z]

/-- **The probability that at least `n` further events come.**

* `[MeasurableSpace Z]`: the measurable sets of `Z`
* `Z`: the states, with what a rate may depend on (the time left, the history)
* `K`: for each state the law of the next state, on the event that there is a next event
* the number `n` of events and the state

The result is 1 for `n = 0`; for `n + 1` it is the integral, over the next state, of the
probability of at least `n` events from there. -/
noncomputable def reach (K : Z → Measure Z) : ℕ → Z → ℝ≥0∞
  | 0, _ => 1
  | n + 1, z => ∫⁻ z', reach K n z' ∂(K z)

/-- **The geometric bound**: if at every state another event comes with probability at most `q`, at
least `n` events come with probability at most `q ^ n`.

* `Z`: the states, with what a rate may depend on (the time left, the history) (implicit)
* `[MeasurableSpace Z]`: the measurable sets of `Z`
* `z`: a thing to be compared
* `hq`: `∀ (z : Z), (K z) Set.univ ≤ q`
* `K`: the law of the next state (implicit)
* `q`: the bound (implicit), with `hq`: `K z univ ≤ q` for every `z`
* `n`: the number of events; `z`: the state

The result is `reach K n z ≤ q ^ n`. -/
theorem reach_le_pow {K : Z → Measure Z} {q : ℝ≥0∞} (hq : ∀ z, K z univ ≤ q) :
    ∀ n z, reach K n z ≤ q ^ n
  | 0, _ => by simp [reach]
  | n + 1, z => by
    calc reach K (n + 1) z ≤ ∫⁻ _, q ^ n ∂(K z) := lintegral_mono fun z' => reach_le_pow hq n z'
      _ = q ^ n * K z univ := lintegral_const _
      _ ≤ q ^ n * q := by gcongr; exact hq z
      _ = q ^ (n + 1) := (pow_succ _ _).symm

/-- the geometric bound is attained if another event has the same probability at every state.

* `Z`: the states, with what a rate may depend on (the time left, the history) (implicit)
* `[MeasurableSpace Z]`: the measurable sets of `Z`
* `z`: a thing to be compared
* `hq`: `∀ (z : Z), (K z) Set.univ = q`
* `K`: the law of the next state (implicit)
* `q`: the probability (implicit), with `hq`: `K z univ = q` for every `z`
* `n`: the number of events; `z`: the state

The result is `reach K n z = q ^ n`. -/
theorem reach_eq_pow {K : Z → Measure Z} {q : ℝ≥0∞} (hq : ∀ z, K z univ = q) :
    ∀ n z, reach K n z = q ^ n
  | 0, _ => by simp [reach]
  | n + 1, z => by
    rw [reach, lintegral_congr fun z' => reach_eq_pow hq n z', lintegral_const, hq, pow_succ]

/-- **The error of a cut**: the range times the probability that the cut is reached.

* `Z`: the states, with what a rate may depend on (the time left, the history) (implicit)
* `[MeasurableSpace Z]`: the measurable sets of `Z`
* `z`: a thing to be compared
* `hV`, `h0`: `∀ (z : Z), V z = c z + ∫ (z' : Z), V z' ∂K z`; `∀ (z : Z), |V z - W 0 z| ≤ R`
* `hW`: `∀ (n : ℕ) (z : Z), W (n + 1) z = c z + ∫ (z' : Z), W n z' ∂K z`
* `K`: the law of the next state
* `c`: the payment at each state (implicit)
* `V`: the metric (implicit), with `hV`: `V z = c z + ∫ V dK(z)`
* `W`: the cut values (implicit): `W 0` are the continuation values, and `hW`: one more event,
  `W (n + 1) z = c z + ∫ W n dK(z)`; the model cut after `n` events has the value `W (n + 1)`
* `R`: the range (implicit), with `h0`: `|V z - W 0 z| ≤ R`
* `hiV`, `hiW`: `V` and `W n` are integrable (for example measurable and bounded)
* `n`: the number of steps; `z`: the state

The result is `|V z - W n z| ≤ R * reach K n z`, as extended reals. -/
theorem cut_error (K : Z → Measure Z) {c V : Z → ℝ} {W : ℕ → Z → ℝ} {R : ℝ}
    (hV : ∀ z, V z = c z + ∫ z', V z' ∂(K z)) (hW : ∀ n z, W (n + 1) z = c z + ∫ z', W n z' ∂(K z))
    (h0 : ∀ z, |V z - W 0 z| ≤ R) (hiV : ∀ z, Integrable V (K z))
    (hiW : ∀ n z, Integrable (W n) (K z)) :
    ∀ n z, ENNReal.ofReal |V z - W n z| ≤ ENNReal.ofReal R * reach K n z
  | 0, z => by
    rw [reach, mul_one]
    exact ENNReal.ofReal_le_ofReal (h0 z)
  | n + 1, z => by
    have e : V z - W (n + 1) z = ∫ z', (V z' - W n z') ∂(K z) := by
      rw [integral_sub (hiV z) (hiW n z), hV z, hW n z]
      ring
    rw [e, ← Real.eNorm_eq_ofReal_abs, reach, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z' => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact cut_error K hV hW h0 hiV hiW n z'

end Cut

/-! ### Waits at a bounded rate -/

/-- **An event at a rate of at most `Λ`**: by every time `t` it is at most as likely to have come as
the ringing of a clock with the rate `Λ`. The wait is then stochastically at least as long as that
of the clock. The mass of `m` may be less than 1: perhaps no event comes.

* `Λ`: the rate
* `m`: the law of the wait

The result is a proposition. -/
def RateLE (Λ : ℝ) (m : Measure ℝ) : Prop := ∀ t, m (Iic t) ≤ expMeasure Λ (Iic t)

variable {Λ : ℝ} {m : Measure ℝ}

/-- a clock has not rung before the time 0.

* `ht`: `t ≤ 0`
* `Λ`: the rate
* `t`: the time (implicit), with `ht`: `t ≤ 0`

The result is `P(T ≤ t) = 0`. -/
theorem expMeasure_Iic_of_nonpos (Λ : ℝ) {t : ℝ} (ht : t ≤ 0) : expMeasure Λ (Iic t) = 0 := by
  refine measure_mono_null (Iic_subset_Iic.2 ht) ?_
  rw [← Iio_union_right]
  exact measure_union_null (expMeasure_Iio_zero Λ) (expMeasure_singleton Λ 0)

/-- the probability that a clock rings by the time `t`, as an extended real.

* `hΛ`, `ht`: `0 < Λ`; `0 ≤ t`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `t`: the time (implicit), with `ht`: `0 ≤ t`

The result is `P(T ≤ t) = 1 - e^(-Λ t)`. -/
theorem expMeasure_Iic (hΛ : 0 < Λ) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure Λ (Iic t) = ENNReal.ofReal (1 - Real.exp (-(Λ * t))) := by
  have := isProbabilityMeasure_expMeasure hΛ
  rw [← Discretise.expMeasure_real_Iic hΛ ht, ofReal_measureReal]

/-- a wait at a bounded rate is a wait: it is not negative, and its mass is at most 1.

* `hΛ`, `h`: `0 < Λ`; `Truncate.RateLE Λ m`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `m`: the law (implicit), with `h`: `RateLE Λ m`

The result is `IsTimeLaw m`. -/
theorem RateLE.isTimeLaw (hΛ : 0 < Λ) (h : RateLE Λ m) : IsTimeLaw m where
  nonneg := measure_mono_null Iio_subset_Iic_self
    (le_antisymm ((h 0).trans (expMeasure_Iic_of_nonpos Λ le_rfl).le) bot_le)
  le_one := by
    have := isProbabilityMeasure_expMeasure hΛ
    exact le_of_tendsto' (tendsto_measure_Iic_atTop m) fun t => (h t).trans prob_le_one

/-- **The test at the times `t ≥ 0`**.

* `hΛ`, `hm`: `0 < Λ`; `m (Set.Iic 0) = 0`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `m`: the law (implicit), with `hm`: no wait is `≤ 0`
* `h`: `P(T ≤ t) ≤ 1 - e^(-Λ t)` for `t ≥ 0`

The result is `RateLE Λ m`. -/
theorem rateLE_of_nonneg (hΛ : 0 < Λ) (hm : m (Iic 0) = 0)
    (h : ∀ t, 0 ≤ t → m (Iic t) ≤ ENNReal.ofReal (1 - Real.exp (-(Λ * t)))) : RateLE Λ m := by
  intro t
  rcases le_total 0 t with ht | ht
  · rw [expMeasure_Iic hΛ ht]
    exact h t ht
  · rw [measure_mono_null (Iic_subset_Iic.2 ht) hm]
    exact bot_le

/-- **A rate that depends on the age of the wait** and is at most `Λ`: with the integrated rate
`H t = ∫_0^t λ(s) ds ≤ Λ t` the event comes by the time `t` with probability `1 - e^(-H t)`.

* `hΛ`, `h0`, `hle`: `0 < Λ`; `H 0 = 0`; `∀ (t : ℝ), 0 ≤ t → H t ≤ Λ * t`
* `hH`: `∀ (t : ℝ), 0 ≤ t → m (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-H t))`
* `Λ`: the bound of the rate (implicit), with `hΛ`: it is positive
* `m`: the law (implicit)
* `H`: the integrated rate (implicit), with `hH`: `P(T ≤ t) = 1 - e^(-H t)` for `t ≥ 0`, `h0`:
  `H 0 = 0`, and `hle`: `H t ≤ Λ t` for `t ≥ 0`

The result is `RateLE Λ m`. -/
theorem rateLE_of_hazard (hΛ : 0 < Λ) {H : ℝ → ℝ}
    (hH : ∀ t, 0 ≤ t → m (Iic t) = ENNReal.ofReal (1 - Real.exp (-H t))) (h0 : H 0 = 0)
    (hle : ∀ t, 0 ≤ t → H t ≤ Λ * t) : RateLE Λ m := by
  refine rateLE_of_nonneg hΛ (by simp [hH 0 le_rfl, h0]) fun t ht => ?_
  rw [hH t ht]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.2 ?_) 1)
  linarith [hle t ht]

/-- a clock of a rate of at most `Λ`.

* `hμ`, `h`: `0 < μ`; `μ ≤ Λ`
* `μ`: the rate of the clock (implicit), with `hμ`: it is positive
* `Λ`: the bound (implicit), with `h`: `μ ≤ Λ`

The result is `RateLE Λ (expMeasure μ)`. -/
theorem rateLE_exp {μ : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) : RateLE Λ (expMeasure μ) :=
  rateLE_of_hazard (hμ.trans_le h) (H := fun t => μ * t) (fun _ ht => expMeasure_Iic hμ ht)
    (mul_zero μ) fun _ ht => mul_le_mul_of_nonneg_right h ht

/-- a part of a wait at a bounded rate, for example the part on which a certain state follows.

* `h`, `hle`: `Truncate.RateLE Λ m`; `m' ≤ m`
* `Λ`: the rate (implicit)
* `m`, `m'`: the laws (implicit), with `h`: `RateLE Λ m` and `hle`: `m' ≤ m`

The result is `RateLE Λ m'`. -/
theorem RateLE.mono {m' : Measure ℝ} (h : RateLE Λ m) (hle : m' ≤ m) : RateLE Λ m' :=
  fun t => (hle _).trans (h t)

/-- **Forced events are excluded**: if an event comes for sure by some time `d`, its rate is not
bounded, whatever the bound.

* `hΛ`, `hd`: `0 < Λ`; `m (Set.Iic d) = 1`
* `Λ`: the bound (implicit), with `hΛ`: it is positive
* `m`: the law (implicit)
* `d`: the time (implicit), with `hd`: `P(T ≤ d) = 1`

The result is `¬ RateLE Λ m`. -/
theorem not_rateLE_of_forced (hΛ : 0 < Λ) {d : ℝ} (hd : m (Iic d) = 1) : ¬ RateLE Λ m := by
  intro h
  have h1 := h d
  rw [hd] at h1
  rcases le_total 0 d with h0 | h0
  · rw [expMeasure_Iic hΛ h0, ENNReal.one_le_ofReal] at h1
    linarith [Real.exp_pos (-(Λ * d))]
  · simp [expMeasure_Iic_of_nonpos Λ h0] at h1

end SafeAgents.Truncate
