import SafeAgents.Power.RandCountIff
import Trial.Levels.VersionsRounding

/-!
# Rounding to the nearest multiple: both factors are right

A chain of `n` events, each after a sure wait `s` (`isTimeLaw_dirac`), with the payment 1 at the
end; its value is `e^(-n ω s)` (`chain_sure`).

* `lower_reached`: with `s = δ/2` each wait is rounded up to `δ`, and the value shrinks by exactly
  the factor `e^(-n ω δ/2)` of `waitValue_roundNear_mem`.
* `upper_near`: with a shorter wait `s < δ/2` each wait is rounded to 0, and the value grows by the
  factor `e^(n ω s)`.  As `s` grows to `δ/2` this comes as near to `e^(n ω δ/2)` as one likes.
* `value_too_high`: so the value with rounded waits can be too high, which never happens when waits
  are rounded up.
-/

namespace SafeAgents.Discretise

open MeasureTheory Set Filter Topology

variable {ω δ : ℝ}

/-- Half a step is rounded up to one step.

* `δ`: the step
* `hδ`: the hypothesis that it is positive

The result is `roundNear δ (δ / 2) = δ`. -/
theorem roundNear_half (hδ : 0 < δ) : roundNear δ (δ / 2) = δ := by
  have h1 : δ / 2 / δ = 2⁻¹ := by field_simp
  rw [roundNear, h1, round_eq]
  norm_num

/-- Less than half a step is rounded to 0.

* `δ`: the step
* `hδ`: the hypothesis that it is positive
* `s`: the time
* `h0`, `h1`: the hypotheses `0 ≤ s` and `s < δ / 2`

The result is `roundNear δ s = 0`. -/
theorem roundNear_low (hδ : 0 < δ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < δ / 2) : roundNear δ s = 0 := by
  have h2 : s / δ < 1 / 2 := by
    rw [div_lt_iff₀ hδ]
    linarith
  have h3 : 0 ≤ s / δ := by positivity
  have h4 : ⌊s / δ + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  rw [roundNear, round_eq, h4, Int.cast_zero, zero_mul]

/-- **The value of a chain of `n` events with sure waits.**

* `ω`: the discount rate
* `s`: the wait before each event
* `n`: the number of events

The result is `e^(-n ω s)`. -/
theorem chain_sure (ω s : ℝ) (n : ℕ) :
    waitValue (fun k => k) chainPay chainKern (fun _ _ => laplace ω (Measure.dirac s)) n
      = Real.exp (-(n * ω * s)) := by
  rw [waitValue_chain, laplace_dirac, expFactor, ← Real.exp_nat_mul]
  ring_nf

/-- The value of the chain when each wait is rounded to the nearest multiple.

* `ω`, `δ`: the discount rate and the step
* `s`: the wait before each event
* `n`: the number of events

The result is `e^(-n ω s')` for the rounded wait `s'`. -/
theorem chain_rounded (ω δ s : ℝ) (n : ℕ) :
    waitValue (fun k => k) chainPay chainKern
      (fun _ _ => laplace ω ((Measure.dirac s).map (roundNear δ))) n
        = Real.exp (-(n * ω * roundNear δ s)) := by
  rw [Measure.map_dirac' (measurable_roundNear δ), chain_sure]

/-- **The lower factor is reached**: with sure waits of half a step.

* `ω`, `δ`: the discount rate and the step
* `hδ`: the hypothesis that the step is positive
* `n`: the number of events

The result is `V_δ = e^(-n ω δ/2) V` for the value `V` of the chain and the value `V_δ` with
rounded waits. -/
theorem lower_reached (ω : ℝ) (hδ : 0 < δ) (n : ℕ) :
    waitValue (fun k => k) chainPay chainKern
      (fun _ _ => laplace ω ((Measure.dirac (δ / 2)).map (roundNear δ))) n
        = Real.exp (-(n * ω * (δ / 2)))
          * waitValue (fun k => k) chainPay chainKern
            (fun _ _ => laplace ω (Measure.dirac (δ / 2))) n := by
  rw [chain_rounded, chain_sure, roundNear_half hδ, ← Real.exp_add]
  ring_nf

/-- With sure waits `s` of less than half a step the value grows by the factor `e^(n ω s)`.

* `ω`, `δ`: the discount rate and the step
* `hδ`: the hypothesis that the step is positive
* `s`: the wait before each event
* `h0`, `h1`: the hypotheses `0 ≤ s` and `s < δ / 2`
* `n`: the number of events

The result is `V_δ = e^(n ω s) V` for the value `V` of the chain and the value `V_δ` with rounded
waits. -/
theorem upper_at (ω : ℝ) (hδ : 0 < δ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < δ / 2) (n : ℕ) :
    waitValue (fun k => k) chainPay chainKern
      (fun _ _ => laplace ω ((Measure.dirac s).map (roundNear δ))) n
        = Real.exp (n * ω * s)
          * waitValue (fun k => k) chainPay chainKern
            (fun _ _ => laplace ω (Measure.dirac s)) n := by
  rw [chain_rounded, chain_sure, roundNear_low hδ h0 h1, ← Real.exp_add]
  ring_nf

/-- **The upper factor is approached**: as the sure waits grow to half a step from below.

* `ω`, `δ`: the discount rate and the step
* `hδ`: the hypothesis that the step is positive
* `n`: the number of events

The result is that the ratio of the value of the chain with rounded waits to its exact value tends
to `e^(n ω δ/2)` as `s` tends to `δ/2` from below. -/
theorem upper_near (ω : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Tendsto (fun s => waitValue (fun k => k) chainPay chainKern
        (fun _ _ => laplace ω ((Measure.dirac s).map (roundNear δ))) n
      / waitValue (fun k => k) chainPay chainKern (fun _ _ => laplace ω (Measure.dirac s)) n)
      (𝓝[<] (δ / 2)) (𝓝 (Real.exp (n * ω * (δ / 2)))) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (n * ω * s)) (𝓝[<] (δ / 2))
      (𝓝 (Real.exp (n * ω * (δ / 2)))) :=
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (n * ω * s)).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (0 : ℝ) < δ / 2)] with s hs
  rw [upper_at ω hδ hs.1.le hs.2, chain_sure, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- **The value with rounded waits can be too high.**

* `ω`, `δ`: the discount rate and the step
* `hω`, `hδ`: the hypotheses that both are positive
* `s`: the wait before each event
* `h0`, `h1`: the hypotheses `0 < s` and `s < δ / 2`
* `n`: the number of events
* `hn`: the hypothesis that there is at least one

The result is that the value of the chain is less than its value with waits rounded to the nearest
multiple. -/
theorem value_too_high (hω : 0 < ω) (hδ : 0 < δ) {s : ℝ} (h0 : 0 < s) (h1 : s < δ / 2) {n : ℕ}
    (hn : 0 < n) :
    waitValue (fun k => k) chainPay chainKern (fun _ _ => laplace ω (Measure.dirac s)) n
      < waitValue (fun k => k) chainPay chainKern
        (fun _ _ => laplace ω ((Measure.dirac s).map (roundNear δ))) n := by
  rw [chain_sure, chain_rounded, roundNear_low hδ h0.le h1, mul_zero, neg_zero, Real.exp_zero,
    Real.exp_lt_one_iff]
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : 0 < n * ω * s := by positivity
  linarith

end SafeAgents.Discretise
