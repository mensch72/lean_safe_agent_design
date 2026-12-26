import SafeAgents.Core.Linear
import Trial.Measurable.TruncateCut

/-!
# Trial: A model cut after `n` events, if the world ends at a random time

The model ends at the ringing of a clock of the rate `h`, independent of everything else (the
terminal hazard `λ_∂`). Another event comes before the end if the wait `T` is shorter than the time
`E` of the end.

* `prob_before_end`: `P(T < E) = E[e^(-h T)]`, the discounted probability at the rate `h`. So the
  hazard acts like a discount, and for a metric with the discount rate `ω` both add up to `ω + h`:
  in this file `h` may be read as `ω + λ_∂`.
* `laplace_le_of_rateLE`: if events come at a rate of at most `Λ`, this is at most `Λ/(Λ + h)`.
* `cut_error_hazard`: **the finite layer**: the model cut after `n` events errs by at most
  `(Λ/(Λ + h)) ^ (n + 1)` times the range, from the bound `cutSolve_abs_error_range` of the core.
* `cut_error_hazardStep`: the same for states of any kind and waits that depend on the move.
  `reach_hazard_clock`: for clocks of the rate `Λ` the probability of `n` more events is equal to
  the bound.
* Forced events: `reach_hazard_instant`: if events follow at once, no cut gets better, whatever the
  hazard. `laplace_le_of_min`: with a least wait `d` between events there is the other bound
  `e^(-h d)` per event.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Truncate

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Λ h : ℝ} {m : Measure ℝ}

/-! ### The next event or the end -/

/-- **An event before the end**: the wait `T` has the law `m`, the end `E` is the ringing of an
independent clock of the rate `h`.

* `hh`, `hm`: `0 < h`; `IsTimeLaw m`
* `h`: the terminal hazard (implicit), with `hh`: it is positive
* `m`: the law of the wait (implicit), with `hm`: it is the law of a wait

The result is `P(T < E) = E[e^(-h T)] = laplace h m`. -/
theorem prob_before_end (hh : 0 < h) (hm : IsTimeLaw m) :
    (m.prod (expMeasure h)) {p | p.1 < p.2} = ENNReal.ofReal (laplace h m) := by
  have := isProbabilityMeasure_expMeasure hh
  have := hm.finite
  rw [Measure.prod_apply (measurableSet_lt measurable_fst measurable_snd), laplace,
    ofReal_integral_eq_lintegral_ofReal (hm.integrable hh.le)
      (ae_of_all _ fun t => (Real.exp_pos _).le)]
  refine lintegral_congr_ae ?_
  filter_upwards [hm.ae_nonneg] with s hs
  have e : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 < p.2} = (Iic s)ᶜ := by
    ext y
    simp
  rw [e, ← ofReal_measureReal, probReal_compl_eq_one_sub measurableSet_Iic,
    Discretise.expMeasure_real_Iic hh hs, sub_sub_cancel]
  rfl

/-- **At a rate of at most `Λ` another event comes before the end with probability at most
`Λ/(Λ + h)`.**

* `hΛ`, `hh`, `hm`: `0 < Λ`; `0 ≤ h`; `Truncate.RateLE Λ m`
* `Λ`: the bound of the rate (implicit), with `hΛ`: it is positive
* `h`: the terminal hazard, plus the discount rate if there is one (implicit), with `hh`: `0 ≤ h`
* `m`: the law of the wait (implicit), with `hm`: `RateLE Λ m`

The result is `laplace h m ≤ Λ / (Λ + h)`. -/
theorem laplace_le_of_rateLE (hΛ : 0 < Λ) (hh : 0 ≤ h) (hm : RateLE Λ m) :
    laplace h m ≤ Λ / (Λ + h) :=
  (laplace_mono hh (hm.isTimeLaw hΛ) (Discretise.isTimeLaw_expMeasure hΛ) hm).trans_eq
    (Discretise.laplace_expMeasure hΛ hh)

/-- **With a least wait `d` between events**, for example at fixed ticks, another event comes before
the end with probability at most `e^(-h d)`.

* `hh`, `hm`, `hd`: `0 ≤ h`; `IsTimeLaw m`; `m (Set.Iio d) = 0`
* `h`: the terminal hazard, plus the discount rate if there is one (implicit), with `hh`: `0 ≤ h`
* `m`: the law of the wait (implicit), with `hm`: it is the law of a wait
* `d`: the least wait (implicit), with `hd`: no wait is shorter

The result is `laplace h m ≤ e^(-h d)`. -/
theorem laplace_le_of_min (hh : 0 ≤ h) (hm : IsTimeLaw m) {d : ℝ} (hd : m (Iio d) = 0) :
    laplace h m ≤ Real.exp (-(h * d)) := by
  have := hm.finite
  have h1 : laplace h m ≤ ∫ _, Real.exp (-(h * d)) ∂m := by
    refine integral_mono_ae (hm.integrable hh) (integrable_const _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hd] with t ht
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (not_lt.1 ht) hh))
  rw [integral_const, smul_eq_mul] at h1
  have h2 : m.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm.le_one)
  exact h1.trans (mul_le_of_le_one_left (Real.exp_pos _).le h2)

/-! ### The finite layer -/

/-- **The error of a cut under a terminal hazard, on the finite layer.** From the state `x` the next
event comes after a wait with the law `m x`, if the end does not come before, and leads to `y` with
the probability `p x y`; so the kernel is `laplace h (m x) • p x`.

* `x`: the state
* `hp`, `hp1`, `hm`, `hΛ`: `∀ (x : X), (p x).NonNeg`; `∀ (x : X), (p x).mass ≤ 1`; `∀ (x : X),
  Truncate.RateLE Λ (m x)`; `0 < Λ`
* `hh`, `hV`, `hVr`, `hur`: `0 ≤ h`; `∀ (x : X), V x = c x + (laplace h (m x) • p x).expect V`; `∀
  (x : X), lo ≤ V x ∧ V x ≤ hi`; `∀ (x : X), lo ≤ u x ∧ u x ≤ hi`
* `X`: the states
* `p`: the probabilities of the moves (implicit), with `hp`: they are not negative and `hp1`: they
  add up to at most 1
* `m`: the law of the wait at each state (implicit), with `hm`: `RateLE Λ (m x)`
* `Λ`: the bound of the rate (implicit), with `hΛ`: it is positive
* `h`: the terminal hazard, plus the discount rate if there is one (implicit), with `hh`: `0 ≤ h`
* `c`: the payment at each state, with what the metric counts at the end (implicit)
* `V`: the metric (implicit), with `hV`: it solves its equation
* `u`: the continuation values used after the cut (implicit)
* `lo`, `hi`: a range (implicit), with `hVr`, `hur`: `V` and `u` lie in it
* `n`: the number of events before the cut; `x`: the state

The result is that the error is at most `(Λ/(Λ + h)) ^ (n + 1) * (hi - lo)`. -/
theorem cut_error_hazard {X : Type} {p : Kern ℝ X X} (hp : ∀ x, Meas.NonNeg (p x))
    (hp1 : ∀ x, Meas.mass (p x) ≤ 1) {m : X → Measure ℝ} (hm : ∀ x, RateLE Λ (m x)) (hΛ : 0 < Λ)
    (hh : 0 ≤ h) {c V u : X → ℝ}
    (hV : ∀ x, V x = c x + Meas.expect (laplace h (m x) • p x) V) {lo hi : ℝ}
    (hVr : ∀ x, lo ≤ V x ∧ V x ≤ hi) (hur : ∀ x, lo ≤ u x ∧ u x ≤ hi) (n : ℕ) (x : X) :
    |V x - cutSolve c (fun x => laplace h (m x) • p x) u n x|
      ≤ (Λ / (Λ + h)) ^ (n + 1) * (hi - lo) := by
  have hL : ∀ x, 0 ≤ laplace h (m x) := fun x => (laplace_mem hh ((hm x).isTimeLaw hΛ)).1
  refine cutSolve_abs_error_range (fun x y => mul_nonneg (hL x) (hp x y)) (by positivity)
    (fun x => ?_) c hV u hVr hur n x
  rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, smul_eq_mul]
  exact (mul_le_of_le_one_right (hL x) (hp1 x)).trans (laplace_le_of_rateLE hΛ hh (hm x))

/-! ### States of any kind -/

variable {X : Type} [MeasurableSpace X]

/-- **One event before the end.**

* `[MeasurableSpace X]`: the measurable sets of `X`
* `X`: the states
* `h`: the terminal hazard, plus the discount rate if there is one
* `κ`: for each state the joint law of the wait and of the next state
* `x`: the state

The result is the law of the next state on the event that the next event comes before the end: the
joint law with the density `e^(-h t)` at the wait `t`. -/
noncomputable def hazardStep (h : ℝ) (κ : X → Measure (ℝ × X)) (x : X) : Measure X :=
  ((κ x).withDensity fun p => ENNReal.ofReal (expFactor h p.1)).map Prod.snd

/-- the probability that another event comes before the end.

* `X`: the states (implicit)
* `[MeasurableSpace X]`: the measurable sets of `X`
* `x`: the state (implicit)
* `hh`, `hx`: `0 ≤ h`; `IsTimeLaw (MeasureTheory.Measure.map Prod.fst (κ x))`
* `h`: the terminal hazard (implicit), with `hh`: `0 ≤ h`
* `κ`: the joint law of the wait and of the next state (implicit); `x`: the state (implicit), with
  `hx`: its wait has the law of a wait

The result is `hazardStep h κ x univ = laplace h ((κ x).map Prod.fst)`. -/
theorem hazardStep_univ (hh : 0 ≤ h) {κ : X → Measure (ℝ × X)} {x : X}
    (hx : IsTimeLaw ((κ x).map Prod.fst)) :
    hazardStep h κ x univ = ENNReal.ofReal (laplace h ((κ x).map Prod.fst)) := by
  have hf : Measurable fun t => ENNReal.ofReal (expFactor h t) := by
    unfold expFactor
    fun_prop
  rw [hazardStep, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, laplace,
    ofReal_integral_eq_lintegral_ofReal (hx.integrable hh)
      (ae_of_all _ fun t => (Real.exp_pos _).le), lintegral_map hf measurable_fst]

/-- **At least `n` more events before the end**, at a rate of at most `Λ`.

* `[MeasurableSpace X]`: the measurable sets of `X`
* `x`: the state
* `hΛ`, `hh`: `0 < Λ`; `0 ≤ h`
* `hκ`: `∀ (x : X), Truncate.RateLE Λ (MeasureTheory.Measure.map Prod.fst (κ x))`
* `X`: the states
* `Λ`: the bound of the rate (implicit), with `hΛ`: it is positive
* `h`: the terminal hazard, plus the discount rate if there is one (implicit), with `hh`: `0 ≤ h`
* `κ`: the joint law of the wait and of the next state (implicit), with `hκ`: from every state the
  wait ends at a rate of at most `Λ`
* `n`: the number of events; `x`: the state

The result is `reach (hazardStep h κ) n x ≤ (Λ/(Λ + h)) ^ n`. -/
theorem reach_hazard_le (hΛ : 0 < Λ) (hh : 0 ≤ h) {κ : X → Measure (ℝ × X)}
    (hκ : ∀ x, RateLE Λ ((κ x).map Prod.fst)) (n : ℕ) (x : X) :
    reach (hazardStep h κ) n x ≤ ENNReal.ofReal (Λ / (Λ + h)) ^ n :=
  reach_le_pow (fun x => by
    rw [hazardStep_univ hh ((hκ x).isTimeLaw hΛ)]
    exact ENNReal.ofReal_le_ofReal (laplace_le_of_rateLE hΛ hh (hκ x))) n x

/-- **The bound is attained** if from every state the next event comes after the wait of a clock of
the rate `Λ`.

* `[MeasurableSpace X]`: the measurable sets of `X`
* `x`: the state
* `hΛ`, `hh`: `0 < Λ`; `0 ≤ h`
* `hκ`: `∀ (x : X), MeasureTheory.Measure.map Prod.fst (κ x) = ProbabilityTheory.expMeasure Λ`
* `X`: the states
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `h`: the terminal hazard, plus the discount rate if there is one (implicit), with `hh`: `0 ≤ h`
* `κ`: the joint law of the wait and of the next state (implicit), with `hκ`: the wait is that of
  the clock
* `n`: the number of events; `x`: the state

The result is `reach (hazardStep h κ) n x = (Λ/(Λ + h)) ^ n`. -/
theorem reach_hazard_clock (hΛ : 0 < Λ) (hh : 0 ≤ h) {κ : X → Measure (ℝ × X)}
    (hκ : ∀ x, (κ x).map Prod.fst = expMeasure Λ) (n : ℕ) (x : X) :
    reach (hazardStep h κ) n x = ENNReal.ofReal (Λ / (Λ + h)) ^ n :=
  reach_eq_pow (fun x => by
    rw [hazardStep_univ hh (by rw [hκ x]; exact Discretise.isTimeLaw_expMeasure hΛ), hκ x,
      Discretise.laplace_expMeasure hΛ hh]) n x

/-- **Events that follow at once**: no cut gets better, whatever the hazard.

* `[MeasurableSpace X]`: the measurable sets of `X`
* `x`: the state
* `hh`: `0 ≤ h`
* `hκ`: `∀ (x : X), MeasureTheory.Measure.map Prod.fst (κ x) = MeasureTheory.Measure.dirac 0`
* `X`: the states
* `h`: the terminal hazard (implicit), with `hh`: `0 ≤ h`
* `κ`: the joint law of the wait and of the next state (implicit), with `hκ`: every wait is 0
* `n`: the number of events; `x`: the state

The result is `reach (hazardStep h κ) n x = 1`. -/
theorem reach_hazard_instant (hh : 0 ≤ h) {κ : X → Measure (ℝ × X)}
    (hκ : ∀ x, (κ x).map Prod.fst = Measure.dirac 0) (n : ℕ) (x : X) :
    reach (hazardStep h κ) n x = 1 := by
  rw [reach_eq_pow (q := 1) (fun x => ?_) n x, one_pow]
  rw [hazardStep_univ hh (by rw [hκ x]; exact ⟨by simp, by simp⟩), hκ x]
  simp [laplace, expFactor]

/-- **The error of a cut under a terminal hazard**, for states of any kind.

* `[MeasurableSpace X]`: the measurable sets of `X`
* `x`: the state
* `hΛ`, `hh`, `hR`, `h0`: `0 < Λ`; `0 ≤ h`; `0 ≤ R`; `∀ (x : X), |V x - W 0 x| ≤ R`
* `hκ`: `∀ (x : X), Truncate.RateLE Λ (MeasureTheory.Measure.map Prod.fst (κ x))`
* `hV`: `∀ (x : X), V x = c x + ∫ (y : X), V y ∂Truncate.hazardStep h κ x`
* `hW`: `∀ (n : ℕ) (x : X), W (n + 1) x = c x + ∫ (y : X), W n y ∂Truncate.hazardStep h κ x`
* `X`: the states
* `Λ`: the bound of the rate (implicit), with `hΛ`: it is positive
* `h`: the terminal hazard, plus the discount rate if there is one (implicit), with `hh`: `0 ≤ h`
* `κ`: the joint law of the wait and of the next state (implicit), with `hκ`: from every state the
  wait ends at a rate of at most `Λ`
* `c`: the payment at each state, with what the metric counts at the end (implicit)
* `V`: the metric (implicit), with `hV`: its equation
* `W`: the cut values (implicit), with `hW`: one more event; `W (n + 1)` is the cut after `n` events
* `R`: the range (implicit), with `hR`: `0 ≤ R` and `h0`: `|V x - W 0 x| ≤ R`
* `hiV`, `hiW`: `V` and `W n` are integrable (for example measurable and bounded)
* `n`: the number of events; `x`: the state

The result is `|V x - W (n + 1) x| ≤ R * (Λ/(Λ + h)) ^ (n + 1)`. -/
theorem cut_error_hazardStep (hΛ : 0 < Λ) (hh : 0 ≤ h) {κ : X → Measure (ℝ × X)}
    (hκ : ∀ x, RateLE Λ ((κ x).map Prod.fst)) {c V : X → ℝ} {W : ℕ → X → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ x, V x = c x + ∫ y, V y ∂(hazardStep h κ x))
    (hW : ∀ n x, W (n + 1) x = c x + ∫ y, W n y ∂(hazardStep h κ x))
    (h0 : ∀ x, |V x - W 0 x| ≤ R) (hiV : ∀ x, Integrable V (hazardStep h κ x))
    (hiW : ∀ n x, Integrable (W n) (hazardStep h κ x)) (n : ℕ) (x : X) :
    |V x - W (n + 1) x| ≤ R * (Λ / (Λ + h)) ^ (n + 1) := by
  have hq : 0 ≤ Λ / (Λ + h) := by positivity
  have h1 := cut_error (hazardStep h κ) hV hW h0 hiV hiW (n + 1) x
  have h2 := h1.trans (mul_le_mul_right (reach_hazard_le hΛ hh hκ (n + 1) x) _)
  rw [← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul hR] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR (pow_nonneg hq _))).1 h2

end SafeAgents.Truncate
