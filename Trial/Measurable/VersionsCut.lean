import SafeAgents.Measurable.TruncateHorizon

/-!
# Cutting off a play, with a bound on the mean number of events

`Truncate.cut_error_horizon` bounds the error of a cut if events come at a bounded rate.  In
another version one only knows that at most `m` events come in the mean.

* `meanEvents`: the mean number of further events, the sum over `n` of the chances that at least
  `n + 1` further events come.  `meanEvents_step`: each event counts once.
* `mul_reach_le_meanEvents`: at least `n` events come with chance at most `m/n`.
* `tendsto_mul_reach`: in one model with a finite mean the chance of at least `n` events falls
  faster than `1/n`.
* `cut_error_mean`: **a model cut at the `n`-th event errs by at most `R m/n`**, where `R` bounds
  how wrong the value at the cut may be.
* `cut_error_mean_horizon`: the same under a time horizon, with the mean number of events within the
  time left.  Nothing is asked of the waits: events may also be sure to come by some time.

`VersionsCutEx.lean` has for each `n` an example that reaches this bound.
-/

namespace SafeAgents.Truncate

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Z : Type} [MeasurableSpace Z]

/-- **The mean number of further events.**

* `Z`: the states, with what a rate may depend on (the time left, the history)
* `[MeasurableSpace Z]`: the measurable sets of states
* `K`: for each state the law of the next state, on the event that there is a next event
* `z`: the state

The result is the sum over `n` of the chance of at least `n + 1` further events, an extended
number. -/
noncomputable def meanEvents (K : Z → Measure Z) (z : Z) : ℝ≥0∞ := ∑' n, reach K (n + 1) z

/-- **Each event counts once**: the mean number of events is the mean, over the next event, of one
plus the mean number of events after it.

* `Z`: the states
* `[MeasurableSpace Z]`: the measurable sets of states
* `K`: for each state the law of the next state, on the event that there is a next event
* `hm`: the hypothesis that the chances of at least `n` events are measurable functions of the state
* `z`: the state

The result is the equation. -/
theorem meanEvents_step {K : Z → Measure Z} (hm : ∀ n, Measurable (reach K n)) (z : Z) :
    meanEvents K z = ∫⁻ z', 1 + meanEvents K z' ∂(K z) := by
  have h1 : ∀ z', 1 + meanEvents K z' = ∑' n, reach K n z' := fun z' => by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    rfl
  simp only [h1]
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  rfl

/-- More events are not more likely than fewer.

* `Z`: the states
* `[MeasurableSpace Z]`: the measurable sets of states
* `K`: for each state the law of the next state, on the event that there is a next event
* `hK`: the hypothesis that its mass, the chance of a next event, is at most 1
* `z`: the state

The result is that the chance of at least `n` further events from `z` falls with `n`. -/
theorem reach_antitone {K : Z → Measure Z} (hK : ∀ z, K z univ ≤ 1) (z : Z) :
    Antitone fun n => reach K n z := by
  have key : ∀ n z, reach K (n + 1) z ≤ reach K n z := by
    intro n
    induction n with
    | zero => intro z; simpa [reach] using hK z
    | succ n ih => intro z; exact lintegral_mono fun z' => ih z'
  exact antitone_nat_of_succ_le fun n => key n z

/-- **At least `n` events come with chance at most the mean number divided by `n`.**

* `Z`: the states
* `[MeasurableSpace Z]`: the measurable sets of states
* `K`: for each state the law of the next state, on the event that there is a next event
* `hK`: the hypothesis that its mass is at most 1
* `n`: the number of events
* `z`: the state

The result is `n * reach K n z ≤ meanEvents K z`. -/
theorem mul_reach_le_meanEvents {K : Z → Measure Z} (hK : ∀ z, K z univ ≤ 1) (n : ℕ) (z : Z) :
    n * reach K n z ≤ meanEvents K z := by
  calc (n : ℝ≥0∞) * reach K n z = ∑ _k ∈ Finset.range n, reach K n z := by simp
    _ ≤ ∑ k ∈ Finset.range n, reach K (k + 1) z := Finset.sum_le_sum fun k hk =>
        reach_antitone hK z (Finset.mem_range.1 hk)
    _ ≤ meanEvents K z := sum_le_tsum _

/-- **In one model with a finite mean number of events the chance of at least `n` events falls
faster than `1/n`.**  So no single model reaches the bound `m/n` for all `n`.

* `Z`: the states
* `[MeasurableSpace Z]`: the measurable sets of states
* `K`: for each state the law of the next state, on the event that there is a next event
* `hK`: the hypothesis that its mass is at most 1
* `z`: the state
* `h`: the hypothesis that the mean number of events from `z` is finite

The result is that `n * reach K n z` tends to 0 as `n` grows. -/
theorem tendsto_mul_reach {K : Z → Measure Z} (hK : ∀ z, K z univ ≤ 1) {z : Z}
    (h : meanEvents K z ≠ ∞) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * reach K n z) atTop (𝓝 0) := by
  have hT := ENNReal.tendsto_sum_nat_add (fun n => reach K (n + 1) z) h
  have h1 : ∀ j n : ℕ, 2 * j ≤ n →
      (n : ℝ≥0∞) * reach K n z ≤ 2 * ∑' k, reach K (k + j + 1) z := by
    intro j n hn
    have h2 : ((n - j : ℕ) : ℝ≥0∞) * reach K n z ≤ ∑' k, reach K (k + j + 1) z := by
      calc ((n - j : ℕ) : ℝ≥0∞) * reach K n z = ∑ _k ∈ Finset.range (n - j), reach K n z := by simp
        _ ≤ ∑ k ∈ Finset.range (n - j), reach K (k + j + 1) z := Finset.sum_le_sum fun k hk =>
            reach_antitone hK z (by have := Finset.mem_range.1 hk; omega)
        _ ≤ _ := sum_le_tsum _
    have h3 : (n : ℝ≥0∞) ≤ 2 * ((n - j : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - j))
    calc (n : ℝ≥0∞) * reach K n z ≤ 2 * ((n - j : ℕ) : ℝ≥0∞) * reach K n z := by gcongr
      _ = 2 * (((n - j : ℕ) : ℝ≥0∞) * reach K n z) := mul_assoc _ _ _
      _ ≤ _ := by gcongr
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h4 : Tendsto (fun j : ℕ => 2 * ∑' k, reach K (k + j + 1) z) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) hT (Or.inr (by simp))
    simpa using this
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.1 h4 ε hε).exists
  filter_upwards [eventually_ge_atTop (2 * j)] with n hn
  exact (h1 j n hn).trans hj

/-- **The error of a cut at the `n`-th event, with at most `m` events in the mean**, is at most
`R m/n`.

* `Z`: the states
* `[MeasurableSpace Z]`: the measurable sets of states
* `K`: for each state the law of the next state, on the event that there is a next event
* `hK`: the hypothesis that its mass is at most 1
* `c`: the payment at each state
* `V`: the metric
* `W`: the cut values: `W 0` are the values assumed at the cut, and `W n` is the value of the model
  that is cut at the `n`-th event
* `R`: the bound of the error at the cut
* `hR`: the hypothesis `0 ≤ R`
* `hV`: the hypothesis that the metric solves `V = c + K V`
* `hW`: the hypothesis `W (n + 1) = c + K W n`
* `h0`: the hypothesis that the metric and the assumed values differ by at most `R`
* `hiV`, `hiW`: the hypotheses that the metric and the cut values are integrable
* `n`: the number of events up to the cut
* `hn`: the hypothesis `0 < n`
* `z`: the state
* `m`: the bound of the mean number of events
* `hm0`: the hypothesis `0 ≤ m`
* `hm`: the hypothesis that at most `m` events come from `z` in the mean

The result is `|V z - W n z| ≤ R * m / n`. -/
theorem cut_error_mean {K : Z → Measure Z} (hK : ∀ z, K z univ ≤ 1) {c V : Z → ℝ} {W : ℕ → Z → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hV : ∀ z, V z = c z + ∫ z', V z' ∂(K z))
    (hW : ∀ n z, W (n + 1) z = c z + ∫ z', W n z' ∂(K z)) (h0 : ∀ z, |V z - W 0 z| ≤ R)
    (hiV : ∀ z, Integrable V (K z)) (hiW : ∀ n z, Integrable (W n) (K z)) {n : ℕ} (hn : 0 < n)
    (z : Z) {m : ℝ} (hm0 : 0 ≤ m) (hm : meanEvents K z ≤ ENNReal.ofReal m) :
    |V z - W n z| ≤ R * m / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := cut_error K hV hW h0 hiV hiW n z
  have h2 : (n : ℝ≥0∞) * ENNReal.ofReal |V z - W n z| ≤ ENNReal.ofReal (R * m) := by
    calc (n : ℝ≥0∞) * ENNReal.ofReal |V z - W n z|
        ≤ n * (ENNReal.ofReal R * reach K n z) := by gcongr
      _ = ENNReal.ofReal R * (n * reach K n z) := by ring
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal m := by
          gcongr
          exact (mul_reach_le_meanEvents hK n z).trans hm
      _ = ENNReal.ofReal (R * m) := (ENNReal.ofReal_mul hR).symm
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR hm0)] at h2
  rw [le_div_iff₀ hn']
  linarith

variable {X : Type} [MeasurableSpace X]

/-- One event within the time left has at most the mass of one event.

* `X`: the states
* `[MeasurableSpace X]`: the measurable sets of states
* `κ`: for each state the joint law of the wait and of the next state
* `hκ`: the hypothesis that its mass, the chance of a next event, is at most 1
* `z`: the time left and the state

The result is that the mass of `horizonStep κ z` is at most 1. -/
theorem horizonStep_univ_le {κ : X → Measure (ℝ × X)} (hκ : ∀ x, κ x univ ≤ 1) (z : ℝ × X) :
    horizonStep κ z univ ≤ 1 := by
  rw [horizonStep, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  exact (Measure.restrict_apply_le _ _).trans ((measure_mono (subset_univ _)).trans (hκ _))

/-- **The error of a cut under a time horizon, with at most `m` events in the mean**: a metric with
a horizon is a function of the time left and of the state.

* `X`: the states
* `[MeasurableSpace X]`: the measurable sets of states
* `κ`: for each state the joint law of the wait and of the next state
* `hκ`: the hypothesis that its mass, the chance of a next event, is at most 1
* `c`: the payment at each time left and state
* `V`: the metric
* `W`: the cut values: `W 0` are the values assumed at the cut, and `W n` is the value of the model
  that is cut at the `n`-th event
* `R`: the bound of the error at the cut
* `hR`: the hypothesis `0 ≤ R`
* `hV`, `hW`: the hypotheses that the metric and the cut values solve the equations of one event
  within the time left
* `h0`: the hypothesis that the metric and the assumed values differ by at most `R`
* `hiV`, `hiW`: the hypotheses that the metric and the cut values are integrable
* `n`: the number of events up to the cut
* `hn`: the hypothesis `0 < n`
* `t`: the time left
* `x`: the state
* `m`: the bound of the mean number of events
* `hm0`: the hypothesis `0 ≤ m`
* `hm`: the hypothesis that at most `m` events come within the time `t` in the mean

The result is `|V (t, x) - W n (t, x)| ≤ R * m / n`. -/
theorem cut_error_mean_horizon {κ : X → Measure (ℝ × X)} (hκ : ∀ x, κ x univ ≤ 1)
    {c V : ℝ × X → ℝ} {W : ℕ → ℝ × X → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ z, V z = c z + ∫ z', V z' ∂(horizonStep κ z))
    (hW : ∀ n z, W (n + 1) z = c z + ∫ z', W n z' ∂(horizonStep κ z))
    (h0 : ∀ z, |V z - W 0 z| ≤ R) (hiV : ∀ z, Integrable V (horizonStep κ z))
    (hiW : ∀ n z, Integrable (W n) (horizonStep κ z)) {n : ℕ} (hn : 0 < n) (t : ℝ) (x : X)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : meanEvents (horizonStep κ) (t, x) ≤ ENNReal.ofReal m) :
    |V (t, x) - W n (t, x)| ≤ R * m / n :=
  cut_error_mean (horizonStep_univ_le hκ) hR hV hW h0 hiV hiW hn (t, x) hm0 hm

end SafeAgents.Truncate
