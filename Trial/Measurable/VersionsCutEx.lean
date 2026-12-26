import Trial.Measurable.VersionsCut

/-!
# The bound on a cut with a mean number of events is reached

For each number `n ≥ 1` of events up to the cut, each mean `m ≤ n` and each range `R` there is a
model with a horizon in which the cut at the `n`-th event errs by exactly `R m/n`
(`cut_error_mean_reached`).  With chance `m/n` a chain of `n` events starts, each after the sure
wait `d`, and `R` is paid when all have come; otherwise nothing ever happens.  In the mean `m`
events come.  At the cut the value 0 is assumed, so the cut model misses the whole payment.

The example depends on `n`, as it must (`tendsto_mul_reach`).  For `m > n` the bound says less than
`R`, which bounds the error in any case.
-/

namespace SafeAgents.Truncate.MeanCut

open MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} {m R d t : ℝ}

/-- The chance of the next event when `k` events are to come: `m/n` before the first of the `n`
events, and 1 later.

* `n`: the number of events of the chain
* `m`: the mean number of events
* `k`: the number of events to come

The result is a number. -/
noncomputable def chance (n : ℕ) (m : ℝ) (k : ℕ) : ℝ := if k = n then m / n else 1

/-- **The model**: a state is the number of events to come, if the next one comes.

* `n`: the number of events of the chain
* `m`: the mean number of events
* `d`: the wait before each event

Applied to a state (the unnamed argument) the result is the joint law of the wait and of the next
state. -/
noncomputable def law (n : ℕ) (m d : ℝ) : ℕ → Measure (ℝ × ℕ)
  | 0 => 0
  | k + 1 => ENNReal.ofReal (chance n m (k + 1)) • Measure.dirac (d, k)

/-- What is paid: `R` when all events have come.

* `R`: the payment
* `z`: the time left and the state

The result is a number. -/
def pay (R : ℝ) (z : ℝ × ℕ) : ℝ := if z.2 = 0 then R else 0

/-- The value with `k` events to come, by recursion.

* `n`, `m`, `R`, `d`: the numbers of the example

Applied to the number of events to come and the time left (the unnamed arguments) the result is a
number. -/
noncomputable def val (n : ℕ) (m R d : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => R
  | k + 1, s => if d ≤ s then chance n m (k + 1) * val n m R d k (s - d) else 0

/-- **The metric of the example.**

* `n`, `m`, `R`, `d`: the numbers of the example
* `z`: the time left and the state

The result is the expected payment within the time left. -/
noncomputable def metric (n : ℕ) (m R d : ℝ) (z : ℝ × ℕ) : ℝ := val n m R d z.2 z.1

/-- **The cut values of the example**: 0 is assumed at the cut.

* `n`, `m`, `R`, `d`: the numbers of the example

Applied to the number of events up to the cut and to the time left and the state (the unnamed
arguments) the result is a number. -/
noncomputable def cut (n : ℕ) (m R d : ℝ) : ℕ → ℝ × ℕ → ℝ
  | 0, _ => 0
  | j + 1, z => pay R z + ∫ z', cut n m R d j z' ∂(horizonStep (law n m d) z)

/-- With no event to come, nothing happens within the time left.

* `n`, `m`, `d`: the numbers of the example
* `s`: the time left

The result is that the law of the next event is 0. -/
theorem step_zero (n : ℕ) (m d s : ℝ) : horizonStep (law n m d) (s, 0) = 0 := by
  simp [horizonStep, law]

/-- The next event within the time left.

* `n`, `m`, `d`: the numbers of the example
* `s`: the time left
* `k`: the number of events that remain after the next one

The result is the law of the time left and the state after it: a point if the wait is at most the
time left, and 0 otherwise. -/
theorem step_succ (n : ℕ) (m d s : ℝ) (k : ℕ) : horizonStep (law n m d) (s, k + 1)
    = if d ≤ s then ENNReal.ofReal (chance n m (k + 1)) • Measure.dirac (s - d, k) else 0 := by
  have hs : MeasurableSet {p : ℝ × ℕ | p.1 ≤ s} := measurableSet_le measurable_fst measurable_const
  have hf : Measurable fun p : ℝ × ℕ => (s - p.1, p.2) := by fun_prop
  rw [horizonStep]
  change ((ENNReal.ofReal (chance n m (k + 1)) • Measure.dirac (d, k)).restrict
    {p | p.1 ≤ s}).map (fun p => (s - p.1, p.2)) = _
  classical
  rw [Measure.restrict_smul, restrict_dirac' hs]
  split_ifs with h1 h2 h2
  · rw [Measure.map_smul, Measure.map_dirac' hf]
    exact hf.aemeasurable
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

/-- An integral over the next event.

* `n`, `m`, `d`: the numbers of the example
* `h0`: the hypothesis that the chances of the next event are not negative
* `s`: the time left
* `k`: the number of events that remain after the next one
* `F`: the integrand

The result is the chance of the event times the integrand after it, if the event comes within the
time left. -/
theorem integral_step (h0 : ∀ k, 0 ≤ chance n m k) (s : ℝ) (k : ℕ) (F : ℝ × ℕ → ℝ) :
    ∫ z, F z ∂(horizonStep (law n m d) (s, k + 1))
      = if d ≤ s then chance n m (k + 1) * F (s - d, k) else 0 := by
  rw [step_succ]
  split_ifs
  · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  · exact integral_zero_measure _

/-- Every function is integrable over the next event, whose law is a point or 0.

* `n`, `m`, `d`: the numbers of the example
* `F`: the function
* `z`: the time left and the state

The result is `Integrable F (horizonStep (law n m d) z)`. -/
theorem integrable_step (F : ℝ × ℕ → ℝ) (z : ℝ × ℕ) :
    Integrable F (horizonStep (law n m d) z) := by
  obtain ⟨s, _ | k⟩ := z
  · rw [step_zero]
    exact integrable_zero_measure
  · rw [step_succ]
    split_ifs
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact integrable_zero_measure

/-- The chances of the next event are chances.

* `n`, `m`: the numbers of the example
* `hn`: the hypothesis `0 < n`
* `h0`, `hm`: the hypotheses `0 ≤ m` and `m ≤ n`
* `k`: the number of events to come

The result is that the chance lies between 0 and 1. -/
theorem chance_mem (hn : 0 < n) (h0 : 0 ≤ m) (hm : m ≤ n) (k : ℕ) :
    0 ≤ chance n m k ∧ chance n m k ≤ 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold chance
  split_ifs
  · exact ⟨by positivity, (div_le_one hn').2 hm⟩
  · simp

/-- The values lie between 0 and `R`.

* `n`, `m`, `R`, `d`: the numbers of the example
* `hc`: the hypothesis that the chances of the next event are chances
* `hR`: the hypothesis `0 ≤ R`
* `k`: the number of events to come
* `s`: the time left

The result is `0 ≤ val n m R d k s ≤ R`. -/
theorem val_mem (hc : ∀ k, 0 ≤ chance n m k ∧ chance n m k ≤ 1) (hR : 0 ≤ R) :
    ∀ (k : ℕ) (s : ℝ), 0 ≤ val n m R d k s ∧ val n m R d k s ≤ R
  | 0, _ => ⟨hR, le_rfl⟩
  | k + 1, s => by
    have ih := val_mem hc hR k (s - d)
    have h1 := hc (k + 1)
    rw [val]
    split_ifs
    · exact ⟨mul_nonneg h1.1 ih.1, (mul_le_of_le_one_left ih.1 h1.2).trans ih.2⟩
    · exact ⟨le_rfl, hR⟩

/-- Within the chain the payment is sure, if the time left is enough.

* `n`, `m`, `R`, `d`: the numbers of the example
* `hd`: the hypothesis `0 ≤ d`
* `k`: the number of events to come
* `s`: the time left
* `hk`: the hypothesis `k < n`
* `hs`: the hypothesis that `k` waits take at most the time left

The result is `val n m R d k s = R`. -/
theorem val_chain (hd : 0 ≤ d) : ∀ (k : ℕ) (s : ℝ), (hk : k < n) → (hs : k * d ≤ s) →
    val n m R d k s = R
  | 0, _, _, _ => rfl
  | k + 1, s, hk, hs => by
    have h1 : 0 ≤ k * d := by positivity
    rw [Nat.cast_succ, add_mul, one_mul] at hs
    rw [val, ite_eq_left (by linarith), val_chain hd k (s - d) (by omega) (by linarith), chance,
      ite_eq_right (by omega), one_mul]

/-- The cut model misses the payment as long as the cut comes before the last event.

* `n`, `m`, `R`, `d`: the numbers of the example
* `h0`: the hypothesis that the chances of the next event are not negative
* `j`: the number of events up to the cut
* `k`: the number of events to come
* `s`: the time left
* `h`: the hypothesis `j ≤ k`

The result is `cut n m R d j (s, k) = 0`. -/
theorem cut_eq_zero (h0 : ∀ k, 0 ≤ chance n m k) :
    ∀ (j k : ℕ) (s : ℝ), (h : j ≤ k) → cut n m R d j (s, k) = 0
  | 0, _, _, _ => rfl
  | j + 1, 0, _, h => absurd h (by omega)
  | j + 1, k + 1, s, h => by
    rw [cut, integral_step h0, cut_eq_zero h0 j k _ (by omega)]
    simp [pay]

/-- The chance of at least `j` further events within the chain, if the time left is enough.

* `n`, `m`, `d`: the numbers of the example
* `hd`: the hypothesis `0 ≤ d`
* `j`: the number of events
* `k`: the number of events to come
* `s`: the time left
* `hk`: the hypothesis `k < n`
* `hs`: the hypothesis that `k` waits take at most the time left

The result is 1 if `j ≤ k` and 0 otherwise. -/
theorem reach_chain (hd : 0 ≤ d) : ∀ (j k : ℕ) (s : ℝ), (hk : k < n) → (hs : k * d ≤ s) →
    reach (horizonStep (law n m d)) j (s, k) = if j ≤ k then 1 else 0
  | 0, _, _, _, _ => by simp [reach]
  | j + 1, 0, s, _, _ => by simp [reach, step_zero]
  | j + 1, k + 1, s, hk, hs => by
    have h1 : 0 ≤ k * d := by positivity
    rw [Nat.cast_succ, add_mul, one_mul] at hs
    rw [reach, step_succ, ite_eq_left (by linarith), lintegral_smul_measure, lintegral_dirac,
      reach_chain hd j k (s - d) (by omega) (by linarith), chance, ite_eq_right (by omega)]
    simp

/-- **The mean number of events is `m`.**

* `n`, `m`, `d`, `t`: the numbers of the example, and the time left
* `hn`: the hypothesis `0 < n`
* `h0`: the hypothesis `0 ≤ m`
* `hd`: the hypothesis `0 ≤ d`
* `ht`: the hypothesis that `n` waits take at most the time left

The result is the equation for the mean number of events within the time `t`. -/
theorem meanEvents_eq (hn : 0 < n) (h0 : 0 ≤ m) (hd : 0 ≤ d) (ht : n * d ≤ t) :
    meanEvents (horizonStep (law n m d)) (t, n) = ENNReal.ofReal m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : 0 ≤ k * d := by positivity
  have h2 : (k : ℝ) * d ≤ t - d ∧ d ≤ t := by
    rw [Nat.succ_eq_add_one, Nat.cast_succ, add_mul, one_mul] at ht
    exact ⟨by linarith, by linarith⟩
  have h3 : ∀ j, reach (horizonStep (law (k + 1) m d)) (j + 1) (t, k + 1)
      = ENNReal.ofReal (m / (k + 1 : ℕ)) * if j ≤ k then 1 else 0 := by
    intro j
    rw [reach, step_succ, ite_eq_left h2.2, lintegral_smul_measure, lintegral_dirac,
      reach_chain hd j k _ (by omega) h2.1, chance, ite_eq_left rfl, smul_eq_mul]
  have h4 : ∑' j, (if j ≤ k then (1 : ℝ≥0∞) else 0) = (k + 1 : ℕ) := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj => by
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl fun j hj => ite_eq_left (by have := Finset.mem_range.1 hj; omega)]
    simp
  rw [meanEvents]
  simp only [Nat.succ_eq_add_one, h3]
  have hk : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.2 (by omega)
  rw [ENNReal.tsum_mul_left, h4, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ hk.ne']

/-- **The bound `R m/n` is reached**, for each number `n` of events up to the cut, each mean
`m ≤ n`, each range `R`, each wait `d` and each time `t` in which `n` waits fit.

* `n`, `m`, `R`, `d`, `t`: these numbers
* `hn`: the hypothesis `0 < n`
* `h0`, `hm`: the hypotheses `0 ≤ m` and `m ≤ n`
* `hR`: the hypothesis `0 ≤ R`
* `hd`: the hypothesis `0 ≤ d`
* `ht`: the hypothesis that `n` waits take at most the time left

The result is that all hypotheses of `cut_error_mean_horizon` hold for the example, that the mean
number of events within the time `t` is `m`, and that the error of the cut at the `n`-th event is
exactly `R * m / n`. -/
theorem cut_error_mean_reached (hn : 0 < n) (h0 : 0 ≤ m) (hm : m ≤ n) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (ht : n * d ≤ t) :
    (∀ x, law n m d x univ ≤ 1) ∧
    (∀ z, metric n m R d z
      = pay R z + ∫ z', metric n m R d z' ∂(horizonStep (law n m d) z)) ∧
    (∀ j z, cut n m R d (j + 1) z
      = pay R z + ∫ z', cut n m R d j z' ∂(horizonStep (law n m d) z)) ∧
    (∀ z, |metric n m R d z - cut n m R d 0 z| ≤ R) ∧
    (∀ z, Integrable (metric n m R d) (horizonStep (law n m d) z)) ∧
    (∀ j z, Integrable (cut n m R d j) (horizonStep (law n m d) z)) ∧
    meanEvents (horizonStep (law n m d)) (t, n) = ENNReal.ofReal m ∧
    |metric n m R d (t, n) - cut n m R d n (t, n)| = R * m / n := by
  have hc := chance_mem hn h0 hm
  refine ⟨?_, ?_, fun _ _ => rfl, ?_, integrable_step _, fun j => integrable_step _,
    meanEvents_eq hn h0 hd ht, ?_⟩
  · rintro (_ | k)
    · simp [law]
    · simpa [law] using (hc (k + 1)).2
  · rintro ⟨s, _ | k⟩
    · simp [step_zero, pay, metric, val]
    · rw [integral_step fun k => (hc k).1]
      simp [pay, metric, val]
  · intro z
    have h1 := val_mem (d := d) hc hR z.2 z.1
    rw [cut, sub_zero, abs_le]
    exact ⟨by linarith [h1.1, show metric n m R d z = val n m R d z.2 z.1 from rfl],
      by linarith [h1.2, show metric n m R d z = val n m R d z.2 z.1 from rfl]⟩
  · rw [cut_eq_zero (fun k => (hc k).1) n n t le_rfl, sub_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h1 : 0 ≤ k * d := by positivity
    have h2 : (k : ℝ) * d ≤ t - d ∧ d ≤ t := by
      rw [Nat.succ_eq_add_one, Nat.cast_succ, add_mul, one_mul] at ht
      exact ⟨by linarith, by linarith⟩
    have h3 : metric (k + 1) m R d (t, k + 1) = m / (k + 1 : ℕ) * R := by
      rw [metric, val, ite_eq_left h2.2, val_chain hd k _ (by omega) h2.1, chance, ite_eq_left rfl]
    rw [Nat.succ_eq_add_one, h3, abs_of_nonneg (by positivity)]
    ring

end SafeAgents.Truncate.MeanCut
