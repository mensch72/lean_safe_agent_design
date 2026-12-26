import Trial.Power.EndlessValues
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Trial: values that may be infinite, and limits of a step that is repeated

Where plays may never end, a count can be `∞`, and so can power. This file has what is needed for
that, for any step `v ↦ c + k v` with a kernel `k` whose weights are not negative.

* `bits c v`: `c log₂ v` for a count `v` in `[0, ∞]`, with values in `[-∞, ∞]`; `lack ξ x`:
  `2^(-ξ x)` for a power `x` in `[-∞, ∞]`. Both are continuous (`continuous_bits`,
  `continuous_lack`).
* `expectTop`: the mean of a function with values in `[0, ∞]`.
* `iter_mono`: if the first step does not lower the values, no step does.
* `iSup_step`: the supremum over all numbers of steps solves the recursion `V = c + k V`.
* `iSup_le_of_super`: it is the least solution above the start, and below every function that one
  step does not raise.
* `tendsto_zero_of_bounded`: a bounded error dies out if the kernel does.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow
open scoped ENNReal

namespace Endless

/-! ### Logarithms and exponentials with the value `∞` -/

/-- **`c log₂ v`** for a count that may be 0 or `∞`.

* `c`: the factor, positive for the power of a player and negative for the power of all
* `v`: the count

The result is an extended real: for `c > 0` it is `-∞` at 0 and `∞` at `∞`, for `c < 0` the other
way round. -/
noncomputable def bits (c : ℝ) (v : ℝ≥0∞) : EReal := ((c / Real.log 2 : ℝ) : EReal) * ENNReal.log v

/-- **`2^(-ξ x)`**, the lack of power, for a power that may be `-∞` or `∞`.

* `ξ`: the exponent
* `x`: the power

The result is an extended nonnegative real: for `ξ > 0` it is 0 at `x = ∞`. -/
noncomputable def lack (ξ : ℝ) (x : EReal) : ℝ≥0∞ := EReal.exp x ^ (-(ξ * Real.log 2))

/-- `c log₂ v` is the logarithm of a power of `v`.

* `c`, `v`: the factor and the count

The result is the equation. -/
theorem bits_eq (c : ℝ) (v : ℝ≥0∞) : bits c v = ENNReal.log (v ^ (c / Real.log 2)) :=
  (ENNReal.log_rpow).symm

/-- `c log₂ v` is continuous in the count, also at 0 and `∞`.

* `c`: the factor

The result is the statement. -/
theorem continuous_bits (c : ℝ) : Continuous (bits c) := by
  have h : bits c = fun v => ENNReal.log (v ^ (c / Real.log 2)) := funext (bits_eq c)
  rw [h]
  exact ENNReal.continuous_log.comp ENNReal.continuous_rpow_const

/-- `2^(-ξ x)` is continuous in the power, also at `-∞` and `∞`.

* `ξ`: the exponent

The result is the statement. -/
theorem continuous_lack (ξ : ℝ) : Continuous (lack ξ) :=
  ENNReal.continuous_rpow_const.comp ENNReal.continuous_exp

/-- For a positive real count this is the usual logarithm.

* `hv`: `0 < v`
* `c`: the factor
* `v`: the count (implicit), with `hv`: it is positive

The result is the equation. -/
theorem bits_ofReal (c : ℝ) {v : ℝ} (hv : 0 < v) :
    bits c (ENNReal.ofReal v) = ((c * Real.logb 2 v : ℝ) : EReal) := by
  rw [bits, ENNReal.log_ofReal_of_pos hv, ← EReal.coe_mul, Real.logb]
  congr 1
  ring

/-- For a real power this is the usual lack of power.

* `ξ`, `x`: the exponent and the power

The result is the equation. -/
theorem lack_coe (ξ x : ℝ) : lack ξ (x : EReal) = ENNReal.ofReal (lowOf ξ x) := by
  rw [lack, EReal.exp_coe, ENNReal.ofReal_rpow_of_pos (Real.exp_pos x), ← Real.exp_mul, lowOf,
    Real.rpow_def_of_pos two_pos]
  congr 2
  ring

/-! ### Linear systems without a rank -/

variable {X : Type} {k : Kern ℝ X X}

/-- **A bounded error dies out if the kernel does**: errors `e` with `e (n+1) = δ n + k (e n)`,
where `δ` goes to 0 and the total weight of `n` steps of `k` goes to 0, go to 0.

* `hk`, `he`, `hC`: `∀ (x : X), (k x).NonNeg`; `∀ (n : ℕ) (x : X), e (n + 1) x = δ n x + (k
  x).expect (e n)`; `∀ (n : ℕ) (x : X), |e n x| ≤ C`
* `hδ`: `∀ (x : X), Filter.Tendsto (fun n ↦ δ n x) Filter.atTop (nhds 0)`
* `X`, `k`: the states and a kernel on them (implicit), with `hk`: its weights are not negative
* `hk1`: its total weights are at most 1
* `h0`: the total weight of `n` steps goes to 0
* `δ`, `e`: the new errors and the errors (implicit), with `hδ`: the new errors go to 0, and `he`:
  the recursion
* `C`: a bound (implicit), with `hC`: the errors stay below it
* `x`: the state

The result is that limit. -/
theorem tendsto_zero_of_bounded (hk : ∀ x, Meas.NonNeg (k x)) (hk1 : ∀ x, Meas.mass (k x) ≤ 1)
    (h0 : ∀ x, Tendsto (fun n => kPow k n (fun _ => (1 : ℝ)) x) atTop (𝓝 0))
    {δ e : ℕ → X → ℝ} (hδ : ∀ x, Tendsto (fun n => δ n x) atTop (𝓝 0))
    (he : ∀ n x, e (n + 1) x = δ n x + Meas.expect (k x) (e n)) {C : ℝ}
    (hC : ∀ n x, |e n x| ≤ C) (x : X) : Tendsto (fun n => e n x) atTop (𝓝 0) := by
  have key : ∀ m : ℕ, ∀ x, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, |e n x| ≤ C * kPow k m (fun _ => (1 : ℝ)) x + ε := by
    intro m
    induction m with
    | zero =>
      intro x ε hε
      refine Eventually.of_forall fun n => ?_
      show |e n x| ≤ C * 1 + ε
      linarith [hC n x]
    | succ m ih =>
      intro x ε hε
      have h1 : ∀ᶠ n in atTop, ∀ y ∈ (k x).support,
          |e n y| ≤ C * kPow k m (fun _ => (1 : ℝ)) y + ε / 2 :=
        (Filter.eventually_all_finset _).2 fun y _ => ih y (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ n in atTop, |δ n x| < ε / 2 := by
        have := (hδ x).abs
        rw [abs_zero] at this
        exact this.eventually_lt_const (half_pos hε)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.and h2)
      refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      obtain ⟨h1, h2⟩ := hN n (by omega)
      have h3 : Meas.expect (k x) (fun y => C * kPow k m (fun _ => (1 : ℝ)) y + ε / 2) =
          C * kPow k (m + 1) (fun _ => (1 : ℝ)) x + Meas.mass (k x) * (ε / 2) := by
        rw [Meas.expect_add_fun, expect_mul_left, expect_const]
        rfl
      have h4 : Meas.mass (k x) * (ε / 2) ≤ ε / 2 :=
        mul_le_of_le_one_left (half_pos hε).le (hk1 x)
      have h5 : Meas.expect (k x) (e n) ≤
          C * kPow k (m + 1) (fun _ => (1 : ℝ)) x + Meas.mass (k x) * (ε / 2) :=
        (Meas.expect_mono (hk x) fun y hy => (le_abs_self _).trans (h1 y hy)).trans_eq h3
      have h6 : -(C * kPow k (m + 1) (fun _ => (1 : ℝ)) x + Meas.mass (k x) * (ε / 2)) ≤
          Meas.expect (k x) (e n) := by
        rw [← h3, neg_eq_neg_one_mul, ← expect_mul_left]
        refine Meas.expect_mono (hk x) fun y hy => ?_
        have := neg_abs_le (e n y)
        have := h1 y hy
        linarith
      rw [he, abs_le]
      have := abs_lt.1 h2
      constructor <;> linarith [this.1, this.2]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : Tendsto (fun m => C * kPow k m (fun _ => (1 : ℝ)) x) atTop (𝓝 0) := by
    have := (h0 x).const_mul C
    rwa [mul_zero] at this
  obtain ⟨m, hm⟩ := (h1.eventually_lt_const (half_pos hε)).exists
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (key m x (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  linarith [hN n hn]

/-- **The mean of a function that may be `∞`.**

* `X`: the states (implicit)
* `d`: the weights, finitely many
* `f`: the function

The result is an extended nonnegative real. -/
noncomputable def expectTop (d : Meas ℝ X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ y ∈ d.support, ENNReal.ofReal (d y) * f y

/-- A larger function has a larger mean.

* `h`: `∀ (x : X), f x ≤ g x`
* `X`: the states (implicit)
* `d`: the weights
* `f`, `g`: the functions (implicit), with `h`: the second is at least the first

The result is the inequality. -/
theorem expectTop_mono (d : Meas ℝ X) {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    expectTop d f ≤ expectTop d g :=
  Finset.sum_le_sum fun y _ => mul_le_mul_right (h y) _

/-- For a function with nonnegative real values this is the usual mean.

* `hd`, `hf`: `d.NonNeg`; `∀ (x : X), 0 ≤ f x`
* `X`, `d`: the states and the weights (implicit), with `hd`: they are not negative
* `f`: the function (implicit), with `hf`: it is not negative

The result is the equation. -/
theorem ofReal_expect {d : Meas ℝ X} (hd : Meas.NonNeg d) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (Meas.expect d f) = expectTop d fun x => ENNReal.ofReal (f x) := by
  refine (ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hd y) (hf y)).trans ?_
  exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (hd y)

variable {c : X → ℝ} {u : ℕ → X → ℝ}

/-- **The supremum over all numbers of steps solves the recursion.**

* `hk`, `hc`, `hu`, `h0`: `∀ (x : X), (k x).NonNeg`; `∀ (x : X), 0 ≤ c x`; `∀ (n : ℕ) (x : X), u (n
  + 1) x = c x + (k x).expect (u n)`; `∀ (n : ℕ) (x : X), 0 ≤ u n x`
* `hm`: `∀ (x : X), Monotone fun n ↦ u n x`
* `X`, `k`: the states and a kernel on them (implicit), with `hk`: its weights are not negative
* `c`: what each step adds (implicit), with `hc`: it is not negative
* `u`: the values after `n` steps (implicit), with `hu`: the recursion, `h0`: they are not negative,
  and `hm`: they grow with `n`
* `x`: the state

The result is the equation. -/
theorem iSup_step (hk : ∀ x, Meas.NonNeg (k x)) (hc : ∀ x, 0 ≤ c x)
    (hu : ∀ n x, u (n + 1) x = c x + Meas.expect (k x) (u n)) (h0 : ∀ n x, 0 ≤ u n x)
    (hm : ∀ x, Monotone fun n => u n x) (x : X) :
    (⨆ n, ENNReal.ofReal (u n x)) =
      ENNReal.ofReal (c x) + expectTop (k x) fun y => ⨆ n, ENNReal.ofReal (u n y) := by
  have hlim : ∀ y, Tendsto (fun n => ENNReal.ofReal (u n y)) atTop
      (𝓝 (⨆ n, ENNReal.ofReal (u n y))) := fun y =>
    tendsto_atTop_iSup fun i j hij => ENNReal.ofReal_le_ofReal (hm y hij)
  have h1 := (tendsto_add_atTop_iff_nat 1).2 (hlim x)
  have h2 : (fun n => ENNReal.ofReal (u (n + 1) x)) = fun n =>
      ENNReal.ofReal (c x) + expectTop (k x) fun y => ENNReal.ofReal (u n y) := funext fun n => by
    rw [hu, ENNReal.ofReal_add (hc x) (Meas.expect_nonneg (hk x) fun y _ => h0 n y),
      ofReal_expect (hk x) (h0 n)]
  rw [h2] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.add (tendsto_finsetSum _ fun y _ => ?_))
  exact ENNReal.Tendsto.const_mul (hlim y) (Or.inr ENNReal.ofReal_ne_top)

/-- **The supremum is below every function that one step does not raise** and that is at least the
start.

* `hk`, `hc`, `hu`, `h0`: `∀ (x : X), (k x).NonNeg`; `∀ (x : X), 0 ≤ c x`; `∀ (n : ℕ) (x : X), u (n
  + 1) x = c x + (k x).expect (u n)`; `∀ (n : ℕ) (x : X), 0 ≤ u n x`
* `hs`: `∀ (x : X), ENNReal.ofReal (u 0 x) ≤ U x`
* `hU`: `∀ (x : X), ENNReal.ofReal (c x) + Endless.expectTop (k x) U ≤ U x`
* `X`, `k`: the states and a kernel on them (implicit), with `hk`: its weights are not negative
* `c`: what each step adds (implicit), with `hc`: it is not negative
* `u`: the values after `n` steps (implicit), with `hu`: the recursion, and `h0`: they are not
  negative
* `U`: the function (implicit), with `hs`: it is at least the start, and `hU`: one step does not
  raise it
* `x`: the state

The result is the inequality. -/
theorem iSup_le_of_super (hk : ∀ x, Meas.NonNeg (k x)) (hc : ∀ x, 0 ≤ c x)
    (hu : ∀ n x, u (n + 1) x = c x + Meas.expect (k x) (u n)) (h0 : ∀ n x, 0 ≤ u n x)
    {U : X → ℝ≥0∞} (hs : ∀ x, ENNReal.ofReal (u 0 x) ≤ U x)
    (hU : ∀ x, ENNReal.ofReal (c x) + expectTop (k x) U ≤ U x) (x : X) :
    (⨆ n, ENNReal.ofReal (u n x)) ≤ U x := by
  refine iSup_le fun n => ?_
  induction n generalizing x with
  | zero => exact hs x
  | succ n ih =>
    rw [hu, ENNReal.ofReal_add (hc x) (Meas.expect_nonneg (hk x) fun y _ => h0 n y),
      ofReal_expect (hk x) (h0 n)]
    exact (add_le_add_right (expectTop_mono _ ih) _).trans (hU x)

/-- **If the first step does not lower the values, no step does.**

* `hk`, `hu`: `∀ (x : X), (k x).NonNeg`; `∀ (n : ℕ) (x : X), u (n + 1) x = c x + (k x).expect (u n)`
* `X`, `k`: the states and a kernel on them (implicit), with `hk`: its weights are not negative
* `c`, `u`: what each step adds, and the values after `n` steps (implicit), with `hu`: the recursion
* `h1`: the first step does not lower the values
* `x`: the state

The result is that the values grow with the number of steps. -/
theorem iter_mono (hk : ∀ x, Meas.NonNeg (k x))
    (hu : ∀ n x, u (n + 1) x = c x + Meas.expect (k x) (u n)) (h1 : ∀ x, u 0 x ≤ u 1 x) (x : X) :
    Monotone fun n => u n x := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing x with
  | zero => exact h1 x
  | succ n ih =>
    rw [hu, hu (n + 1)]
    exact add_le_add_right (Meas.expect_mono (hk x) fun y _ => ih y) _

end Endless

end SafeAgents
