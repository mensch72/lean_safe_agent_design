import Trial.Rules.RoughSharp

/-!
# A robot that follows the rule in a model with wrong values, chances and times

Two hierarchies are close to each other: chances and times of each move differ by at most `ε` bits,
and the power and the long-term level at their edges by at most `ε₀` bits. In each of them the robot
follows the rule of the published note, so its behaviour differs, too. By `near_rule_sharp` in
`RoughSharp.lean` power and long-term level then differ by at most `g^n (ε₀ + n (1 + 1/η) ε)` bits
with `n` moves left, where `g = 1 + 2β max(1, 1/η)`. For `ε > 0` the bounds of this file are better.

* `ruleP`, `ruleL`: the two bounds, move by move.
* **`near_both`: the powers differ by at most `ruleP` bits, and the long-term levels by at most
  `ruleL` bits.**
* **`rule_slow`, `rule_fast`: these bounds in closed form**, for `η ≥ 1` and for `η ≤ 1`. The part
  with `ε₀` is as before. The part with `ε` grows like `g^n` and not like `n g^n`.
* `rule_le_sharp`: they are nowhere above the bound of `near_rule_sharp`.

## Why

Let `n` moves be left after the present one, and let `L` be the bound for the long-term level then.
The values of the robot's actions read the levels after the move and the chances of the move. So
they differ by at most `L + ε/η` bits, and the probabilities of the actions by at most `x = 2β (L +
ε/η)` bits (`shiftOf`).

* The power reads the chances of the waypoints, and these contain the probabilities of the actions.
  So the bound for the power grows by `ε + x`.
* The long-term level reads the present power for the time of the move, and the levels after the
  move with their discounts. So its bound is the larger one of two, plus `ε/η`: one from the present
  power, and one from the levels after the move, which grows by `x/η`.

If `ε = 0`, these are the least bounds (`bounds_iff` in `RoughGrowsLeast.lean`). If `β = 0`, they
are the bounds for the same behaviour in both hierarchies, and these are the least ones, too
(`fixedBounds_iff` in `RoughFixedGrows.lean`). Whether they are the least ones in general is open.
-/

namespace SafeAgents
namespace Rough
open Hierarchy Constrained Finset

/-- How much the probabilities of the actions can differ, in bits, if the long-term levels after the
move differ by at most `e` bits: `2β (e + ε/η)`.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `e`: how much the long-term levels after the move differ, in bits

The result is a number. -/
noncomputable def shiftOf (m : MetricPar) (ε e : ℝ) : ℝ := 2 * (m.β * (e + ε / m.η))

/-- **The bounds for the power and for the long-term level, move by move.** At the edge both are
`ε₀`. Before a move the bound for the power is larger by `ε` and by the shift `x` of the
probabilities. The bound for the long-term level is `ε/η` plus the larger one of two numbers: what
the present power can contribute, and the bound after the move plus `x/η`.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits

The result: for each number of moves left the pair of the two bounds. -/
noncomputable def ruleBounds (m : MetricPar) (ε ε₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ε₀, ε₀)
  | n + 1 =>
    ((ruleBounds m ε ε₀ n).1 + ε + shiftOf m ε (ruleBounds m ε ε₀ n).2,
      max ((ruleBounds m ε ε₀ n).1 + ε + shiftOf m ε (ruleBounds m ε ε₀ n).2 * max 1 (1 / m.η))
        ((ruleBounds m ε ε₀ n).2 + shiftOf m ε (ruleBounds m ε ε₀ n).2 / m.η) + ε / m.η)

/-- **The bound for the power**, in bits.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left

The result is a number. -/
noncomputable def ruleP (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : ℝ := (ruleBounds m ε ε₀ n).1

/-- **The bound for the long-term level**, in bits.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left

The result is a number. -/
noncomputable def ruleL (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : ℝ := (ruleBounds m ε ε₀ n).2

/-- The bound for the power before a move.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left after the present one

The result is the equation. -/
theorem ruleP_succ (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) :
    ruleP m ε ε₀ (n + 1) = ruleP m ε ε₀ n + ε + shiftOf m ε (ruleL m ε ε₀ n) := rfl

/-- The bound for the long-term level before a move.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left after the present one

The result is the equation. -/
theorem ruleL_succ (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) :
    ruleL m ε ε₀ (n + 1) =
      max (ruleP m ε ε₀ n + ε + shiftOf m ε (ruleL m ε ε₀ n) * max 1 (1 / m.η))
        (ruleL m ε ε₀ n + shiftOf m ε (ruleL m ε ε₀ n) / m.η) + ε / m.η := rfl

/-- Neither bound is negative.

* `m`, `hβ`, `hη`: the numbers of the metric; `β` is not negative, and `η` is positive
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left

The result is the pair of the two inequalities. -/
theorem rule_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) {ε ε₀ : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) : ∀ n, 0 ≤ ruleP m ε ε₀ n ∧ 0 ≤ ruleL m ε ε₀ n
  | 0 => ⟨h0, h0⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rule_nonneg hβ hη hε h0 n
    have x0 : 0 ≤ shiftOf m ε (ruleL m ε ε₀ n) :=
      mul_nonneg two_pos.le (mul_nonneg hβ (add_nonneg h2 (div_nonneg hε hη.le)))
    refine ⟨add_nonneg (add_nonneg h1 hε) x0, add_nonneg (le_max_of_le_right ?_)
      (div_nonneg hε hη.le)⟩
    exact add_nonneg h2 (div_nonneg x0 hη.le)

/-- The shift of the probabilities is not negative.

* `m`, `hβ`, `hη`: the numbers of the metric; `β` is not negative, and `η` is positive
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left after the present one

The result is the inequality. -/
theorem shift_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) {ε ε₀ : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) : 0 ≤ shiftOf m ε (ruleL m ε ε₀ n) :=
  mul_nonneg two_pos.le (mul_nonneg hβ
    (add_nonneg (rule_nonneg hβ hη hε h0 n).2 (div_nonneg hε hη.le)))

/-- The bound for the power grows with the number of moves.

* `m`, `hβ`, `hη`: the numbers of the metric; `β` is not negative, and `η` is positive
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative

The result is `Monotone`. -/
theorem ruleP_mono {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) {ε ε₀ : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) : Monotone (ruleP m ε ε₀) :=
  monotone_nat_of_le_succ fun n => by
    rw [ruleP_succ]
    linarith [shift_nonneg hβ hη hε h0 n]

/-- The bound for the long-term level grows with the number of moves.

* `m`, `hβ`, `hη`: the numbers of the metric; `β` is not negative, and `η` is positive
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative

The result is `Monotone`. -/
theorem ruleL_mono {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) {ε ε₀ : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) : Monotone (ruleL m ε ε₀) :=
  monotone_nat_of_le_succ fun n => by
    rw [ruleL_succ]
    have h1 := div_nonneg (shift_nonneg hβ hη hε h0 n) hη.le
    have h2 := div_nonneg hε hη.le
    have h3 := le_max_right
      (ruleP m ε ε₀ n + ε + shiftOf m ε (ruleL m ε ε₀ n) * max 1 (1 / m.η))
      (ruleL m ε ε₀ n + shiftOf m ε (ruleL m ε ε₀ n) / m.η)
    linarith

/-- What the proof needs of the two bounds in one step: the first line is for the power, the second
one for the present power as a part of the long-term level, and the third one for the levels after
the move.

* `m`, `hη`: the numbers of the metric; `η` is positive
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left after the present one
* `x`, `hx`: half the shift of the probabilities

The result is an equation and two inequalities. -/
theorem rule_steps {m : MetricPar} (hη : 0 < m.η) (ε ε₀ : ℝ) (n : ℕ) {x : ℝ}
    (hx : x = m.β * (ruleL m ε ε₀ n + ε / m.η)) :
    ruleP m ε ε₀ n + (ε + x) + x = ruleP m ε ε₀ (n + 1) ∧
      x + (m.η * (ruleP m ε ε₀ n + (ε + x)) + ε) + |1 - m.η| * x ≤ m.η * ruleL m ε ε₀ (n + 1) ∧
        x + (m.η * ruleL m ε ε₀ n + ε) + x ≤ m.η * ruleL m ε ε₀ (n + 1) := by
  have sx : shiftOf m ε (ruleL m ε ε₀ n) = 2 * x := by rw [shiftOf, hx]
  rw [ruleP_succ, ruleL_succ, sx]
  set a := ruleP m ε ε₀ n
  set e := ruleL m ε ε₀ n
  set μ := max 1 (1 / m.η) with eμ
  have y1 : m.η * (ε / m.η) = ε := mul_div_cancel₀ _ hη.ne'
  have m4 : 1 + m.η + |1 - m.η| = 2 * (m.η * μ) := by
    rcases le_total m.η 1 with h | h
    · have : μ = 1 / m.η := max_eq_right ((one_le_div hη).2 h)
      rw [this, mul_one_div_cancel hη.ne', abs_of_nonneg (sub_nonneg.2 h)]
      ring
    · have : μ = 1 := max_eq_left ((div_le_one hη).2 h)
      rw [this, abs_of_nonpos (sub_nonpos.2 h)]
      ring
  refine ⟨by ring, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_max_left (a + ε + 2 * x * μ)
      (e + 2 * x / m.η)) (le_refl (ε / m.η))) hη.le
    refine le_trans (le_of_eq ?_) h1
    linear_combination x * m4 - y1
  · have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_max_right (a + ε + 2 * x * μ)
      (e + 2 * x / m.η)) (le_refl (ε / m.η))) hη.le
    refine le_trans (le_of_eq ?_) h1
    have y2 : m.η * (2 * x / m.η) = 2 * x := mul_div_cancel₀ _ hη.ne'
    linear_combination -y1 - y2

/-- **The two bounds are nowhere above the bound of `near_rule_sharp`.**

* `m`, `hβ`, `hη`: the numbers of the metric; `β` is not negative, and `η` is positive
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left

The result is the pair of the two inequalities. -/
theorem rule_le_sharp {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) {ε ε₀ : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) : ∀ n, ruleP m ε ε₀ n ≤ sharp m ε ε₀ n ∧ ruleL m ε ε₀ n ≤ sharp m ε ε₀ n
  | 0 => by
    have b0 : sharp m ε ε₀ 0 = ε₀ := by simp [sharp]
    exact ⟨b0.ge, b0.ge⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rule_le_sharp hβ hη hε h0 n
    have hs := sharp_succ (ε₀ := ε₀) hβ hη hε n
    have hE := sharp_nonneg (m := m) hβ hη hε h0 n
    rw [ruleP_succ, ruleL_succ]
    set E := sharp m ε ε₀ n
    have c0 : 0 ≤ ε / m.η := div_nonneg hε hη.le
    have g0 : pace m = 1 + 2 * m.β * max 1 (1 / m.η) := rfl
    have p2 : (1 + 1 / m.η) * ε = ε + ε / m.η := by ring
    rw [g0, p2] at hs
    have m1 : (1 : ℝ) ≤ max 1 (1 / m.η) := le_max_left _ _
    have m2 : 1 / m.η ≤ max 1 (1 / m.η) := le_max_right _ _
    set μ := max 1 (1 / m.η)
    have x1 : shiftOf m ε (ruleL m ε ε₀ n) ≤ 2 * (m.β * (E + ε / m.η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) hβ) two_pos.le
    have x0 : 0 ≤ shiftOf m ε (ruleL m ε ε₀ n) := shift_nonneg hβ hη hε h0 n
    have x2 : shiftOf m ε (ruleL m ε ε₀ n) * μ ≤ 2 * (m.β * (E + ε / m.η)) * μ :=
      mul_le_mul_of_nonneg_right x1 (zero_le_one.trans m1)
    have x3 : shiftOf m ε (ruleL m ε ε₀ n) ≤ shiftOf m ε (ruleL m ε ε₀ n) * μ :=
      le_mul_of_one_le_right x0 m1
    have x4 : shiftOf m ε (ruleL m ε ε₀ n) / m.η ≤ shiftOf m ε (ruleL m ε ε₀ n) * μ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left m2 x0
    have x5 : 0 ≤ 2 * (m.β * ε) * μ :=
      mul_nonneg (mul_nonneg two_pos.le (mul_nonneg hβ hε)) (zero_le_one.trans m1)
    have key : E + ε + 2 * (m.β * (E + ε / m.η)) * μ + ε / m.η ≤ sharp m ε ε₀ (n + 1) := by
      linarith
    refine ⟨by linarith, ?_⟩
    rcases le_total (ruleP m ε ε₀ n + ε + shiftOf m ε (ruleL m ε ε₀ n) * μ)
      (ruleL m ε ε₀ n + shiftOf m ε (ruleL m ε ε₀ n) / m.η) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith

/-- **The bounds in closed form for `η ≥ 1`**, with `g = 1 + 2β` and at least one move left: `g^n ε₀
+ (1 + g + … + g^(n−1)) ε + (g^n + g^(n−1) − 2) ε/η` for the power, and `ε/η` more for the long-term
level.

* `m`, `hβ`, `hη`: the numbers of the metric; `β` is not negative, and `η` is at least 1
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left after the present one

The result is the pair of the two equations. -/
theorem rule_slow {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 1 ≤ m.η) {ε ε₀ : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) :
    ruleP m ε ε₀ (n + 1) = (1 + 2 * m.β) ^ (n + 1) * ε₀ +
        (∑ k ∈ range (n + 1), (1 + 2 * m.β) ^ k) * ε +
          ((1 + 2 * m.β) ^ (n + 1) + (1 + 2 * m.β) ^ n - 2) * (ε / m.η) ∧
      ruleL m ε ε₀ (n + 1) = ruleP m ε ε₀ (n + 1) + ε / m.η := by
  have η0 : 0 < m.η := zero_lt_one.trans_le hη
  have i1 : 1 / m.η ≤ 1 := (div_le_one η0).2 hη
  have c0 : 0 ≤ ε / m.η := div_nonneg hε η0.le
  have c1 : ε / m.η ≤ ε := div_le_self hε hη
  have step : ∀ k, ruleL m ε ε₀ k ≤ ruleP m ε ε₀ k + ε →
      ruleL m ε ε₀ (k + 1) = ruleP m ε ε₀ (k + 1) + ε / m.η := fun k hk => by
    have x0 := shift_nonneg hβ η0 hε h0 k
    rw [ruleL_succ, max_eq_left i1, mul_one, ← ruleP_succ, max_eq_left]
    rw [ruleP_succ]
    linarith [div_le_self x0 hη]
  have hL : ∀ k, ruleL m ε ε₀ k ≤ ruleP m ε ε₀ k + ε := by
    intro k
    induction k with
    | zero => exact le_add_of_nonneg_right hε
    | succ k ih => rw [step k ih]; exact add_le_add le_rfl c1
  refine ⟨?_, step n (hL n)⟩
  induction n with
  | zero =>
    rw [ruleP_succ]
    simp only [shiftOf, ruleP, ruleL, ruleBounds, zero_add, range_one, sum_singleton, pow_zero,
      pow_one]
    ring
  | succ n ih =>
    rw [ruleP_succ, step n (hL n), ih, sum_range_succ' _ (n + 1), shiftOf]
    simp only [pow_succ, ← sum_mul, pow_zero]
    ring

/-- **The bounds in closed form for `η ≤ 1`**, with `g = 1 + 2β/η` and at least one move left: `(1 +
η (g^n − 1)) ε₀ + (g + … + g^n) ε + η (g^(n−1) − 1) ε` for the power, and `g^n ε₀ + g^(n−1) ε + (g +
… + g^n) ε/η` for the long-term level.

* `m`, `hβ`, `hη`, `hη1`: the numbers of the metric; `β` is not negative, and `η` is positive and at
  most 1
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left after the present one

The result is the pair of the two equations. -/
theorem rule_fast {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hη1 : m.η ≤ 1) {ε ε₀ : ℝ}
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    ruleP m ε ε₀ (n + 1) = (1 + m.η * ((1 + 2 * m.β / m.η) ^ (n + 1) - 1)) * ε₀ +
        (∑ k ∈ range (n + 1), (1 + 2 * m.β / m.η) ^ (k + 1)) * ε +
          m.η * ((1 + 2 * m.β / m.η) ^ n - 1) * ε ∧
      ruleL m ε ε₀ (n + 1) = (1 + 2 * m.β / m.η) ^ (n + 1) * ε₀ + (1 + 2 * m.β / m.η) ^ n * ε +
        (∑ k ∈ range (n + 1), (1 + 2 * m.β / m.η) ^ (k + 1)) * (ε / m.η) := by
  have i1 : 1 ≤ 1 / m.η := (one_le_div hη).2 hη1
  have c0 : 0 ≤ ε / m.η := div_nonneg hε hη.le
  have c1 : ε ≤ ε / m.η := by
    rw [div_eq_mul_one_div]
    exact le_mul_of_one_le_right hε i1
  have mx : ∀ k, ruleL m ε ε₀ (k + 1) = max (ruleP m ε ε₀ k + ε) (ruleL m ε ε₀ k) +
      shiftOf m ε (ruleL m ε ε₀ k) / m.η + ε / m.η := fun k => by
    rw [ruleL_succ, max_eq_right i1, mul_one_div, max_add_add_right]
  have hP : ∀ k, ruleP m ε ε₀ (k + 1) + ε ≤ ruleL m ε ε₀ (k + 1) := by
    intro k
    have x0 := shift_nonneg hβ hη hε h0 k
    have x1 : shiftOf m ε (ruleL m ε ε₀ k) ≤ shiftOf m ε (ruleL m ε ε₀ k) / m.η := by
      rw [div_eq_mul_one_div]
      exact le_mul_of_one_le_right x0 i1
    rw [mx, ruleP_succ]
    linarith [le_max_left (ruleP m ε ε₀ k + ε) (ruleL m ε ε₀ k)]
  induction n with
  | zero =>
    constructor
    · rw [ruleP_succ]
      simp only [shiftOf, ruleP, ruleL, ruleBounds, zero_add, range_one, sum_singleton, pow_zero,
        pow_one]
      field_simp
      ring
    · rw [mx, show max (ruleP m ε ε₀ 0 + ε) (ruleL m ε ε₀ 0) = ε₀ + ε from
        max_eq_left (le_add_of_nonneg_right hε)]
      simp only [shiftOf, ruleL, ruleBounds, zero_add, range_one, sum_singleton, pow_zero, pow_one]
      ring
  | succ n ih =>
    have e1 : ruleL m ε ε₀ (n + 1 + 1) =
        (1 + 2 * m.β / m.η) * (ruleL m ε ε₀ (n + 1) + ε / m.η) := by
      rw [mx, max_eq_right (hP n), shiftOf]
      ring
    constructor
    · rw [ruleP_succ, ih.1, ih.2, sum_range_succ' _ (n + 1), shiftOf]
      simp only [pow_succ, ← sum_mul, pow_zero, one_mul]
      field_simp
      ring
    · rw [e1, ih.2, sum_range_succ' _ (n + 1)]
      simp only [pow_succ, ← sum_mul, pow_zero, one_mul]
      ring

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- The bounds in terms of counts. The count of each person differs by at most `ζ` times `ruleP`
bits, and the long-term count by at most `η` times `ruleL` bits. The probabilities of the actions
differ by at most `ruleP` bits. The proof goes by induction over the rank of the situation.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`: two hierarchies that are close to each other
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the powers at the edge differ, in bits; not negative
* `hL`: the long-term levels at the edge differ by at most `ε₀` bits, too
* `hN`, `hN'`, `hS`, `hS'`: both hierarchies meet the laws of a hierarchy
* `hξ`, `hη`, `hβ`: two exponents of the metric are positive, and `β` is not negative
* `p`, `p'`, `hc`, `hc'`: the behaviour in each hierarchy; it follows the rule of the published note
  there
* `s`: the situation

The result is the statement about the counts and the behaviour. -/
theorem both_core [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, Upto (N.par.ζ * ruleP N.par ε ε₀ (N.base.rank s)) (N.V p j s) (N'.V p' j s)) ∧
      Upto (N.par.η * ruleL N.par ε ε₀ (N.base.rank s)) (N.VL p s) (N'.VL p' s) ∧
        (N.Moves s → ∀ a ∈ N.base.menuAt s,
          Upto (ruleP N.par ε ε₀ (N.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hζ := hS.zeta
  have hA := ruleP_mono (m := N.par) hβ hη hε h0
  have hE := ruleL_mono (m := N.par) hβ hη hε h0
  have A0 := fun n => (rule_nonneg (m := N.par) hβ hη hε h0 n).1
  have E0 := fun n => (rule_nonneg (m := N.par) hβ hη hε h0 n).2
  have X0 := fun n => shift_nonneg (m := N.par) hβ hη hε h0 n
  have v1 : ∀ j s, 0 < N.V p j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s)
  have v1' : ∀ j s, 0 < N'.V p' j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμ0 : N'.base.hand s ≠ none := fun e => by
        rw [(h.hand_none s).2 e] at hμ
        cases hμ
      obtain ⟨μ', hμ'⟩ := Option.ne_none_iff_exists'.1 hμ0
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_hand hN hS hμ)).symm⟩
      have hl : ∀ s' ∈ μ.support, N.base.rank s' < m + 1 := fun s' hs' =>
        hk ▸ hN.hand s μ hμ s' hs'
      have stA : ruleP N.par ε ε₀ m + ε ≤ ruleP N.par ε ε₀ (m + 1) := by
        rw [ruleP_succ]
        linarith [X0 m]
      have stE : ruleL N.par ε ε₀ m + ε / N.par.η ≤ ruleL N.par ε ε₀ (m + 1) := by
        rw [ruleL_succ]
        refine add_le_add (le_max_of_le_right ?_) le_rfl
        exact le_add_of_nonneg_right (div_nonneg (X0 m) hη.le)
      refine ⟨fun j => ?_, ?_, fun hM => absurd hM.1 (by simp [hμ])⟩
      · rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hN' p' j hμ']
        have a1 : Upto (N.par.ζ * ruleP N.par ε ε₀ m) (Meas.expect μ (N.V p j))
            (Meas.expect μ (N'.V p' j)) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hA (Nat.lt_succ_iff.1 (hl s' hs'))) hζ.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (v1' j s).le
        refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => (v1 _ _).le)
          (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (v1' _ _).le) ?_
        have b1 : min N.par.ζ 1 * ε ≤ N.par.ζ * ε :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hε
        have b2 := mul_le_mul_of_nonneg_left stA hζ.le
        linarith
      · rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hN' p' hμ']
        have a1 : Upto (N.par.η * ruleL N.par ε ε₀ m) (Meas.expect μ (N.VL p))
            (Meas.expect μ (N'.VL p')) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).2.1).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hE (Nat.lt_succ_iff.1 (hl s' hs'))) hη.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (l1' s).le
        refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => (l1 _).le)
          (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (l1' _).le) ?_
        have b1 : min N.par.ζ 1 * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (min_le_right _ _) hε
        have b2 := mul_le_mul_of_nonneg_left stE hη.le
        rw [mul_add, mul_div_cancel₀ _ hη.ne'] at b2
        linarith
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        have hbA : ε₀ ≤ ruleP N.par ε ε₀ k := hA (Nat.zero_le k)
        have hbE : ε₀ ≤ ruleL N.par ε ε₀ k := hE (Nat.zero_le k)
        refine ⟨fun j => ?_, ?_, fun hM => absurd hM.2 (by simp [he])⟩
        · rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p' j hμ' ((h.atEdge s).trans he)]
          exact (h.edgeV j s).mono (zero_le_one.trans (hS.one_le_edge j s))
            (zero_le_one.trans (hS'.one_le_edge j s)) (mul_le_mul_of_nonneg_left hbA hζ.le)
        · rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p' hμ' ((h.atEdge s).trans he)]
          exact (hL s).mono (hS.edge_pos s).le (hS'.edge_pos s).le
            (mul_le_mul_of_nonneg_left hbE hη.le)
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          have hM' := (h.moves _).2 hM
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          have later : ∀ a ∈ N.base.menuAt (ix :: up),
              ∀ x ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
                Upto (N.par.η * ruleL N.par ε ε₀ m) (N.VL p ((⟨ix.1, x.2⟩ : Σ i, St i) :: up))
                  (N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)) := fun a ha x hx => by
            have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.act ix.1 ix.2 up hμ ht a ha x hx
            exact ((ih _ hl _ rfl).2.1).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hE (Nat.lt_succ_iff.1 hl)) hη.le)
          have way : ∀ j, ∀ y ∈ (N.base.model ix.1).ways j ix.2,
              Upto (N.par.ζ * ruleP N.par ε ε₀ m) (N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                (N'.V p' j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) := fun j y hy => by
            have hl : N.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.way ix.1 ix.2 up hμ ht j y hy
            exact ((ih _ hl _ rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hA (Nat.lt_succ_iff.1 hl)) hζ.le)
          have hQ : ∀ a ∈ N.base.menuAt (ix :: up), |N.Q p (ix :: up) a - N'.Q p' (ix :: up) a| ≤
              ruleL N.par ε ε₀ m + ε / N.par.η := fun a ha => by
            have ha' : a ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ ha
            rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.par, levelL_upto hη
              (expect_pos (hS.move _ _ ht a ha) fun _ => l1 _)
              (expect_pos (hS'.move _ _ ht' a ha') fun _ => l1' _), mul_add,
              mul_div_cancel₀ _ hη.ne']
            exact Upto.trans (expect_upto (hS.move _ _ ht a ha).1 fun x hx => later a ha x hx)
              (h.land ix.1 ix.2 ht a ha (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up))
                fun x' => (l1' _).le)
          obtain ⟨τ, hτ, hr⟩ := soft_shift (hN.menu _ hμ he) hβ hQ
          set x := N.par.β * (ruleL N.par ε ε₀ m + ε / N.par.η) with ex
          obtain ⟨n1, n2, n3⟩ := rule_steps (m := N.par) hη ε ε₀ m ex
          have hr' : ∀ a ∈ N.base.menuAt (ix :: up),
              Upto x (p' (ix :: up) a) ((2 : ℝ) ^ τ * p (ix :: up) a) := fun a ha => by
            rw [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt, h.par]
            exact hr a ha
          have x0 : 0 ≤ x := (abs_nonneg _).trans hτ
          have hV := fun j => V_step h hN hN' hS hS' hp hp' hM hτ (A0 m) hε hr' j (way j)
          have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
          have one : ∀ c : ℝ, 0 ≤ c → ∀ X : ℝ, 0 ≤ X →
              Upto (c * x) ((2 : ℝ) ^ (c * τ) * X) X := fun c hc X hX => by
            have q := (upto_two_rpow (a := c * τ) (b := 0) (e := c * x) (by
              rw [sub_zero, abs_mul, abs_of_nonneg hc]
              exact mul_le_mul_of_nonneg_left hτ hc)).mul (upto_self le_rfl hX) (u0 _).le
                (u0 _).le hX hX
            rwa [Real.rpow_zero, one_mul, add_zero] at q
          have hP : |N'.P p' (ix :: up) - (τ + N.P p (ix :: up))| ≤
              ruleP N.par ε ε₀ m + (ε + x) := by
            rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans, ← levelP_add hξ.ne' hS.humans]
            refine (levelP_upto hξ hS.humans hS.humans (d := 0) (fun j => ?_) fun j => ?_).trans_eq
              (zero_add _)
            · have e1 : τ + levelI N.par.ζ (N.V p j (ix :: up)) =
                  levelI N.par.ζ ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up)) := by
                rw [levelI, levelI, Real.logb_mul (u0 _).ne' (v1 _ _).ne',
                  Real.logb_rpow two_pos (by norm_num)]
                field_simp
              rw [e1]
              exact (levelI_upto hζ (v1' _ _) (mul_pos (u0 _) (v1 _ _))).2 (hV j)
            · exact upto_self (mul_zero _).ge (hS.humans j).le
          refine ⟨fun j => ?_, ?_, fun _ a ha => ?_⟩
          · refine ((hV j).trans (one _ hζ.le _ (v1 _ _).le)).symm.mono (v1 _ _).le (v1' _ _).le ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left n1.le hζ.le
          · exact (VL_step h hN hN' hS hS' hη hp hp' hM hτ hr' hP later n2 n3).symm
          · have p0 := (hp _ hM).1 a
            have p0' := (hp' _ hM).1 a
            have q := (hr' a ha).trans (by
              have := one 1 zero_le_one _ p0
              rwa [one_mul, one_mul] at this)
            refine q.symm.mono p0 p0' ?_
            have := A0 m
            linarith

/-- **If the robot follows the rule in each of two hierarchies that are close to each other, the
power differs by at most `ruleP` bits, and the long-term level by at most `ruleL` bits**, in a
situation of rank `n`, that is, with at most `n` moves left.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`: two hierarchies that are close to each other
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the powers at the edge differ, in bits; not negative
* `hL`: the long-term levels at the edge differ by at most `ε₀` bits, too
* `hN`, `hN'`, `hS`, `hS'`: both hierarchies meet the laws of a hierarchy
* `hξ`, `hη`, `hβ`: two exponents of the metric are positive, and `β` is not negative
* `p`, `p'`, `hc`, `hc'`: the behaviour in each hierarchy; it follows the rule of the published note
  there
* `s`: the situation

The result: the bound for the power of each person, for the power of all, for the long-term level,
and for the probabilities of the actions. -/
theorem near_both [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ruleP N.par ε ε₀ (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ ruleP N.par ε ε₀ (N.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ ruleL N.par ε ε₀ (N.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (ruleP N.par ε ε₀ (N.base.rank s)) (p s a) (p' s a)) := by
  obtain ⟨h1, h2, h3⟩ := both_core h hL hN hN' hS hS' hξ hη hβ hε h0 hc hc' s
  have hp := consistent_laws hN hc
  have hp' := consistent_laws hN' hc'
  have hI : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      ruleP N.par ε ε₀ (N.base.rank s) := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' hp' j s))).2 (h1 j)
  refine ⟨hI, ?_, ?_, h3⟩
  · rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
    exact (levelP_upto hξ hS.humans hS.humans (d := 0) hI fun j =>
      upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
  · rw [L_eq, L_eq, h.par]
    exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s) (OpenHier.VL_pos hN' hS' hp' s)).2 h2

end Rough
end SafeAgents
