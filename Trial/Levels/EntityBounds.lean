import Trial.Levels.EntityValue
import Mathlib.Probability.Moments.SubGaussian

/-!
# A player that stands for many humans: the mean power in place of the right value

Plan task 6.6 (trial, for review). `oneValue ξ m` is the value of power that is right for the player
that stands for all humans of `m` (`EntityValue.lean`). What is the error if the player gets the
mean of their powers? In the following, all powers lie between `a` and `a + Δ`.

* `oneValue_mem`: the right value lies between `a` and `a + Δ`.
* **`oneValue_le_meanPower`**, `oneValue_lt_meanPower`: the mean is never too low, and it is too
  high unless all powers are the same.
* **`meanPower_sub_le`**: it is too high by at most `meanGap ξ Δ = (y − 1 − ln y)/(ξ ln 2)`, where
  `y = u/(1 − e^(−u))` and `u = ξ Δ ln 2`; `meanGap_attained`: two players attain this.
* `meanPower_sub_le_sq`: so by at most `ξ (ln 2) Δ²/8`, the bound for small spreads (Hoeffding's
  lemma).
* `two_humans`, `meanPower_sub_unbounded`: for two humans with the powers `0` and `Δ` the right
  value is below `1/ξ`, and the mean is `Δ/2`: no bound works for all spreads.

The smallest power, and the errors over whole lives, are in `EntityLeast.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `meanPower`, `meanGap`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Pool

namespace Entity

variable {ξ : ℝ} {m : Population ℝ}

/-! ### The mean and the shifted sums -/

/-- **The mean power of the humans of `m`**, each counted once.

* `m`: the pairs (number of humans, power)

The result is a power in bits. -/
noncomputable def meanPower (m : Population ℝ) : ℝ := (m.map fun q => q.1 * q.2).sum / number m

/-- the sum of the differences from a number.

* `hm`: `Pool.Peopled m`
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `c`: the number

The result is the equation. -/
theorem sum_sub (hm : Peopled m) (c : ℝ) :
    (m.map fun q => q.1 * (q.2 - c)).sum = number m * (meanPower m - c) := by
  have h1 : (fun q : ℝ × ℝ => q.1 * (q.2 - c)) = fun q => q.1 * q.2 + q.1 * -c :=
    funext fun q => by ring
  rw [h1, Multiset.sum_map_add, Multiset.sum_map_mul_right, mul_sub, meanPower,
    mul_div_cancel₀ _ (number_pos hm).ne', number]
  ring

/-- the sum of the powerlessnesses of the differences from a number.

* `hξ`, `hm`: `ξ ≠ 0`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `c`: the number

The result is the equation. -/
theorem sum_lowOf_sub (hξ : ξ ≠ 0) (hm : Peopled m) (c : ℝ) :
    (m.map fun q => q.1 * lowOf ξ (q.2 - c)).sum = number m * lowOf ξ (oneValue ξ m - c) := by
  have h1 : (fun q : ℝ × ℝ => q.1 * lowOf ξ (q.2 - c)) =
      fun q => q.1 * lowOf ξ q.2 * lowOf ξ (-c) :=
    funext fun q => by rw [sub_eq_add_neg, lowOf_add, mul_assoc]
  rw [h1, Multiset.sum_map_mul_right, sub_eq_add_neg, lowOf_add, ← mul_assoc,
    number_mul_lowOf hξ hm]
  rfl

/-- powerlessness as an exponential.

* `x`: a number
* `ξ`: the exponent, `x`: the power

The result is `2^(−ξ x) = e^(−ξ (ln 2) x)`. -/
theorem lowOf_eq_exp (ξ x : ℝ) : lowOf ξ x = Real.exp (-(ξ * Real.log 2 * x)) := by
  rw [lowOf, Real.rpow_def_of_pos two_pos]
  congr 1
  ring

/-- the power of a powerlessness, with the natural logarithm.

* `v`: a number
* `ξ`: the exponent, `v`: the powerlessness

The result is `−(1/ξ) log₂ v = −ln v/(ξ ln 2)`. -/
theorem levelL_eq_log (ξ v : ℝ) : levelL ξ v = -(Real.log v / (ξ * Real.log 2)) := by
  rw [levelL, Real.logb, one_div, neg_mul, inv_mul_eq_div, div_div, mul_comm (Real.log 2)]

/-- a bound from above for the one value.

* `hξ`, `hm`: `0 < ξ`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `c`, `v`: a number that is subtracted from all powers, and the bound (implicit)
* `h`: the mean powerlessness, after the subtraction, is at least that of `v`

The result is `oneValue ξ m ≤ v`. -/
theorem oneValue_le_of (hξ : 0 < ξ) (hm : Peopled m) {c v : ℝ}
    (h : number m * lowOf ξ (v - c) ≤ (m.map fun q => q.1 * lowOf ξ (q.2 - c)).sum) :
    oneValue ξ m ≤ v := by
  rw [sum_lowOf_sub hξ.ne' hm] at h
  have := (lowOf_le hξ).1 (le_of_mul_le_mul_left h (number_pos hm))
  linarith

/-- a bound from below for the one value.

* `hξ`, `hm`: `0 < ξ`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `c`, `v`: a number that is subtracted from all powers, and the bound (implicit)
* `h`: the mean powerlessness, after the subtraction, is at most that of `v`

The result is `v ≤ oneValue ξ m`. -/
theorem le_oneValue_of (hξ : 0 < ξ) (hm : Peopled m) {c v : ℝ}
    (h : (m.map fun q => q.1 * lowOf ξ (q.2 - c)).sum ≤ number m * lowOf ξ (v - c)) :
    v ≤ oneValue ξ m := by
  rw [sum_lowOf_sub hξ.ne' hm] at h
  have := (lowOf_le hξ).1 (le_of_mul_le_mul_left h (number_pos hm))
  linarith

/-- the right value and the mean lie between the smallest and the largest power.

* `hξ`, `hm`, `h`: `0 < ξ`; `Pool.Peopled m`; `∀ q ∈ m, a ≤ q.2 ∧ q.2 ≤ b`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `a`, `b`: two numbers (implicit), `h`: all powers lie between them

The result is the conjunction of the two bounds for `oneValue ξ m` and the two for `meanPower m`. -/
theorem oneValue_mem (hξ : 0 < ξ) (hm : Peopled m) {a b : ℝ} (h : ∀ q ∈ m, a ≤ q.2 ∧ q.2 ≤ b) :
    (a ≤ oneValue ξ m ∧ oneValue ξ m ≤ b) ∧ a ≤ meanPower m ∧ meanPower m ≤ b := by
  have hN := number_pos hm
  have e : number m = (m.map fun q => q.1 * lowOf ξ 0).sum := by
    simp only [lowOf_zero, mul_one]
    rfl
  refine ⟨⟨le_oneValue_of hξ hm (c := a) ?_, oneValue_le_of hξ hm (c := b) ?_⟩, ?_, ?_⟩
  · rw [sub_self, lowOf_zero, mul_one, e]
    exact Multiset.sum_map_le_sum_map _ _ fun q hq =>
      mul_le_mul_of_nonneg_left ((lowOf_le hξ).2 (sub_nonneg.2 (h q hq).1)) (hm.pos q hq).le
  · rw [sub_self, lowOf_zero, mul_one, e]
    exact Multiset.sum_map_le_sum_map _ _ fun q hq =>
      mul_le_mul_of_nonneg_left ((lowOf_le hξ).2 (sub_nonpos.2 (h q hq).2)) (hm.pos q hq).le
  · have h1 : 0 ≤ (m.map fun q => q.1 * (q.2 - a)).sum := Multiset.sum_nonneg fun y hy => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
      exact mul_nonneg (hm.pos q hq).le (sub_nonneg.2 (h q hq).1)
    rw [sum_sub hm] at h1
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 hN)
  · have h1 : (m.map fun q => q.1 * (q.2 - b)).sum ≤ (m.map fun _ => (0 : ℝ)).sum :=
      Multiset.sum_map_le_sum_map _ _ fun q hq =>
        mul_nonpos_of_nonneg_of_nonpos (hm.pos q hq).le (sub_nonpos.2 (h q hq).2)
    rw [sum_sub hm, Multiset.sum_map_zero] at h1
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h1 hN)

/-! ### The mean is too high -/

/-- **The mean is never too low.**

* `hξ`, `hm`: `0 < ξ`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is `oneValue ξ m ≤ meanPower m`. -/
theorem oneValue_le_meanPower (hξ : 0 < ξ) (hm : Peopled m) : oneValue ξ m ≤ meanPower m := by
  refine oneValue_le_of hξ hm (c := meanPower m) ?_
  have h1 : (m.map fun q => q.1 * (1 + -(ξ * Real.log 2) * (q.2 - meanPower m))).sum =
      number m := by
    have : (fun q : ℝ × ℝ => q.1 * (1 + -(ξ * Real.log 2) * (q.2 - meanPower m))) =
        fun q => q.1 + -(ξ * Real.log 2) * (q.1 * (q.2 - meanPower m)) := funext fun q => by ring
    rw [this, Multiset.sum_map_add, Multiset.sum_map_mul_left, sum_sub hm, sub_self, mul_zero,
      mul_zero, add_zero]
    rfl
  rw [sub_self, lowOf_zero, mul_one]
  nth_rewrite 1 [← h1]
  refine Multiset.sum_map_le_sum_map _ _ fun q hq => mul_le_mul_of_nonneg_left ?_ (hm.pos q hq).le
  rw [lowOf_eq_exp]
  have := Real.add_one_le_exp (-(ξ * Real.log 2 * (q.2 - meanPower m)))
  linarith

/-- **The mean is too high unless all powers are the same.**

* `hξ`, `hm`: `0 < ξ`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `h`: somebody's power is not the mean

The result is `oneValue ξ m < meanPower m`. -/
theorem oneValue_lt_meanPower (hξ : 0 < ξ) (hm : Peopled m) (h : ∃ q ∈ m, q.2 ≠ meanPower m) :
    oneValue ξ m < meanPower m := by
  have h1 : (m.map fun q => q.1 * (1 + -(ξ * Real.log 2) * (q.2 - meanPower m))).sum =
      number m := by
    have : (fun q : ℝ × ℝ => q.1 * (1 + -(ξ * Real.log 2) * (q.2 - meanPower m))) =
        fun q => q.1 + -(ξ * Real.log 2) * (q.1 * (q.2 - meanPower m)) := funext fun q => by ring
    rw [this, Multiset.sum_map_add, Multiset.sum_map_mul_left, sum_sub hm, sub_self, mul_zero,
      mul_zero, add_zero]
    rfl
  have h2 : number m < number m * lowOf ξ (oneValue ξ m - meanPower m) := by
    rw [← sum_lowOf_sub hξ.ne' hm]
    nth_rewrite 1 [← h1]
    refine Multiset.sum_lt_sum (fun q hq => mul_le_mul_of_nonneg_left ?_ (hm.pos q hq).le) ?_
    · rw [lowOf_eq_exp]
      have := Real.add_one_le_exp (-(ξ * Real.log 2 * (q.2 - meanPower m)))
      linarith
    · obtain ⟨q, hq, hne⟩ := h
      refine ⟨q, hq, mul_lt_mul_of_pos_left ?_ (hm.pos q hq)⟩
      rw [lowOf_eq_exp]
      have := Real.add_one_lt_exp (x := -(ξ * Real.log 2 * (q.2 - meanPower m)))
        (neg_ne_zero.2 (mul_ne_zero (mul_pos hξ (Real.log_pos one_lt_two)).ne' (sub_ne_zero.2 hne)))
      linarith
  have h3 : lowOf ξ 0 < lowOf ξ (oneValue ξ m - meanPower m) := by
    rw [lowOf_zero]
    exact (lt_mul_iff_one_lt_right (number_pos hm)).1 h2
  exact sub_neg.1 ((lowOf_lt_iff hξ).1 h3)

/-- **The largest error of the mean** for powers that differ by at most `Δ`:
`(y − 1 − ln y)/(ξ ln 2)` with `y = u/(1 − e^(−u))` and `u = ξ Δ ln 2`.

* `ξ`: the exponent over the humans
* `Δ`: the spread, a positive number

The result is a power in bits. -/
noncomputable def meanGap (ξ Δ : ℝ) : ℝ :=
  (ξ * Real.log 2 * Δ / (1 - lowOf ξ Δ) - 1 - Real.log (ξ * Real.log 2 * Δ / (1 - lowOf ξ Δ))) /
    (ξ * Real.log 2)

/-- the error of the mean is largest if every human has one of the two extreme powers.

* `hξ`, `hm`, `hΔ`: `0 < ξ`; `Pool.Peopled m`; `0 < Δ`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `a`, `Δ`: the smallest power and the spread (implicit), `hΔ`: the spread is positive
* `h`: all powers lie between `a` and `a + Δ`

The result: the share `p` of the humans at the top that gives the same mean lies between 0 and 1,
and the error is at most `(p u + ln (1 − p (1 − e^(−u))))/(ξ ln 2)`, with `u = ξ Δ ln 2`. -/
theorem meanPower_sub_le_two (hξ : 0 < ξ) (hm : Peopled m) {a Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ q ∈ m, a ≤ q.2 ∧ q.2 ≤ a + Δ) :
    (0 ≤ (meanPower m - a) / Δ ∧ (meanPower m - a) / Δ ≤ 1) ∧
      0 < 1 - (meanPower m - a) / Δ * (1 - lowOf ξ Δ) ∧
      meanPower m - oneValue ξ m ≤ ((meanPower m - a) / Δ * (ξ * Real.log 2 * Δ) +
        Real.log (1 - (meanPower m - a) / Δ * (1 - lowOf ξ Δ))) / (ξ * Real.log 2) := by
  have hk : 0 < ξ * Real.log 2 := mul_pos hξ (Real.log_pos one_lt_two)
  obtain ⟨p, hp⟩ : ∃ p, p = (meanPower m - a) / Δ := ⟨_, rfl⟩
  obtain ⟨-, h1, h2⟩ := oneValue_mem hξ hm h
  have hp0 : 0 ≤ p := hp ▸ div_nonneg (sub_nonneg.2 h1) hΔ.le
  have hp1 : p ≤ 1 := hp ▸ (div_le_one hΔ).2 (by linarith)
  have hl := lowOf_pos ξ Δ
  have hl1 : lowOf ξ Δ < 1 := by rw [← lowOf_zero ξ]; exact (lowOf_lt_iff hξ).2 hΔ
  have hv : 0 < 1 - p * (1 - lowOf ξ Δ) := by nlinarith
  rw [← hp]
  refine ⟨⟨hp0, hp1⟩, hv, ?_⟩
  have key : lowOf ξ (oneValue ξ m - a) ≤ 1 - p * (1 - lowOf ξ Δ) := by
    refine le_of_mul_le_mul_left ?_ (number_pos hm)
    rw [← sum_lowOf_sub hξ.ne' hm]
    have e : (m.map fun q => q.1 * (1 + -((1 - lowOf ξ Δ) / Δ) * (q.2 - a))).sum =
        number m * (1 - p * (1 - lowOf ξ Δ)) := by
      have : (fun q : ℝ × ℝ => q.1 * (1 + -((1 - lowOf ξ Δ) / Δ) * (q.2 - a))) =
          fun q => q.1 + -((1 - lowOf ξ Δ) / Δ) * (q.1 * (q.2 - a)) := funext fun q => by ring
      rw [this, Multiset.sum_map_add, Multiset.sum_map_mul_left, sum_sub hm, hp]
      show number m + _ = _
      ring
    rw [← e]
    refine Multiset.sum_map_le_sum_map _ _ fun q hq =>
      mul_le_mul_of_nonneg_left ?_ (hm.pos q hq).le
    obtain ⟨h3, h4⟩ := h q hq
    have h5 := convexOn_exp.2 (Set.mem_univ (-(ξ * Real.log 2 * Δ))) (Set.mem_univ (0 : ℝ))
      (div_nonneg (sub_nonneg.2 h3) hΔ.le)
      (sub_nonneg.2 ((div_le_one hΔ).2 (show q.2 - a ≤ Δ by linarith))) (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Real.exp_zero,
      mul_one, ← lowOf_eq_exp] at h5
    rw [lowOf_eq_exp ξ (q.2 - a), show -(ξ * Real.log 2 * (q.2 - a)) =
      (q.2 - a) / Δ * -(ξ * Real.log 2 * Δ) by field_simp]
    calc _ ≤ _ := h5
      _ = _ := by ring
  have h6 : levelL ξ (1 - p * (1 - lowOf ξ Δ)) ≤ oneValue ξ m - a := by
    rw [← levelL_lowOf hξ.ne' (oneValue ξ m - a)]
    exact (levelL_le_iff hξ hv (lowOf_pos _ _)).2 key
  rw [levelL_eq_log] at h6
  have h7 : p * (ξ * Real.log 2 * Δ) / (ξ * Real.log 2) = meanPower m - a := by
    rw [hp]
    field_simp
  rw [add_div, h7]
  linarith

/-- **The mean is too high by at most `meanGap ξ Δ`.**

* `hξ`, `hm`, `hΔ`: `0 < ξ`; `Pool.Peopled m`; `0 < Δ`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `a`, `Δ`: the smallest power and the spread (implicit), `hΔ`: the spread is positive
* `h`: all powers lie between `a` and `a + Δ`

The result is `meanPower m − oneValue ξ m ≤ meanGap ξ Δ`. -/
theorem meanPower_sub_le (hξ : 0 < ξ) (hm : Peopled m) {a Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ q ∈ m, a ≤ q.2 ∧ q.2 ≤ a + Δ) : meanPower m - oneValue ξ m ≤ meanGap ξ Δ := by
  have hk : 0 < ξ * Real.log 2 := mul_pos hξ (Real.log_pos one_lt_two)
  have hl1 : lowOf ξ Δ < 1 := by rw [← lowOf_zero ξ]; exact (lowOf_lt_iff hξ).2 hΔ
  obtain ⟨-, hv, h1⟩ := meanPower_sub_le_two hξ hm hΔ h
  refine h1.trans (div_le_div_of_nonneg_right ?_ hk.le)
  obtain ⟨p, hp⟩ : ∃ p, p = (meanPower m - a) / Δ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ξ * Real.log 2 * Δ := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ mul_pos hk hΔ
  have hw : 0 < 1 - lowOf ξ Δ := sub_pos.2 hl1
  rw [← hp] at hv ⊢
  rw [← hu]
  -- the tangent of the logarithm at `(1 − e^(−u))/u`
  have h2 := Real.log_le_sub_one_of_pos (mul_pos hv (div_pos hu0 hw))
  rw [Real.log_mul hv.ne' (div_pos hu0 hw).ne'] at h2
  have h3 : (1 - p * (1 - lowOf ξ Δ)) * (u / (1 - lowOf ξ Δ)) = u / (1 - lowOf ξ Δ) - p * u := by
    field_simp
  rw [h3] at h2
  linarith

/-- the number, the mean and the one value of two players who stand for one human together.

* `hξ`, `h0`, `h1`: `0 < ξ`; `0 < p`; `p < 1`
* `ξ`: the exponent (implicit), `hξ`: positive
* `p`: the share of the second player (implicit), `h0`, `h1`: `0 < p < 1`
* `x`, `y`: the two powers

The result is the triple of facts. -/
theorem two_players (hξ : 0 < ξ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (x y : ℝ) :
    Peopled ((1 - p, x) ::ₘ {(p, y)}) ∧ meanPower ((1 - p, x) ::ₘ {(p, y)}) = x + p * (y - x) ∧
      oneValue ξ ((1 - p, x) ::ₘ {(p, y)}) = x + levelL ξ (1 - p * (1 - lowOf ξ (y - x))) := by
  have hm : Peopled ((1 - p, x) ::ₘ {(p, y)}) :=
    peopled_cons (sub_pos.2 h1) x (posNumbers_cons.2 ⟨h0, posNumbers_zero⟩)
  have hN : number ((1 - p, x) ::ₘ {(p, y)}) = 1 := by
    rw [number_cons, number, Multiset.map_singleton, Multiset.sum_singleton]
    ring
  have hl1 := lowOf_pos ξ (y - x)
  refine ⟨hm, ?_, ?_⟩
  · rw [meanPower, hN, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    ring
  · have h2 : 0 < 1 - p * (1 - lowOf ξ (y - x)) := by nlinarith
    refine ((eq_oneValue_iff hξ.ne' hm _).1 ?_).symm
    rw [hN, aggLow_cons, aggLow_singleton, lowOf_add, lowOf_levelL hξ.ne' h2, one_mul]
    show _ = (1 - p) * lowOf ξ x + p * lowOf ξ y
    rw [show y = x + (y - x) by ring, lowOf_add, add_sub_cancel_left]
    ring

/-- **The bound `meanGap ξ Δ` is attained**: by two players with the powers `a` and `a + Δ`.

* `hξ`, `hΔ`: `0 < ξ`; `0 < Δ`
* `ξ`: the exponent (implicit), `hξ`: positive
* `a`: the smaller power
* `Δ`: the spread (implicit), `hΔ`: positive

The result is a share `p` of the humans at the top for which the error of the mean is the bound. -/
theorem meanGap_attained (hξ : 0 < ξ) (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) : ∃ p, 0 < p ∧ p < 1 ∧
    meanPower ((1 - p, a) ::ₘ {(p, a + Δ)}) - oneValue ξ ((1 - p, a) ::ₘ {(p, a + Δ)}) =
      meanGap ξ Δ := by
  have hk : 0 < ξ * Real.log 2 := mul_pos hξ (Real.log_pos one_lt_two)
  have hl1 : lowOf ξ Δ < 1 := by rw [← lowOf_zero ξ]; exact (lowOf_lt_iff hξ).2 hΔ
  have hl := lowOf_eq_exp ξ Δ
  obtain ⟨u, hu⟩ : ∃ u, u = ξ * Real.log 2 * Δ := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ mul_pos hk hΔ
  have hw : 0 < 1 - lowOf ξ Δ := sub_pos.2 hl1
  -- `1 − e^(−u) < u` and `u < e^u − 1`
  have k1 : 1 - lowOf ξ Δ < u := by
    have := Real.add_one_lt_exp (neg_ne_zero.2 hu0.ne')
    rw [hl, ← hu]
    linarith
  have k2 : u * lowOf ξ Δ < 1 - lowOf ξ Δ := by
    have h1 := Real.add_one_lt_exp hu0.ne'
    have h2 : lowOf ξ Δ * Real.exp u = 1 := by
      rw [hl, ← hu, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [lowOf_pos ξ Δ]
  obtain ⟨p, hp⟩ : ∃ p, p = 1 / (1 - lowOf ξ Δ) - 1 / u := ⟨_, rfl⟩
  have hp0 : 0 < p := hp ▸ sub_pos.2 (one_div_lt_one_div_of_lt hw k1)
  have hp1 : p < 1 := by
    rw [hp, div_sub_div _ _ hw.ne' hu0.ne', div_lt_one (mul_pos hw hu0)]
    linarith
  refine ⟨p, hp0, hp1, ?_⟩
  obtain ⟨-, h1, h2⟩ := two_players hξ hp0 hp1 a (a + Δ)
  rw [h1, h2, add_sub_cancel_left, levelL_eq_log, meanGap, ← hu]
  have e1 : 1 - p * (1 - lowOf ξ Δ) = (u / (1 - lowOf ξ Δ))⁻¹ := by
    rw [hp]
    field_simp
    ring
  have e2 : p * Δ = (u / (1 - lowOf ξ Δ) - 1) / (ξ * Real.log 2) := by
    rw [hp, hu]
    field_simp
  rw [e1, Real.log_inv, sub_div, ← e2]
  ring

/-! ### Small and large spreads -/

/-- Hoeffding's lemma for a coin.

* `h0`, `h1`: `0 ≤ p`; `p ≤ 1`
* `p`: the chance of the outcome 1 (implicit), `h0`, `h1`: between 0 and 1
* `u`: a number

The result is `1 − p (1 − e^(−u)) ≤ e^(−p u + u²/8)`. -/
theorem coin_exp_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : ℝ) :
    1 - p * (1 - Real.exp (-u)) ≤ Real.exp (-(p * u) + u ^ 2 / 8) := by
  open MeasureTheory in
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = ENNReal.ofReal (1 - p) • Measure.dirac 0 +
    ENNReal.ofReal p • Measure.dirac 1 := ⟨_, rfl⟩
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = (1 - p) * f 0 + p * f 1 := fun f => by
    rw [hμ, MeasureTheory.integral_add_measure
      ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    rw [hμ, add_apply, smul_apply, smul_apply, MeasureTheory.measure_univ,
      MeasureTheory.measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 h1) h0,
      sub_add_cancel, ENNReal.ofReal_one]⟩
  have hmem : ∀ᵐ x ∂μ, id x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hμ, MeasureTheory.ae_add_measure_iff]
    exact ⟨MeasureTheory.Measure.ae_smul_measure
        ((MeasureTheory.ae_dirac_iff (measurableSet_Icc)).2 (by simp)) _,
      MeasureTheory.Measure.ae_smul_measure
        ((MeasureTheory.ae_dirac_iff (measurableSet_Icc)).2 (by simp)) _⟩
  have h2 := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc aemeasurable_id hmem).mgf_le (-u)
  rw [ProbabilityTheory.mgf, hint, hint] at h2
  simp only [id, mul_zero, mul_one, zero_add, zero_sub, sub_zero] at h2
  have h3 : Real.exp (-u * -p) = Real.exp (p * u) := by congr 1; ring
  have h4 : Real.exp (-u * (1 - p)) = Real.exp (p * u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : (((‖(1 : ℝ)‖₊ / 2) ^ 2 : NNReal) : ℝ) * (-u) ^ 2 / 2 = u ^ 2 / 8 := by
    push_cast
    rw [norm_one]
    ring
  rw [h3, h4, h5] at h2
  rw [Real.exp_add, Real.exp_neg (p * u)]
  have h6 := Real.exp_pos (p * u)
  rw [inv_mul_eq_div, le_div_iff₀ h6]
  linarith

/-- **For small spreads the error of the mean is of second order**: at most `ξ (ln 2) Δ²/8`.

* `hξ`, `hm`, `hΔ`: `0 < ξ`; `Pool.Peopled m`; `0 < Δ`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `a`, `Δ`: the smallest power and the spread (implicit), `hΔ`: the spread is positive
* `h`: all powers lie between `a` and `a + Δ`

The result is the inequality. -/
theorem meanPower_sub_le_sq (hξ : 0 < ξ) (hm : Peopled m) {a Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ q ∈ m, a ≤ q.2 ∧ q.2 ≤ a + Δ) :
    meanPower m - oneValue ξ m ≤ ξ * Real.log 2 * Δ ^ 2 / 8 := by
  have hk : 0 < ξ * Real.log 2 := mul_pos hξ (Real.log_pos one_lt_two)
  obtain ⟨⟨h0, h1⟩, hv, h2⟩ := meanPower_sub_le_two hξ hm hΔ h
  refine h2.trans ((div_le_iff₀ hk).2 ?_)
  have h3 := (Real.log_le_iff_le_exp (hv)).2
    ((congrArg (fun l => 1 - (meanPower m - a) / Δ * (1 - l)) (lowOf_eq_exp ξ Δ)).trans_le
      (coin_exp_le h0 h1 (ξ * Real.log 2 * Δ)))
  linarith

/-- **Two humans, one with the power `x`, one with the power `x + Δ`.**

* `hξ`: `0 < ξ`
* `ξ`: the exponent (implicit), `hξ`: positive
* `x`, `Δ`: the smaller power and the difference

The result: the right value is `x + 1/ξ − (1/ξ) log₂ (1 + 2^(−ξ Δ))`, which is below `x + 1/ξ`; the
mean is `x + Δ/2`. -/
theorem two_humans (hξ : 0 < ξ) (x Δ : ℝ) :
    Peopled ((1, x) ::ₘ {((1 : ℝ), x + Δ)}) ∧ meanPower ((1, x) ::ₘ {(1, x + Δ)}) = x + Δ / 2 ∧
      oneValue ξ ((1, x) ::ₘ {(1, x + Δ)}) = x + 1 / ξ + levelL ξ (1 + lowOf ξ Δ) ∧
      oneValue ξ ((1, x) ::ₘ {(1, x + Δ)}) < x + 1 / ξ := by
  have hm : Peopled ((1, x) ::ₘ {((1 : ℝ), x + Δ)}) :=
    peopled_cons one_pos x (posNumbers_cons.2 ⟨one_pos, posNumbers_zero⟩)
  have hN : number ((1, x) ::ₘ {((1 : ℝ), x + Δ)}) = 2 := by
    rw [number_cons, number, Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  have h1 : 0 < 1 + lowOf ξ Δ := add_pos one_pos (lowOf_pos _ _)
  have h2 : lowOf ξ (1 / ξ) = 1 / 2 := by
    rw [lowOf, mul_one_div_cancel hξ.ne', Real.rpow_neg_one, one_div]
  have h3 : oneValue ξ ((1, x) ::ₘ {(1, x + Δ)}) = x + 1 / ξ + levelL ξ (1 + lowOf ξ Δ) := by
    refine ((eq_oneValue_iff hξ.ne' hm _).1 ?_).symm
    rw [hN, aggLow_cons, aggLow_singleton, lowOf_add, lowOf_add, lowOf_levelL hξ.ne' h1, h2]
    show _ = 1 * lowOf ξ x + 1 * lowOf ξ (x + Δ)
    rw [lowOf_add]
    ring
  refine ⟨hm, ?_, h3, ?_⟩
  · rw [meanPower, hN, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    ring
  · have h4 : levelL ξ (1 + lowOf ξ Δ) < levelL ξ 1 :=
      (levelL_lt_iff hξ h1 one_pos).2 (lt_add_of_pos_right _ (lowOf_pos _ _))
    rw [levelL_eq_log ξ 1, Real.log_one, zero_div, neg_zero] at h4
    rw [h3]
    linarith

/-- **The error of the mean has no bound that does not depend on the spread.**

* `hξ`: `0 < ξ`
* `ξ`: the exponent (implicit), `hξ`: positive
* `B`: a number

The result is a population of two humans for which the mean is too high by more than `B`. -/
theorem meanPower_sub_unbounded (hξ : 0 < ξ) (B : ℝ) :
    ∃ m : Population ℝ, Peopled m ∧ B < meanPower m - oneValue ξ m := by
  obtain ⟨hm, h1, -, h2⟩ := two_humans hξ 0 (2 * (B + 1 / ξ))
  exact ⟨_, hm, by rw [h1]; linarith⟩

end Entity

end SafeAgents
