import Trial.Rules.RoughFewActions
import Trial.Rules.RoughCapThreeExponentLimit
import Trial.Rules.RoughMenuGeneralLeast

/-!
# Few actions: an error grows in one step by at most about half the logarithm of their number

If the robot may have any number of actions, an error in the counts of the actions can grow by the
factor `2 s − 1` in one step, where `s = β/η` is the exponent of the tilted mean. This has no bound
if `η` is small. `Trial/Rules/RoughFewActions.lean` has the exact factor `sharpMenuConstant K s`
for a robot with at most `K ≥ 2` actions. This file says how large it is, with `a = ln (K − 1)`:

* **`sharpMenuConstant_le_log`**: it is at most `6/5 + a/2`, for every exponent. So a large ratio
  `β/η` does little harm if the robot has few actions. For two actions the error grows by less than
  a fifth in each step.
* `le_sharpMenuConstant_log`: it is at least `s a/(2 (s − 1) + a)`, which tends to `a/2` for large
  exponents. So the logarithm is needed.
* **`evenBoundsAtMost_log`**: whole plays. If all moves of a situation take equally long and the
  robot has at most `K` actions, the error of the long-term level grows with each move by at most
  the greater one of the factors `1 + 2β` and `6/5 + a/2`, whatever `η` is.
* `leastInf_eq_selfPace_of_log_le`: if `6/5 + a/2 ≤ 1 + 2β`, the least bounds are `(1 + 2β)^n ε₀`,
  again whatever `η < β` is.

**The proof.** In `excess (K − 1) s t` the two shares differ by at most a quarter of `−ln t`
(`share_sub_le`). This gives the part `a/4`. What is left is an excess for two actions with another
exponent, and for two actions the factor is at most `yStar/2 < 6/5`
(`sharpMenuConstant_two_le_yStar_half_all`).
-/

namespace SafeAgents.Rough.FewActions

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.ExactSupremum SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize

/-- **How far two shares are apart.**

* `x`: a ratio (implicit)
* `hx`: it is positive
* `t`: a factor by which it is lowered (implicit)
* `ht`: it is positive
* `ht1`: it is at most 1

The shares `x/(1 + x)` and `x t/(1 + x t)` differ by at most a quarter of `−ln t`. -/
lemma share_sub_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht1 : t ≤ 1) :
    x / (1 + x) - x * t / (1 + x * t) ≤ -Real.log t / 4 := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 < z ∧ t = z ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  have hz1 : z ≤ 1 := by nlinarith
  have h1 : x / (1 + x) - x * z ^ 2 / (1 + x * z ^ 2) ≤ (1 - z) / (1 + z) := by
    have h : x / (1 + x) - x * z ^ 2 / (1 + x * z ^ 2) =
        x * (1 - z ^ 2) / ((1 + x) * (1 + x * z ^ 2)) := by
      have h2 : (0 : ℝ) < 1 + x * z ^ 2 := by positivity
      field_simp
      ring
    rw [h, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ (1 - z) * (1 - x * z) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have h2 : (1 - z) / (1 + z) ≤ -Real.log z / 2 := by
    have h3 := Real.le_log_one_add_of_nonneg (x := z⁻¹ - 1)
      (by have := one_le_inv_iff₀.2 ⟨hz, hz1⟩; linarith)
    rw [show 1 + (z⁻¹ - 1) = z⁻¹ by ring, Real.log_inv] at h3
    have h4 : 2 * (z⁻¹ - 1) / (z⁻¹ - 1 + 2) = 2 * ((1 - z) / (1 + z)) := by
      have h5 : z⁻¹ - 1 + 2 = (1 + z) / z := by field_simp; ring
      rw [h5]
      field_simp
    linarith
  rw [Real.log_pow]
  push_cast
  linarith

/-- **With few actions an error grows by at most about half the logarithm of their number.**

* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

The least factor is at most `yStar/2` plus half the logarithm of `K − 1`, where `yStar/2` is just
below `6/5`. -/
theorem sharpMenuConstant_le_yStar_log {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 1 < s) :
    sharpMenuConstant K s ≤ yStar / 2 + Real.log (K - 1) / 2 := by
  have hN : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have y1 : 1 ≤ yStar / 2 :=
    (one_le_sharpMenuConstant (K := 2) (by norm_num) (s := 2) (by norm_num)).trans
      (sharpMenuConstant_two_le_yStar_half_all (by norm_num))
  rw [sharpMenuConstant_le_iff hK hs]
  generalize (K : ℝ) - 1 = N at hN ⊢
  have hN0 : 0 < N := by linarith
  have a0 : 0 ≤ Real.log N := Real.log_nonneg hN
  intro t ht
  have t0 : 0 < t := ht.1
  have L0 : 0 < -Real.log t := by linarith [Real.log_neg t0 ht.2]
  have split : ∀ e : ℝ, t ^ e = t ^ (e - 1) * t := fun e => by
    have h := Real.rpow_add t0 (e - 1) 1
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  obtain ⟨x, hx⟩ : ∃ x, x = N * t ^ (s - 1) := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ mul_pos hN0 (Real.rpow_pos_of_pos t0 _)
  have hxt : N * t ^ s = x * t := by rw [split s, hx]; ring
  have hlog : (s - 1) * -Real.log t = Real.log N - Real.log x := by
    rw [hx, Real.log_mul hN0.ne' (Real.rpow_pos_of_pos t0 _).ne', Real.log_rpow t0]
    ring
  obtain ⟨D, hD⟩ : ∃ D, D = x / (1 + x) - x * t / (1 + x * t) := ⟨_, rfl⟩
  have D1 : D ≤ -Real.log t / 4 := hD ▸ share_sub_le x0 t0 ht.2.le
  have D0 : 0 ≤ D := by
    rw [hD, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos x0 t0, mul_le_mul_of_nonneg_left ht.2.le x0.le]
  have y0 : 0 ≤ x * t / (1 + x * t) := by positivity
  have hexc : excess N s t = (s - 1) * D - x * t / (1 + x * t) := by
    unfold excess
    rw [← hx, hxt, hD]
    ring
  -- the quotient of the difference of the shares and `−ln t`
  obtain ⟨c, hc⟩ : ∃ c, c = D / -Real.log t := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ div_nonneg D0 L0.le
  have c1 : c ≤ 1 / 4 := by rw [hc, div_le_iff₀ L0]; linarith
  have hDc : D = c * -Real.log t := by rw [hc, div_mul_cancel₀ _ L0.ne']
  have hsD : (s - 1) * D = (Real.log N - Real.log x) * c := by rw [← hlog, hDc]; ring
  have hNc : Real.log N * c ≤ Real.log N / 4 := by nlinarith
  rcases le_or_gt 1 x with h1 | h1
  · have h2 : 0 ≤ Real.log x * c := mul_nonneg (Real.log_nonneg h1) c0
    rw [hexc, hsD, sub_mul]
    linarith
  · have lx : Real.log x < 0 := Real.log_neg x0 h1
    have lt : Real.log t < 0 := by linarith
    have hs' : 1 < 1 + Real.log x / Real.log t := by linarith [div_pos_of_neg_of_neg lx lt]
    have e1 : t ^ (1 + Real.log x / Real.log t - 1) = x := by
      rw [add_sub_cancel_left, Real.rpow_def_of_pos t0, mul_div_cancel₀ _ lt.ne, Real.exp_log x0]
    have two := (sharpMenuConstant_le_iff (K := 2) le_rfl hs').1
      (sharpMenuConstant_two_le_yStar_half_all hs'.le) t ht
    have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    have hexc' : excess 1 (1 + Real.log x / Real.log t) t =
        -Real.log x * c - x * t / (1 + x * t) := by
      have h3 : (1 + Real.log x / Real.log t - 1) * D = -Real.log x * c := by
        rw [hDc, add_sub_cancel_left, mul_left_comm, mul_neg, div_mul_cancel₀ _ lt.ne, mul_comm]
      rw [← h3, hD]
      unfold excess
      rw [split (1 + Real.log x / Real.log t), e1]
      ring
    rw [h21, hexc'] at two
    rw [hexc, hsD, sub_mul]
    linarith

/-- **The same bound with a round number.**

* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

The least factor is less than `6/5` plus half the logarithm of `K − 1`. -/
theorem sharpMenuConstant_le_log {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 1 < s) :
    sharpMenuConstant K s < 6 / 5 + Real.log (K - 1) / 2 := by
  have h := sharpMenuConstant_le_yStar_log hK hs
  linarith [yStar_lt_twelve_div_five]

/-- **The logarithm is needed.**

* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

With `a` the logarithm of `K − 1`, the least factor is at least `s a/(2 (s − 1) + a)`. For large
exponents this tends to `a/2`. -/
theorem le_sharpMenuConstant_log {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 1 < s) :
    s * Real.log (K - 1) / (2 * (s - 1) + Real.log (K - 1)) ≤ sharpMenuConstant K s := by
  obtain ⟨u, _, _, hmax, h⟩ := sharpMenuConstant_eq hK hs
  rw [h]
  have hN : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  generalize (K : ℝ) - 1 = N at hN hmax ⊢
  have hN0 : 0 < N := by linarith
  have hs1 : 0 < s - 1 := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = Real.log N := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ Real.log_nonneg hN
  obtain ⟨t, htdef⟩ : ∃ t, t = Real.exp (-(a / (s - 1))) := ⟨_, rfl⟩
  have t0 : 0 < t := htdef ▸ Real.exp_pos _
  have e1 : N * t ^ (s - 1) = 1 := by
    rw [htdef, ← Real.exp_mul, show -(a / (s - 1)) * (s - 1) = -a by field_simp, Real.exp_neg, ha,
      Real.exp_log hN0, mul_inv_cancel₀ hN0.ne']
  have e2 : N * t ^ s = t := by
    have h2 := Real.rpow_add t0 (s - 1) 1
    rw [Real.rpow_one, sub_add_cancel] at h2
    rw [h2, ← mul_assoc, e1, one_mul]
  have tle : t * (s - 1 + a) ≤ s - 1 := by
    have h2 := Real.add_one_le_exp (a / (s - 1))
    have h3 : t * Real.exp (a / (s - 1)) = 1 := by
      rw [htdef, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 := mul_le_mul_of_nonneg_left h2 t0.le
    rw [h3] at h4
    have h5 : t * (s - 1 + a) = t * (a / (s - 1) + 1) * (s - 1) := by
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ hs1.ne', one_mul, add_comm]
    rw [h5]
    exact mul_le_of_le_one_left hs1.le h4
  have hd : 0 < 2 * (s - 1) + a := by linarith
  have h2 : t / (1 + t) ≤ (s - 1) / (2 * (s - 1) + a) := by
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith
  have hexc : excess N s t = (s - 1) / 2 - s * (t / (1 + t)) := by
    unfold excess
    rw [e1, e2]
    ring
  have h3 : 1 + 2 * ((s - 1) / 2 - s * ((s - 1) / (2 * (s - 1) + a))) =
      s * a / (2 * (s - 1) + a) := by
    field_simp
    ring
  have h4 := hmax t t0
  rw [hexc] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ s)
  rw [← ha, ← h3]
  linarith

/-- **Whole plays if the robot has few actions: the errors do not depend on `η`.**

* `m`: the numbers of the metric and of the robot's rule (implicit)
* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `ε₀`: how far, in bits, the data of the two models are apart (implicit)
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `hβ`, `h0`: the strength `β` and `ε₀` are not negative

Let `g` be the greater one of `1 + 2β` and `6/5` plus half the logarithm of `K − 1`. If all moves of
a situation take equally long and the robot has at most `K` actions, the long-term level is wrong by
at most `g^n ε₀` bits if at most `n` moves are left, and the power by at most
`(1 + 2β/(g − 1) (g^n − 1)) ε₀` bits. -/
theorem evenBoundsAtMost_log {m : MetricPar} {K : ℕ} {ε₀ : ℝ} (hK : 2 ≤ K) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m K ε₀ (fun n => meanPace m.β (6 / 5 + Real.log (K - 1) / 2) ^ n * ε₀)
      (pacedPower m.β (meanPace m.β (6 / 5 + Real.log (K - 1) / 2)) ε₀) := by
  have hN : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have a0 : 0 ≤ Real.log ((K : ℝ) - 1) := Real.log_nonneg hN
  refine evenBoundsAtMost_meanPace hξ hη hβ h0 (by linarith) fun Ar => ?_
  have hs0 : 0 ≤ m.β / m.η := div_nonneg hβ hη.le
  rcases le_or_gt (m.β / m.η) 1 with h | h
  · have h1 : MenuMeanBound Ar K (m.β / m.η) (|1 - m.β / m.η| + m.β / m.η) := by
      intro t ht hcard b q q' hq hq' hb
      exact tiltedMean_upto ht hs0 hq hq' hb
    have h2 : |1 - m.β / m.η| + m.β / m.η ≤ 6 / 5 + Real.log (K - 1) / 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    intro t ht hcard b q q' hq hq' hb
    exact menuMeanBound_mono_factor h2 h1 ht hcard hq hq' hb
  · intro t ht hcard b q q' hq hq' hb
    exact (universalMenuBound_iff_sharpMenuConstant_le (by omega) h.le).2
      (sharpMenuConstant_le_log hK h).le Ar ht hcard hq hq' hb

/-- **The least bounds if the robot's rule is decided enough for its number of actions.**

* `m`: the numbers of the metric and of the robot's rule (implicit)
* `K`: the greatest number of actions (implicit)
* `ε₀`: how far, in bits, the data of the two models are apart (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: the exponents, the strength, the yardstick and the robot's
  discount rate are positive
* `h0`: `ε₀` is not negative
* `hK`: there are at least 2 actions
* `hs`: `η` is less than `β`
* `h`: `6/5` plus half the logarithm of `K − 1` is at most `1 + 2β`

Then the least bounds for the long-term level and for the power are both `(1 + 2β)^n ε₀` if `n`
moves are left. They do not depend on `η`. -/
theorem leastInf_eq_selfPace_of_log_le {m : MetricPar} {K : ℕ} {ε₀ : ℝ} (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hK : 2 ≤ K) (hs : m.η < m.β) (h : 6 / 5 + Real.log (K - 1) / 2 ≤ 1 + 2 * m.β) :
    LeastInfimum.leastLevelBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hs1 : 1 < m.β / m.η := (one_lt_div hη).2 hs
  exact MenuGeneralM7.leastInf_eq_selfPace_of_sharpMenuConstant_le hζ hξ hη hβ hp₀ hω h0 hK hs1.le
    ((sharpMenuConstant_le_log hK hs1).le.trans h)

end SafeAgents.Rough.FewActions
