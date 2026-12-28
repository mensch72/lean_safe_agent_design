import Trial.Power.RefineTimeMetric

/-!
# The mean of the lack of power, if the counts are random

The lack of power of several persons at one moment is `W(V) = (∑_h ω_h V_h^(−ξ/ζ))^(η/ξ)`, for the
counts `V_h` (`lowWeight`). If the counts are random, one can take the mean of `W(V)`, or `W` of the
mean counts, which is simpler. This file compares the two.

* **`lowWeight_le_mean`**: the mean of the lack of power is at least the lack of power of the mean
  counts. So who computes with mean counts takes power to be too great, never too small.
* **`mean_lowWeight_le`**: if no count falls below the share `b` of its mean, and the mean square of
  the relative error of each count is at most `ε`, then the mean of the lack is greater by at most
  the factor `1 + κ (θ + 1) b^(−(θ+2)) ε`, with `κ = η/ζ` and `θ = max(ξ, η)/ζ`.

Both follow from bounds for single draws, a tangent and a parabola (`mean_rpow_ge`,
`mean_rpow_le`), which need no more than the logarithm.
-/

namespace SafeAgents

open MeasureTheory

/-! ### One number -/

/-- a negative power lies above its tangent at 1.

* `q`, `x`: the exponent and the number (implicit)
* `hq`, `hx`: `q` is not negative, `x` is positive

The result is the inequality. -/
theorem one_sub_le_rpow_neg {q x : ℝ} (hq : 0 ≤ q) (hx : 0 < x) :
    1 - q * (x - 1) ≤ x ^ (-q) := by
  have h1 := Real.add_one_le_exp (Real.log x * -q)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hq
  rw [Real.rpow_def_of_pos hx]
  linarith

/-- a negative power lies above its tangent at `x`, also at 1.

* `q`, `x`: the exponent and the number (implicit)
* `hq`, `hx`: `q` is not negative, `x` is positive

The result is the inequality. -/
theorem rpow_neg_le_tangent {q x : ℝ} (hq : 0 ≤ q) (hx : 0 < x) :
    x ^ (-q) ≤ 1 + q * x ^ (-(q + 1)) * (1 - x) := by
  have h := mul_le_mul_of_nonneg_left (one_sub_le_rpow_neg hq (inv_pos.2 hx))
    (Real.rpow_nonneg hx.le (-q))
  rw [← Real.mul_rpow hx.le (inv_pos.2 hx).le, mul_inv_cancel₀ hx.ne', Real.one_rpow] at h
  have e : x ^ (-(q + 1)) = x ^ (-q) * x⁻¹ := by
    rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub_one hx.ne', div_eq_mul_inv]
  have e2 : q * (x ^ (-q) * x⁻¹) * (1 - x) = q * x ^ (-q) * (x⁻¹ - 1) := by
    have := inv_mul_cancel₀ hx.ne'
    linear_combination -(q * x ^ (-q)) * this
  rw [e, e2]
  linarith

/-- **A negative power lies below a parabola**, away from zero.

* `κ`, `b`, `x`: the exponent, the bound and the number (implicit)
* `hκ`, `hb`, `hb1`: the exponent is not negative, and `0 < b ≤ 1`
* `hx`: the number is at least `b`

The result is the inequality. -/
theorem rpow_neg_le_quadratic {κ b x : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hb1 : b ≤ 1) (hx : b ≤ x) :
    x ^ (-κ) ≤ 1 - κ * (x - 1) + κ * (κ + 1) * b ^ (-(κ + 2)) * (x - 1) ^ 2 := by
  have hx0 := hb.trans_le hx
  have h1 := rpow_neg_le_tangent hκ hx0
  have hk : 0 ≤ κ + 1 := by linarith
  have hB : x ^ (-(κ + 1 + 1)) ≤ b ^ (-(κ + 2)) := by
    rw [show κ + 1 + 1 = κ + 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos hb hx (by linarith)
  have key : (x - 1) * (1 - x ^ (-(κ + 1))) ≤ (κ + 1) * b ^ (-(κ + 2)) * (x - 1) ^ 2 := by
    rcases le_total 1 x with h | h
    · have h2 := one_sub_le_rpow_neg hk hx0
      have h3 : 1 ≤ b ^ (-(κ + 2)) := by
        rw [← Real.rpow_zero b]
        exact Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
      have h4 : (x - 1) * (1 - x ^ (-(κ + 1))) ≤ (x - 1) * ((κ + 1) * (x - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h)
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hk (sq_nonneg (x - 1)))
      nlinarith
    · have h2 := rpow_neg_le_tangent hk hx0
      have h4 : (1 - x) * (x ^ (-(κ + 1)) - 1) ≤
          (1 - x) * ((κ + 1) * x ^ (-(κ + 1 + 1)) * (1 - x)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h)
      have h5 := mul_le_mul_of_nonneg_left hB (mul_nonneg hk (sq_nonneg (x - 1)))
      nlinarith
  have h6 := mul_le_mul_of_nonneg_left key hκ
  nlinarith

/-! ### Several persons -/

section Several

variable {H : Type} [Fintype H]

/-- **A mean of negative powers, to a power, lies above its tangent.**

* `H`, `[Fintype H]`: finitely many persons (implicit)
* `p`, `hp`, `h1`: weights that are not negative and add up to 1 (`p` implicit)
* `X`, `hX`: a positive number for each person (`X` implicit)
* `a`, `c`, `ha`, `hc`: the exponents, not negative (`a` and `c` implicit)

The result is the inequality. -/
theorem mean_rpow_ge {p X : H → ℝ} (hp : ∀ h, 0 ≤ p h) (h1 : ∑ h, p h = 1) (hX : ∀ h, 0 < X h)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    1 - a * c * ∑ h, p h * (X h - 1) ≤ (∑ h, p h * X h ^ (-a)) ^ c := by
  set Y := ∑ h, p h * X h ^ (-a) with hY
  have hYpos : 0 < Y := by
    obtain ⟨h, hh⟩ : ∃ h, 0 < p h := by
      by_contra hn
      push Not at hn
      have : ∑ h, p h = 0 := Finset.sum_eq_zero fun h _ => le_antisymm (hn h) (hp h)
      linarith
    exact Finset.sum_pos' (fun h _ => mul_nonneg (hp h) (Real.rpow_nonneg (hX h).le _))
      ⟨h, Finset.mem_univ h, mul_pos hh (Real.rpow_pos_of_pos (hX h) _)⟩
  -- the logarithm of a mean is at least the mean of the logarithms
  have hlog : -(a * ∑ h, p h * (X h - 1)) ≤ Real.log Y := by
    have h2 : ∀ h, p h * (-(a * (X h - 1)) - Real.log Y) ≤ p h * (X h ^ (-a) / Y - 1) := fun h => by
      refine mul_le_mul_of_nonneg_left ?_ (hp h)
      have h3 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (hX h) (-a)) hYpos)
      rw [Real.log_div (Real.rpow_pos_of_pos (hX h) _).ne' hYpos.ne', Real.log_rpow (hX h)] at h3
      have h4 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hX h)) ha
      linarith
    have h5 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => h2 h
    have e1 : ∑ h, p h * (-(a * (X h - 1)) - Real.log Y) =
        -(a * ∑ h, p h * (X h - 1)) - (∑ h, p h) * Real.log Y := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    have e2 : ∑ h, p h * (X h ^ (-a) / Y - 1) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one, h1, mul_div_assoc']
      rw [← Finset.sum_div, ← hY, div_self hYpos.ne', sub_self]
    rw [e1, e2, h1] at h5
    linarith
  have h6 := Real.add_one_le_exp (Real.log Y * c)
  have h7 := mul_le_mul_of_nonneg_right hlog hc
  rw [Real.rpow_def_of_pos hYpos]
  linarith

/-- **A mean of negative powers, to a power, lies below a parabola.**

* `H`, `[Fintype H]`: finitely many persons (implicit)
* `p`, `hp`, `h1`: weights that are not negative and add up to 1 (`p` implicit)
* `X`, `b`, `hb`, `hb1`, `hX`: a number for each person, at least `b`, where `0 < b ≤ 1` (`X` and
  `b` implicit)
* `a`, `c`, `ha`, `hc`: the exponents, not negative (`a` and `c` implicit)

The result is the inequality. -/
theorem mean_rpow_le {p X : H → ℝ} (hp : ∀ h, 0 ≤ p h) (h1 : ∑ h, p h = 1) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hX : ∀ h, b ≤ X h) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∑ h, p h * X h ^ (-a)) ^ c ≤ 1 - a * c * ∑ h, p h * (X h - 1) +
      a * c * (max a (a * c) + 1) * b ^ (-(max a (a * c) + 2)) * ∑ h, p h * (X h - 1) ^ 2 := by
  have hX0 : ∀ h, 0 < X h := fun h => hb.trans_le (hX h)
  have hac := mul_nonneg ha hc
  have hS : 0 ≤ ∑ h, p h * (X h - 1) ^ 2 :=
    Finset.sum_nonneg fun h _ => mul_nonneg (hp h) (sq_nonneg _)
  have hY : 0 ≤ ∑ h, p h * X h ^ (-a) :=
    Finset.sum_nonneg fun h _ => mul_nonneg (hp h) (Real.rpow_nonneg (hX0 h).le _)
  -- the bound for one exponent, summed over the persons
  have sum : ∀ q, 0 ≤ q → ∑ h, p h * X h ^ (-q) ≤ 1 - q * ∑ h, p h * (X h - 1) +
      q * (q + 1) * b ^ (-(q + 2)) * ∑ h, p h * (X h - 1) ^ 2 := fun q hq => by
    have e : ∑ h, p h * (1 - q * (X h - 1) + q * (q + 1) * b ^ (-(q + 2)) * (X h - 1) ^ 2) =
        ∑ h, p h - q * ∑ h, p h * (X h - 1) +
          q * (q + 1) * b ^ (-(q + 2)) * ∑ h, p h * (X h - 1) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [h1] at e
    exact (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
      (rpow_neg_le_quadratic hq hb hb1 (hX h)) (hp h)).trans_eq e
  have grow : ∀ q, 0 ≤ q → q ≤ max a (a * c) →
      (q + 1) * b ^ (-(q + 2)) ≤ (max a (a * c) + 1) * b ^ (-(max a (a * c) + 2)) := fun q hq h =>
    mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith))
      (Real.rpow_nonneg hb.le _) (by linarith)
  rcases le_total c 1 with h | h
  · -- a power below 1 lies below its tangent
    have h2 : (∑ h, p h * X h ^ (-a)) ^ c ≤ 1 + c * (∑ h, p h * X h ^ (-a) - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := ∑ h, p h * X h ^ (-a) - 1)
        (by linarith) hc h
      rwa [add_sub_cancel] at this
    have h3 := mul_le_mul_of_nonneg_left (sum a ha) hc
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (grow a ha (le_max_left _ _))
      hS) hac
    linarith
  · -- a power above 1 of a mean is at most the mean of the powers
    have h2 : (∑ h, p h * X h ^ (-a)) ^ c ≤ ∑ h, p h * X h ^ (-(a * c)) := by
      refine (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ p (fun h => X h ^ (-a))
        (fun h _ => hp h) h1 (fun h _ => Real.rpow_nonneg (hX0 h).le _) h).trans_eq ?_
      exact Finset.sum_congr rfl fun h _ => by rw [← Real.rpow_mul (hX0 h).le, neg_mul]
    have h3 := sum _ hac
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (grow _ hac (le_max_right _ _)) hS) hac
    linarith

/-- the share of a person in the lack of power at the counts `m`.

* `H`, `[Fintype H]`: finitely many persons (implicit)
* `ζ`, `ξ`, `ω`: the exponents and the weights of the persons
* `m`: the counts
* `h`: the person

The result is a real; the shares add up to 1. -/
noncomputable def lackShare (ζ ξ : ℝ) (ω m : H → ℝ) (h : H) : ℝ :=
  ω h * m h ^ (-(ξ / ζ)) / lowAgg ζ ξ ω m

/-- the lack of power at the counts `V`, measured by that at the counts `m`.

* `H`, `[Fintype H]`, `[Nonempty H]`: finitely many persons, at least one (implicit)
* `ζ`, `ξ`, `η`: the exponents (implicit), and `hζ`, `hξ`: the first two are positive
* `ω`, `hω`: the weights of the persons, positive (`ω` implicit)
* `m`, `V`, `hm`, `hV`: two lists of positive counts (`m` and `V` implicit)

The result has three parts: the shares are not negative, they add up to 1, and the equation. -/
theorem lowWeight_ratio [Nonempty H] {ζ ξ η : ℝ} {ω : H → ℝ} (hω : ∀ h, 0 < ω h) {m V : H → ℝ}
    (hm : ∀ h, 0 < m h) (hV : ∀ h, 0 < V h) :
    (∀ h, 0 ≤ lackShare ζ ξ ω m h) ∧ ∑ h, lackShare ζ ξ ω m h = 1 ∧
      lowWeight ζ ξ η ω V = lowWeight ζ ξ η ω m *
        (∑ h, lackShare ζ ξ ω m h * (V h / m h) ^ (-(ξ / ζ))) ^ (η / ξ) := by
  have hA : 0 < lowAgg ζ ξ ω m := Finset.sum_pos
    (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos (hm h) _)) Finset.univ_nonempty
  have h0 : ∀ h, 0 ≤ lackShare ζ ξ ω m h := fun h =>
    div_nonneg (mul_nonneg (hω h).le (Real.rpow_nonneg (hm h).le _)) hA.le
  refine ⟨h0, ?_, ?_⟩
  · unfold lackShare
    rw [← Finset.sum_div]
    exact div_self hA.ne'
  · rw [lowWeight, lowWeight, ← Real.mul_rpow hA.le (Finset.sum_nonneg fun h _ =>
      mul_nonneg (h0 h) (Real.rpow_nonneg (div_pos (hV h) (hm h)).le _)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [lackShare, Real.div_rpow (hV h).le (hm h).le]
    have := (Real.rpow_pos_of_pos (hm h) (-(ξ / ζ))).ne'
    field_simp

/-! ### Random counts -/

variable [Nonempty H] {ζ ξ η : ℝ} {ω : H → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {V : Ω → H → ℝ} {m : H → ℝ}

omit [Nonempty H] [IsProbabilityMeasure μ] in
/-- The lack of power of random counts is measurable.

* `H`, `[Fintype H]`: finitely many persons (implicit)
* `ζ`, `ξ`, `η`, `ω`: the exponents and the weights of the persons (implicit)
* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `V`, `hV`: the random counts, measurable (`V` implicit)

The result is that it is measurable. -/
theorem measurable_lowWeight (hV : ∀ h, Measurable fun x => V x h) :
    Measurable fun x => lowWeight ζ ξ η ω (V x) :=
  (Finset.measurable_sum _ fun h _ => ((hV h).pow_const _).const_mul _).pow_const _

/-- The lack of power of random counts that are at least 1 has a mean.

* `H`, `[Fintype H]`, `[Nonempty H]`: finitely many persons, at least one (implicit)
* `ζ`, `ξ`, `η`, `hζ`, `hξ`, `hη`: the exponents, all positive (the first three implicit)
* `ω`, `hω`: the weights of the persons, positive (`ω` implicit)
* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `V`, `hV`, `h1`: the random counts, measurable and at least 1 (`V` implicit)

The result has two parts: the lack of power is measurable, and it lies between 0 and the lack of
power of the counts 1. -/
theorem lowWeight_mem (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) (hω : ∀ h, 0 < ω h)
    (hV : ∀ h, Measurable fun x => V x h) (h1 : ∀ x h, 1 ≤ V x h) :
    (Measurable fun x => lowWeight ζ ξ η ω (V x)) ∧
      ∀ x, ‖lowWeight ζ ξ η ω (V x)‖ ≤ lowWeight ζ ξ η ω fun _ => 1 := by
  refine ⟨measurable_lowWeight hV, fun x => ?_⟩
  rw [Real.norm_of_nonneg (lowWeight_pos ζ ξ η hω fun h => one_pos.trans_le (h1 x h)).le]
  exact lowWeight_anti hζ hξ hη (fun h => (hω h).le) (fun _ => one_pos) (h1 x)

/-- **The mean of the lack of power is at least the lack of power of the mean counts.**

* `H`, `[Fintype H]`, `[Nonempty H]`: finitely many persons, at least one (implicit)
* `ζ`, `ξ`, `η`, `hζ`, `hξ`, `hη`: the exponents, all positive (the first three implicit)
* `ω`, `hω`: the weights of the persons, positive (`ω` implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `V`, `hV`, `hi`: the random counts, almost surely positive, and with a mean (`V` implicit)
* `m`, `hm`, `hle`: positive counts that the means do not exceed (`m` implicit)
* `hW`: the lack of power has a mean

The result is the inequality. -/
theorem lowWeight_le_mean (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) (hω : ∀ h, 0 < ω h)
    (hm : ∀ h, 0 < m h) (hV : ∀ᵐ x ∂μ, ∀ h, 0 < V x h) (hi : ∀ h, Integrable (fun x => V x h) μ)
    (hle : ∀ h, ∫ x, V x h ∂μ ≤ m h)
    (hW : Integrable (fun x => lowWeight ζ ξ η ω (V x)) μ) :
    lowWeight ζ ξ η ω m ≤ ∫ x, lowWeight ζ ξ η ω (V x) ∂μ := by
  have hp0 := (lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm hm).1
  have hp1 := (lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm hm).2.1
  have hWm : 0 < lowWeight ζ ξ η ω m := lowWeight_pos ζ ξ η hω hm
  have ha : 0 ≤ ξ / ζ := (div_pos hξ hζ).le
  have hc : 0 ≤ η / ξ := (div_pos hη hξ).le
  have hi1 : ∀ h, Integrable (fun x => lackShare ζ ξ ω m h * (V x h / m h - 1)) μ := fun h =>
    (((hi h).div_const _).sub (integrable_const _)).const_mul _
  have hi2 : Integrable (fun x => ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1)) μ :=
    integrable_finsetSum _ fun h _ => hi1 h
  have h1 : ∀ᵐ x ∂μ, lowWeight ζ ξ η ω m * (1 - ξ / ζ * (η / ξ) *
      ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1)) ≤ lowWeight ζ ξ η ω (V x) := by
    filter_upwards [hV] with x hx
    rw [(lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm hx).2.2]
    exact mul_le_mul_of_nonneg_left (mean_rpow_ge hp0 hp1
      (fun h => div_pos (hx h) (hm h)) ha hc) hWm.le
  have hG : Integrable (fun x => lowWeight ζ ξ η ω m * (1 - ξ / ζ * (η / ξ) *
      ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1))) μ :=
    ((integrable_const _).sub (hi2.const_mul _)).const_mul _
  refine le_trans ?_ (integral_mono_ae hG hW h1)
  rw [integral_const_mul, integral_sub (integrable_const _) (hi2.const_mul _), integral_const_mul,
    integral_finsetSum _ fun h _ => hi1 h, integral_const, probReal_univ, one_smul]
  refine le_mul_of_one_le_right hWm.le ?_
  have h2 : ∑ h, ∫ x, lackShare ζ ξ ω m h * (V x h / m h - 1) ∂μ ≤ 0 :=
    Finset.sum_nonpos fun h _ => by
      rw [integral_const_mul, integral_sub ((hi h).div_const _) (integrable_const _),
        integral_div, integral_const, probReal_univ, one_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (hp0 h)
        (sub_nonpos.2 ((div_le_one (hm h)).2 (hle h)))
  have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hc) h2
  linarith

/-- **The factor by which the mean of the lack of power can be greater than the lack of power of the
mean counts.**

* `ζ`, `ξ`, `η`: the exponents
* `b`: the least share of its mean that a count can have
* `ε`: a bound for the mean square of the relative errors

The result is a real, 1 for `ε = 0`. -/
noncomputable def meanFactor (ζ ξ η b ε : ℝ) : ℝ :=
  1 + η / ζ * (max (ξ / ζ) (η / ζ) + 1) * b ^ (-(max (ξ / ζ) (η / ζ) + 2)) * ε

/-- **How much greater the mean of the lack of power can be than the lack of power of the mean
counts.**

* `H`, `[Fintype H]`, `[Nonempty H]`: finitely many persons, at least one (implicit)
* `ζ`, `ξ`, `η`, `hζ`, `hξ`, `hη`: the exponents, all positive (the first three implicit)
* `ω`, `hω`: the weights of the persons, positive (`ω` implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `m`, `hm`: the mean counts, positive (`m` implicit)
* `b`, `hb`, `hb1`, `hV`: almost surely every count is at least the share `b` of its mean, with
  `0 < b ≤ 1` (`b` implicit)
* `V`, `hi`, `he`: the random counts have the means `m` (`V` implicit)
* `ε`, `hs`, `hvar`: the mean squares of the errors are at most `ε m²` (`ε` implicit)
* `hW`: the lack of power has a mean

The result is the inequality. -/
theorem mean_lowWeight_le (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) (hω : ∀ h, 0 < ω h)
    (hm : ∀ h, 0 < m h) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hV : ∀ᵐ x ∂μ, ∀ h, b * m h ≤ V x h)
    (hi : ∀ h, Integrable (fun x => V x h) μ) (he : ∀ h, ∫ x, V x h ∂μ = m h)
    (hs : ∀ h, Integrable (fun x => (V x h - m h) ^ 2) μ) {ε : ℝ}
    (hvar : ∀ h, ∫ x, (V x h - m h) ^ 2 ∂μ ≤ ε * m h ^ 2)
    (hW : Integrable (fun x => lowWeight ζ ξ η ω (V x)) μ) :
    ∫ x, lowWeight ζ ξ η ω (V x) ∂μ ≤ meanFactor ζ ξ η b ε * lowWeight ζ ξ η ω m := by
  have hp0 := (lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm hm).1
  have hp1 := (lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm hm).2.1
  have hWm : 0 < lowWeight ζ ξ η ω m := lowWeight_pos ζ ξ η hω hm
  have ha : 0 ≤ ξ / ζ := (div_pos hξ hζ).le
  have hc : 0 ≤ η / ξ := (div_pos hη hξ).le
  have hac : ξ / ζ * (η / ξ) = η / ζ := by field_simp
  have hκ : 0 ≤ η / ζ := (div_pos hη hζ).le
  set θ := max (ξ / ζ) (η / ζ) with hθ
  have hθ0 : 0 ≤ θ := ha.trans (le_max_left _ _)
  set C := η / ζ * (θ + 1) * b ^ (-(θ + 2)) with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg hκ (by linarith)) (Real.rpow_nonneg hb.le _)
  have hi1 : ∀ h, Integrable (fun x => lackShare ζ ξ ω m h * (V x h / m h - 1)) μ := fun h =>
    (((hi h).div_const _).sub (integrable_const _)).const_mul _
  have hi2 : Integrable (fun x => ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1)) μ :=
    integrable_finsetSum _ fun h _ => hi1 h
  have e2 : ∀ h x, (V x h / m h - 1) ^ 2 = (V x h - m h) ^ 2 / m h ^ 2 := fun h x => by
    have := (hm h).ne'
    field_simp
  have hi3 : ∀ h, Integrable (fun x => lackShare ζ ξ ω m h * (V x h / m h - 1) ^ 2) μ := fun h => by
    simp only [e2]
    exact ((hs h).div_const _).const_mul _
  have hi4 : Integrable (fun x => ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1) ^ 2) μ :=
    integrable_finsetSum _ fun h _ => hi3 h
  have h1 : ∀ᵐ x ∂μ, lowWeight ζ ξ η ω (V x) ≤ lowWeight ζ ξ η ω m *
      (1 - η / ζ * ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1) +
        C * ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1) ^ 2) := by
    filter_upwards [hV] with x hx
    rw [(lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm
      fun h => (mul_pos hb (hm h)).trans_le (hx h)).2.2]
    refine mul_le_mul_of_nonneg_left ?_ hWm.le
    have := mean_rpow_le hp0 hp1 hb hb1 (fun h => (le_div_iff₀ (hm h)).2 (hx h)) ha hc
    rwa [hac] at this
  have hG1 : Integrable (fun x =>
      1 - η / ζ * ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1)) μ :=
    (integrable_const _).sub (hi2.const_mul _)
  have hG : Integrable (fun x => lowWeight ζ ξ η ω m *
      (1 - η / ζ * ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1) +
        C * ∑ h, lackShare ζ ξ ω m h * (V x h / m h - 1) ^ 2)) μ :=
    (hG1.add (hi4.const_mul _)).const_mul _
  refine (integral_mono_ae hW hG h1).trans ?_
  rw [integral_const_mul, integral_add hG1 (hi4.const_mul _),
    integral_sub (integrable_const _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun h _ => hi1 h, integral_finsetSum _ fun h _ => hi3 h, integral_const,
    probReal_univ, one_smul]
  have h2 : ∑ h, ∫ x, lackShare ζ ξ ω m h * (V x h / m h - 1) ∂μ = 0 :=
    Finset.sum_eq_zero fun h _ => by
      rw [integral_const_mul, integral_sub ((hi h).div_const _) (integrable_const _),
        integral_div, integral_const, probReal_univ, one_smul, he, div_self (hm h).ne', sub_self,
        mul_zero]
  have h3 : ∑ h, ∫ x, lackShare ζ ξ ω m h * (V x h / m h - 1) ^ 2 ∂μ ≤ ε := by
    calc ∑ h, ∫ x, lackShare ζ ξ ω m h * (V x h / m h - 1) ^ 2 ∂μ
        ≤ ∑ h, lackShare ζ ξ ω m h * ε := Finset.sum_le_sum fun h _ => by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hp0 h)
          simp only [e2]
          rw [integral_div]
          exact (div_le_iff₀ (pow_pos (hm h) 2)).2 (hvar h)
      _ = ε := by rw [← Finset.sum_mul, hp1, one_mul]
  rw [h2, mul_zero, sub_zero, mul_comm, meanFactor]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hC0)) hWm.le

end Several

end SafeAgents
