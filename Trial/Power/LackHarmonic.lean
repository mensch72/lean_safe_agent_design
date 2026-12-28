import Trial.Power.LackMean

/-!
# The mean of the lack of power lies between two means of the counts

The lack of power of several persons is `W(V) = (∑_h ω_h V_h^(−ξ/ζ))^(η/ξ)`, for the counts `V_h`
(`lowWeight`). If the counts are random, its mean is at least `W` of the mean counts
(`lowWeight_le_mean`, `LackMean.lean`). This file has a bound from the other side, for exponents
with `ξ ≤ ζ` and `η ≤ ζ`: it is at most `W` of the *harmonic* means `1/E[1/V_h]`
(**`mean_lowWeight_le_harmonic`**). Nothing else about the law of the counts matters.

The reason: for such exponents `W` is concave as a function of the numbers `1/V_h`. The proof uses
the tangent plane (`lowWeight_le_tangent`).
-/

namespace SafeAgents

open MeasureTheory

variable {H : Type} [Fintype H]

/-- **A mean of powers lies below its tangent plane at 1**, if the inner exponent `r` and the
product `r s` of both exponents are at most 1.

* `H`, `[Fintype H]`: the finitely many places (implicit)
* `p`, `hp`, `h1`: weights that are not negative and add up to 1 (the first one implicit)
* `X`, `hX`: the numbers, not negative (the first one implicit)
* `r`, `s`, `hr`, `hr1`, `hs`, `hrs`: the exponents, not negative, with `r ≤ 1` and `r s ≤ 1` (the
  first two implicit)

The result is an inequality. -/
theorem mean_rpow_le_tangent {p X : H → ℝ} (hp : ∀ h, 0 ≤ p h) (h1 : ∑ h, p h = 1)
    (hX : ∀ h, 0 ≤ X h) {r s : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hrs : r * s ≤ 1) :
    (∑ h, p h * X h ^ r) ^ s ≤ 1 + r * s * ∑ h, p h * (X h - 1) := by
  -- one power lies below its tangent
  have key : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      ∑ h, p h * X h ^ q ≤ 1 + q * ∑ h, p h * (X h - 1) := fun q h0 hq => by
    have h2 : ∀ h, p h * X h ^ q ≤ p h + q * (p h * (X h - 1)) := fun h => by
      have h3 := rpow_one_add_le_one_add_mul_self (s := X h - 1) (by linarith [hX h]) h0 hq
      rw [add_sub_cancel] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (hp h)
      linarith
    refine (Finset.sum_le_sum fun h _ => h2 h).trans_eq ?_
    rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum]
  have hsum : 0 ≤ ∑ h, p h * X h ^ r :=
    Finset.sum_nonneg fun h _ => mul_nonneg (hp h) (Real.rpow_nonneg (hX h) _)
  rcases le_total s 1 with h2 | h2
  · -- both powers are concave
    have h3 := key r hr hr1
    have h4 := rpow_one_add_le_one_add_mul_self (s := r * ∑ h, p h * (X h - 1)) (by linarith) hs h2
    exact (Real.rpow_le_rpow hsum h3 hs).trans (h4.trans_eq (by ring))
  · -- the outer power is convex, the product of both is concave
    have h3 := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ p (fun h => X h ^ r)
      (fun h _ => hp h) h1 (fun h _ => Real.rpow_nonneg (hX h) _) h2
    refine h3.trans (le_of_eq_of_le (Finset.sum_congr rfl fun h _ => ?_)
      (key (r * s) (mul_nonneg hr hs) hrs))
    rw [Real.rpow_mul (hX h)]

variable [Nonempty H] {ζ ξ η : ℝ} {ω : H → ℝ}

/-- **The lack of power lies below its tangent plane, as a function of the numbers `1/V_h`**, for
exponents with `ξ ≤ ζ` and `η ≤ ζ`.

* `H`, `[Fintype H]`, `[Nonempty H]`: finitely many persons, at least one (implicit)
* `ζ`, `ξ`, `η`, `hζ`, `hξ`, `hη`: the exponents, all positive (the first three implicit)
* `hξζ`, `hηζ`: the last two are at most `ζ`
* `ω`, `hω`: the weights of the persons, positive (the first one implicit)
* `m`, `V`, `hm`, `hV`: the counts at which the plane touches, and any other counts, all positive
  (the first two implicit)

The result is an inequality. -/
theorem lowWeight_le_tangent (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) (hξζ : ξ ≤ ζ) (hηζ : η ≤ ζ)
    (hω : ∀ h, 0 < ω h) {m V : H → ℝ} (hm : ∀ h, 0 < m h) (hV : ∀ h, 0 < V h) :
    lowWeight ζ ξ η ω V ≤
      lowWeight ζ ξ η ω m * (1 + η / ζ * ∑ h, lackShare ζ ξ ω m h * (m h * (V h)⁻¹ - 1)) := by
  obtain ⟨hp, h1, h2⟩ := lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm hV
  have e : ∀ h, (V h / m h) ^ (-(ξ / ζ)) = (m h * (V h)⁻¹) ^ (ξ / ζ) := fun h => by
    rw [Real.rpow_neg (div_pos (hV h) (hm h)).le, ← Real.inv_rpow (div_pos (hV h) (hm h)).le,
      inv_div, div_eq_mul_inv]
  have e2 : ξ / ζ * (η / ξ) = η / ζ := by field_simp
  have h3 := mean_rpow_le_tangent (X := fun h => m h * (V h)⁻¹) hp h1
    (fun h => (mul_pos (hm h) (inv_pos.2 (hV h))).le) (r := ξ / ζ) (s := η / ξ) (div_pos hξ hζ).le
    ((div_le_one hζ).2 hξζ) (div_pos hη hξ).le (e2.trans_le ((div_le_one hζ).2 hηζ))
  rw [e2] at h3
  rw [h2]
  simp only [e]
  exact mul_le_mul_of_nonneg_left h3 (lowWeight_pos _ _ _ hω hm).le

/-- **The mean of the lack of power is at most the lack of power of the harmonic means of the
counts**, for exponents with `ξ ≤ ζ` and `η ≤ ζ`.

* `H`, `[Fintype H]`, `[Nonempty H]`: finitely many persons, at least one (implicit)
* `ζ`, `ξ`, `η`, `hζ`, `hξ`, `hη`: the exponents, all positive (the first three implicit)
* `hξζ`, `hηζ`: the last two are at most `ζ`
* `ω`, `hω`: the weights of the persons, positive (the first one implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `V`, `hV`, `hi`: the counts, almost surely positive, whose reciprocals have a mean (the first one
  implicit)
* `m`, `hm`, `hle`: positive numbers that are at most the harmonic means of the counts (the first
  one implicit)
* `hW`: the lack of power has a mean

The result is an inequality. -/
theorem mean_lowWeight_le_harmonic (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) (hξζ : ξ ≤ ζ)
    (hηζ : η ≤ ζ) (hω : ∀ h, 0 < ω h) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → H → ℝ} (hV : ∀ᵐ x ∂μ, ∀ h, 0 < V x h)
    (hi : ∀ h, Integrable (fun x => (V x h)⁻¹) μ) {m : H → ℝ} (hm : ∀ h, 0 < m h)
    (hle : ∀ h, ∫ x, (V x h)⁻¹ ∂μ ≤ (m h)⁻¹)
    (hW : Integrable (fun x => lowWeight ζ ξ η ω (V x)) μ) :
    ∫ x, lowWeight ζ ξ η ω (V x) ∂μ ≤ lowWeight ζ ξ η ω m := by
  obtain ⟨hp, -, -⟩ := lowWeight_ratio (ζ := ζ) (ξ := ξ) (η := η) hω hm hm
  have hi1 : ∀ h, Integrable (fun x => lackShare ζ ξ ω m h * (m h * (V x h)⁻¹ - 1)) μ := fun h =>
    (((hi h).const_mul _).sub (integrable_const _)).const_mul _
  have hi2 : Integrable (fun x => ∑ h, lackShare ζ ξ ω m h * (m h * (V x h)⁻¹ - 1)) μ :=
    integrable_finsetSum _ fun h _ => hi1 h
  have hi3 : Integrable (fun x => 1 + η / ζ *
      ∑ h, lackShare ζ ξ ω m h * (m h * (V x h)⁻¹ - 1)) μ :=
    (integrable_const _).add (hi2.const_mul _)
  refine (integral_mono_ae hW (hi3.const_mul (lowWeight ζ ξ η ω m)) ?_).trans ?_
  · filter_upwards [hV] with x hx
    exact lowWeight_le_tangent hζ hξ hη hξζ hηζ hω hm hx
  · rw [integral_const_mul]
    refine mul_le_of_le_one_right (lowWeight_pos _ _ _ hω hm).le ?_
    rw [integral_add (integrable_const _) (hi2.const_mul _), integral_const_mul,
      integral_finsetSum _ fun h _ => hi1 h, integral_const, probReal_univ, one_smul]
    have h2 : ∑ h, ∫ x, lackShare ζ ξ ω m h * (m h * (V x h)⁻¹ - 1) ∂μ ≤ 0 := by
      refine Finset.sum_nonpos fun h _ => ?_
      rw [integral_const_mul, integral_sub ((hi h).const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      have h3 := mul_le_mul_of_nonneg_left (hle h) (hm h).le
      rw [mul_inv_cancel₀ (hm h).ne'] at h3
      exact mul_nonpos_of_nonneg_of_nonpos (hp h) (by linarith)
    have h4 := mul_nonpos_of_nonneg_of_nonpos (div_pos hη hζ).le h2
    linarith

end SafeAgents
