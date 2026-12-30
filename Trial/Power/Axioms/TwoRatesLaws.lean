import SafeAgents.Power.RandTime
import Mathlib.Analysis.Convex.Integral

/-!
# Two rates: waits of all laws

`notes/two-rates.md`, Section 3 and Section 10 (2): with random stays the factor of a person is
`a = (E e^(−ω_H D))^ζ = (disc ω_H D)^ζ` and the factor of the robot is `g = E e^(−ω_r D)`.

* **`expFactor_pow_eq`**: `e^(−ω t) ^ ζ = e^(−ζ ω t)`.
* **`disc_rpow_le`**: for `ζ ≥ 1` and `ω_H ≥ 0`, Jensen's inequality gives
  `(disc ω_H d)^ζ ≤ disc (ζ ω_H) d`, the first half of "Axiom A holds for stays of all laws if
  `ζ ω_H > ω_r` and `ζ ≥ 1`".
-/

namespace SafeAgents

namespace TwoRates

open MeasureTheory Filter

/-- `e^(−ω t)` raised to `ζ` is `e^(−ζ ω t)`. -/
theorem expFactor_pow_eq (ω ζ t : ℝ) : expFactor ω t ^ ζ = expFactor (ζ * ω) t := by
  rw [expFactor, expFactor, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- **Jensen's inequality for the discount of a random stay**: for `ζ ≥ 1` and `ω_H ≥ 0`,
`(disc ω_H d)^ζ ≤ disc (ζ ω_H) d`. -/
theorem disc_rpow_le {ζ ωH : ℝ} (hζ : 1 ≤ ζ) (hω : 0 ≤ ωH) (d : RandTime) :
    RandTime.disc ωH d ^ ζ ≤ RandTime.disc (ζ * ωH) d := by
  have hζ0 : 0 < ζ := zero_lt_one.trans_le hζ
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ ζ) := convexOn_rpow hζ
  have hcont : ContinuousOn (fun x : ℝ => x ^ ζ) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ ζ)).continuousOn
  have hfs : ∀ᵐ t ∂d.law, expFactor ωH t ∈ Set.Ici (0 : ℝ) := by
    filter_upwards with t
    exact (Real.exp_pos _).le
  have hfi : Integrable (expFactor ωH) d.law := d.isTimeLaw.integrable hω
  have hω' : 0 ≤ ζ * ωH := mul_nonneg hζ0.le hω
  have hgi : Integrable ((fun x : ℝ => x ^ ζ) ∘ expFactor ωH) d.law := by
    have h := d.isTimeLaw.integrable hω'
    refine h.congr (Eventually.of_forall fun t => ?_)
    exact (expFactor_pow_eq ωH ζ t).symm
  have hJ := hconv.map_integral_le hcont isClosed_Ici hfs hfi hgi
  have hint : ∫ t, expFactor ωH t ^ ζ ∂d.law = ∫ t, expFactor (ζ * ωH) t ∂d.law :=
    integral_congr_ae (Eventually.of_forall fun t => expFactor_pow_eq ωH ζ t)
  show (∫ t, expFactor ωH t ∂d.law) ^ ζ ≤ ∫ t, expFactor (ζ * ωH) t ∂d.law
  rw [← hint]
  simpa using hJ

end TwoRates

end SafeAgents
