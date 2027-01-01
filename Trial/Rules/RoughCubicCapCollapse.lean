import Trial.Rules.RoughGenericCapTransfer
import Trial.Rules.RoughCubicCap

/-!
# Exact two-action collapse from the cubic cap `5 / 4`

The cubic logarithmic-mean estimate `RoughCubicCap` gives `pairValue ≤ 5/4`.
Through the generic cap transfer this gives exact least two-action level and power
sequences `(1 + 2β)^n ε₀` in the high regime whenever `β ≥ 1/8`.
-/

namespace SafeAgents.Rough.CubicCapCollapse

open SafeAgents.Rough
open SafeAgents.Rough.CubicCap
open SafeAgents.Rough.GenericCapTransfer

/-- The cap `5 / 4` in the `CapAt` form of the generic transfer. -/
lemma capAt_cubicCap : CapAt CubicCap.cubicCap := by
  intro t w ht hw hw1
  simpa [CubicCap.cubicCap] using CubicCap.pairValue_le_five_fourths ht hw hw1

/-- The threshold `(5/4 − 1)/2` at which the cubic cap becomes dominated by `1 + 2β`. -/
lemma cubicCap_threshold : (CubicCap.cubicCap - 1) / 2 = (1 / 8 : ℝ) := by
  norm_num [CubicCap.cubicCap]

/-- **Exact least two-action bounds from the cubic cap** in the high regime for `β ≥ 1/8`. -/
theorem cubicCap_leastInf_two_eq_selfPace_of_high_of_threshold_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (1 / 8 : ℝ) ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hthr : (CubicCap.cubicCap - 1) / 2 ≤ m.β := by
    rw [cubicCap_threshold]
    exact hβlarge
  exact cap_leastInf_two_eq_selfPace_of_high_of_threshold_le capAt_cubicCap
    hζ hξ hη hβ hp₀ hω hregime h0 hthr

end SafeAgents.Rough.CubicCapCollapse
