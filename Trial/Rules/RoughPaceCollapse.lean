import Trial.Rules.RoughLeastInfimum
import Trial.Rules.RoughRationalTwoAction

/-!
# Exact two-action bounds when power feedback dominates the scalar factor

If a certified menu-mean factor `c` is at most `1 + 2β`, the canonical pace
`meanPace β c` is exactly `1 + 2β`.  At this pace the paced power formula also
collapses to the same exponential as the level bound.  The universal two-action
lower bound therefore makes both sequences exact least bounds.
-/

namespace SafeAgents.Rough.PaceCollapse

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough.LeastInfimum

/-- At the power-feedback pace `1 + 2β`, the paced power is the same exponential
as the level bound. -/
lemma pacedPower_selfPace {β ε₀ : ℝ} (hβ : β ≠ 0) (n : ℕ) :
    pacedPower β (1 + 2 * β) ε₀ n = (1 + 2 * β) ^ n * ε₀ := by
  rw [pacedPower, show 1 + 2 * β - 1 = 2 * β by ring,
    div_self (mul_ne_zero (by norm_num) hβ)]
  ring

/-- **Exact least two-action bounds from a dominated menu-mean factor.**  If the
certified factor `c` is no larger than `1 + 2β`, both least sequences are
`(1 + 2β)^n ε₀`. -/
theorem isLeastEvenBoundsAtMost_two_of_meanFactor_le
    {m : MetricPar} {ε₀ c : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hc : 1 ≤ c) (hmean : ∀ Ar : Type, MenuMeanBound Ar 2 (m.β / m.η) c)
    (hcg : c ≤ 1 + 2 * m.β) :
    IsLeastEvenBoundsAtMost m 2 ε₀
      (fun n => (1 + 2 * m.β) ^ n * ε₀)
      (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hupper := evenBoundsAtMost_meanPace (m := m) (K := 2) (ε₀ := ε₀) (c := c)
    hξ hη hβ.le h0 hc hmean
  have hpace : meanPace m.β c = 1 + 2 * m.β := by
    unfold meanPace
    exact max_eq_left hcg
  rw [hpace] at hupper
  have hpower : pacedPower m.β (1 + 2 * m.β) ε₀ =
      (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
    funext n
    exact pacedPower_selfPace hβ.ne' n
  rw [hpower] at hupper
  refine ⟨hupper, ?_⟩
  intro E' F' h' n
  exact BudgetGap.evenBoundsAtMost_lower_of_two_le
    (m := m) (K := 2) (ε₀ := ε₀) hζ hξ hη hβ hp₀ hω h0 (by omega) h' n

/-- The pointwise infimum sequences equal the power-feedback exponential whenever
the certified menu-mean factor is dominated by `1 + 2β`. -/
theorem leastInf_two_eq_selfPace_of_meanFactor_le
    {m : MetricPar} {ε₀ c : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hc : 1 ≤ c) (hmean : ∀ Ar : Type, MenuMeanBound Ar 2 (m.β / m.η) c)
    (hcg : c ≤ 1 + 2 * m.β) :
    leastLevelBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      leastPowerBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hinf := isLeastEvenBoundsAtMost_inf (m := m) (K := 2) (ε₀ := ε₀)
    hζ hξ hη hβ hp₀ hω h0 (by omega)
  have hself := isLeastEvenBoundsAtMost_two_of_meanFactor_le
    hζ hξ hη hβ hp₀ hω h0 hc hmean hcg
  exact isLeastEvenBoundsAtMost_unique hinf hself

/-- The rational two-action scalar cap gives the same exact collapse whenever its
factor is dominated by power feedback. -/
theorem leastInf_two_eq_selfPace_of_rationalFactor_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η)
    (hfactor : RationalCap.rationalFactor (m.β / m.η) ≤ 1 + 2 * m.β) :
    leastLevelBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      leastPowerBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact leastInf_two_eq_selfPace_of_meanFactor_le
    hζ hξ hη hβ hp₀ hω h0 (RationalCap.one_le_rationalFactor hs)
    (fun Ar => RationalCap.rational_menuMeanBound Ar hs) hfactor

/-- A tilt ratio below the power-feedback pace is sufficient for the collapse. -/
lemma rationalFactor_le_selfPace_of_ratio_le {β η : ℝ}
    (h : β / η ≤ 1 + 2 * β) :
    RationalCap.rationalFactor (β / η) ≤ 1 + 2 * β := by
  exact (RationalCap.rationalFactor_le_min _).trans ((min_le_left _ _).trans h)

/-- Since `rationalCap = 39/25`, `β ≥ 7/25` is sufficient for the collapse,
independently of the tilt ratio. -/
lemma rationalFactor_le_selfPace_of_seven_div_25_le {β η : ℝ}
    (hβ : (7 / 25 : ℝ) ≤ β) :
    RationalCap.rationalFactor (β / η) ≤ 1 + 2 * β := by
  have hcap : RationalCap.rationalCap ≤ 1 + 2 * β := by
    unfold RationalCap.rationalCap
    linarith
  exact (min_le_right _ _).trans hcap

/-- **An exact high-β regime.**  If `β/η ≤ 1 + 2β`, both least two-action
sequences are exactly `(1 + 2β)^n ε₀`. -/
theorem leastInf_two_eq_selfPace_of_high_of_ratio_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hratio : m.β / m.η ≤ 1 + 2 * m.β) :
    leastLevelBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      leastPowerBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact leastInf_two_eq_selfPace_of_rationalFactor_le
    hζ hξ hη hβ hp₀ hω h0 (m10_one_lt_ratio_of_high hη hβ hregime).le
    (rationalFactor_le_selfPace_of_ratio_le hratio)

/-- **A ratio-independent exact high-β regime.**  For `β ≥ 7/25`, both least
two-action sequences are exactly `(1 + 2β)^n ε₀`. -/
theorem leastInf_two_eq_selfPace_of_high_of_seven_div_25_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (7 / 25 : ℝ) ≤ m.β) :
    leastLevelBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      leastPowerBound m 2 ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact leastInf_two_eq_selfPace_of_rationalFactor_le
    hζ hξ hη hβ hp₀ hω h0 (m10_one_lt_ratio_of_high hη hβ hregime).le
    (rationalFactor_le_selfPace_of_seven_div_25_le hβlarge)

end SafeAgents.Rough.PaceCollapse
