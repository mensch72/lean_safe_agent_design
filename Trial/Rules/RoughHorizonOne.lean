import Trial.Rules.RoughLeastInfimum
import Trial.Rules.RoughRationalTwoAction

/-!
# The exact first-step two-action baseline

The low- and high-softness regimes are complementary.  In the low regime the
existing two-action characterization identifies both least bounds.  In the high
regime the least power bound after one step was already identified on main.
Combining the two cases gives the exact first-step power bound without any
regime hypothesis.  We also record the first-step level bound in the low regime
and simplify the rational scalar pace there.
-/

namespace SafeAgents.Rough.HorizonOne

open Hierarchy Constrained OpenHier Finset

/-- In the low-softness regime, both exact least two-action bounds after one
move equal the universal two-action lower bound. -/
theorem leastInf_two_one_of_low {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hlow : m.β ≤ m.η * (1 + m.β)) (h0 : 0 ≤ ε₀) :
    LeastInfimum.leastLevelBound m 2 ε₀ 1 = (1 + 2 * m.β) * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 1 = (1 + 2 * m.β) * ε₀ := by
  have hleast := LeastInfimum.isLeastEvenBoundsAtMost_inf (m := m) (K := 2)
    (ε₀ := ε₀) hζ hξ hη hβ hp₀ hω h0 (by omega)
  have hlower : EvenBoundsAtMost m 2 ε₀
      (fun n => (1 + 2 * m.β) ^ n * ε₀)
      (fun n => (1 + 2 * m.β) ^ n * ε₀) :=
    (evenBoundsAtMost_two_iff hζ hξ hη hβ hp₀ hω hlow h0 (by omega)).2
      (fun _ => ⟨le_rfl, le_rfl⟩)
  have hupper := hleast.2 _ _ hlower 1
  have hlower' := BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 (K := 2) (by omega) hleast.1 1
  simp only [pow_one] at hupper hlower'
  exact ⟨le_antisymm hupper.1 hlower'.1, le_antisymm hupper.2 hlower'.2⟩

/-- The exact first-step least level bound in the low-softness regime. -/
theorem leastLevelBound_two_one_of_low {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hlow : m.β ≤ m.η * (1 + m.β)) (h0 : 0 ≤ ε₀) :
    LeastInfimum.leastLevelBound m 2 ε₀ 1 = (1 + 2 * m.β) * ε₀ :=
  (leastInf_two_one_of_low hζ hξ hη hβ hp₀ hω hlow h0).1

/-- The exact first-step least power bound in the low-softness regime. -/
theorem leastPowerBound_two_one_of_low {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hlow : m.β ≤ m.η * (1 + m.β)) (h0 : 0 ≤ ε₀) :
    LeastInfimum.leastPowerBound m 2 ε₀ 1 = (1 + 2 * m.β) * ε₀ :=
  (leastInf_two_one_of_low hζ hξ hη hβ hp₀ hω hlow h0).2

/-- **Exact first-step power bound in every parameter regime.**  The low case
uses `evenBoundsAtMost_two_iff`; the complementary high case is the exact
horizon-one theorem already proved for the pointwise infimum on main. -/
theorem leastPowerBound_two_one_all_regimes {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) :
    LeastInfimum.leastPowerBound m 2 ε₀ 1 = (1 + 2 * m.β) * ε₀ := by
  rcases le_total m.β (m.η * (1 + m.β)) with hlow | hhigh
  · exact leastPowerBound_two_one_of_low hζ hξ hη hβ hp₀ hω hlow h0
  · exact LeastInfimum.leastPowerBound_two_one_of_high
      hζ hξ hη hβ hp₀ hω hhigh h0

/-- In the low-softness regime the rational two-action factor is dominated by
the universal one-step factor `1 + 2β`. -/
lemma rationalFactor_le_universal_of_low {m : MetricPar}
    (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hlow : m.β ≤ m.η * (1 + m.β)) :
    RationalCap.rationalFactor (m.β / m.η) ≤ 1 + 2 * m.β := by
  have hs : m.β / m.η ≤ 1 + m.β := by
    rw [div_le_iff₀ hη]
    simpa [mul_comm] using hlow
  calc
    RationalCap.rationalFactor (m.β / m.η) ≤ min (m.β / m.η) 2 :=
      RationalCap.rationalFactor_le_min _
    _ ≤ m.β / m.η := min_le_left _ _
    _ ≤ 1 + m.β := hs
    _ ≤ 1 + 2 * m.β := by linarith

/-- In the low-softness regime the certified rational scalar pace is exactly
the universal pace, so its one-step estimate introduces no gap. -/
lemma rationalPace_eq_universal_of_low {m : MetricPar}
    (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hlow : m.β ≤ m.η * (1 + m.β)) :
    RationalCap.rationalPace m = 1 + 2 * m.β := by
  unfold RationalCap.rationalPace meanPace
  exact max_eq_left (rationalFactor_le_universal_of_low hη hβ hlow)

/-- The rational scalar pace equals the universal pace exactly when its factor
is dominated by that pace. -/
lemma rationalPace_eq_universal_iff {m : MetricPar} :
    RationalCap.rationalPace m = 1 + 2 * m.β ↔
      RationalCap.rationalFactor (m.β / m.η) ≤ 1 + 2 * m.β := by
  unfold RationalCap.rationalPace meanPace
  constructor
  · intro h
    have hc := le_max_right (1 + 2 * m.β)
      (RationalCap.rationalFactor (m.β / m.η))
    rw [h] at hc
    exact hc
  · intro h
    exact max_eq_left h

/-- The certified rational pace is strictly above the universal pace exactly
when the rational factor itself is strictly above that universal pace. -/
lemma universal_lt_rationalPace_iff {m : MetricPar} :
    1 + 2 * m.β < RationalCap.rationalPace m ↔
      1 + 2 * m.β < RationalCap.rationalFactor (m.β / m.η) := by
  unfold RationalCap.rationalPace meanPace
  by_cases h : RationalCap.rationalFactor (m.β / m.η) ≤ 1 + 2 * m.β
  · rw [max_eq_left h]
    simp only [lt_self_iff_false, false_iff]
    exact not_lt_of_ge h
  · have hl : 1 + 2 * m.β < RationalCap.rationalFactor (m.β / m.η) :=
      lt_of_not_ge h
    rw [max_eq_right hl.le]

/-- In the non-dominated high-softness case, the exact first-step level bound
has a strict pace gap between its universal lower bound and its certified
rational-cap upper bound.  This is a sandwich for the level value, not a claim
that either endpoint is attained. -/
theorem leastLevelBound_two_one_high_sandwich_of_factor_lt {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hhigh : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hfactor : 1 + 2 * m.β < RationalCap.rationalFactor (m.β / m.η)) :
    (1 + 2 * m.β) * ε₀ ≤ LeastInfimum.leastLevelBound m 2 ε₀ 1 ∧
      LeastInfimum.leastLevelBound m 2 ε₀ 1 ≤ RationalCap.rationalPace m * ε₀ ∧
      1 + 2 * m.β < RationalCap.rationalPace m := by
  have hleast := LeastInfimum.isLeastEvenBoundsAtMost_inf (m := m) (K := 2)
    (ε₀ := ε₀) hζ hξ hη hβ hp₀ hω h0 (by omega)
  have hupper := hleast.2 _ _
    (RationalCap.rational_evenBoundsAtMost_two_of_high hξ hη hβ hhigh h0) 1
  have hlower := BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 (K := 2) (by omega) hleast.1 1
  simp only [pow_one] at hupper hlower
  exact ⟨hlower.1, hupper.1, universal_lt_rationalPace_iff.2 hfactor⟩

end SafeAgents.Rough.HorizonOne
