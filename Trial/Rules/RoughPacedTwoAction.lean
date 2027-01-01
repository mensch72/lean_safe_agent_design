import Trial.Rules.RoughPacedEven
import Trial.Rules.RoughTwoActionScalar
import Trial.Rules.RoughActionBudgetGap

namespace SafeAgents.Rough

/-- The two-action tilted-mean estimate, packaged as `MenuMeanBound` for budget two. -/
theorem menuMeanBound_two (Ar : Type) {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound Ar 2 s (min s 2) := by
  intro t ht hcard b q q' hq hq' h
  classical
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    have h1 := (upto_iff (hq a ha) (hq' a ha)).1 (h a ha)
    exact (abs_nonneg _).trans h1
  exact m10_tiltedMean_upto_of_card_le_two ht hcard hs hb hq hq' h

/-- The two-action pace `m10Pace` is a valid long-term pace whenever the tilted exponent is at
least one. -/
theorem evenBoundsAtMost_m10Pace {m : MetricPar} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (hs : 1 ≤ m.β / m.η) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀ (fun n => (m10Pace m) ^ n * ε₀)
      (pacedPower m.β (m10Pace m) ε₀) := by
  have hc : 1 ≤ min (m.β / m.η) 2 := le_min hs (by norm_num)
  have h := evenBoundsAtMost_meanPace (m := m) (K := 2) (ε₀ := ε₀)
    (c := min (m.β / m.η) 2) hξ hη hβ h0 hc (fun Ar => menuMeanBound_two Ar hs)
  simpa [m10Pace, m10Factor, meanPace] using h

/-- In the high-softness regime, `m10Pace` is a valid two-action pace, improving the generic
upper pace `2β/η - 1`. -/
theorem evenBoundsAtMost_high_m10_upper {m : MetricPar} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hregime : m.η * (1 + m.β) ≤ m.β) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀ (fun n => (m10Pace m) ^ n * ε₀)
      (pacedPower m.β (m10Pace m) ε₀) :=
  evenBoundsAtMost_m10Pace hξ hη hβ.le
    (le_of_lt (m10_one_lt_ratio_of_high hη hβ hregime)) h0

end SafeAgents.Rough
