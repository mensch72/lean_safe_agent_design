import Trial.Rules.RoughTwoActionScalar
import Trial.Rules.RoughPacedEven

/-!
# A uniform two-action bound from the paced iteration layer

This file proves the missing transfer from the finite two-action tilted-mean estimate to
`EvenBoundsAtMost`.  The factor `uniformTwoFactor` is `1` below exponent one and `min s 2`
above it.  Consequently the same formula recovers the exact low-softness bounds and gives the
strictly smaller high-softness pace `m10Pace`.

The lower bound remains `(1 + 2β)^n ε₀`; equality with the new upper bound in the strict
high-softness regime is not proved here.
-/

namespace SafeAgents.Rough.UniformTwoAction

open Hierarchy Constrained OpenHier Finset

/-- A regime-independent two-action mean factor: the generic factor below exponent one and the
finite two-action factor above it. -/
noncomputable def uniformTwoFactor (s : ℝ) : ℝ := max 1 (min s 2)

lemma one_le_uniformTwoFactor (s : ℝ) : 1 ≤ uniformTwoFactor s :=
  le_max_left _ _

lemma uniformTwoFactor_eq_m10Factor {m : MetricPar} (hs : 1 ≤ m.β / m.η) :
    uniformTwoFactor (m.β / m.η) = m10Factor m := by
  rw [uniformTwoFactor, m10Factor, max_eq_right (le_min hs (by norm_num))]

/-- Every menu with at most two actions obeys the uniform factor bound.  Non negativity of the
input error follows from any one of the positive `Upto` hypotheses. -/
theorem menuMeanBound_two_uniform (Ar : Type) {s : ℝ} (hs : 0 ≤ s) :
    MenuMeanBound Ar 2 s (uniformTwoFactor s) := by
  classical
  intro t ht hcard b q q' hq hq' h
  have he : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (h a ha))
  by_cases hs1 : 1 ≤ s
  · have hf : uniformTwoFactor s = min s 2 := by
      rw [uniformTwoFactor, max_eq_right (le_min hs1 (by norm_num))]
    rw [hf]
    exact m10_tiltedMean_upto_of_card_le_two ht hcard hs1 he hq hq' h
  · have hs1' : s ≤ 1 := (lt_of_not_ge hs1).le
    have hf : uniformTwoFactor s = |1 - s| + s := by
      rw [uniformTwoFactor, min_eq_left (show s ≤ 2 by linarith), max_eq_left hs1',
        abs_of_nonneg (sub_nonneg.2 hs1')]
      ring
    rw [hf]
    exact tiltedMean_upto ht hs hq hq' h

/-- **Uniform certified upper bound for two-action menus.**  This is valid in every parameter
regime, with no high-softness hypothesis. -/
theorem evenBoundsAtMost_two_uniform {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀
      (fun n => (meanPace m.β (uniformTwoFactor (m.β / m.η))) ^ n * ε₀)
      (pacedPower m.β (meanPace m.β (uniformTwoFactor (m.β / m.η))) ε₀) := by
  apply evenBoundsAtMost_meanPace hξ hη hβ h0 (one_le_uniformTwoFactor _)
  intro Ar
  exact menuMeanBound_two_uniform Ar (div_nonneg hβ hη.le)

/-- **High-softness improvement.**  The certified long-term pace is `m10Pace`, strictly below
`evenPace` on the strict high-softness side by `m10Pace_lt_evenPace`. -/
theorem evenBoundsAtMost_two_high_uniform {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀ (fun n => m10Pace m ^ n * ε₀)
      (pacedPower m.β (m10Pace m) ε₀) := by
  have h := evenBoundsAtMost_two_uniform (m := m) (ε₀ := ε₀) hξ hη hβ.le h0
  have hs : 1 ≤ m.β / m.η := (m10_one_lt_ratio_of_high hη hβ hregime).le
  rw [uniformTwoFactor_eq_m10Factor hs] at h
  simpa only [meanPace, m10Pace] using h

lemma uniformTwoFactor_le_one_add_two_mul {m : MetricPar} (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (h : m.β ≤ m.η * (1 + m.β)) :
    uniformTwoFactor (m.β / m.η) ≤ 1 + 2 * m.β := by
  have hs : m.β / m.η ≤ 1 + m.β := by
    rw [div_le_iff₀ hη]
    simpa [mul_comm] using h
  rw [uniformTwoFactor]
  refine max_le (by linarith) ?_
  exact (min_le_left _ _).trans (hs.trans (by linarith))

lemma pacedPower_one_add_two_mul {β ε₀ : ℝ} (hβ : 0 < β) (n : ℕ) :
    pacedPower β (1 + 2 * β) ε₀ n = (1 + 2 * β) ^ n * ε₀ := by
  rw [pacedPower]
  have h2 : 2 * β ≠ 0 := by positivity
  rw [show 1 + 2 * β - 1 = 2 * β by ring, div_self h2, one_mul]
  ring

/-- **Low-softness consistency check.**  The uniform construction specializes to exactly the
already known least sequences `(1 + 2β)^n ε₀` for both level and power. -/
theorem evenBoundsAtMost_two_low_uniform {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hregime : m.β ≤ m.η * (1 + m.β)) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀ (fun n => (1 + 2 * m.β) ^ n * ε₀)
      (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have h := evenBoundsAtMost_two_uniform (m := m) (ε₀ := ε₀) hξ hη hβ.le h0
  have hf := uniformTwoFactor_le_one_add_two_mul hη hβ.le hregime
  have hp : meanPace m.β (uniformTwoFactor (m.β / m.η)) = 1 + 2 * m.β :=
    max_eq_left hf
  rw [hp] at h
  have hF : pacedPower m.β (1 + 2 * m.β) ε₀ =
      (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
    funext n
    exact pacedPower_one_add_two_mul hβ n
  rwa [hF] at h

/-- The paced power bound is monotone in its pace. -/
lemma pacedPower_mono_pace {β ε₀ g G : ℝ} (hβ : 0 ≤ β) (h0 : 0 ≤ ε₀)
    (hg : 1 + 2 * β ≤ g) (hgG : g ≤ G) (n : ℕ) :
    pacedPower β g ε₀ n ≤ pacedPower β G ε₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pacedPower_succ hβ hg, pacedPower_succ hβ (hg.trans hgG)]
      have hg0 : 0 ≤ g := by linarith
      have hp : g ^ n * ε₀ ≤ G ^ n * ε₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg0 hgG n) h0
      have hb : β * (g ^ n * ε₀) ≤ β * (G ^ n * ε₀) :=
        mul_le_mul_of_nonneg_left hp hβ
      exact add_le_add ih (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))

/-- The power bound accompanying `m10Pace` is no larger than the generic power bound. -/
lemma pacedPower_m10Pace_le_evenPower {m : MetricPar} {ε₀ : ℝ}
    (hη : 0 < m.η) (hβ : 0 < m.β) (hregime : m.η * (1 + m.β) ≤ m.β)
    (h0 : 0 ≤ ε₀) (n : ℕ) :
    pacedPower m.β (m10Pace m) ε₀ n ≤ evenPower m ε₀ n := by
  have hbase : 1 + 2 * m.β ≤ m10Pace m := le_max_left _ _
  have h := pacedPower_mono_pace hβ.le h0 hbase
    (m10Pace_le_evenPace hη hβ hregime) n
  simpa only [evenPower, pacedPower] using h

end SafeAgents.Rough.UniformTwoAction
