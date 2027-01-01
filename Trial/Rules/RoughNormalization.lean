import Trial.Rules.RoughSoftStructural

/-!
# Parameter normalizations for the fixed-horizon soft missing-waypoint problem

This file records two different kinds of normalization.  The one-sided recurrence is
homogeneous in its error inputs, and the soft rule is invariant under the corresponding
rescaling of its scores.  At zero missing share the all-hierarchy least bound is exactly
zero at every horizon.  No general invariance of `LeastSoftMissingBoundAt` under a change
of `β` is asserted: changing `β` also changes the consistent-policy fixed point.
-/

namespace SafeAgents.Rough.Normalization

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough.RecurrenceGap
open SafeAgents.Rough.SoftStructural
open SafeAgents.Rough.MissingSoft

variable {m : MetricPar} {δ : ℝ}

/-- The bit loss at zero missing share. -/
theorem m7_bitsLost_zero : bitsLost 0 = 0 := by
  norm_num [bitsLost]

/-- Both components of the one-sided recurrence vanish when both error inputs vanish. -/
theorem m7_wayBounds_zero_input (m : MetricPar) (n : ℕ) :
    wayPower m 0 0 n = 0 ∧ wayLevel m 0 0 n = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hh : wayHalf m 0 0 (n + 1) = 0 := by
        simp [wayHalf, ih.2]
      constructor
      · rw [wayPower_succ, hh, ih.1]
        ring
      · rw [wayLevel_succ, hh, ih.1, ih.2]
        norm_num

/-- The power component vanishes for zero error inputs. -/
theorem m7_wayPower_zero_input (m : MetricPar) (n : ℕ) : wayPower m 0 0 n = 0 :=
  (m7_wayBounds_zero_input m n).1

/-- The long-term component vanishes for zero error inputs. -/
theorem m7_wayLevel_zero_input (m : MetricPar) (n : ℕ) : wayLevel m 0 0 n = 0 :=
  (m7_wayBounds_zero_input m n).2

/-- At zero missing share, a numerical all-hierarchy bound is valid exactly when it is
nonnegative.  The forward direction uses the one-action lower bound; the reverse direction
relaxes the valid zero bound. -/
theorem m7_softMissingBoundAt_zero_delta_iff
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) {n : ℕ} {B : ℝ} :
    SoftMissingBoundAt m 0 n B ↔ 0 ≤ B := by
  constructor
  · intro h
    have hl := softMissingBoundAt_linear_lower hζ hξ hη hp hω
      (m := m) (δ := 0) (n := n) (B := B) (by norm_num) (by norm_num) h
    simpa [m7_bitsLost_zero] using hl
  · intro hB
    have hvalid := softMissingBoundAt_wayPower hζ hξ hη 0 hβ
      (by norm_num) (by norm_num) n
    have hzero : wayPower m (bitsLost 0 / m.ζ) 0 n = 0 := by
      rw [m7_bitsLost_zero, zero_div]
      exact m7_wayPower_zero_input m n
    rw [hzero] at hvalid
    intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
    exact (hvalid H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc' hw s hs j).trans hB

/-- The exact least all-hierarchy soft missing-waypoint bound at zero missing share is
zero at every horizon, for every nonnegative softness. -/
theorem m7_leastSoftMissingBoundAt_zero_delta
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (n : ℕ) :
    LeastSoftMissingBoundAt m 0 n 0 := by
  constructor
  · exact (m7_softMissingBoundAt_zero_delta_iff hζ hξ hη hp hω hβ).2 le_rfl
  · intro C hC
    exact (m7_softMissingBoundAt_zero_delta_iff hζ hξ hη hp hω hβ).1 hC

/-- The horizon-two case of the zero-share exact bound. -/
theorem m7_leastSoftMissingBoundAt_two_zero_delta
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) :
    LeastSoftMissingBoundAt m 0 2 0 :=
  m7_leastSoftMissingBoundAt_zero_delta hζ hξ hη hp hω hβ 2

/-- The explicit horizon-two upper candidate, obtained by evaluating `wayPower`.
This is a valid bound, not a claim that it is least. -/
theorem m7_softMissingBoundAt_two_explicit
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    SoftMissingBoundAt m δ 2
      (2 * (bitsLost δ / m.ζ) + 2 * m.β * (bitsLost δ / m.ζ)) := by
  have hε : 0 ≤ bitsLost δ / m.ζ :=
    div_nonneg (bitsLost_nonneg h0 h1) hζ.le
  have h := softMissingBoundAt_wayPower hζ hξ hη δ hβ h0 h1 2
  rwa [wayPower_two_missing m hε] at h

/-- Every least horizon-two bound lies between the explicit linear lower bound and the
explicit one-sided upper candidate.  The remaining problem is precisely the gap between
these two displayed expressions. -/
theorem m7_leastSoftMissingBoundAt_two_sandwich
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hB : LeastSoftMissingBoundAt m δ 2 B) :
    2 * (bitsLost δ / m.ζ) ≤ B ∧
      B ≤ 2 * (bitsLost δ / m.ζ) + 2 * m.β * (bitsLost δ / m.ζ) := by
  have hε : 0 ≤ bitsLost δ / m.ζ :=
    div_nonneg (bitsLost_nonneg h0 h1) hζ.le
  have h := leastSoftMissingBoundAt_sandwich hζ hξ hη hp hω hβ h0 h1 hB
  simpa [wayPower_two_missing m hε] using h

end SafeAgents.Rough.Normalization
