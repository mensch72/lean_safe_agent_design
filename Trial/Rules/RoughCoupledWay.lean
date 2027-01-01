import Trial.Rules.RoughMisplacedFixedHorizon
import Trial.Rules.RoughRecurrenceGap

/-!
# The coupled recurrence gives no new missing-waypoint bound

For missing waypoints the direct long-term error is zero.  In that regime the
coupled recurrence from the misplaced-chance development is exactly the
one-sided `way` recurrence, not a strictly smaller one.
-/

namespace SafeAgents.Rough.CoupledWay

open SafeAgents.Rough.MisplacedCoupled
open SafeAgents.Rough.MissingSoft
open SafeAgents.Rough.RecurrenceGap

variable (m : MetricPar) (ε ε₀ : ℝ)

/-- At zero direct long-term error, the coupled and one-sided recurrences coincide. -/
theorem coupled_eq_way (n : ℕ) :
    coupledPower m ε 0 ε₀ n = wayPower m ε ε₀ n ∧
      coupledLevel m ε 0 ε₀ n = wayLevel m ε ε₀ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hh : coupledHalf m ε 0 ε₀ (n + 1) = wayHalf m ε ε₀ (n + 1) := by
        simp [coupledHalf, wayHalf, ih.2]
      constructor
      · rw [coupledPower_succ, wayPower_succ, hh, ih.1]
      · rw [coupledLevel_succ, wayLevel_succ, hh, ih.1, ih.2]
        congr 1 <;> ring

/-- In particular, the coupled horizon-two missing-waypoint candidate is exactly
the already known `wayPower` candidate. -/
theorem coupledPower_two_eq_wayPower_two (hε : 0 ≤ ε) :
    coupledPower m ε 0 0 2 = wayPower m ε 0 2 :=
  (coupled_eq_way m ε 0 2).1

/-- Explicitly, both horizon-two candidates equal `2ε + 2βε`. -/
theorem coupledPower_two_missing_eq (hε : 0 ≤ ε) :
    coupledPower m ε 0 0 2 = 2 * ε + 2 * m.β * ε := by
  rw [coupledPower_two_eq_wayPower_two m ε hε, wayPower_two_missing m hε]

end SafeAgents.Rough.CoupledWay
