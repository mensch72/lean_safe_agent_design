import Trial.Rules.HierUnreliable
import Trial.Power.ByHandChecksAnalytic

/-!
# Definitional-fidelity checks for the remaining by-hand claims

This file records the exact finite-horizon meaning of X196.  In particular,
the value `2` for the coin is a bound and a limit, not the value after ten
mornings.
-/

namespace SafeAgents.ByHandChecksAudit

open Hierarchy Constrained Finset
open SafeAgents.Doors
open SafeAgents.Pile (One)

/-- A one-model door situation with no states above it. -/
abbrev DoorSit := Sit Unit (One (ℕ × Bool))

/-- The door situation with `t` mornings to come and last door `c`. -/
def doorSit (t : ℕ) (c : Bool) : DoorSit :=
  [(⟨(), (t, c)⟩ : Σ i, One (ℕ × Bool) i)]

/-- X196: after ten mornings the steady plan has `V = 11`. -/
theorem x196_steady_V_ten :
    (doors 2).V (OpenHier.keepTo fun _ => false) () (doorSit 10 false) = 11 := by
  simp only [doorSit]
  rw [Doors.V_steady (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- At `ζ = 2`, the geometric ratio in `Doors.V_toss` is `1/2`. -/
theorem x196_toss_ratio : (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
  norm_num [Real.rpow_neg, Real.rpow_one]

/-- X196: the exact finite value after ten mornings is `2047/1024`, not `2`. -/
theorem x196_toss_V_ten :
    (doors 2).V toss () (doorSit 10 false) = 2047 / 1024 := by
  simp only [doorSit]
  rw [Doors.V_toss (ζ := (2 : ℝ)) 10 false [], x196_toss_ratio]
  norm_num [Finset.sum_range_succ]

/-- X196: the finite coin value is strictly below its limiting bound `2`. -/
theorem x196_toss_V_ten_lt_two :
    (doors 2).V toss () (doorSit 10 false) < 2 := by
  rw [x196_toss_V_ten]
  norm_num

/-- X196: in particular, the exact finite coin value is not `2`. -/
theorem x196_toss_V_ten_ne_two :
    (doors 2).V toss () (doorSit 10 false) ≠ 2 :=
  ne_of_lt x196_toss_V_ten_lt_two

/-- X196: the power associated with the limiting value `V = 2` is exactly `0.50`. -/
theorem x196_limit_power : levelI 2 2 = 1 / 2 := by
  norm_num [levelI, Real.logb_self_eq_one one_lt_two]

/-- X196: the actual finite coin power rounds to `0.50`, although it is strictly
below `1/2`. -/
theorem x196_toss_power_rounding :
    495 / 1000 < levelI 2 ((doors 2).V toss () (doorSit 10 false)) ∧
      levelI 2 ((doors 2).V toss () (doorSit 10 false)) < 1 / 2 := by
  rw [x196_toss_V_ten]
  constructor
  · have hlog : (99 : ℝ) / 100 < Real.logb 2 (2047 / 1024 : ℝ) := by
      apply SafeAgents.ByHandChecks.div_lt_logb_of_pow_lt (by norm_num) (by norm_num)
        (m := 99) (n := 100) (by norm_num)
      norm_num [div_pow]
    dsimp [levelI]
    linarith
  · have hlog : Real.logb 2 (2047 / 1024 : ℝ) < 1 := by
      have h := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2047 / 1024)
        (by norm_num : (2047 / 1024 : ℝ) < 2)
      rwa [Real.logb_self_eq_one one_lt_two] at h
    dsimp [levelI]
    linarith

/-- X196: the steady power after ten mornings lies strictly between `1.72`
and `1.73`, so it rounds to `1.73`. -/
theorem x196_steady_power_rounding :
    172 / 100 < levelI 2 ((doors 2).V (OpenHier.keepTo fun _ => false) () (doorSit 10 false)) ∧
      levelI 2 ((doors 2).V (OpenHier.keepTo fun _ => false) () (doorSit 10 false)) < 173 / 100 := by
  rw [x196_steady_V_ten]
  have hlower : (86 : ℝ) / 25 < Real.logb 2 11 := by
    apply SafeAgents.ByHandChecks.div_lt_logb_of_pow_lt (by norm_num) (by norm_num)
      (m := 86) (n := 25) (by norm_num)
    norm_num
  have hupper : Real.logb 2 11 < (173 : ℝ) / 50 := by
    apply SafeAgents.ByHandChecks.logb_lt_div_of_pow_lt (by norm_num) (by norm_num)
      (m := 173) (n := 50) (by norm_num)
    norm_num
  dsimp [levelI]
  constructor <;> linarith

end SafeAgents.ByHandChecksAudit
