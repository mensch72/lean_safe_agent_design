import Trial.Rules.HierUnreliable
import Trial.Power.ByHandChecksAnalytic

namespace SafeAgents.ByHandChecksRemaining

open Hierarchy Constrained Finset
open Pile (One sit)
open OpenHier (keepTo)
open Doors

/-- The one-state door situation with `t` mornings still to come. -/
def doorSit (t : ℕ) (c : Bool) : Sit Unit (One (ℕ × Bool)) :=
  [(⟨(), (t, c)⟩ : Σ _i, One (ℕ × Bool) _i)]

/-- X196: at `ζ = 2` and `t = 10`, the steady plan has `V = 11`. -/
theorem x196_steady_V :
    (doors 2).V (keepTo fun _ => false) () (doorSit 10 false) = 11 := by
  convert V_steady (ζ := (2 : ℝ)) (by norm_num) false 10 false [] using 1 <;>
    norm_num [doorSit]

/-- X196: the finite coin plan has `V = 2047 / 1024`, strictly below its infinite-horizon
bound `2`; it is not literally equal to `2` at `t = 10`. -/
theorem x196_toss_V :
    (doors 2).V toss () (doorSit 10 false) = 2047 / 1024 := by
  change (doors 2).V toss ()
    ((⟨(), (10, false)⟩ : Σ _i, One (ℕ × Bool) _i) :: []) = _
  rw [V_toss]
  norm_num [Finset.sum_range_succ, Real.rpow_neg_one]

/-- X196: for every finite horizon at `ζ = 2`, the coin value is below `2`. -/
theorem x196_toss_V_lt_two (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (doors 2).V toss ()
      ((⟨(), (t, c)⟩ : Σ _i, One (ℕ × Bool) _i) :: up) < 2 := by
  have h := V_toss_lt (ζ := (2 : ℝ)) (by norm_num) t c up
  norm_num [Real.rpow_neg_one] at h
  exact h

/-- In the one-person doors example, aggregate power `P` is just `levelI ζ V`. -/
theorem doors_P_eq_levelI (p : Sit Unit (One (ℕ × Bool)) → Bool → ℝ)
    (s : Sit Unit (One (ℕ × Bool))) :
    (doors 2).P p s = levelI 2 ((doors 2).V p () s) := by
  rw [OpenHier.P_eq]
  change levelP 1 (fun _ : Unit => 1)
    (fun _ : Unit => levelI 2 ((doors 2).V p () s)) = _
  rw [levelP_const (by norm_num : (1 : ℝ) ≠ 0)]
  norm_num

/-- X196: the infinite-horizon coin bound `V = 2` gives exactly `0.5` bits. -/
theorem x196_coin_bound_power : levelI 2 2 = 1 / 2 := by
  rw [levelI, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Exact rational certificates for the two logarithms used in X196. -/
theorem x196_logb_two_finite_coin :
    (99 : ℝ) / 100 < Real.logb 2 (2047 / 1024) ∧
      Real.logb 2 (2047 / 1024) < 1 := by
  constructor
  · apply ByHandChecks.div_lt_logb_of_pow_lt (by norm_num) (by norm_num)
      (m := 99) (n := 100) (by norm_num)
    norm_num [div_pow]
  · have h := ByHandChecks.logb_lt_div_of_pow_lt (b := (2 : ℝ)) (x := (2047 / 1024 : ℝ))
      (by norm_num) (by norm_num) (m := 1) (n := 1) (by norm_num) (by norm_num)
    norm_num at h
    exact h

/-- Exact rational certificates for `log₂ 11`, strong enough to justify rounding the
steady power to `1.73` bits. -/
theorem x196_logb_eleven :
    (69 : ℝ) / 20 < Real.logb 2 11 ∧ Real.logb 2 11 < (173 : ℝ) / 50 := by
  constructor
  · apply ByHandChecks.div_lt_logb_of_pow_lt (by norm_num) (by norm_num)
      (m := 69) (n := 20) (by norm_num)
    norm_num
  · apply ByHandChecks.logb_lt_div_of_pow_lt (by norm_num) (by norm_num)
      (m := 173) (n := 50) (by norm_num)
    norm_num

/-- X196: the finite coin plan's power rounds to `0.50` bits and is strictly below the
power `0.5` attached to the infinite-horizon bound. -/
theorem x196_toss_power_bounds :
    495 / 1000 < (doors 2).P toss (doorSit 10 false) ∧
      (doors 2).P toss (doorSit 10 false) < 1 / 2 := by
  rw [doors_P_eq_levelI, x196_toss_V]
  have h := x196_logb_two_finite_coin
  unfold levelI
  constructor <;> linarith [h.1, h.2]

/-- X196: the steady plan's power lies between `1.725` and `1.73`, hence rounds to
`1.73` bits (and in particular lies between `1.72` and `1.73`). -/
theorem x196_steady_power_bounds :
    1725 / 1000 < (doors 2).P (keepTo fun _ => false) (doorSit 10 false) ∧
      (doors 2).P (keepTo fun _ => false) (doorSit 10 false) < 173 / 100 := by
  rw [doors_P_eq_levelI, x196_steady_V]
  have h := x196_logb_eleven
  unfold levelI
  constructor <;> linarith [h.1, h.2]

end SafeAgents.ByHandChecksRemaining
