import Trial.Rules.RoughBothLeast
import Trial.Rules.RoughGrowsLeast

/-!
# `powerSharp` is not the least bound for the power when chances and times are wrong
-/

namespace SafeAgents
namespace Rough
namespace PowerLeastStrict

open Hierarchy Constrained Finset

variable {m : MetricPar} {ε ε₀ : ℝ}

theorem ruleP_zero (m : MetricPar) (ε ε₀ : ℝ) : ruleP m ε ε₀ 0 = ε₀ := rfl

theorem ruleL_zero (m : MetricPar) (ε ε₀ : ℝ) : ruleL m ε ε₀ 0 = ε₀ := rfl

/-- **`ruleP` is nowhere above `powerSharp`.** -/
theorem ruleP_le_powerSharp {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) : ∀ n, ruleP m ε ε₀ n ≤ powerSharp m ε ε₀ n
  | 0 => by rw [ruleP_zero, powerSharp_zero]
  | n + 1 => by
    have ih := ruleP_le_powerSharp hβ hη hε h0 n
    have hL := (rule_le_sharp (m := m) hβ hη hε h0 n).2
    rw [ruleP_succ, powerSharp_succ, shiftOf]
    have hA : 2 * (m.β * (ruleL m ε ε₀ n + ε / m.η)) ≤
        2 * (m.β * (sharp m ε ε₀ n + ε / m.η)) := by
      have : m.β * (ruleL m ε ε₀ n + ε / m.η) ≤ m.β * (sharp m ε ε₀ n + ε / m.η) :=
        mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) hβ
      linarith
    linarith

/-- At one move `ruleP` and `powerSharp` agree. -/
theorem ruleP_one (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 1 = powerSharp m ε ε₀ 1 := by
  have hs : sharp m ε ε₀ 0 = ε₀ := by simp [sharp]
  rw [show (1 : ℕ) = 0 + 1 from rfl, ruleP_succ, powerSharp_succ, ruleP_zero, powerSharp_zero,
    ruleL_zero, shiftOf, hs]
  ring

/-- If `β = 0`, `powerSharp` is `ε₀ + n ε`. -/
theorem powerSharp_beta_zero {m : MetricPar} (hβ : m.β = 0) (ε ε₀ : ℝ) :
    ∀ n, powerSharp m ε ε₀ n = ε₀ + n * ε
  | 0 => by rw [powerSharp_zero]; ring
  | n + 1 => by
    rw [powerSharp_succ, powerSharp_beta_zero hβ ε ε₀ n, hβ]
    push_cast
    ring

/-- If `β = 0`, `ruleP` is `ε₀ + n ε`, the same as `powerSharp`. -/
theorem ruleP_beta_zero {m : MetricPar} (hβ : m.β = 0) (ε ε₀ : ℝ) :
    ∀ n, ruleP m ε ε₀ n = ε₀ + n * ε
  | 0 => by rw [ruleP_zero]; ring
  | n + 1 => by
    rw [ruleP_succ, ruleP_beta_zero hβ ε ε₀ n, shiftOf, hβ]
    push_cast
    ring

theorem powerSharp_eq_ruleP_of_beta_zero {m : MetricPar} (hβ : m.β = 0) (ε ε₀ : ℝ) (n : ℕ) :
    powerSharp m ε ε₀ n = ruleP m ε ε₀ n := by
  rw [powerSharp_beta_zero hβ, ruleP_beta_zero hβ]

theorem powerSharp_eq_ruleP_of_eps_zero {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀)
    (n : ℕ) : powerSharp m 0 ε₀ n = ruleP m 0 ε₀ n := by
  have hvalid : Bounds m ε₀ (ruleL m 0 ε₀) (ruleP m 0 ε₀) := by
    intro N N' hpar hNear hN hN' hS hS' hL p p' hc hc' s
    subst hpar
    have hb := near_both hNear hL hN hN' hS hS' hξ hη hβ.le le_rfl h0 hc hc' s
    exact ⟨hb.2.2.1, hb.2.1⟩
  have hleast := ((bounds_iff hζ hξ hη hβ hp₀ hω h0).1 hvalid n).2
  rw [powerSharp_exact hη ε₀ n]
  refine le_antisymm hleast ?_
  simpa [powerSharp_exact hη ε₀ n] using ruleP_le_powerSharp hβ.le hη le_rfl h0 n

/-- At one move `ruleL` is strictly below `sharp` when `β > 0` and `ε > 0`. -/
theorem ruleL_one_lt_sharp {m : MetricPar} (hβ : 0 < m.β) (hη : 0 < m.η)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) :
    ruleL m ε ε₀ 1 < sharp m ε ε₀ 1 := by
  set μ := max 1 (1 / m.η) with hμ
  have hμ1 : 1 / m.η ≤ μ := le_max_right _ _
  have hμpos : 0 < μ := zero_lt_one.trans_le (le_max_left _ _)
  have hs0 : 0 ≤ 2 * (m.β * (ε₀ + ε / m.η)) := by
    have : 0 ≤ ε₀ + ε / m.η := add_nonneg h0 (div_nonneg hε.le hη.le)
    positivity
  have hA : ruleL m ε ε₀ 1 = ε₀ + ε + 2 * (m.β * (ε₀ + ε / m.η)) * μ + ε / m.η := by
    change ruleL m ε ε₀ (0 + 1) = ε₀ + ε + 2 * (m.β * (ε₀ + ε / m.η)) * μ + ε / m.η
    rw [ruleL_succ]
    have hmax : max (ruleP m ε ε₀ 0 + ε + shiftOf m ε (ruleL m ε ε₀ 0) * μ)
        (ruleL m ε ε₀ 0 + shiftOf m ε (ruleL m ε ε₀ 0) / m.η) =
        ruleP m ε ε₀ 0 + ε + shiftOf m ε (ruleL m ε ε₀ 0) * μ := by
      apply max_eq_left
      rw [ruleP_zero, ruleL_zero, shiftOf]
      rw [div_eq_mul_one_div]
      have h2 : 2 * (m.β * (ε₀ + ε / m.η)) * (1 / m.η) ≤
          2 * (m.β * (ε₀ + ε / m.η)) * μ := mul_le_mul_of_nonneg_left hμ1 hs0
      linarith
    rw [hmax, ruleP_zero, ruleL_zero, shiftOf]
  rw [hA, sharp]
  have hpace : pace m = 1 + 2 * m.β * μ := rfl
  rw [hpace]
  have hexp : ε₀ + ((1 + 1 / m.η) * ε) = ε₀ + ε + ε / m.η := by ring
  rw [pow_one]
  simp only [Nat.cast_one, one_mul]
  rw [hexp]
  have hdiff : (1 + 2 * m.β * μ) * (ε₀ + ε + ε / m.η) -
      (ε₀ + ε + 2 * (m.β * (ε₀ + ε / m.η)) * μ + ε / m.η) = 2 * m.β * μ * ε := by
    ring
  have hpos : 0 < 2 * m.β * μ * ε := by positivity
  linarith

/-- At two moves `ruleP` is strictly below `powerSharp` when `β > 0` and `ε > 0`. -/
theorem ruleP_two_lt_powerSharp {m : MetricPar} (hβ : 0 < m.β) (hη : 0 < m.η)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) :
    ruleP m ε ε₀ 2 < powerSharp m ε ε₀ 2 := by
  have h1 : ruleP m ε ε₀ 1 = powerSharp m ε ε₀ 1 := ruleP_one m ε ε₀
  have hL : ruleL m ε ε₀ 1 < sharp m ε ε₀ 1 := ruleL_one_lt_sharp hβ hη hε h0
  rw [show (2 : ℕ) = 1 + 1 from rfl, ruleP_succ, powerSharp_succ, shiftOf, h1]
  have hlt : m.β * (ruleL m ε ε₀ 1 + ε / m.η) <
      m.β * (sharp m ε ε₀ 1 + ε / m.η) :=
    mul_lt_mul_of_pos_left (add_lt_add_left hL (ε / m.η)) hβ
  linarith

/-- The gap `powerSharp - ruleP` does not decrease with the number of moves. -/
theorem gap_succ {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) :
    powerSharp m ε ε₀ n - ruleP m ε ε₀ n ≤
      powerSharp m ε ε₀ (n + 1) - ruleP m ε ε₀ (n + 1) := by
  have hL := (rule_le_sharp (m := m) hβ hη hε h0 n).2
  rw [powerSharp_succ, ruleP_succ, shiftOf]
  have h : m.β * (ruleL m ε ε₀ n + ε / m.η) ≤
      m.β * (sharp m ε ε₀ n + ε / m.η) :=
    mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) hβ
  linarith

/-- **For `n ≥ 2`, `β > 0` and `ε > 0`, `ruleP` is strictly below `powerSharp`.** -/
theorem ruleP_lt_powerSharp {m : MetricPar} (hβ : 0 < m.β) (hη : 0 < m.η)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 2 ≤ n) :
    ruleP m ε ε₀ n < powerSharp m ε ε₀ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => exact ruleP_two_lt_powerSharp hβ hη hε h0
  | succ k ih =>
    have ih' : ruleP m ε ε₀ (k + 2) < powerSharp m ε ε₀ (k + 2) := ih (by omega)
    have hs := gap_succ hβ.le hη hε.le h0 (k + 2)
    rw [show k + 1 + 2 = (k + 2) + 1 by omega]
    linarith

end PowerLeastStrict
end Rough
end SafeAgents
