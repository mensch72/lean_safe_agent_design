import Trial.Power.WideOwnError
import Trial.Rules.RoughSoftRuleSharp

/-!
# Two-action grid errors with a positive probability floor

The universal `2 * β * e` soft-rule estimate is sharp only when an action probability
can approach zero.  On a two-action menu, a positive floor for both probabilities gives
a strictly smaller explicit bound.  The bound comes from coupling the odds, rather than
from comparing the two normalizing sums separately.
-/

namespace SafeAgents.Rough.GridProbabilityBand

open Finset
open SafeAgents.Rough

/-- The largest probability ratio allowed by a floor `ρ` and an odds-ratio bound `R`. -/
noncomputable def ratioCap (ρ R : ℝ) : ℝ :=
  min ((1 - ρ) / ρ) (R / (1 - ρ + R * ρ))

theorem one_le_ratioCap_left {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) :
    1 ≤ (1 - ρ) / ρ := by
  rw [le_div_iff₀ hρ]
  linarith

theorem one_le_ratioCap_right {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hR : 1 ≤ R) : 1 ≤ R / (1 - ρ + R * ρ) := by
  have hρ1 : 0 < 1 - ρ := by linarith
  have hden : 0 < 1 - ρ + R * ρ := by positivity
  rw [le_div_iff₀ hden]
  have h := mul_le_mul_of_nonneg_right hR hρ1.le
  nlinarith

theorem one_le_ratioCap {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hR : 1 ≤ R) :
    1 ≤ ratioCap ρ R := by
  exact le_min (one_le_ratioCap_left hρ hρhalf) (one_le_ratioCap_right hρ hρhalf hR)

theorem ratioCap_pos {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hR : 1 ≤ R) :
    0 < ratioCap ρ R :=
  zero_lt_one.trans_le (one_le_ratioCap hρ hρhalf hR)

/-- The normalization part of the probability-ratio cap. -/
theorem ratio_le_cap_left {p q ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hp : ρ ≤ p) (hq : q ≤ 1 - ρ) : q ≤ ((1 - ρ) / ρ) * p := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  exact mul_le_mul hq hp hρ.le (by linarith)

/-- The odds part of the probability-ratio cap. -/
theorem ratio_le_cap_right {p q ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hR : 1 ≤ R) (hp : ρ ≤ p) (hq : ρ ≤ q)
    (hodds : q * (1 - p) ≤ R * p * (1 - q)) :
    q ≤ (R / (1 - ρ + R * ρ)) * p := by
  have hρ1 : 0 < 1 - ρ := by linarith
  have hden : 0 < 1 - ρ + R * ρ := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hp0 : 0 ≤ p := hρ.le.trans hp
  have hq0 : 0 ≤ q := hρ.le.trans hq
  have hRρ : R * ρ ≤ R * p := mul_le_mul_of_nonneg_left hp hR0
  have hprod : 0 ≤ (R - 1) * (p - ρ) :=
    mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 hp)
  have hdenle : 1 - ρ + R * ρ ≤ 1 - p + R * p := by nlinarith
  calc
    q * (1 - ρ + R * ρ) ≤ q * (1 - p + R * p) :=
      mul_le_mul_of_nonneg_left hdenle hq0
    _ = q * (1 - p) + R * p * q := by ring
    _ ≤ R * p * (1 - q) + R * p * q := add_le_add hodds le_rfl
    _ = R * p := by ring

/-- Both probability ratios are bounded by `ratioCap` when the odds ratios are bounded by `R`. -/
theorem upto_log_ratioCap {p q ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hR : 1 ≤ R) (hp : ρ ≤ p) (hq : ρ ≤ q) (hp1 : p ≤ 1 - ρ) (hq1 : q ≤ 1 - ρ)
    (hodds : q * (1 - p) ≤ R * p * (1 - q))
    (hodds' : p * (1 - q) ≤ R * q * (1 - p)) :
    Upto (Real.logb 2 (ratioCap ρ R)) q p := by
  have hcap : 0 < ratioCap ρ R := ratioCap_pos hρ hρhalf hR
  rw [Upto, Real.rpow_logb two_pos (by norm_num) hcap]
  constructor
  · unfold ratioCap
    rcases le_total ((1 - ρ) / ρ) (R / (1 - ρ + R * ρ)) with h | h
    · rw [min_eq_left h]
      exact ratio_le_cap_left hρ hρhalf hp hq1
    · rw [min_eq_right h]
      exact ratio_le_cap_right hρ hρhalf hR hp hq hodds
  · unfold ratioCap
    rcases le_total ((1 - ρ) / ρ) (R / (1 - ρ + R * ρ)) with h | h
    · rw [min_eq_left h]
      exact ratio_le_cap_left hρ hρhalf hq hp1
    · rw [min_eq_right h]
      exact ratio_le_cap_right hρ hρhalf hR hq hp hodds'

/-- The unnormalized weight of a Boolean action. -/
noncomputable def weight (β : ℝ) (Q : Bool → ℝ) (b : Bool) : ℝ :=
  (2 : ℝ) ^ (β * Q b)

theorem weight_pos (β : ℝ) (Q : Bool → ℝ) (b : Bool) : 0 < weight β Q b := by
  exact Real.rpow_pos_of_pos two_pos _

theorem softRule_bool_true (β : ℝ) (Q : Bool → ℝ) :
    softRule Finset.univ β Q true =
      weight β Q true / (weight β Q true + weight β Q false) := by
  simp [softRule, weight, Fintype.sum_bool]

theorem softRule_bool_false (β : ℝ) (Q : Bool → ℝ) :
    softRule Finset.univ β Q false =
      weight β Q false / (weight β Q true + weight β Q false) := by
  simp [softRule, weight, Fintype.sum_bool, add_comm]

theorem softRule_bool_false_eq_one_sub (β : ℝ) (Q : Bool → ℝ) :
    softRule Finset.univ β Q false = 1 - softRule Finset.univ β Q true := by
  have h := softRule_sum (t := (Finset.univ : Finset Bool)) Finset.univ_nonempty β Q
  rw [Fintype.sum_bool] at h
  linarith

/-- On two actions, a bound on each weight ratio gives the same bound on the odds ratio.
The two normalizing sums cancel. -/
theorem softRule_bool_odds_le {β r : ℝ} {Q Q' : Bool → ℝ}
    (hT : weight β Q' true ≤ r * weight β Q true)
    (hF : weight β Q false ≤ r * weight β Q' false) :
    softRule Finset.univ β Q' true * (1 - softRule Finset.univ β Q true) ≤
      (r * r) * (softRule Finset.univ β Q true *
        (1 - softRule Finset.univ β Q' true)) := by
  have hQ : 0 < weight β Q true + weight β Q false :=
    add_pos (weight_pos β Q true) (weight_pos β Q false)
  have hQ' : 0 < weight β Q' true + weight β Q' false :=
    add_pos (weight_pos β Q' true) (weight_pos β Q' false)
  have hrw : 0 ≤ r * weight β Q true := (weight_pos β Q' true).le.trans hT
  have hprod : weight β Q' true * weight β Q false ≤
      (r * r) * (weight β Q true * weight β Q' false) := by
    calc
      weight β Q' true * weight β Q false ≤
          (r * weight β Q true) * (r * weight β Q' false) :=
        mul_le_mul hT hF (weight_pos β Q false).le hrw
      _ = (r * r) * (weight β Q true * weight β Q' false) := by ring
  rw [← softRule_bool_false_eq_one_sub β Q,
    ← softRule_bool_false_eq_one_sub β Q']
  simp only [softRule_bool_true, softRule_bool_false]
  calc
    _ = (weight β Q' true * weight β Q false) /
        ((weight β Q' true + weight β Q' false) *
          (weight β Q true + weight β Q false)) := by
      field_simp [hQ.ne', hQ'.ne']
      <;> ring
    _ ≤ ((r * r) * (weight β Q true * weight β Q' false)) /
        ((weight β Q' true + weight β Q' false) *
          (weight β Q true + weight β Q false)) :=
      div_le_div_of_nonneg_right hprod (mul_pos hQ' hQ).le
    _ = _ := by
      field_simp [hQ.ne', hQ'.ne']
      <;> ring

end SafeAgents.Rough.GridProbabilityBand
