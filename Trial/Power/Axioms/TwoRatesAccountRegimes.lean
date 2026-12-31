import Trial.Power.Axioms.TwoRatesAccount

/-!
# Constant-increment accounts: exact values and the three rate regimes

The general account results in `TwoRatesAccount.lean` give a sum and a boundedness
criterion. For a constant increment `u = c`, the sum evaluates explicitly. This
file proves the geometric closed form and residual, the finite limit in the
contracting regime, the linear law at ratio one, and divergence when the ratio is
at least one. The final theorems express the three regimes directly in terms of
`ωr` and `ζ * ωH` for a mere wait.
-/

namespace SafeAgents.TwoRates.AccountConstant

open Filter
open scoped Topology

/-- A constant increment gives a constant times a finite geometric sum. -/
theorem account_const_eq_geomSum (r c : ℝ) (K : ℕ) :
    account r (fun _ => c) K = c * geomSum r (K + 1) := by
  induction K with
  | zero => simp [account, geomSum]
  | succ K ih =>
      calc
        account r (fun _ => c) (K + 1) =
            c + r * (c * geomSum r (K + 1)) := by rw [account_succ, ih]
        _ = c * (1 + r * geomSum r (K + 1)) := by ring
        _ = c * geomSum r (K + 2) := by
          have h := geomSum_succ_eq r (K + 1)
          rw [show K + 2 = (K + 1) + 1 by omega, h]

/-- The explicit rational closed form away from ratio one. -/
theorem account_const_eq_div {r : ℝ} (hr : r ≠ 1) (c : ℝ) (K : ℕ) :
    account r (fun _ => c) K = c * ((1 - r ^ (K + 1)) / (1 - r)) := by
  rw [account_const_eq_geomSum, ← mul_div_assoc]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  apply (eq_div_iff hden).2
  calc
    c * geomSum r (K + 1) * (1 - r) =
        c * ((1 - r) * geomSum r (K + 1)) := by ring
    _ = c * (1 - r ^ (K + 1)) := by rw [geomSum_mul_one_sub]

/-- The exact algebraic residual from the geometric-series value. When
`0 ≤ r < 1`, this is the tail between the limit and the finite-time account. -/
theorem account_const_limit_sub {r : ℝ} (hr : r ≠ 1) (c : ℝ) (K : ℕ) :
    c * (1 / (1 - r)) - account r (fun _ => c) K =
      c * (r ^ (K + 1) / (1 - r)) := by
  rw [account_const_eq_div hr]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hden]
  ring

/-- In the contracting regime the constant-increment account converges to its
infinite geometric sum. -/
theorem tendsto_account_const_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (c : ℝ) :
    Tendsto (account r (fun _ => c)) atTop (nhds (c * (1 / (1 - r)))) := by
  simpa only [Function.comp_def, ← account_const_eq_geomSum] using
    ((geomSum_tendsto_inv hr0 hr1).const_mul c).comp (tendsto_add_atTop_nat 1)

/-- At ratio one the account is exactly linear, including its initial value. -/
theorem account_const_one (c : ℝ) (K : ℕ) :
    account 1 (fun _ => c) K = c * ((K : ℝ) + 1) := by
  induction K with
  | zero => simp [account]
  | succ K ih =>
      rw [account_succ, ih]
      push_cast
      ring

/-- For ratio at least one and a positive constant increment, the account tends
to infinity. This includes both linear critical growth and exponential growth. -/
theorem tendsto_account_const_of_one_le {r c : ℝ} (hr : 1 ≤ r) (hc : 0 < c) :
    Tendsto (account r (fun _ => c)) atTop atTop := by
  simpa only [Function.comp_def, ← account_const_eq_geomSum] using
    (Filter.Tendsto.const_mul_atTop hc (geomSum_tendsto_atTop hr)).comp
      (tendsto_add_atTop_nat 1)

/-- The mere-wait weight ratio equals one exactly at equality of the two rates. -/
theorem mereWaitRatio_eq_one_iff {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    expFactor ωH d ^ ζ / expFactor ωr d = 1 ↔ ζ * ωH = ωr := by
  have hg : expFactor ωr d ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_one_iff_eq hg, expFactor_rpow]
  exact exp_wait_eq hd

/-- At the critical rate equality, the mere-wait account with constant increment
is exactly linear. -/
theorem account_mereWait_const_eq_linear_of_rate_eq {ζ ωH ωr d c : ℝ}
    (hd : 0 < d) (hrate : ζ * ωH = ωr) (K : ℕ) :
    account (expFactor ωH d ^ ζ / expFactor ωr d) (fun _ => c) K =
      c * ((K : ℝ) + 1) := by
  rw [(mereWaitRatio_eq_one_iff hd).2 hrate]
  exact account_const_one c K

/-- Below the critical rate, the mere-wait account with constant increment has
the explicit finite limit `c / (1 - a / g)`. -/
theorem tendsto_account_mereWait_const_of_rate_lt {ζ ωH ωr d c : ℝ}
    (hd : 0 < d) (hrate : ωr < ζ * ωH) :
    Tendsto (account (expFactor ωH d ^ ζ / expFactor ωr d) (fun _ => c)) atTop
      (nhds (c * (1 / (1 - expFactor ωH d ^ ζ / expFactor ωr d)))) := by
  have ha0 : 0 < expFactor ωH d ^ ζ := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < expFactor ωr d := Real.exp_pos _
  have hr0 : 0 ≤ expFactor ωH d ^ ζ / expFactor ωr d := (div_pos ha0 hg0).le
  have hr1 : expFactor ωH d ^ ζ / expFactor ωr d < 1 := by
    rw [div_lt_one hg0]
    exact (expFactor_rpow_lt_expFactor_iff hd).2 hrate
  exact tendsto_account_const_of_lt_one hr0 hr1 c

/-- At or above the critical rate, a positive constant increment makes the
mere-wait account tend to infinity. -/
theorem tendsto_account_mereWait_const_atTop_of_rate_le {ζ ωH ωr d c : ℝ}
    (hd : 0 < d) (hrate : ζ * ωH ≤ ωr) (hc : 0 < c) :
    Tendsto (account (expFactor ωH d ^ ζ / expFactor ωr d) (fun _ => c)) atTop atTop := by
  have hg0 : 0 < expFactor ωr d := Real.exp_pos _
  have hga : expFactor ωr d ≤ expFactor ωH d ^ ζ :=
    (expFactor_le_expFactor_rpow_iff hd).2 hrate
  have hr : 1 ≤ expFactor ωH d ^ ζ / expFactor ωr d := by
    rw [le_div_iff₀ hg0]
    simpa using hga
  exact tendsto_account_const_of_one_le hr hc

end SafeAgents.TwoRates.AccountConstant
