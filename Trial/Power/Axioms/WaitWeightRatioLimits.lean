import Trial.Power.Axioms.WaitWeightResidualIdentities
import Trial.Power.Axioms.WaitWeightMinMax

/-!
# Division-free wait-weight factorisation and ratio limits

The successive wait-weight ratios decrease to the larger rate.  In fact their
excess over that rate has an explicit `O(1 / K)` bound, which is an equality
on the diagonal.  The first theorem also exposes the division-free form of the
usual off-diagonal closed formula, valid without any hypothesis on the rates.
-/

namespace SafeAgents.TwoRates.WaitWeightRatioLimits

open Filter SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightRatioAudit
open SafeAgents.TwoRates.WaitWeightMinMax

/-- The division-free closed factorisation of a wait weight.  Unlike the
quotient formula, this also covers the diagonal `a = g`. -/
theorem waitWeight_mul_sub (a g : ℝ) (K : ℕ) :
    (a - g) * waitWeight a g K = a ^ (K + 1) - g ^ (K + 1) := by
  induction K with
  | zero => simp [waitWeight_zero]
  | succ K ih =>
      calc
        (a - g) * waitWeight a g (K + 1) =
            a * ((a - g) * waitWeight a g K) + (a - g) * g ^ (K + 1) := by
              rw [waitWeight_succ]
              ring
        _ = a * (a ^ (K + 1) - g ^ (K + 1)) + (a - g) * g ^ (K + 1) := by rw [ih]
        _ = a ^ (K + 2) - g ^ (K + 2) := by
              rw [show K + 2 = (K + 1) + 1 by omega, pow_succ, pow_succ]
              ring

/-- The exact amount by which a successive wait-weight ratio exceeds the
larger rate is at most the smaller rate divided by `K + 1`. -/
theorem waitWeight_ratio_defect_le {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (K : ℕ) :
    waitWeight a g (K + 1) / waitWeight a g K - max a g ≤
      min a g / ((K : ℝ) + 1) := by
  have hmin : 0 < min a g := lt_min ha hg
  have hw : 0 < waitWeight a g K := waitWeight_pos ha.le hg K
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hlower := waitWeight_min_le ha.le hg.le K
  rw [waitWeight_succ_div_sub_max a g ha hg K]
  apply (div_le_div_iff₀ hw hK).2
  calc
    min a g ^ (K + 1) * ((K : ℝ) + 1) =
        min a g * (((K : ℝ) + 1) * min a g ^ K) := by rw [pow_succ]; ring
    _ ≤ min a g * waitWeight a g K :=
      mul_le_mul_of_nonneg_left hlower hmin.le

/-- On the diagonal the ratio-defect bound is exact, so the general bound is
sharp at every index. -/
theorem waitWeight_ratio_defect_diag {a : ℝ} (ha : a ≠ 0) (K : ℕ) :
    waitWeight a a (K + 1) / waitWeight a a K - a = a / ((K : ℝ) + 1) := by
  simp only [waitWeight_eq_of_eq]
  push_cast
  have hK : (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ha, hK]
  ring

/-- For positive rates, successive wait-weight ratios converge to the larger
rate.  The proof uses the explicit defect bound above and therefore includes
the diagonal case without a separate argument. -/
theorem tendsto_waitWeight_succ_div {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    Tendsto (fun K : ℕ => waitWeight a g (K + 1) / waitWeight a g K)
      atTop (nhds (max a g)) := by
  have hmajorant : Tendsto (fun K : ℕ => min a g / ((K : ℝ) + 1)) atTop (nhds 0) := by
    have h := (Filter.tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (min a g))
    simpa using h
  have hzero : Tendsto
      (fun K : ℕ => waitWeight a g (K + 1) / waitWeight a g K - max a g)
      atTop (nhds 0) := by
    apply squeeze_zero (fun K => ?_) (fun K => waitWeight_ratio_defect_le ha hg K) hmajorant
    exact sub_nonneg.mpr (max_lt_waitWeight_succ_div a g ha hg K).le
  have h := (tendsto_const_nhds (x := max a g)).add hzero
  have heq : (fun K : ℕ => waitWeight a g (K + 1) / waitWeight a g K) =
      (fun K : ℕ => max a g +
        (waitWeight a g (K + 1) / waitWeight a g K - max a g)) := by
    funext K
    ring
  rw [heq]
  simpa only [add_zero] using h

end SafeAgents.TwoRates.WaitWeightRatioLimits
