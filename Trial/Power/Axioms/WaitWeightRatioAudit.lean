import Trial.Power.Axioms.WaitWeightCasoratian

/-!
# Exact one-step residuals and ratio forms for wait weights

The merged development proves min–max envelopes and consecutive log-concavity.
This file identifies the exact residual from the larger rate, then converts the
Casoratian into strict decrease of successive wait-weight ratios.
-/

namespace SafeAgents.TwoRates.WaitWeightRatioAudit

open SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightCasoratian

/-- The one-step wait-weight residual about the larger rate is exactly the
next power of the smaller rate.  No order or nonnegativity hypothesis is needed. -/
theorem waitWeight_sub_max_mul (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 1) - max a g * waitWeight a g K =
      (min a g) ^ (K + 1) := by
  rcases le_total a g with hag | hga
  · rw [max_eq_right hag, min_eq_left hag, waitWeight_succ_left]
    ring
  · rw [max_eq_left hga, min_eq_right hga, waitWeight_succ]
    ring

/-- For nonnegative rates, the larger rate times a wait weight is at most the
next wait weight. -/
theorem max_mul_waitWeight_le (a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    max a g * waitWeight a g K ≤ waitWeight a g (K + 1) := by
  have h := waitWeight_sub_max_mul a g K
  have hnonneg : 0 ≤ (min a g) ^ (K + 1) :=
    pow_nonneg (le_min ha hg) _
  linarith

/-- For positive rates, the larger-rate bound is strict at every index. -/
theorem max_mul_waitWeight_lt (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K : ℕ) :
    max a g * waitWeight a g K < waitWeight a g (K + 1) := by
  have h := waitWeight_sub_max_mul a g K
  have hpos : 0 < (min a g) ^ (K + 1) :=
    pow_pos (lt_min ha hg) _
  linarith

/-- The exact residual divided by the current wait weight. -/
theorem waitWeight_succ_div_sub_max (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K : ℕ) :
    waitWeight a g (K + 1) / waitWeight a g K - max a g =
      (min a g) ^ (K + 1) / waitWeight a g K := by
  have hK : 0 < waitWeight a g K := waitWeight_pos ha.le hg K
  calc
    waitWeight a g (K + 1) / waitWeight a g K - max a g =
        (waitWeight a g (K + 1) - max a g * waitWeight a g K) /
          waitWeight a g K := by
            field_simp [hK.ne']
    _ = (min a g) ^ (K + 1) / waitWeight a g K := by
      rw [waitWeight_sub_max_mul]

/-- Successive wait-weight ratios are strictly larger than the larger rate. -/
theorem max_lt_waitWeight_succ_div (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K : ℕ) :
    max a g < waitWeight a g (K + 1) / waitWeight a g K := by
  have hK : 0 < waitWeight a g K := waitWeight_pos ha.le hg K
  exact (lt_div_iff₀ hK).2 (max_mul_waitWeight_lt a g ha hg K)

/-- Positive wait weights have strictly decreasing successive ratios; this is
the ratio form of their strict consecutive log-concavity. -/
theorem waitWeight_succ_div_lt (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K : ℕ) :
    waitWeight a g (K + 2) / waitWeight a g (K + 1) <
      waitWeight a g (K + 1) / waitWeight a g K := by
  have hK : 0 < waitWeight a g K := waitWeight_pos ha.le hg K
  have hK1 : 0 < waitWeight a g (K + 1) := waitWeight_pos ha.le hg (K + 1)
  apply (div_lt_div_iff₀ hK1 hK).2
  simpa [pow_two, mul_comm] using waitWeight_mul_add_two_lt_sq a g ha hg K

end SafeAgents.TwoRates.WaitWeightRatioAudit
