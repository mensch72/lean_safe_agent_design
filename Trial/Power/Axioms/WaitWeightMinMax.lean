import Trial.Power.Axioms.TwoRatesWait
import Trial.Power.Axioms.WaitWeightGapAudit

/-!
# Min–max envelopes for wait weights

The merged development records an upper bound by the larger rate.  This file
proves the matching lower bound by the smaller rate and shows that both bounds
are strict at a positive index when the two rates differ.
-/

namespace SafeAgents.TwoRates.WaitWeightMinMax

open Finset
open SafeAgents.TwoRates.WaitWeightGapAudit

/-- A common lower rate gives a termwise lower bound for the wait weight. -/
theorem waitWeight_ge_of_ge {a g r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hrg : r ≤ g)
    (K : ℕ) :
    ((K : ℝ) + 1) * r ^ K ≤ waitWeight a g K := by
  rw [waitWeight]
  calc
    ((K : ℝ) + 1) * r ^ K = ∑ _t ∈ range (K + 1), r ^ K := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ t ∈ range (K + 1), g ^ t * a ^ (K - t) := by
      apply Finset.sum_le_sum
      intro t ht
      have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      calc
        r ^ K = r ^ t * r ^ (K - t) := by
          rw [← pow_add, Nat.add_sub_cancel' htK]
        _ ≤ g ^ t * a ^ (K - t) := by
          exact mul_le_mul (pow_le_pow_left₀ hr hrg t)
            (pow_le_pow_left₀ hr hra (K - t)) (pow_nonneg hr _)
            (pow_nonneg (hr.trans hrg) _)

/-- The order-free lower envelope uses the smaller of the two rates. -/
theorem waitWeight_min_le {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    ((K : ℝ) + 1) * (min a g) ^ K ≤ waitWeight a g K := by
  exact waitWeight_ge_of_ge (le_min ha hg) (min_le_left _ _) (min_le_right _ _) K

/-- The smaller and larger rates give a two-sided order-free envelope. -/
theorem waitWeight_min_max_sandwich {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    ((K : ℝ) + 1) * (min a g) ^ K ≤ waitWeight a g K ∧
      waitWeight a g K ≤ ((K : ℝ) + 1) * (max a g) ^ K := by
  exact ⟨waitWeight_min_le ha hg K,
    waitWeight_le_of_le ha hg (le_max_left _ _) (le_max_right _ _) K⟩

/-- At a positive index, distinct rates make the lower envelope strict. -/
theorem waitWeight_min_lt_of_ne {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hne : a ≠ g)
    {K : ℕ} (hK : 0 < K) :
    ((K : ℝ) + 1) * (min a g) ^ K < waitWeight a g K := by
  rcases lt_or_gt_of_ne hne with hag | hga
  · calc
      ((K : ℝ) + 1) * (min a g) ^ K = waitWeight a a K := by
        rw [min_eq_left hag.le, waitWeight_eq_of_eq]
      _ < waitWeight a g K := waitWeight_lt_of_g_lt ha le_rfl ha hag hK
  · calc
      ((K : ℝ) + 1) * (min a g) ^ K = waitWeight g g K := by
        rw [min_eq_right hga.le, waitWeight_eq_of_eq]
      _ < waitWeight a g K := waitWeight_lt_of_a_lt hg hga hg le_rfl hK

/-- At a positive index, distinct rates make the upper envelope strict. -/
theorem waitWeight_lt_max_of_ne {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hne : a ≠ g)
    {K : ℕ} (hK : 0 < K) :
    waitWeight a g K < ((K : ℝ) + 1) * (max a g) ^ K := by
  rcases lt_or_gt_of_ne hne with hag | hga
  · calc
      waitWeight a g K < waitWeight g g K :=
        waitWeight_lt_of_a_lt ha hag hg le_rfl hK
      _ = ((K : ℝ) + 1) * (max a g) ^ K := by
        rw [max_eq_right hag.le, waitWeight_eq_of_eq]
  · calc
      waitWeight a g K < waitWeight a a K :=
        waitWeight_lt_of_g_lt ha le_rfl hg hga hK
      _ = ((K : ℝ) + 1) * (max a g) ^ K := by
        rw [max_eq_left hga.le, waitWeight_eq_of_eq]

/-- For distinct rates and a positive index, the wait weight lies strictly
between its min-rate and max-rate envelopes. -/
theorem waitWeight_strict_min_max_sandwich_of_ne {a g : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hne : a ≠ g) {K : ℕ} (hK : 0 < K) :
    ((K : ℝ) + 1) * (min a g) ^ K < waitWeight a g K ∧
      waitWeight a g K < ((K : ℝ) + 1) * (max a g) ^ K := by
  exact ⟨waitWeight_min_lt_of_ne ha hg hne hK,
    waitWeight_lt_max_of_ne ha hg hne hK⟩

end SafeAgents.TwoRates.WaitWeightMinMax
