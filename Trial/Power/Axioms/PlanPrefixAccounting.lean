import Trial.Power.Axioms.PlanCumulativeUse
import Trial.Power.Axioms.TwoRatesRoundSuffixChoice

/-!
# Count-form accounting for prefixes of a round plan

The merged cumulative-use files split stock use into dated-use sums.  This file
proves the complementary count-form identity: after any prefix, the remaining
use is the discounted current count plus `1 - a` times every remaining count.
Specialising to a canonical least-loss plan identifies this quantity with the
unused stock.
-/

namespace SafeAgents.TwoRates.PlanPrefixAccounting

open Finset

/-- A positive-length prefix also has an exact count form, with the terminal
correction `-a * V n` and the interior counts weighted by `1 - a`. -/
theorem roundPrefixUse_eq_count_form
    {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (V : ℕ → ℝ) :
    roundPrefixUse a V n =
      V 0 - a * V n + (1 - a) * ∑ t ∈ Finset.Ico 1 n, V t := by
  have hA : (∑ t ∈ Finset.range n, V t) =
      V 0 + ∑ t ∈ Finset.Ico 1 n, V t := by
    calc
      (∑ t ∈ Finset.range n, V t) = ∑ t ∈ Finset.Ico 0 n, V t := by
        rw [Finset.range_eq_Ico]
      _ = (∑ t ∈ Finset.Ico 0 1, V t) + ∑ t ∈ Finset.Ico 1 n, V t :=
        (Finset.sum_Ico_consecutive V (Nat.zero_le 1) hn).symm
      _ = V 0 + ∑ t ∈ Finset.Ico 1 n, V t := by simp
  have hB : (∑ t ∈ Finset.range n, V (t + 1)) =
      (∑ t ∈ Finset.Ico 1 n, V t) + V n := by
    calc
      (∑ t ∈ Finset.range n, V (t + 1)) = ∑ t ∈ Finset.Ico 1 (n + 1), V t := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm]
      _ = (∑ t ∈ Finset.Ico 1 n, V t) + V n :=
        Finset.sum_Ico_succ_top hn V
  unfold roundPrefixUse roundUse
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB]
  ring

/-- The total use of a suffix has an exact count form.  The current count is
counted with coefficient `a`, while the current and all later counts together
also carry the factor `1 - a`. -/
theorem roundTotalUse_roundSuffix_eq_count_form
    {K n : ℕ} (hnK : n ≤ K) (a : ℝ) (V : ℕ → ℝ) (hVK : V K = 0) :
    roundTotalUse a (K - n) (roundSuffix n V) =
      a * V n + (1 - a) * ∑ t ∈ Finset.Ico n K, V t := by
  by_cases hn : n = K
  · subst n
    simp [roundTotalUse, hVK]
  · have hnlt : n < K := by omega
    have hterminal : roundSuffix n V (K - n) = 0 := by
      simp only [roundSuffix_apply]
      rw [show n + (K - n) = K by omega, hVK]
    rw [roundTotalUse_eq hterminal]
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : K - n = (K - n - 1) + 1 := by omega
    have hsum : (∑ t ∈ Finset.range (K - n), V (n + t)) =
        (∑ t ∈ Finset.range (K - n - 1), V (n + (t + 1))) + V n := by
      conv_lhs => rw [hlen]
      rw [Finset.sum_range_succ']
      simp
    rw [hsum]
    simp only [roundSuffix_apply, Nat.add_zero]
    ring

/-- Total use minus prefix use is the count-form remaining use. -/
theorem roundTotalUse_sub_roundPrefixUse_eq_count_form
    {K n : ℕ} (hnK : n ≤ K) (a : ℝ) (V : ℕ → ℝ) (hVK : V K = 0) :
    roundTotalUse a K V - roundPrefixUse a V n =
      a * V n + (1 - a) * ∑ t ∈ Finset.Ico n K, V t := by
  have hsplit := roundTotalUse_add_roundSuffix a hnK V
  rw [roundTotalUse_roundSuffix_eq_count_form hnK a V hVK] at hsplit
  rw [roundPrefixUse_eq_roundTotalUse, hsplit]
  ring

/-- **Canonical-plan stock accounting in count form.**  After the first `n`
dates, the unused stock is exactly the discounted date-`n` count plus `1 - a`
times the sum of all counts from date `n` through the end of the horizon. -/
theorem roundStock_sub_roundPrefixUse_eq_count_form
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K) :
    R - roundPrefixUse a (roundOptimalPlan K a g θ R) n =
      a * roundOptimalPlan K a g θ R n +
        (1 - a) * ∑ t ∈ Finset.Ico n K, roundOptimalPlan K a g θ R t := by
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  have htotal : roundTotalUse a K (roundOptimalPlan K a g θ R) = R :=
    roundTotalUse_eq_of_leastLoss hopt.1 hopt.2 hθ hg0 hR (by omega)
  have h := roundTotalUse_sub_roundPrefixUse_eq_count_form hnK a
    (roundOptimalPlan K a g θ R) hopt.1.1
  rw [htotal] at h
  exact h

end SafeAgents.TwoRates.PlanPrefixAccounting
