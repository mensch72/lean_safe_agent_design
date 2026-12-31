import Trial.Power.Axioms.PlanPrefixAccounting
import Trial.Power.Axioms.TwoRatesBanOptimality
import Trial.Power.Axioms.TwoRatesRoundClosedForms

/-!
# Exact residual, suffix and canonical-plan accounting identities

This file extends `PlanPrefixAccounting` with the terminal-corrected forms of
the prefix and suffix total-use identities, the recursive residual-use
sequence at an arbitrary cut date, and exact closed forms for the canonical
finite-horizon plan on its ban prefix and geometric tail.
-/

namespace SafeAgents.TwoRates.PlanSuffixAccounting

open Finset

/-- Total use in count form with the terminal-count correction. -/
theorem roundTotalUse_eq_count_form_terminal
    (a : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundTotalUse a K V =
      a * V 0 + (1 - a) * (∑ t ∈ Finset.range K, V t) - a * V K := by
  induction K with
  | zero => simp [roundTotalUse]
  | succ K ih =>
      rw [roundTotalUse, Finset.sum_range_succ]
      have ih' : roundTotalUse a K V =
          a * V 0 + (1 - a) * (∑ t ∈ Finset.range K, V t) - a * V K := ih
      unfold roundTotalUse at ih'
      rw [ih', Finset.sum_range_succ]
      ring

/-- The total use of a suffix in count form with the terminal-count correction. -/
theorem roundTotalUse_roundSuffix_eq_count_form_terminal
    {K n : ℕ} (hnK : n ≤ K) (a : ℝ) (V : ℕ → ℝ) :
    roundTotalUse a (K - n) (roundSuffix n V) =
      a * V n + (1 - a) * (∑ t ∈ Finset.Ico n K, V t) - a * V K := by
  rw [roundTotalUse_eq_count_form_terminal]
  have hsum : (∑ t ∈ Finset.range (K - n), roundSuffix n V t) =
      ∑ t ∈ Finset.Ico n K, V t := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    simp [roundSuffix_apply]
  have hlast : roundSuffix n V (K - n) = V K := by
    simp only [roundSuffix_apply]
    rw [show n + (K - n) = K by omega]
  rw [hsum, hlast]
  simp only [roundSuffix_apply, Nat.add_zero]

/-- Residual total use from date `n` on. -/
noncomputable def roundResidualUse (a : ℝ) (K : ℕ) (V : ℕ → ℝ) (n : ℕ) : ℝ :=
  roundTotalUse a (K - n) (roundSuffix n V)

/-- The residual use at date `0` is the full total use. -/
@[simp] theorem roundResidualUse_zero (a : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundResidualUse a K V 0 = roundTotalUse a K V := by
  simp [roundResidualUse]

/-- The residual use at the terminal date is zero. -/
@[simp] theorem roundResidualUse_self (a : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundResidualUse a K V K = 0 := by
  simp [roundResidualUse, roundTotalUse]

/-- Residual use is the sum of dated use from date `n` to the end of the horizon. -/
theorem roundResidualUse_eq_sum_Ico_roundUse
    {K n : ℕ} (_hnK : n ≤ K) (a : ℝ) (V : ℕ → ℝ) :
    roundResidualUse a K V n =
      ∑ t ∈ Finset.Ico n K, roundUse a V t := by
  unfold roundResidualUse roundTotalUse roundSuffix roundUse
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : n + (j + 1) = n + j + 1 := by omega
  rw [h1]

/-- Residual recursion: the suffix total use is current dated use plus the
residual use from the next date. -/
theorem roundResidualUse_succ
    {K n : ℕ} (hnK : n < K) (a : ℝ) (V : ℕ → ℝ) :
    roundResidualUse a K V n = roundUse a V n + roundResidualUse a K V (n + 1) := by
  rw [roundResidualUse_eq_sum_Ico_roundUse (by omega : n ≤ K),
    roundResidualUse_eq_sum_Ico_roundUse (by omega : n + 1 ≤ K)]
  have hcon := Finset.sum_Ico_consecutive (fun t => roundUse a V t)
    (Nat.le_succ n) (by omega : n + 1 ≤ K)
  rw [← hcon]
  simp

/-- Residual use in terminal-corrected count form. -/
theorem roundResidualUse_eq_count_form_terminal
    {K n : ℕ} (hnK : n ≤ K) (a : ℝ) (V : ℕ → ℝ) :
    roundResidualUse a K V n =
      a * V n + (1 - a) * (∑ t ∈ Finset.Ico n K, V t) - a * V K :=
  roundTotalUse_roundSuffix_eq_count_form_terminal hnK a V

/-- Total use minus prefix use is the residual use from the cut date. -/
theorem roundResidualUse_eq_totalUse_sub_prefixUse
    {K n : ℕ} (hnK : n ≤ K) (a : ℝ) (V : ℕ → ℝ) :
    roundResidualUse a K V n = roundTotalUse a K V - roundPrefixUse a V n := by
  rw [roundResidualUse_eq_sum_Ico_roundUse hnK]
  have hsplit := roundPrefixUse_add_sum_Ico a V (K := n) (L := K) hnK
  rw [show roundPrefixUse a V K = roundTotalUse a K V from
    roundPrefixUse_eq_roundTotalUse a K V] at hsplit
  linarith

end SafeAgents.TwoRates.PlanSuffixAccounting
