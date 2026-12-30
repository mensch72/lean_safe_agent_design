import Trial.Power.Axioms.TwoRatesRoundSuffixChoice
import Trial.Power.Axioms.TwoRatesHoldFirstFeasibility

/-!
# Comparative statics in the date of a two-rates round continuation

The suffix clock is restarted at each date.  Consequently the undiscounted
loss of an arbitrary suffix need not be monotone.  The monotone quantities are
the prefix loss, the discounted remaining loss, and (for feasible plans) the
remaining use.  We also identify the date-one continuation after holding first
with the fresh tail problem, and compare it strictly with the suffix of the
longer no-ban candidate.
-/

namespace SafeAgents.TwoRates

open Finset
open SafeAgents.Constrained

/-- The date-one suffix of a plan with one dormant date prepended is exactly
the original tail plan. -/
theorem roundSuffix_one_roundHoldSucc (a : ℝ) (W : ℕ → ℝ) :
    roundSuffix 1 (roundHoldSucc a W) = W := by
  funext j
  simp [roundSuffix_apply, Nat.add_comm]

/-- The date-one suffix of the hold-first candidate is the fresh no-ban
candidate on the remaining horizon. -/
theorem roundSuffix_one_roundHoldCandV (K : ℕ) (a g θ R : ℝ) :
    roundSuffix 1 (roundHoldCandV (K + 1) a g θ R) = roundCandV K a g θ R := by
  rw [roundHoldCandV_succ_eq, roundSuffix_one_roundHoldSucc]

/-- On a horizon written as `t + K`, the date-`t` choice is definitionally the
ordinary date-zero choice on the `K`-round continuation. -/
theorem roundPlanChoiceAt_add (g θ : ℝ) (t K : ℕ) (V W : ℕ → ℝ) :
    roundPlanChoiceAt g θ t (t + K) V W = roundPlanChoice g θ K V W := by
  have h : t + K - t = K := by omega
  simp [roundPlanChoiceAt, h]

/-- The date-one endpoint on a successor horizon. -/
theorem roundPlanChoiceAt_one (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundPlanChoiceAt g θ 1 (K + 1) V W = roundPlanChoice g θ K V W := by
  simpa [Nat.add_comm] using roundPlanChoiceAt_add g θ 1 K V W

/-- After one dormant date, the date-one choice between two extended plans is
exactly the date-zero choice between their tails. -/
theorem roundPlanChoiceAt_one_roundHoldSucc (g θ : ℝ) (K : ℕ) (a : ℝ)
    (V W : ℕ → ℝ) :
    roundPlanChoiceAt g θ 1 (K + 1)
        (roundSuffix 1 (roundHoldSucc a V)) (roundSuffix 1 (roundHoldSucc a W)) =
      roundPlanChoice g θ K V W := by
  rw [roundSuffix_one_roundHoldSucc, roundSuffix_one_roundHoldSucc,
    roundPlanChoiceAt_one]

/-- The loss through date one, with the suffix clock restarted at date one. -/
theorem roundLoss_succ_eq_add_roundSuffix_one (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundLoss g θ (K + 1) V =
      V 0 ^ (-θ) + g * roundLoss g θ K (roundSuffix 1 V) := by
  have h := roundLoss_add_roundSuffix g θ (K := K + 1) (t := 1) (by omega) V
  simpa [roundLoss, Finset.sum_range_succ] using h

/-- The total use through date one, with the suffix clock restarted at date one. -/
theorem roundTotalUse_succ_eq_add_roundSuffix_one (a : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundTotalUse a (K + 1) V =
      (V 0 - a * V 1) + roundTotalUse a K (roundSuffix 1 V) := by
  have h := roundTotalUse_add_roundSuffix a (K := K + 1) (t := 1) (by omega) V
  simpa [roundTotalUse, Finset.sum_range_succ] using h

/-- Prefix loss is monotone in the date at which the prefix is cut off. -/
theorem roundLoss_mono_prefix {K s t : ℕ} {g θ : ℝ} {V : ℕ → ℝ}
    (hg0 : 0 < g) (hV : ∀ j < K, 0 < V j) (hst : s ≤ t) (htK : t ≤ K) :
    roundLoss g θ s V ≤ roundLoss g θ t V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  unfold roundLoss
  rw [Finset.sum_range_add]
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range d, g ^ (s + j) * V (s + j) ^ (-θ) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hjK : s + j < K := by
      have := Finset.mem_range.1 hj
      omega
    exact (mul_pos (pow_pos hg0 _) (Real.rpow_pos_of_pos (hV _ hjK) _)).le
  linarith

/-- Prefix loss strictly increases when the cutoff advances, since every newly
included date makes a strictly positive contribution. -/
theorem roundLoss_strictMono_prefix {K s t : ℕ} {g θ : ℝ} {V : ℕ → ℝ}
    (hg0 : 0 < g) (hV : ∀ j < K, 0 < V j) (hst : s < t) (htK : t ≤ K) :
    roundLoss g θ s V < roundLoss g θ t V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst.le
  have hd : 0 < d := by omega
  unfold roundLoss
  rw [Finset.sum_range_add]
  have hpos : 0 < ∑ j ∈ Finset.range d, g ^ (s + j) * V (s + j) ^ (-θ) := by
    refine Finset.sum_pos (fun j hj => ?_) (Finset.nonempty_range_iff.2 (by omega))
    have hjK : s + j < K := by
      have := Finset.mem_range.1 hj
      omega
    exact mul_pos (pow_pos hg0 _) (Real.rpow_pos_of_pos (hV _ hjK) _)
  linarith

/-- Prefix use is monotone for every feasible plan. -/
theorem roundTotalUse_mono_prefix {K s t : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hst : s ≤ t) (htK : t ≤ K) :
    roundTotalUse a s V ≤ roundTotalUse a t V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  unfold roundTotalUse
  rw [Finset.sum_range_add]
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range d,
      (V (s + j) - a * V (s + j + 1)) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hjK : s + j < K := by
      have := Finset.mem_range.1 hj
      omega
    exact sub_nonneg.2 (hV.2.2.1 _ hjK)
  linarith

/-- The remaining use of a feasible plan is antitone in the date at which the
suffix starts. -/
theorem roundTotalUse_roundSuffix_antitone {K s t : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hst : s ≤ t) (htK : t ≤ K) :
    roundTotalUse a (K - t) (roundSuffix t V) ≤
      roundTotalUse a (K - s) (roundSuffix s V) := by
  have hsK : s ≤ K := by omega
  have hs := roundTotalUse_add_roundSuffix a hsK V
  have ht := roundTotalUse_add_roundSuffix a htK V
  have hpre := roundTotalUse_mono_prefix hV hst htK
  linarith

/-- The discounted remaining loss is antitone in the suffix date.  This is the
correct monotone loss statement when the suffix discount clock is restarted. -/
theorem roundLoss_roundSuffix_discounted_antitone {K s t : ℕ} {g θ : ℝ} {V : ℕ → ℝ}
    (hg0 : 0 < g) (hV : ∀ j < K, 0 < V j) (hst : s ≤ t) (htK : t ≤ K) :
    g ^ t * roundLoss g θ (K - t) (roundSuffix t V) ≤
      g ^ s * roundLoss g θ (K - s) (roundSuffix s V) := by
  have hsK : s ≤ K := by omega
  have hs := roundLoss_add_roundSuffix g θ hsK V
  have ht := roundLoss_add_roundSuffix g θ htK V
  have hpre := roundLoss_mono_prefix (θ := θ) hg0 hV hst htK
  linarith

/-- Advancing the suffix date strictly decreases the discounted remaining loss. -/
theorem roundLoss_roundSuffix_discounted_strictAnti {K s t : ℕ} {g θ : ℝ} {V : ℕ → ℝ}
    (hg0 : 0 < g) (hV : ∀ j < K, 0 < V j) (hst : s < t) (htK : t ≤ K) :
    g ^ t * roundLoss g θ (K - t) (roundSuffix t V) <
      g ^ s * roundLoss g θ (K - s) (roundSuffix s V) := by
  have hsK : s ≤ K := by omega
  have hs := roundLoss_add_roundSuffix g θ hsK V
  have ht := roundLoss_add_roundSuffix g θ htK V
  have hpre := roundLoss_strictMono_prefix (θ := θ) hg0 hV hst htK
  linarith

end SafeAgents.TwoRates
