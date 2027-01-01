import Trial.Rules.LedgerTwoPersonThreeExact
import Trial.Rules.LedgerTwoPersonQuadraticEnvelope

/-!
# Initial oscillation and attainment structure of the normalized origin ratios

The unnormalised origin value is horizon-monotone, but division by `sqrt n`
destroys monotonicity.  The exact values at horizons one, two and three give
`originRatio 2 < 19/50 < originRatio 3 < originRatio 1`.  Consequently the
shifted sequence is not antitone, its first term is strictly below the least
uniform constant, and any finite horizon attaining that constant has index at
least three.
-/

namespace SafeAgents.Rough.TwoPersonRatioStructure

open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonSmallHorizons
open SafeAgents.Ledger.TwoPersonThreeStep
open SafeAgents.Ledger.TwoPersonThreeExact
open SafeAgents.Ledger.TwoPersonHorizonFourLower
open SafeAgents.Ledger.TwoPersonQuadraticEnvelope
open SafeAgents.Ledger.TwoPersonAsymptotic

/-! ## Exact initial ratios -/

theorem originRatio_one : originRatio 1 = 1 / 2 := by
  rw [originRatio, value_one_origin (G := 1) (by norm_num)]
  norm_num

theorem originRatio_two :
    originRatio 2 = (4 - 2 * Real.sqrt 3) / Real.sqrt 2 := by
  rw [originRatio, value_two_origin_pos (G := 1) (by norm_num)]
  norm_num only [Nat.cast_ofNat, mul_one]

theorem originRatio_three : originRatio 3 = threeConstant / Real.sqrt 3 := by
  rw [originRatio, value_three_origin_eq_unit]
  norm_num only [Nat.cast_ofNat]

theorem shiftedOriginRatio_zero :
    shiftedOriginRatio 0 = (4 - 2 * Real.sqrt 3) / Real.sqrt 2 := by
  simpa only [shiftedOriginRatio, Nat.zero_add] using originRatio_two

theorem shiftedOriginRatio_one :
    shiftedOriginRatio 1 = threeConstant / Real.sqrt 3 := by
  simpa only [shiftedOriginRatio, Nat.reduceAdd] using originRatio_three

/-! ## Horizon-four bounds in normalized coordinates -/

theorem fourCandidate_div_two_le_originRatio_four :
    fourCandidate / 2 ≤ originRatio 4 := by
  rw [originRatio]
  norm_num only [Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right fourCandidate_le_value_four_origin_unit
    (by norm_num : (0 : ℝ) ≤ 2)

theorem originRatio_four_bounds :
    fourCandidate / 2 ≤ originRatio 4 ∧ originRatio 4 ≤ 113 / 288 :=
  ⟨fourCandidate_div_two_le_originRatio_four, originRatio_four_le_113_288⟩

/-! ## Rational certificates for the initial rise -/

lemma sqrt_two_lt_71_50 : Real.sqrt 2 < 71 / 50 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 71 / 50)]
  norm_num

lemma sqrt_three_gt_433_250 : 433 / 250 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 433 / 250)]
  norm_num

lemma sqrt_three_gt_8_5 : 8 / 5 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 5)]
  norm_num

theorem originRatio_two_lt_19_50 : originRatio 2 < 19 / 50 := by
  rw [originRatio_two, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  nlinarith [sqrt_two_gt_707_500, sqrt_three_gt_433_250]

theorem ratio_three_gt_19_50 : 19 / 50 < originRatio 3 := by
  rw [originRatio_three, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
  dsimp only [threeConstant]
  nlinarith [sqrt_two_lt_71_50, sqrt_three_lt_26_15]

theorem originRatio_three_lt_half : originRatio 3 < 1 / 2 := by
  rw [originRatio_three, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
  dsimp only [threeConstant]
  nlinarith [sqrt_two_gt_707_500, sqrt_three_gt_8_5]

theorem originRatio_two_lt_three : originRatio 2 < originRatio 3 :=
  originRatio_two_lt_19_50.trans ratio_three_gt_19_50

theorem originRatio_three_lt_one : originRatio 3 < originRatio 1 := by
  rw [originRatio_one]
  exact originRatio_three_lt_half

theorem originRatio_two_lt_one : originRatio 2 < originRatio 1 :=
  originRatio_two_lt_three.trans originRatio_three_lt_one

/-! ## Monotonicity fails in both directions -/

theorem not_monotone_originRatio : ¬ Monotone originRatio := by
  intro h
  have h12 := h (by norm_num : 1 ≤ 2)
  exact (not_le_of_gt originRatio_two_lt_one) h12

theorem not_antitone_originRatio : ¬ Antitone originRatio := by
  intro h
  have h23 := h (by norm_num : 2 ≤ 3)
  exact (not_le_of_gt originRatio_two_lt_three) h23

theorem shiftedOriginRatio_zero_lt_one :
    shiftedOriginRatio 0 < shiftedOriginRatio 1 := by
  simpa only [shiftedOriginRatio, Nat.zero_add, Nat.reduceAdd] using
    originRatio_two_lt_three

theorem not_antitone_shiftedOriginRatio : ¬ Antitone shiftedOriginRatio := by
  intro h
  have h01 := h (by norm_num : 0 ≤ 1)
  exact (not_le_of_gt shiftedOriginRatio_zero_lt_one) h01

/-! ## The unnormalised comparison underlying every ratio bound -/

theorem value_origin_mono_of_le {m n : ℕ} (hmn : m ≤ n) :
    value 1 m (0, 0) ≤ value 1 n (0, 0) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
      exact ih.trans (value_horizon_mono (by norm_num) n (0, 0))

theorem originRatio_mul_sqrt_mono_of_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    originRatio m * Real.sqrt m ≤ originRatio n * Real.sqrt n := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn : 0 < n := hm.trans_le hmn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc
    originRatio m * Real.sqrt m = value 1 m (0, 0) := by
      rw [originRatio]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hm0).ne'
    _ ≤ value 1 n (0, 0) := value_origin_mono_of_le hmn
    _ = originRatio n * Real.sqrt n := by
      rw [originRatio]
      exact (div_mul_cancel₀ _ (Real.sqrt_pos.2 hn0).ne').symm

/-! ## Consequences for the least constant and finite attainment -/

theorem shiftedOriginRatio_zero_lt_leastConstantFromTwo :
    shiftedOriginRatio 0 < leastConstantFromTwo :=
  shiftedOriginRatio_zero_lt_one.trans_le
    (shiftedOriginRatio_le_leastConstantFromTwo 1)

theorem originRatio_two_lt_leastConstantFromTwo :
    originRatio 2 < leastConstantFromTwo := by
  simpa only [shiftedOriginRatio, Nat.zero_add] using
    shiftedOriginRatio_zero_lt_leastConstantFromTwo

theorem ratio_three_gt_19_50_leastConstantFromTwo :
    19 / 50 < leastConstantFromTwo := by
  apply ratio_three_gt_19_50.trans_le
  have h := shiftedOriginRatio_le_leastConstantFromTwo 1
  simpa only [shiftedOriginRatio, Nat.reduceAdd] using h

theorem leastConstantFromTwo_rational_bounds :
    19 / 50 < leastConstantFromTwo ∧ leastConstantFromTwo ≤ 1 / 2 :=
  ⟨ratio_three_gt_19_50_leastConstantFromTwo, leastConstantFromTwo_le_half⟩

theorem originRatio_two_lt_of_isUniformConstant {c : ℝ}
    (hc : IsUniformConstantFromTwo c) : originRatio 2 < c :=
  originRatio_two_lt_leastConstantFromTwo.trans_le
    (isLeast_uniformConstantFromTwo.2 hc)

/-- If the least constant is attained rather than asymptotic, the attaining
shifted index is positive; equivalently, the original horizon is at least 3. -/
theorem leastConstantFromTwo_eq_asymptotic_or_exists_later :
    leastConstantFromTwo = asymptoticConstantFromTwo ∨
      ∃ k : ℕ, 0 < k ∧ shiftedOriginRatio k = leastConstantFromTwo := by
  rcases leastConstantFromTwo_eq_asymptotic_or_exists with h | ⟨k, hk⟩
  · exact Or.inl h
  · refine Or.inr ⟨k, ?_, hk⟩
    apply Nat.pos_of_ne_zero
    intro hk0
    subst k
    exact (ne_of_lt shiftedOriginRatio_zero_lt_leastConstantFromTwo) hk

theorem leastConstantFromTwo_eq_asymptotic_or_exists_horizon_three :
    leastConstantFromTwo = asymptoticConstantFromTwo ∨
      ∃ n : ℕ, 3 ≤ n ∧ originRatio n = leastConstantFromTwo := by
  rcases leastConstantFromTwo_eq_asymptotic_or_exists_later with h | ⟨k, hk, hvalue⟩
  · exact Or.inl h
  · refine Or.inr ⟨k + 2, by omega, ?_⟩
    simpa only [shiftedOriginRatio] using hvalue

theorem exists_horizon_three_le_eq_leastConstantFromTwo_of_asymptotic_lt
    (h : asymptoticConstantFromTwo < leastConstantFromTwo) :
    ∃ n : ℕ, 3 ≤ n ∧ originRatio n = leastConstantFromTwo := by
  rcases leastConstantFromTwo_eq_asymptotic_or_exists_horizon_three with heq | hex
  · exact (h.ne heq.symm).elim
  · exact hex

end SafeAgents.Rough.TwoPersonRatioStructure
