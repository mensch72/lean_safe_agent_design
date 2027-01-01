import Trial.Rules.RoughBoundaryLayer

/-!
# Certified lower bounds for the two-action scalar supremum

Both certificates below are finite rational points.  After rewriting `pairU`
as a quotient, natural-power expansion reduces each proof to exact rational
arithmetic; no numerical approximation is used in the Lean proofs.
-/

namespace SafeAgents.Rough.SharpnessLowerBound

open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.ExactSupremum

/-- A small rational point close to the finite-`t` interior maximizer. -/
noncomputable def nearW : ℝ := 476798763 / 500000000

lemma nearW_pos : 0 < nearW := by
  norm_num [nearW]

lemma nearW_le_one : nearW ≤ 1 := by
  norm_num [nearW]

/-- At `t = 50`, exact rational arithmetic gives `pairU > 1.09983`. -/
lemma pairU_near_gt : (109983 / 100000 : ℝ) < pairU 50 nearW := by
  rw [RationalCap.pairU_eq_quotient nearW_pos]
  rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num [nearW, pow_succ]

/-- The small finite point has scalar value strictly above `1.19966`. -/
lemma pairValue_near_gt : (59983 / 50000 : ℝ) < pairValue 50 nearW := by
  have hu : (1 : ℝ) ≤ pairU 50 nearW := by linarith [pairU_near_gt]
  rw [BoundaryLayer.pairValue_eq_two_mul_pairU_sub_one_of_one_le
    (by norm_num) nearW_pos nearW_le_one hu]
  linarith [pairU_near_gt]

lemma pairValue_near_mem : pairValue 50 nearW ∈ PairValueSet := by
  exact ⟨50, nearW, by norm_num, nearW_pos, nearW_le_one, rfl⟩

lemma near_lt_sSup_pairValueSet :
    (59983 / 50000 : ℝ) < sSup PairValueSet := by
  exact pairValue_near_gt.trans_le
    (le_csSup bddAbove_pairValueSet pairValue_near_mem)

/-- A larger rational point, again close to the finite-`t` interior maximizer. -/
noncomputable def veryNearW : ℝ := 199520943 / 200000000

lemma veryNearW_pos : 0 < veryNearW := by
  norm_num [veryNearW]

lemma veryNearW_le_one : veryNearW ≤ 1 := by
  norm_num [veryNearW]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- At `t = 1000`, exact rational arithmetic gives `pairU > 1.099839`. -/
lemma pairU_veryNear_gt :
    (1099839 / 1000000 : ℝ) < pairU 1000 veryNearW := by
  rw [RationalCap.pairU_eq_quotient veryNearW_pos]
  rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num [veryNearW, pow_succ]

/-- This single finite point certifies `pairValue > 1.199678`. -/
lemma pairValue_veryNear_gt :
    (599839 / 500000 : ℝ) < pairValue 1000 veryNearW := by
  have hu : (1 : ℝ) ≤ pairU 1000 veryNearW := by linarith [pairU_veryNear_gt]
  rw [BoundaryLayer.pairValue_eq_two_mul_pairU_sub_one_of_one_le
    (by norm_num) veryNearW_pos veryNearW_le_one hu]
  linarith [pairU_veryNear_gt]

lemma pairValue_veryNear_mem : pairValue 1000 veryNearW ∈ PairValueSet := by
  exact ⟨1000, veryNearW, by norm_num, veryNearW_pos, veryNearW_le_one, rfl⟩

/-- The stronger finite-point lower bound for the scalar supremum. -/
lemma veryNear_lt_sSup_pairValueSet :
    (599839 / 500000 : ℝ) < sSup PairValueSet := by
  exact pairValue_veryNear_gt.trans_le
    (le_csSup bddAbove_pairValueSet pairValue_veryNear_mem)

/-- The small finite lower bound in the two-coefficient coordinates. -/
lemma near_lt_sSup_twoCoeffValueSet :
    (59983 / 50000 : ℝ) < sSup TwoCoeffValueSet := by
  rw [← sSup_pairValueSet_eq_sSup_twoCoeffValueSet]
  exact near_lt_sSup_pairValueSet

/-- The stronger finite lower bound in the two-coefficient coordinates. -/
lemma veryNear_lt_sSup_twoCoeffValueSet :
    (599839 / 500000 : ℝ) < sSup TwoCoeffValueSet := by
  rw [← sSup_pairValueSet_eq_sSup_twoCoeffValueSet]
  exact veryNear_lt_sSup_pairValueSet

end SafeAgents.Rough.SharpnessLowerBound
