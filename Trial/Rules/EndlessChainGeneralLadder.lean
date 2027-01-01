import Trial.Rules.EndlessChainComparativeStatics

/-!
# The explicit ladder for a uniform finite chain

For a constant reading probability and three equal discounts `δ`, every room has
the same affine slope `δ / (2 - δ)`.  On `Fin (n + 1)`, with the edge at `Fin.last n`,
the nested solution is `1 + a ^ (n - i) * (v - 1)`.  The constant reading weight
cancels, and the scalar map is independent of its own-value argument.
-/

namespace SafeAgents.OpenHier.GeneralChainLadder

open Set Function Topology
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.OpenHier.ChainComparativeStatics

/-- A constant level-reading probability. -/
noncomputable def constantProbability (q : ℝ) : ℝ → ℝ := fun _ => q

/-- The common affine slope of a uniform room. -/
noncomputable def ladderSlope (δ : ℝ) : ℝ := δ / (2 - δ)

/-- The explicit value at coordinate `i`; coordinate `n` is the edge. -/
noncomputable def ladderValue (n : ℕ) (δ v : ℝ) (i : Fin (n + 1)) : ℝ :=
  1 + (ladderSlope δ) ^ (n - i.val) * (v - 1)

/-- The edge and room equations for a constant probability and common discount. -/
def UniformNestedFixedPoints (n : ℕ) (q δ v : ℝ) (w : Fin (n + 1) → ℝ) : Prop :=
  w (Fin.last n) = v ∧
    ∀ i : Fin n, selfRoomMap (constantProbability q) δ δ δ (w i.succ) (w i.castSucc) =
      w i.castSucc

/-- Equal staying discounts make the constant reading weight cancel. -/
theorem selfRoomMap_constantProbability_equal {q δ outside value : ℝ} :
    selfRoomMap (constantProbability q) δ δ δ outside value =
      roomValueMap δ outside δ := by
  unfold selfRoomMap levelDiscount mixedDiscount constantProbability
  rw [show q * δ + (1 - q) * δ = δ by ring]

/-- The fractional form of a uniform room map. -/
theorem selfRoomMap_constantProbability_equal_eq {q δ outside value : ℝ} :
    selfRoomMap (constantProbability q) δ δ δ outside value =
      1 + δ * (outside - 1) / (2 - δ) := by
  rw [selfRoomMap_constantProbability_equal]
  rfl

theorem ladderValue_edge (n : ℕ) (δ v : ℝ) :
    ladderValue n δ v (Fin.last n) = v := by
  change 1 + (ladderSlope δ) ^ (n - n) * (v - 1) = v
  rw [Nat.sub_self, pow_zero, one_mul]
  ring

theorem ladderValue_sub_one (n : ℕ) (δ v : ℝ) (i : Fin (n + 1)) :
    ladderValue n δ v i - 1 = (ladderSlope δ) ^ (n - i.val) * (v - 1) := by
  unfold ladderValue
  ring

/-- The exponent drops by one from a room to its leaving landing. -/
theorem exponent_next {n : ℕ} (i : Fin n) :
    n - i.succ.val + 1 = n - i.val := by
  have hi := i.isLt
  change n - (i.val + 1) + 1 = n - i.val
  omega

/-- The explicit ladder satisfies every room-local fixed-point equation. -/
theorem ladderValue_fixed {n : ℕ} {q δ v : ℝ} (hδ : δ ≤ 1) (i : Fin n) :
    selfRoomMap (constantProbability q) δ δ δ
      (ladderValue n δ v i.succ) (ladderValue n δ v i.castSucc) =
      ladderValue n δ v i.castSucc := by
  rw [selfRoomMap_constantProbability_equal_eq, ladderValue_sub_one]
  have hden : 2 - δ ≠ 0 := (two_sub_pos hδ).ne'
  change 1 + δ * ((ladderSlope δ) ^ (n - (i.val + 1)) * (v - 1)) / (2 - δ) =
    1 + (ladderSlope δ) ^ (n - i.val) * (v - 1)
  rw [show n - i.val = (n - (i.val + 1)) + 1 from (exponent_next i).symm, pow_succ]
  unfold ladderSlope
  field_simp [hden]

/-- The explicit ladder is a solution of all the uniform nested equations. -/
theorem ladderValue_nested {n : ℕ} {q δ v : ℝ} (hδ : δ ≤ 1) :
    UniformNestedFixedPoints n q δ v (ladderValue n δ v) := by
  exact ⟨ladderValue_edge n δ v, fun i => ladderValue_fixed hδ i⟩

/-- In duration coordinates, equal nonnegative durations give equal discounts. -/
theorem ladderValue_expFactor_nested {n : ℕ} (q d v : ℝ) (hd : 0 ≤ d) :
    UniformNestedFixedPoints n q (expFactor 1 d) v
      (ladderValue n (expFactor 1 d) v) :=
  ladderValue_nested (expFactor_one_le_one hd)

/-- Positive edge value and positive discount at most one make every ladder
value positive.  The proof goes backwards using the one-room interval bound. -/
theorem ladderValue_pos {n : ℕ} {q δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hv : 0 < v) (i : Fin (n + 1)) : 0 < ladderValue n δ v i := by
  induction i using Fin.reverseInduction with
  | last =>
      rw [ladderValue_edge]
      exact hv
  | cast i ih =>
      have hfixed := ladderValue_fixed (q := q) (v := v) hδ1 i
      rw [selfRoomMap_constantProbability_equal] at hfixed
      rw [← hfixed]
      have hmem := roomValueMap_mem_Icc (e₀ := δ)
        (v := ladderValue n δ v i.succ) (e := δ) ih hδ0 hδ1 hδ0 hδ1
      exact (lt_min zero_lt_one ih).trans_le hmem.1

/-- A uniform nested system has at most one solution, even without positivity:
its room maps do not depend on their own-value arguments. -/
theorem uniformNestedFixedPoints_unique {n : ℕ} {q δ v : ℝ}
    {w w' : Fin (n + 1) → ℝ}
    (hw : UniformNestedFixedPoints n q δ v w)
    (hw' : UniformNestedFixedPoints n q δ v w') : w = w' := by
  funext j
  induction j using Fin.reverseInduction with
  | last => exact hw.1.trans hw'.1.symm
  | cast i ih =>
      have h₁ := hw.2 i
      have h₂ := hw'.2 i
      rw [selfRoomMap_constantProbability_equal] at h₁ h₂
      rw [ih] at h₁
      exact h₁.symm.trans h₂

/-- Every solution of the uniform nested system is the explicit ladder. -/
theorem eq_ladderValue_of_uniformNested {n : ℕ} {q δ v : ℝ}
    {w : Fin (n + 1) → ℝ} (hδ : δ ≤ 1)
    (hw : UniformNestedFixedPoints n q δ v w) : w = ladderValue n δ v :=
  uniformNestedFixedPoints_unique hw (ladderValue_nested hδ)

theorem ladderSlope_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < ladderSlope δ :=
  div_pos hδ0 (two_sub_pos hδ1)

/-- Every room value is strictly increasing in the edge value. -/
theorem ladderValue_strictMono {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {v w : ℝ} (hvw : v < w) (i : Fin (n + 1)) :
    ladderValue n δ v i < ladderValue n δ w i := by
  unfold ladderValue
  have hp : 0 < (ladderSlope δ) ^ (n - i.val) :=
    pow_pos (ladderSlope_pos hδ0 hδ1) _
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hvw 1) hp
  linarith

/-- Non-strict comparative statics at every coordinate. -/
theorem ladderValue_mono {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {v w : ℝ} (hvw : v ≤ w) (i : Fin (n + 1)) :
    ladderValue n δ v i ≤ ladderValue n δ w i := by
  rcases hvw.eq_or_lt with rfl | hvw
  · exact le_rfl
  · exact (ladderValue_strictMono hδ0 hδ1 hvw i).le

/-- At `n = 2`, coordinate zero is the existing upper-room value. -/
theorem ladder_two_upper (v : ℝ) :
    ladderValue 2 halfChainDiscount v 0 = halfChainUpperValueAt v := by
  norm_num [ladderValue, halfChainUpperValueAt, ladderSlope]

/-- At `n = 2`, coordinate one is the existing lower-room value. -/
theorem ladder_two_lower (v : ℝ) :
    ladderValue 2 halfChainDiscount v 1 = halfChainLowerValueAt v := by
  norm_num [ladderValue, halfChainLowerValueAt, ladderSlope] ; ring

/-- The general lower coordinate recovers the original fixed-point theorem. -/
theorem ladder_two_lower_fixed (v : ℝ) :
    selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount v
      (ladderValue 2 halfChainDiscount v 1) = ladderValue 2 halfChainDiscount v 1 := by
  rw [ladder_two_lower]
  exact halfChainLowerValueAt_fixed v

/-- The general upper coordinate recovers the original nested fixed-point theorem. -/
theorem ladder_two_upper_fixed (v : ℝ) :
    selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
      (ladderValue 2 halfChainDiscount v 1) (ladderValue 2 halfChainDiscount v 0) =
      ladderValue 2 halfChainDiscount v 0 := by
  rw [ladder_two_lower, ladder_two_upper]
  exact halfChainUpperValueAt_fixed v

/-- At edge value two, the lower coordinate is the original named constant. -/
theorem ladder_two_lower_at_two :
    ladderValue 2 halfChainDiscount 2 1 = halfChainLowerValue :=
  (ladder_two_lower 2).trans halfChainLowerValueAt_two

/-- At edge value two, the upper coordinate is the original named constant. -/
theorem ladder_two_upper_at_two :
    ladderValue 2 halfChainDiscount 2 0 = halfChainUpperValue :=
  (ladder_two_upper 2).trans halfChainUpperValueAt_two

end SafeAgents.OpenHier.GeneralChainLadder
