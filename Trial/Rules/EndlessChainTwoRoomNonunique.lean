import Trial.Rules.EndlessChainLevelReadingKernel
import Trial.Rules.EndlessChainNonunique

/-!
# Two distinct coupled solutions in one two-room level-reading chain

We lift the one-room continuous two-fixed-point construction `twoFixedΦ` to the
two-room chain of `EndlessChainLevelReadingKernel`.  The lower room uses the
discounts `1/2`, `4/5`, `2/5` of `EndlessChainNonunique`, so its two positive
fixed values are `fixedA = 4/3` and `fixedB = 17/12`.  In the upper room both
staying component discounts are chosen equal to `4/5`; consequently its mean
staying discount is identically `4/5`, independent of the read level, and the
upper map is affine in the outside value with explicit fixed points.

This gives two canonical `MoveCoupledChain` solutions whose low values differ
both at `downHome` and at `upHome`.
-/

namespace SafeAgents.OpenHier.ChainTwoRoomNonunique

open Set
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.OpenHier.ChainNonunique
  (twoFixedΦ continuous_twoFixedΦ twoFixedΦ_mem_Icc
   fixedA fixedB fixedA_pos fixedB_pos fixedA_ne_fixedB
   selfRoomMap_twoFixedΦ_fixedA selfRoomMap_twoFixedΦ_fixedB
   expFactor_one_neg_log neg_log_pos_of_lt_one)
open SafeAgents.WholeLow

/-! ### The three positive durations -/

/-- Duration realizing the leaving discount `1/2`. -/
noncomputable def dHalf : ℝ := -Real.log (1 / 2)

/-- Duration realizing the discount `4/5`. -/
noncomputable def dFourFifths : ℝ := -Real.log (4 / 5)

/-- Duration realizing the discount `2/5`. -/
noncomputable def dTwoFifths : ℝ := -Real.log (2 / 5)

theorem dHalf_pos : 0 < dHalf :=
  neg_log_pos_of_lt_one (by norm_num) (by norm_num)

theorem dFourFifths_pos : 0 < dFourFifths :=
  neg_log_pos_of_lt_one (by norm_num) (by norm_num)

theorem dTwoFifths_pos : 0 < dTwoFifths :=
  neg_log_pos_of_lt_one (by norm_num) (by norm_num)

theorem expFactor_dHalf : SafeAgents.expFactor 1 dHalf = 1 / 2 :=
  expFactor_one_neg_log (by norm_num)

theorem expFactor_dFourFifths : SafeAgents.expFactor 1 dFourFifths = 4 / 5 :=
  expFactor_one_neg_log (by norm_num)

theorem expFactor_dTwoFifths : SafeAgents.expFactor 1 dTwoFifths = 2 / 5 :=
  expFactor_one_neg_log (by norm_num)

/-! ### The affine upper-room map obtained by equal staying discounts -/

/-- With equal component discounts the level discount is independent of the
read level law and of the read value. -/
theorem levelDiscount_equal_discounts (φ : ℝ → ℝ) (e w : ℝ) :
    levelDiscount φ e e w = e := by
  unfold levelDiscount mixedDiscount
  ring

/-- In particular the upper map with both staying discounts `4/5` is affine in
its outside value and has the explicit fixed point `1 + (5/12)(v - 1)`. -/
theorem selfRoomMap_upper_const (v w : ℝ) :
    selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (4 / 5) v w =
      1 + (5 / 12) * (v - 1) := by
  unfold selfRoomMap roomValueMap
  rw [levelDiscount_equal_discounts]
  field_simp
  ring

theorem selfRoomMap_upper_fixedA :
    selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (4 / 5) fixedA (41 / 36) = 41 / 36 := by
  rw [selfRoomMap_upper_const]
  norm_num [fixedA]

theorem selfRoomMap_upper_fixedB :
    selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (4 / 5) fixedB (169 / 144) = 169 / 144 := by
  rw [selfRoomMap_upper_const]
  norm_num [fixedB]

/-! ### The nested scalar fixed points realized by positive durations -/

theorem lower_fixedA :
    selfRoomMap twoFixedΦ (SafeAgents.expFactor 1 dHalf)
        (SafeAgents.expFactor 1 dFourFifths)
        (SafeAgents.expFactor 1 dTwoFifths) 2 fixedA = fixedA := by
  rw [expFactor_dHalf, expFactor_dFourFifths, expFactor_dTwoFifths]
  exact selfRoomMap_twoFixedΦ_fixedA

theorem lower_fixedB :
    selfRoomMap twoFixedΦ (SafeAgents.expFactor 1 dHalf)
        (SafeAgents.expFactor 1 dFourFifths)
        (SafeAgents.expFactor 1 dTwoFifths) 2 fixedB = fixedB := by
  rw [expFactor_dHalf, expFactor_dFourFifths, expFactor_dTwoFifths]
  exact selfRoomMap_twoFixedΦ_fixedB

theorem upper_fixedA :
    selfRoomMap twoFixedΦ (SafeAgents.expFactor 1 dHalf)
        (SafeAgents.expFactor 1 dFourFifths)
        (SafeAgents.expFactor 1 dFourFifths) fixedA (41 / 36) = 41 / 36 := by
  rw [expFactor_dHalf, expFactor_dFourFifths]
  exact selfRoomMap_upper_fixedA

theorem upper_fixedB :
    selfRoomMap twoFixedΦ (SafeAgents.expFactor 1 dHalf)
        (SafeAgents.expFactor 1 dFourFifths)
        (SafeAgents.expFactor 1 dFourFifths) fixedB (169 / 144) = 169 / 144 := by
  rw [expFactor_dHalf, expFactor_dFourFifths]
  exact selfRoomMap_upper_fixedB

/-! ### The two coupled chain solutions -/

/-- The first canonical coupled solution, with lower value `fixedA = 4/3` and
upper value `41/36`. -/
theorem moveCoupledChain_twoFixedΦ_fixedA_solution :
    MoveCoupledChain twoFixedΦ
      dFourFifths dFourFifths dHalf dFourFifths dTwoFifths dHalf 2
      chainUniformPolicy chainUnitCounts
      (canonicalChainLevel 2 fixedA (41 / 36)) := by
  exact moveCoupledChain_of_fixedPoints
    (φ := twoFixedΦ)
    twoFixedΦ_mem_Icc
    dFourFifths_pos.le dFourFifths_pos.le
    dFourFifths_pos.le dTwoFifths_pos.le
    (by norm_num) fixedA_pos (by norm_num)
    lower_fixedA upper_fixedA

/-- The second canonical coupled solution, with lower value `fixedB = 17/12` and
upper value `169/144`. -/
theorem moveCoupledChain_twoFixedΦ_fixedB_solution :
    MoveCoupledChain twoFixedΦ
      dFourFifths dFourFifths dHalf dFourFifths dTwoFifths dHalf 2
      chainUniformPolicy chainUnitCounts
      (canonicalChainLevel 2 fixedB (169 / 144)) := by
  exact moveCoupledChain_of_fixedPoints
    (φ := twoFixedΦ)
    twoFixedΦ_mem_Icc
    dFourFifths_pos.le dFourFifths_pos.le
    dFourFifths_pos.le dTwoFifths_pos.le
    (by norm_num) fixedB_pos (by norm_num)
    lower_fixedB upper_fixedB

/-! ### The values of the two solutions -/

theorem lowValues_twoFixedΦ_A_down :
    lowValues 1 (canonicalChainLevel 2 fixedA (41 / 36)) downHome = fixedA := by
  rw [lowValues_canonicalChainLevel (by norm_num) fixedA_pos (by norm_num)]
  exact chainVals_down 2 fixedA (41 / 36)

theorem lowValues_twoFixedΦ_A_up :
    lowValues 1 (canonicalChainLevel 2 fixedA (41 / 36)) upHome = 41 / 36 := by
  rw [lowValues_canonicalChainLevel (by norm_num) fixedA_pos (by norm_num)]
  exact chainVals_up 2 fixedA (41 / 36)

theorem lowValues_twoFixedΦ_B_down :
    lowValues 1 (canonicalChainLevel 2 fixedB (169 / 144)) downHome = fixedB := by
  rw [lowValues_canonicalChainLevel (by norm_num) fixedB_pos (by norm_num)]
  exact chainVals_down 2 fixedB (169 / 144)

theorem lowValues_twoFixedΦ_B_up :
    lowValues 1 (canonicalChainLevel 2 fixedB (169 / 144)) upHome = 169 / 144 := by
  rw [lowValues_canonicalChainLevel (by norm_num) fixedB_pos (by norm_num)]
  exact chainVals_up 2 fixedB (169 / 144)

/-- **Two-room non-uniqueness.**  There is one continuous level law `twoFixedΦ`
and one set of positive durations for which the two-room level-reading chain has
two coupled solutions with different values both in the lower and in the upper
room. -/
theorem moveCoupledChain_twoFixedΦ_not_unique :
    ∃ p V L p' V' L',
      MoveCoupledChain twoFixedΦ
          dFourFifths dFourFifths dHalf dFourFifths dTwoFifths dHalf 2 p V L ∧
        MoveCoupledChain twoFixedΦ
          dFourFifths dFourFifths dHalf dFourFifths dTwoFifths dHalf 2 p' V' L' ∧
        lowValues 1 L downHome ≠ lowValues 1 L' downHome ∧
        lowValues 1 L upHome ≠ lowValues 1 L' upHome := by
  refine ⟨chainUniformPolicy, chainUnitCounts,
    canonicalChainLevel 2 fixedA (41 / 36),
    chainUniformPolicy, chainUnitCounts,
    canonicalChainLevel 2 fixedB (169 / 144),
    moveCoupledChain_twoFixedΦ_fixedA_solution,
    moveCoupledChain_twoFixedΦ_fixedB_solution, ?_, ?_⟩
  · rw [lowValues_twoFixedΦ_A_down, lowValues_twoFixedΦ_B_down]
    exact fixedA_ne_fixedB
  · rw [lowValues_twoFixedΦ_A_up, lowValues_twoFixedΦ_B_up]
    norm_num

/-- A bundled statement of the counterexample: continuity, probability bounds,
positive durations, and two coupled solutions whose lower and upper low values
both differ. -/
theorem twoRoom_twoFixedΦ_specification :
    Continuous twoFixedΦ ∧ (∀ x : ℝ, twoFixedΦ x ∈ Icc (0 : ℝ) 1) ∧
      0 < dHalf ∧ 0 < dFourFifths ∧ 0 < dTwoFifths ∧
      ∃ p V L p' V' L',
        MoveCoupledChain twoFixedΦ
            dFourFifths dFourFifths dHalf dFourFifths dTwoFifths dHalf 2 p V L ∧
          MoveCoupledChain twoFixedΦ
            dFourFifths dFourFifths dHalf dFourFifths dTwoFifths dHalf 2 p' V' L' ∧
          lowValues 1 L downHome ≠ lowValues 1 L' downHome ∧
          lowValues 1 L upHome ≠ lowValues 1 L' upHome := by
  exact ⟨continuous_twoFixedΦ, twoFixedΦ_mem_Icc, dHalf_pos, dFourFifths_pos,
    dTwoFifths_pos, moveCoupledChain_twoFixedΦ_not_unique⟩

/-- The canonical long-term levels themselves differ at the lower room. -/
theorem canonicalChainLevel_twoFixedΦ_distinct_down :
    canonicalChainLevel 2 fixedA (41 / 36) downHome ≠
      canonicalChainLevel 2 fixedB (169 / 144) downHome := by
  intro h
  rw [canonicalChainLevel_down, canonicalChainLevel_down] at h
  have hlow := congrArg (lowOf 1) h
  rw [lowOf_levelL one_ne_zero fixedA_pos, lowOf_levelL one_ne_zero fixedB_pos] at hlow
  exact fixedA_ne_fixedB hlow

/-- The canonical long-term levels themselves differ at the upper room. -/
theorem canonicalChainLevel_twoFixedΦ_distinct_up :
    canonicalChainLevel 2 fixedA (41 / 36) upHome ≠
      canonicalChainLevel 2 fixedB (169 / 144) upHome := by
  intro h
  rw [canonicalChainLevel_up, canonicalChainLevel_up] at h
  have hlow := congrArg (lowOf 1) h
  rw [lowOf_levelL one_ne_zero (by norm_num : (0 : ℝ) < 41 / 36),
    lowOf_levelL one_ne_zero (by norm_num : (0 : ℝ) < 169 / 144)] at hlow
  norm_num at hlow

end SafeAgents.OpenHier.ChainTwoRoomNonunique
