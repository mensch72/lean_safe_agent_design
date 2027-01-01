import Trial.Rules.EndlessChainNonunique

/-!
# Completion of the continuous two-fixed-point counterexample

The main construction supplies a continuous probability-valued level law with two
positive fixed points.  This file packages those hypotheses, gives closed-form
bounds for the resulting scalar map, and shows that the two roots obstruct both
standard uniqueness criteria on every domain containing them.
-/

namespace SafeAgents.OpenHier.TwoFixedCompletion

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.ChainNonunique
open SafeAgents.OpenHier.EndlessRoomDifferent

/-- A continuous probability-valued level law with two explicit distinct positive
fixed points of its one-room scalar map. -/
structure ContinuousTwoFixedWitness (φ : ℝ → ℝ) (e₀ e₁ e₂ v : ℝ) where
  continuous_φ : Continuous φ
  φ_mem_Icc : ∀ x, φ x ∈ Icc (0 : ℝ) 1
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  right_pos : 0 < right
  left_ne_right : left ≠ right
  left_fixed : selfRoomMap φ e₀ e₁ e₂ v left = left
  right_fixed : selfRoomMap φ e₀ e₁ e₂ v right = right

/-- The continuous two-root construction on main, packaged with all its bounds. -/
noncomputable def twoFixedΦWitness :
    ContinuousTwoFixedWitness twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 where
  continuous_φ := continuous_twoFixedΦ
  φ_mem_Icc := twoFixedΦ_mem_Icc
  left := fixedA
  right := fixedB
  left_pos := fixedA_pos
  right_pos := fixedB_pos
  left_ne_right := fixedA_ne_fixedB
  left_fixed := selfRoomMap_twoFixedΦ_fixedA
  right_fixed := selfRoomMap_twoFixedΦ_fixedB

/-- The packaged witness gives two distinct positive scalar fixed points. -/
theorem ContinuousTwoFixedWitness.two_positive_fixedPoints
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v : ℝ} (h : ContinuousTwoFixedWitness φ e₀ e₁ e₂ v) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      selfRoomMap φ e₀ e₁ e₂ v x = x ∧
      selfRoomMap φ e₀ e₁ e₂ v y = y :=
  ⟨h.left, h.right, h.left_pos, h.right_pos, h.left_ne_right,
    h.left_fixed, h.right_fixed⟩

/-- Two distinct fixed points rule out every contraction estimate with constant
less than one on a set containing them. -/
theorem not_contractionOn_of_two_fixedPoints
    {f : ℝ → ℝ} {s : Set ℝ} {K x y : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : IsFixedPt f x) (hfy : IsFixedPt f y) (hxy : x ≠ y) :
    ¬ (∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y) := by
  intro hcontract
  exact hxy (fixedPoint_unique_of_contractionOn hK0 hK1 hcontract hx hy hfx hfy)

/-- Two distinct fixed points rule out strict monotonicity of `x - f x` on a set
containing them. -/
theorem not_strictMonoOn_sub_of_two_fixedPoints
    {f : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s)
    (hfx : IsFixedPt f x) (hfy : IsFixedPt f y) (hxy : x ≠ y) :
    ¬ StrictMonoOn (fun x => x - f x) s := by
  intro hmono
  exact hxy (fixedPoint_unique_of_strictMono_sub hmono hx hy hfx hfy)

/-- The obstruction to contraction is a property of the packaged witness, not of
the particular choice of `fixedA` and `fixedB`. -/
theorem ContinuousTwoFixedWitness.not_contractionOn_of_mem
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v : ℝ} (h : ContinuousTwoFixedWitness φ e₀ e₁ e₂ v)
    {s : Set ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hleft : h.left ∈ s) (hright : h.right ∈ s) :
    ¬ (∀ x ∈ s, ∀ y ∈ s,
      dist (selfRoomMap φ e₀ e₁ e₂ v x) (selfRoomMap φ e₀ e₁ e₂ v y) ≤
        K * dist x y) :=
  not_contractionOn_of_two_fixedPoints hK0 hK1 hleft hright
    h.left_fixed h.right_fixed h.left_ne_right

/-- The obstruction to the strict-monotonicity uniqueness criterion is likewise
independent of the particular two-root construction. -/
theorem ContinuousTwoFixedWitness.not_strictMonoOn_sub_of_mem
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v : ℝ} (h : ContinuousTwoFixedWitness φ e₀ e₁ e₂ v)
    {s : Set ℝ} (hleft : h.left ∈ s) (hright : h.right ∈ s) :
    ¬ StrictMonoOn (fun x => x - selfRoomMap φ e₀ e₁ e₂ v x) s :=
  not_strictMonoOn_sub_of_two_fixedPoints hleft hright
    h.left_fixed h.right_fixed h.left_ne_right

/-- The scalar map with the explicit discounts used by the counterexample. -/
noncomputable def twoFixedScalarMap (w : ℝ) : ℝ :=
  selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 w

/-- The same scalar map after realizing all three discounts by positive durations. -/
noncomputable def realizedTwoFixedScalarMap (w : ℝ) : ℝ :=
  selfRoomMap twoFixedΦ
    (SafeAgents.expFactor 1 (-Real.log (1 / 2)))
    (SafeAgents.expFactor 1 (-Real.log (4 / 5)))
    (SafeAgents.expFactor 1 (-Real.log (2 / 5))) 2 w

theorem twoFixedScalarMap_fixedA : twoFixedScalarMap fixedA = fixedA :=
  selfRoomMap_twoFixedΦ_fixedA

theorem twoFixedScalarMap_fixedB : twoFixedScalarMap fixedB = fixedB :=
  selfRoomMap_twoFixedΦ_fixedB

/-- Realizing the discounts by their logarithmic durations does not change the
scalar map. -/
theorem realizedTwoFixedScalarMap_eq (w : ℝ) :
    realizedTwoFixedScalarMap w = twoFixedScalarMap w := by
  unfold realizedTwoFixedScalarMap twoFixedScalarMap
  rw [expFactor_one_neg_log (by norm_num : (0 : ℝ) < 1 / 2),
    expFactor_one_neg_log (by norm_num : (0 : ℝ) < 4 / 5),
    expFactor_one_neg_log (by norm_num : (0 : ℝ) < 2 / 5)]

theorem realizedTwoFixedScalarMap_fixedA :
    realizedTwoFixedScalarMap fixedA = fixedA := by
  rw [realizedTwoFixedScalarMap_eq]
  exact twoFixedScalarMap_fixedA

theorem realizedTwoFixedScalarMap_fixedB :
    realizedTwoFixedScalarMap fixedB = fixedB := by
  rw [realizedTwoFixedScalarMap_eq]
  exact twoFixedScalarMap_fixedB

/-- Neither root set admits a contraction estimate with constant below one. -/
theorem twoFixedScalarMap_not_contractionOn_of_mem
    {s : Set ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hA : fixedA ∈ s) (hB : fixedB ∈ s) :
    ¬ (∀ x ∈ s, ∀ y ∈ s,
      dist (twoFixedScalarMap x) (twoFixedScalarMap y) ≤ K * dist x y) :=
  not_contractionOn_of_two_fixedPoints hK0 hK1 hA hB
    twoFixedScalarMap_fixedA twoFixedScalarMap_fixedB fixedA_ne_fixedB

/-- Neither root set admits the strict-monotonicity uniqueness hypothesis. -/
theorem twoFixedScalarMap_not_strictMonoOn_sub_of_mem
    {s : Set ℝ} (hA : fixedA ∈ s) (hB : fixedB ∈ s) :
    ¬ StrictMonoOn (fun x => x - twoFixedScalarMap x) s :=
  not_strictMonoOn_sub_of_two_fixedPoints hA hB
    twoFixedScalarMap_fixedA twoFixedScalarMap_fixedB fixedA_ne_fixedB

/-- In particular, the duration-realized map is not a contraction on the positive
half-line, despite both roots being positive. -/
theorem realizedTwoFixedScalarMap_not_contractionOn_Ioi
    {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) :
    ¬ (∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (realizedTwoFixedScalarMap x) (realizedTwoFixedScalarMap y) ≤
        K * dist x y) := by
  apply not_contractionOn_of_two_fixedPoints hK0 hK1
    (show fixedA ∈ Ioi (0 : ℝ) from fixedA_pos)
    (show fixedB ∈ Ioi (0 : ℝ) from fixedB_pos)
  exact realizedTwoFixedScalarMap_fixedA
  exact realizedTwoFixedScalarMap_fixedB
  exact fixedA_ne_fixedB

/-- The duration-realized map also fails the strict-monotonicity criterion on the
whole positive half-line. -/
theorem realizedTwoFixedScalarMap_not_strictMonoOn_sub_Ioi :
    ¬ StrictMonoOn (fun x => x - realizedTwoFixedScalarMap x) (Ioi (0 : ℝ)) := by
  apply not_strictMonoOn_sub_of_two_fixedPoints
    (show fixedA ∈ Ioi (0 : ℝ) from fixedA_pos)
    (show fixedB ∈ Ioi (0 : ℝ) from fixedB_pos)
  exact realizedTwoFixedScalarMap_fixedA
  exact realizedTwoFixedScalarMap_fixedB
  exact fixedA_ne_fixedB

/-- A closed form for the counterexample's scalar map.  The denominator is always
positive because the level reading is at most one. -/
theorem twoFixedScalarMap_eq (w : ℝ) :
    twoFixedScalarMap w =
      1 + 5 / (4 * (4 - twoFixedΦ (levelL 1 w))) := by
  let q := twoFixedΦ (levelL 1 w)
  have hq : q ∈ Icc (0 : ℝ) 1 := twoFixedΦ_mem_Icc _
  have hmix : q * (4 / 5) + (1 - q) * (2 / 5) ≤ 1 := by
    nlinarith [hq.1, hq.2]
  have hden₁ : 2 - (q * (4 / 5) + (1 - q) * (2 / 5)) ≠ 0 := by
    linarith
  have hden₂ : 4 * (4 - q) ≠ 0 := by
    linarith [hq.2]
  unfold twoFixedScalarMap selfRoomMap roomValueMap levelDiscount mixedDiscount
  change 1 + (1 / 2) * (2 - 1) / (2 - (q * (4 / 5) + (1 - q) * (2 / 5))) =
    1 + 5 / (4 * (4 - q))
  have hfrac : (1 / 2) * (2 - 1) / (2 - (q * (4 / 5) + (1 - q) * (2 / 5))) =
      5 / (4 * (4 - q)) := by
    apply (div_eq_div_iff hden₁ hden₂).2
    ring
  rw [hfrac]

/-- Every value of the explicit scalar map is at least `21 / 16`. -/
theorem twoFixedScalarMap_lower_bound (w : ℝ) :
    (21 / 16 : ℝ) ≤ twoFixedScalarMap w := by
  let q := twoFixedΦ (levelL 1 w)
  have hq : q ∈ Icc (0 : ℝ) 1 := twoFixedΦ_mem_Icc _
  have hden : 0 < 4 * (4 - q) := by linarith [hq.2]
  have hfrac : (5 / 16 : ℝ) ≤ 5 / (4 * (4 - q)) := by
    apply (div_le_div_iff₀ (by norm_num) hden).2
    nlinarith [hq.1]
  rw [twoFixedScalarMap_eq]
  change (21 / 16 : ℝ) ≤ 1 + 5 / (4 * (4 - q))
  linarith

/-- Every value of the explicit scalar map is at most `17 / 12`. -/
theorem twoFixedScalarMap_upper_bound (w : ℝ) :
    twoFixedScalarMap w ≤ (17 / 12 : ℝ) := by
  let q := twoFixedΦ (levelL 1 w)
  have hq : q ∈ Icc (0 : ℝ) 1 := twoFixedΦ_mem_Icc _
  have hden : 0 < 4 * (4 - q) := by linarith [hq.2]
  have hfrac : 5 / (4 * (4 - q)) ≤ (5 / 12 : ℝ) := by
    apply (div_le_div_iff₀ hden (by norm_num)).2
    linarith [hq.2]
  rw [twoFixedScalarMap_eq]
  change 1 + 5 / (4 * (4 - q)) ≤ (17 / 12 : ℝ)
  linarith

/-- Consequently every fixed point, even without a positivity assumption, lies in
the explicit positive interval `[21/16, 17/12]`. -/
theorem fixedPoint_mem_twoFixedScalarMap_bounds {w : ℝ}
    (hfixed : twoFixedScalarMap w = w) :
    w ∈ Icc (21 / 16 : ℝ) (17 / 12 : ℝ) := by
  rw [← hfixed]
  exact ⟨twoFixedScalarMap_lower_bound w, twoFixedScalarMap_upper_bound w⟩

/-- In particular, positivity is a consequence of the fixed-point equation. -/
theorem fixedPoint_pos_of_twoFixedScalarMap {w : ℝ}
    (hfixed : twoFixedScalarMap w = w) : 0 < w :=
  (by norm_num : (0 : ℝ) < 21 / 16).trans_le
    (fixedPoint_mem_twoFixedScalarMap_bounds hfixed).1

/-- The same fixed-point localization holds after realizing the discounts by
positive durations. -/
theorem realizedFixedPoint_mem_twoFixedScalarMap_bounds {w : ℝ}
    (hfixed : realizedTwoFixedScalarMap w = w) :
    w ∈ Icc (21 / 16 : ℝ) (17 / 12 : ℝ) := by
  apply fixedPoint_mem_twoFixedScalarMap_bounds
  rw [← realizedTwoFixedScalarMap_eq]
  exact hfixed

/-- The two canonical home values are exactly the explicit roots. -/
theorem lowValues_canonicalLevel_twoFixedΦ_fixedA :
    lowValues 1 (canonicalLevel 2 fixedA) home = fixedA := by
  rw [lowValues_canonicalLevel (by norm_num) fixedA_pos]
  rfl

theorem lowValues_canonicalLevel_twoFixedΦ_fixedB :
    lowValues 1 (canonicalLevel 2 fixedB) home = fixedB := by
  rw [lowValues_canonicalLevel (by norm_num) fixedB_pos]
  rfl

/-- The two canonical solutions also have different home levels, not merely
 different low values. -/
theorem canonicalLevel_twoFixedΦ_home_ne :
    canonicalLevel 2 fixedA home ≠ canonicalLevel 2 fixedB home := by
  rw [canonicalLevel_home, canonicalLevel_home]
  exact level_fixedA_ne_level_fixedB

/-- The explicit roots are strictly ordered and separated by `1 / 12`. -/
theorem fixedA_lt_fixedB : fixedA < fixedB := by
  norm_num [fixedA, fixedB]

theorem fixedB_sub_fixedA : fixedB - fixedA = 1 / 12 := by
  norm_num [fixedA, fixedB]

/-- Quantitative non-uniqueness: the second canonical home value exceeds the first
by exactly `1 / 12`. -/
theorem moveCoupled_twoFixedΦ_home_value_gap :
    lowValues 1 (canonicalLevel 2 fixedB) home -
      lowValues 1 (canonicalLevel 2 fixedA) home = 1 / 12 := by
  rw [lowValues_canonicalLevel_twoFixedΦ_fixedB,
    lowValues_canonicalLevel_twoFixedΦ_fixedA]
  exact fixedB_sub_fixedA

end SafeAgents.OpenHier.TwoFixedCompletion
