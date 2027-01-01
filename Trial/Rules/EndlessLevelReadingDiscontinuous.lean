import Trial.Rules.EndlessSelfReferentialMoveLaws

/-!
# Continuity is necessary: an explicit discontinuous level reading

For edge value `3` and discounts `1/2`, `1/2`, `1/4`, a two-valued level-reading
function makes the scalar room map jump across the diagonal.  The map has no
positive fixed point, although all the other hypotheses of the scalar existence
theorem hold.  The three discounts are exponential discounts of strictly positive
durations.
-/

namespace SafeAgents.OpenHier.LevelReadingDiscontinuous

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.WholeLow

/-- `levelL 1` reverses strict inequalities between positive counts. -/
theorem levelL_one_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    levelL 1 x < levelL 1 y ↔ y < x := by
  simp only [levelL, div_one, neg_one_mul, neg_lt_neg_iff]
  exact Real.logb_lt_logb_iff one_lt_two hy hx

/-- `levelL 1` reverses nonstrict inequalities between positive counts. -/
theorem levelL_one_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    levelL 1 x ≤ levelL 1 y ↔ y ≤ x := by
  simp only [levelL, div_one, neg_one_mul, neg_le_neg_iff]
  exact Real.logb_le_logb one_lt_two hy hx

/-- A step in level coordinates.  Its threshold is the level of `8 / 5`. -/
noncomputable def boundaryStepΦ (x : ℝ) : ℝ :=
  if levelL 1 ((8 : ℝ) / 5) < x then 1 else 0

/-- The step function takes values in `[0,1]`. -/
theorem boundaryStepΦ_mem_Icc (x : ℝ) : boundaryStepΦ x ∈ Icc (0 : ℝ) 1 := by
  unfold boundaryStepΦ
  split_ifs <;> norm_num

/-- Below `8 / 5`, the level reading selects the first discount. -/
theorem boundaryStepΦ_levelL_of_lt {w : ℝ} (hw : 0 < w)
    (hwt : w < (8 : ℝ) / 5) : boundaryStepΦ (levelL 1 w) = 1 := by
  have ht : 0 < (8 : ℝ) / 5 := by norm_num
  have hlevel : levelL 1 ((8 : ℝ) / 5) < levelL 1 w :=
    (levelL_one_lt_iff ht hw).2 hwt
  simp [boundaryStepΦ, hlevel]

/-- At or above `8 / 5`, the level reading selects the second discount. -/
theorem boundaryStepΦ_levelL_of_le {w : ℝ} (hw : 0 < w)
    (hwt : (8 : ℝ) / 5 ≤ w) : boundaryStepΦ (levelL 1 w) = 0 := by
  have ht : 0 < (8 : ℝ) / 5 := by norm_num
  have hlevel : ¬levelL 1 ((8 : ℝ) / 5) < levelL 1 w :=
    not_lt.2 ((levelL_one_le_iff hw ht).2 hwt)
  simp [boundaryStepΦ, hlevel]

/-- Below the threshold, the scalar room map has the constant value `5 / 3`. -/
theorem selfRoomMap_boundaryStepΦ_of_lt {w : ℝ} (hw : 0 < w)
    (hwt : w < (8 : ℝ) / 5) :
    selfRoomMap boundaryStepΦ (1 / 2) (1 / 2) (1 / 4) 3 w = 5 / 3 := by
  unfold selfRoomMap levelDiscount
  rw [boundaryStepΦ_levelL_of_lt hw hwt]
  norm_num [roomValueMap, mixedDiscount]

/-- At or above the threshold, the scalar room map has the constant value `11 / 7`. -/
theorem selfRoomMap_boundaryStepΦ_of_le {w : ℝ} (hw : 0 < w)
    (hwt : (8 : ℝ) / 5 ≤ w) :
    selfRoomMap boundaryStepΦ (1 / 2) (1 / 2) (1 / 4) 3 w = 11 / 7 := by
  unfold selfRoomMap levelDiscount
  rw [boundaryStepΦ_levelL_of_le hw hwt]
  norm_num [roomValueMap, mixedDiscount]

/-- The explicit discontinuous level reading has no positive scalar fixed point.
Indeed, below `8 / 5` the map returns `5 / 3 > 8 / 5`, while at or above the
threshold it returns `11 / 7 < 8 / 5`. -/
theorem not_exists_positive_fixedPoint_boundaryStepΦ :
    ¬ ∃ w : ℝ, 0 < w ∧
      IsFixedPt (selfRoomMap boundaryStepΦ (1 / 2) (1 / 2) (1 / 4) 3) w := by
  rintro ⟨w, hw, hfixed⟩
  change selfRoomMap boundaryStepΦ (1 / 2) (1 / 2) (1 / 4) 3 w = w at hfixed
  by_cases hwt : w < (8 : ℝ) / 5
  · rw [selfRoomMap_boundaryStepΦ_of_lt hw hwt] at hfixed
    have hw_eq : w = 5 / 3 := hfixed.symm
    rw [hw_eq] at hwt
    norm_num at hwt
  · have hwt' : (8 : ℝ) / 5 ≤ w := le_of_not_gt hwt
    rw [selfRoomMap_boundaryStepΦ_of_le hw hwt'] at hfixed
    have hw_eq : w = 11 / 7 := hfixed.symm
    rw [hw_eq] at hwt'
    norm_num at hwt'

/-- In particular, there is no fixed point in the interval where the continuous
scalar existence theorem would put one. -/
theorem not_exists_fixedPoint_boundaryStepΦ_interval :
    ¬ ∃ w ∈ Icc (min (1 : ℝ) 3) (max (1 : ℝ) 3),
      IsFixedPt (selfRoomMap boundaryStepΦ (1 / 2) (1 / 2) (1 / 4) 3) w := by
  rintro ⟨w, hw, hfixed⟩
  apply not_exists_positive_fixedPoint_boundaryStepΦ
  refine ⟨w, ?_, hfixed⟩
  have hmin : 0 < min (1 : ℝ) 3 := lt_min zero_lt_one (by norm_num)
  exact hmin.trans_le hw.1

/-- The step function is not continuous at its threshold. -/
theorem not_continuous_boundaryStepΦ : ¬ Continuous boundaryStepΦ := by
  intro hcont
  let c := levelL 1 ((8 : ℝ) / 5)
  have hc : ContinuousAt boundaryStepΦ c := hcont.continuousAt
  obtain ⟨δ, hδ, hbound⟩ := (Metric.continuousAt_iff.1 hc) 1 zero_lt_one
  let x := c + δ / 2
  have hcx : c < x := by
    dsimp [x]
    linarith
  have hxdist : dist x c < δ := by
    rw [Real.dist_eq]
    have hpos : 0 < δ / 2 := by linarith
    have heq : x - c = δ / 2 := by
      dsimp [x]
      ring
    rw [heq, abs_of_pos hpos]
    linarith
  have h := hbound hxdist
  have hφx : boundaryStepΦ x = 1 := by
    have hcx' : levelL 1 ((8 : ℝ) / 5) < x := by simpa [c] using hcx
    simp [boundaryStepΦ, hcx']
  have hφc : boundaryStepΦ c = 0 := by
    simp [boundaryStepΦ, c]
  rw [hφx, hφc] at h
  norm_num [Real.dist_eq] at h

/-- The discount `1 / 2` is realized by the positive duration `log 2`. -/
theorem expFactor_one_log_two :
    SafeAgents.expFactor 1 (Real.log 2) = 1 / 2 := by
  unfold SafeAgents.expFactor
  norm_num only [one_mul]
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The discount `1 / 4` is realized by the positive duration `2 * log 2`. -/
theorem expFactor_one_two_mul_log_two :
    SafeAgents.expFactor 1 (2 * Real.log 2) = 1 / 4 := by
  calc
    SafeAgents.expFactor 1 (2 * Real.log 2) =
        SafeAgents.expFactor 1 (Real.log 2 + Real.log 2) := by
      congr 1
      ring
    _ = SafeAgents.expFactor 1 (Real.log 2) *
        SafeAgents.expFactor 1 (Real.log 2) :=
      SafeAgents.expFactor_add 1 (Real.log 2) (Real.log 2)
    _ = 1 / 4 := by rw [expFactor_one_log_two]; norm_num

/-- All three discounts in the counterexample come from strictly positive
durations: `d₀ = d₁ = log 2` and `d₂ = 2 * log 2`. -/
theorem boundaryStepΦ_discounts_realizable :
    ∃ d₀ d₁ d₂ : ℝ, 0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      SafeAgents.expFactor 1 d₀ = 1 / 2 ∧
      SafeAgents.expFactor 1 d₁ = 1 / 2 ∧
      SafeAgents.expFactor 1 d₂ = 1 / 4 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨Real.log 2, Real.log 2, 2 * Real.log 2, hlog, hlog,
    mul_pos (by norm_num) hlog, expFactor_one_log_two, expFactor_one_log_two,
    expFactor_one_two_mul_log_two⟩

end SafeAgents.OpenHier.LevelReadingDiscontinuous
