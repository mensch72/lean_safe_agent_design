import Trial.Power.WideMoveDirect
import Trial.Power.WideGridLimit
import SafeAgents.Rules.HierOwn

/-!
# Continuity and existence for the stay-inclusive rule on a fixed grid

The proofs in this file use the finite cell sums for a fixed grid.  In particular,
positivity of the long-term count only needs `WideModel.Fits`, even when the robot's
behaviour is not measurable.
-/

namespace SafeAgents.WideOpen.GridMove

open MeasureTheory Constrained WideGrid

variable {H A Ar J S Y : Type} [MeasurableSpace Y]

/-- A nonnegative finite family whose sum is one has a strictly positive member. -/
theorem exists_pos_of_sum_eq_one {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hsum : ∑ i ∈ s, f i = 1) :
    ∃ i ∈ s, 0 < f i := by
  by_contra h
  push_neg at h
  have hz : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero fun i hi =>
    le_antisymm (h i hi) (hf i hi)
  rw [hsum] at hz
  norm_num at hz

section Positivity

variable (W : WideModel H A Ar J S Y) [Fintype Ar] [Fintype H] [Fintype A]
variable [MeasurableSingletonClass Y] {r : SimpleFunc Y Y} {m : MetricPar}

/-- A stay-inclusive grid mean is strictly positive when the present lack and all
lower-rank continuation values are strictly positive. -/
theorem gridStay_pos (hW : W.Fits) (hωr : 0 < m.ωr) (hr : W.Keeps r)
    {x : S} (hx : x ∉ W.terminal) {low : ℝ} (hlow : 0 < low) {u : S → ℝ}
    (hu : ∀ y ∈ r.range, W.rank (W.next x y) < W.rank x → 0 < u (W.next x y))
    (b : Ar) : 0 < W.gridStay m r low u b x := by
  rw [← WideModel.sum_cells_stay hW m r low u b x]
  have hcell : ∀ y ∈ r.range, 0 ≤ ∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol x :=
    fun y _ => integral_nonneg fun z => hW.move_nonneg b x z
  obtain ⟨y, hy, hypos⟩ := exists_pos_of_sum_eq_one r.range
    (fun y => ∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol x) hcell
    (WideModel.sum_cellMove hW r b hx)
  have hrank : W.rank (W.next x y) < W.rank x := by
    by_contra hn
    have hz := WideModel.cellMove_eq_zero hW hr b hx (Nat.le_of_not_gt hn)
    rw [hz] at hypos
    exact lt_irrefl _ hypos
  apply Finset.sum_pos'
  · intro z hz
    by_cases hzr : W.rank (W.next x z) < W.rank x
    · exact mul_nonneg (hcell z hz) (add_nonneg
        (mul_nonneg hlow.le (OpenHier.stayExp_nonneg hωr (hW.dur_nonneg b x z)))
        (mul_nonneg (expFactor_pos _ _).le (hu z hz hzr).le))
    · rw [WideModel.cellMove_eq_zero hW hr b hx (Nat.le_of_not_gt hzr), zero_mul]
  · refine ⟨y, hy, mul_pos hypos ?_⟩
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hlow.le (OpenHier.stayExp_nonneg hωr (hW.dur_nonneg b x y)))
      (mul_pos (expFactor_pos _ _) (hu y hy hrank))

/-- The lack of power on a grid is strictly positive. -/
theorem gridLow_pos (Vbar : H → S → ℝ) (x : S) : 0 < W.gridLow m r Vbar x := by
  unfold WideModel.gridLow Hierarchy.metricLow
  exact Real.rpow_pos_of_pos two_pos _

/-- The long-term count on a grid is strictly positive for every behaviour, without
any measurability assumption on that behaviour. -/
theorem gridVL_pos (hW : W.Fits) (hωr : 0 < m.ωr) (hr : W.Keeps r)
    (Vbar : H → S → ℝ) {VLbar : S → ℝ} (hVL : ∀ x, 0 < VLbar x) (x : S) :
    0 < W.gridVL m r Vbar VLbar x := by
  induction hn : W.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x ∈ W.terminal
    · rw [WideModel.gridVL_end W m r Vbar VLbar hx]
      exact hVL x
    · rw [WideModel.gridVL_move hW m hr Vbar VLbar hx]
      have hstay : ∀ b, 0 < W.gridStay m r (W.gridLow m r Vbar x)
          (W.gridVL m r Vbar VLbar) b x := fun b =>
        gridStay_pos W hW hωr hr hx (gridLow_pos W Vbar x)
          (fun y _ hy => ih _ (hn ▸ hy) _ rfl) b
      obtain ⟨b, -, hb⟩ := exists_pos_of_sum_eq_one Finset.univ (W.robot x)
        (fun b _ => hW.robot_nonneg x b) (by simpa using hW.robot_sum x)
      apply Finset.sum_pos'
      · intro b _
        exact mul_nonneg (hW.robot_nonneg x b) (hstay b).le
      · exact ⟨b, Finset.mem_univ b, mul_pos hb (hstay b)⟩

end Positivity

end SafeAgents.WideOpen.GridMove
