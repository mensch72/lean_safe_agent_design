import Trial.Power.Axioms.TwoRatesStockOwnSaddleNode

/-!
# One-sided jumps of the extreme own-reference fixed-point branches

The closed fixed-point graph makes the nontrivial one-sided limits of the extreme
branches fixed points again.  Consequently, a strict jump gives two distinct fixed
points at the same strength.  The other one-sided limits agree with the branch value,
and monotonicity makes the discontinuity set on the physical domain countable.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Jumps

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.BetaContinuity
open SafeAgents.StockChain.OwnFixedPoint.SaddleNode
open Filter Set Function
open scoped Topology

variable {γh ζ γr η : ℝ}

private theorem tendsto_rightLim_stockOwnLeast
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun a => stockOwnLeast γh ζ γr η a) (𝓝[>] b)
      (𝓝 (rightLim (fun a => stockOwnLeast γh ζ γr η a) b)) := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hmono : MonotoneOn (fun a => stockOwnLeast γh ζ γr η a) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnLeast_monotone_beta hγh hθ hγr (hb.trans ha.1.le) hac
  have hbdd : BddBelow ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo b (b + 1)) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh hθ hγr (hb.trans ha.1.le)).1
  have hlim := MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have heq : rightLim (fun a => stockOwnLeast γh ζ γr η a) b =
      sInf ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo b (b + 1)) :=
    rightLim_eq_of_tendsto hlim
  rw [heq]
  exact hlim

private theorem tendsto_leftLim_stockOwnGreatest
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a => stockOwnGreatest γh ζ γr η a) (𝓝[<] b)
      (𝓝 (leftLim (fun a => stockOwnGreatest γh ζ γr η a) b)) := by
  have hbb : b / 2 < b := by linarith
  have hnonempty : (Ioo (b / 2) b).Nonempty := nonempty_Ioo.mpr hbb
  have hmono : MonotoneOn (fun a => stockOwnGreatest γh ζ γr η a) (Ioo (b / 2) b) := by
    intro a ha c _ hac
    have ha0 : 0 ≤ a := by linarith [ha.1]
    exact stockOwnGreatest_monotone_beta hγh hθ hγr ha0 hac
  have hbdd : BddAbove ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo (b / 2) b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    have ha0 : 0 ≤ a := by linarith [ha.1]
    exact (stockOwnGreatest_mem hγh hθ hγr ha0).2
  have hlim := MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have heq : leftLim (fun a => stockOwnGreatest γh ζ γr η a) b =
      sSup ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo (b / 2) b) :=
    leftLim_eq_of_tendsto hlim
  rw [heq]
  exact hlim

/-- The right limit of the least branch is a fixed point at the same strength. -/
theorem stockOwnFixedPoint_rightLim_stockOwnLeast
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b) :
    stockOwnFixedPoint γh ζ γr η b
      (rightLim (fun a => stockOwnLeast γh ζ γr η a) b) := by
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh ζ γr η a (stockOwnLeast γh ζ γr η a) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact stockOwnLeast_fixedPoint hγh hθ hγr (hb.trans ha.le)
  exact stockOwnFixedPoint_of_tendsto_of_tendsto hγh.le hγr hb_tendsto
    (tendsto_rightLim_stockOwnLeast hγh hθ hγr hb) hfix

/-- The left limit of the greatest branch is a fixed point at the same strength. -/
theorem stockOwnFixedPoint_leftLim_stockOwnGreatest
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b) :
    stockOwnFixedPoint γh ζ γr η b
      (leftLim (fun a => stockOwnGreatest γh ζ γr η a) b) := by
  have hbb : b / 2 < b := by linarith
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh ζ γr η a (stockOwnGreatest γh ζ γr η a) := by
    filter_upwards [Ioo_mem_nhdsLT hbb] with a ha
    have ha0 : 0 ≤ a := by linarith [ha.1]
    exact stockOwnGreatest_fixedPoint hγh hθ hγr ha0
  exact stockOwnFixedPoint_of_tendsto_of_tendsto hγh.le hγr hb_tendsto
    (tendsto_leftLim_stockOwnGreatest hγh hθ hγr hb) hfix

/-- The least branch has no left jump at a positive strength. -/
theorem leftLim_stockOwnLeast
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b) :
    leftLim (fun a => stockOwnLeast γh ζ γr η a) b = stockOwnLeast γh ζ γr η b :=
  leftLim_eq_of_tendsto (continuousWithinAt_stockOwnLeast_left hγh hθ hγr hb)

/-- The greatest branch has no right jump at a nonnegative strength. -/
theorem rightLim_stockOwnGreatest
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b) :
    rightLim (fun a => stockOwnGreatest γh ζ γr η a) b = stockOwnGreatest γh ζ γr η b :=
  rightLim_eq_of_tendsto (continuousWithinAt_stockOwnGreatest_right hγh hθ hγr hb)

/-- A strict right jump of the least branch gives two distinct fixed points. -/
theorem exists_two_fixedPoints_of_stockOwnLeast_lt_rightLim
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hlt : stockOwnLeast γh ζ γr η b <
      rightLim (fun a => stockOwnLeast γh ζ γr η a) b) :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint γh ζ γr η b x ∧ stockOwnFixedPoint γh ζ γr η b y :=
  ⟨stockOwnLeast γh ζ γr η b, rightLim (fun a => stockOwnLeast γh ζ γr η a) b,
    hlt, stockOwnLeast_fixedPoint hγh hθ hγr hb,
    stockOwnFixedPoint_rightLim_stockOwnLeast hγh hθ hγr hb⟩

/-- A strict left jump of the greatest branch gives two distinct fixed points. -/
theorem exists_two_fixedPoints_of_leftLim_lt_stockOwnGreatest
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b)
    (hlt : leftLim (fun a => stockOwnGreatest γh ζ γr η a) b <
      stockOwnGreatest γh ζ γr η b) :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint γh ζ γr η b x ∧ stockOwnFixedPoint γh ζ γr η b y :=
  ⟨leftLim (fun a => stockOwnGreatest γh ζ γr η a) b, stockOwnGreatest γh ζ γr η b,
    hlt, stockOwnFixedPoint_leftLim_stockOwnGreatest hγh hθ hγr hb,
    stockOwnGreatest_fixedPoint hγh hθ hγr hb.le⟩

/-- Failure of right-continuity of the least branch is a strict upward jump. -/
theorem stockOwnLeast_lt_rightLim_of_not_continuousWithinAt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Ioi b) b) :
    stockOwnLeast γh ζ γr η b <
      rightLim (fun a => stockOwnLeast γh ζ γr η a) b := by
  have hle : stockOwnLeast γh ζ γr η b ≤
      rightLim (fun a => stockOwnLeast γh ζ γr η a) b :=
    stockOwnLeast_le_of_fixedPoint hγh hθ hγr hb
      (stockOwnFixedPoint_rightLim_stockOwnLeast hγh hθ hγr hb)
  have hne : stockOwnLeast γh ζ γr η b ≠
      rightLim (fun a => stockOwnLeast γh ζ γr η a) b := by
    intro heq
    apply hcont
    have hlim := tendsto_rightLim_stockOwnLeast hγh hθ hγr hb
    rw [← heq] at hlim
    exact hlim
  exact lt_of_le_of_ne hle hne

/-- Failure of right-continuity of the least branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnLeast_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Ioi b) b) :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint γh ζ γr η b x ∧ stockOwnFixedPoint γh ζ γr η b y :=
  exists_two_fixedPoints_of_stockOwnLeast_lt_rightLim hγh hθ hγr hb
    (stockOwnLeast_lt_rightLim_of_not_continuousWithinAt hγh hθ hγr hb hcont)

/-- Failure of left-continuity of the greatest branch is a strict upward jump
from the left limit to the value at the point. -/
theorem leftLim_lt_stockOwnGreatest_of_not_continuousWithinAt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Iio b) b) :
    leftLim (fun a => stockOwnGreatest γh ζ γr η a) b <
      stockOwnGreatest γh ζ γr η b := by
  have hle : leftLim (fun a => stockOwnGreatest γh ζ γr η a) b ≤
      stockOwnGreatest γh ζ γr η b :=
    le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hb.le
      (stockOwnFixedPoint_leftLim_stockOwnGreatest hγh hθ hγr hb)
  have hne : leftLim (fun a => stockOwnGreatest γh ζ γr η a) b ≠
      stockOwnGreatest γh ζ γr η b := by
    intro heq
    apply hcont
    have hlim := tendsto_leftLim_stockOwnGreatest hγh hθ hγr hb
    rw [heq] at hlim
    exact hlim
  exact lt_of_le_of_ne hle hne

/-- Failure of left-continuity of the greatest branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnGreatest_left
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Iio b) b) :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint γh ζ γr η b x ∧ stockOwnFixedPoint γh ζ γr η b y :=
  exists_two_fixedPoints_of_leftLim_lt_stockOwnGreatest hγh hθ hγr hb
    (leftLim_lt_stockOwnGreatest_of_not_continuousWithinAt hγh hθ hγr hb hcont)

/-- At an interior strength, any discontinuity of the least branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnLeast γh ζ γr η a) b) :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint γh ζ γr η b x ∧ stockOwnFixedPoint γh ζ γr η b y := by
  apply exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnLeast_right hγh hθ hγr hb.le
  intro hright
  apply hcont
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnLeast_left hγh hθ hγr hb, hright⟩

/-- At an interior strength, any discontinuity of the greatest branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnGreatest
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnGreatest γh ζ γr η a) b) :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint γh ζ γr η b x ∧ stockOwnFixedPoint γh ζ γr η b y := by
  apply exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnGreatest_left hγh hθ hγr hb
  intro hleft
  apply hcont
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨hleft, continuousWithinAt_stockOwnGreatest_right hγh hθ hγr hb.le⟩

/-- The least branch is monotone on the physical strength domain. -/
theorem monotoneOn_stockOwnLeast_nonneg
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    MonotoneOn (fun a => stockOwnLeast γh ζ γr η a) (Ici 0) := by
  intro a ha c _ hac
  exact stockOwnLeast_monotone_beta hγh hθ hγr ha hac

/-- The greatest branch is monotone on the physical strength domain. -/
theorem monotoneOn_stockOwnGreatest_nonneg
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    MonotoneOn (fun a => stockOwnGreatest γh ζ γr η a) (Ici 0) := by
  intro a ha c _ hac
  exact stockOwnGreatest_monotone_beta hγh hθ hγr ha hac

/-- The least branch has at most countably many discontinuities on `β ≥ 0`. -/
theorem countable_not_continuousWithinAt_stockOwnLeast
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Set.Countable {b ∈ Ici (0 : ℝ) |
      ¬ ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Ici 0) b} :=
  (monotoneOn_stockOwnLeast_nonneg hγh hθ hγr).countable_not_continuousWithinAt

/-- The greatest branch has at most countably many discontinuities on `β ≥ 0`. -/
theorem countable_not_continuousWithinAt_stockOwnGreatest
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Set.Countable {b ∈ Ici (0 : ℝ) |
      ¬ ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Ici 0) b} :=
  (monotoneOn_stockOwnGreatest_nonneg hγh hθ hγr).countable_not_continuousWithinAt

/-- The right-discontinuity points of the least branch on `β ≥ 0` form a countable set. -/
theorem countable_not_continuousWithinAt_stockOwnLeast_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Set.Countable {b ∈ Ici (0 : ℝ) |
      ¬ ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Ioi b) b} := by
  apply (monotoneOn_stockOwnLeast_nonneg hγh hθ hγr).countable_not_continuousWithinAt_Ioi.mono
  intro b hb
  refine ⟨hb.1, ?_⟩
  have hset : Ici (0 : ℝ) ∩ Ioi b = Ioi b :=
    inter_eq_right.mpr (by
      intro x hx
      change (0 : ℝ) ≤ x
      exact hb.1.trans hx.le)
  rw [hset]
  exact hb.2

/-- The left-discontinuity points of the greatest branch on `β > 0` form a countable set. -/
theorem countable_not_continuousWithinAt_stockOwnGreatest_left
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Set.Countable {b ∈ Ioi (0 : ℝ) |
      ¬ ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Iio b) b} := by
  apply (monotoneOn_stockOwnGreatest_nonneg hγh hθ hγr).countable_not_continuousWithinAt_Iio.mono
  intro b hb
  have hbpos : 0 < b := hb.1
  refine ⟨hbpos.le, ?_⟩
  intro hrel
  apply hb.2
  have hset : Ici (0 : ℝ) ∩ Iio b = Ico 0 b := by
    ext x
    simp
  rw [hset] at hrel
  exact (continuousWithinAt_Ico_iff_Iio hbpos).mp hrel

/-- The least branch has only countably many ordinary discontinuities at `β > 0`. -/
theorem countable_not_continuousAt_stockOwnLeast_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Set.Countable {b ∈ Ioi (0 : ℝ) |
      ¬ ContinuousAt (fun a => stockOwnLeast γh ζ γr η a) b} := by
  apply (countable_not_continuousWithinAt_stockOwnLeast_right hγh hθ hγr).mono
  intro b hb
  have hbpos : 0 < b := hb.1
  refine ⟨hbpos.le, ?_⟩
  intro hright
  apply hb.2
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnLeast_left hγh hθ hγr hbpos, hright⟩

/-- The greatest branch has only countably many ordinary discontinuities at `β > 0`. -/
theorem countable_not_continuousAt_stockOwnGreatest_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Set.Countable {b ∈ Ioi (0 : ℝ) |
      ¬ ContinuousAt (fun a => stockOwnGreatest γh ζ γr η a) b} := by
  apply (countable_not_continuousWithinAt_stockOwnGreatest_left hγh hθ hγr).mono
  intro b hb
  have hbpos : 0 < b := hb.1
  refine ⟨hbpos, ?_⟩
  intro hleft
  apply hb.2
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨hleft, continuousWithinAt_stockOwnGreatest_right hγh hθ hγr hbpos.le⟩

/-- The general interior-discontinuity theorem is non-vacuous: it applies to the
explicit saddle-node, whose least branch is discontinuous at `saddleBeta`. -/
theorem saddle_two_fixedPoints_of_least_discontinuity :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x ∧
      stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta y :=
  exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast
    saddleGammaH_pos (by simpa using saddleTheta_pos) (by norm_num)
    saddle_beta_pos not_continuousAt_stockOwnLeast_saddle

end SafeAgents.StockChain.OwnFixedPoint.Jumps
