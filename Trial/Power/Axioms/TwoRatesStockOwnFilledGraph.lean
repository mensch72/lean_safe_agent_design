import Trial.Power.Axioms.TwoRatesStockOwnSaddleNode

/-!
# The filled least branch is not contained in the fixed-point graph

For a function on a domain `s`, the one-sided limits used here are the supremum
of its values strictly to the left and the infimum of its values strictly to the
right, both relative to `s`.  The completed graph fills the vertical section
between these two values.  The exact saddle-node example shows that this
completion can add points which are not fixed points.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SaddleNode
open Filter Set
open scoped Topology

/-- The left one-sided limit of `L` at `x`, relative to the domain `s`. -/
noncomputable def leftLimitOn (L : ℝ → ℝ) (s : Set ℝ) (x : ℝ) : ℝ :=
  sSup (L '' (s ∩ Iio x))

/-- The right one-sided limit of `L` at `x`, relative to the domain `s`. -/
noncomputable def rightLimitOn (L : ℝ → ℝ) (s : Set ℝ) (x : ℝ) : ℝ :=
  sInf (L '' (s ∩ Ioi x))

/-- The graph of `L` with each vertical jump section filled in, relative to `s`. -/
def completedGraphOn (L : ℝ → ℝ) (s : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ s ∧ leftLimitOn L s p.1 ≤ p.2 ∧ p.2 ≤ rightLimitOn L s p.1}

/-- The fixed-point set in the strength/probability plane, with the stated bounds. -/
def stockOwnS (γh ζ γr η : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
    stockOwnFixedPoint γh ζ γr η p.1 p.2}

/-- The rational point `3 / 4` is not a fixed point at the critical strength. -/
theorem saddle_not_fixed_three_quarters :
    ¬ stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta (3 / 4) := by
  intro hfix
  have hzero : stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta (3 / 4) = 0 :=
    (stockOwnFixedPoint_iff_phi (by norm_num) (by norm_num)).1 hfix
  have hneg : stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta (3 / 4) < 0 :=
    saddle_phi_critical_neg_of_mem_of_ne (x := (3 / 4 : ℝ))
      (by constructor <;> norm_num) (by norm_num)
  linarith

/-- At the saddle-node, `3 / 4` belongs to the filled vertical section of the
least branch on the nonnegative strength domain. -/
theorem saddle_completedGraph_membership :
    (saddleBeta, (3 / 4 : ℝ)) ∈
      completedGraphOn
        (fun β => stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β) (Ici 0) := by
  constructor
  · exact saddle_beta_pos.le
  constructor
  · unfold leftLimitOn
    refine csSup_le ?_ ?_
    · refine ⟨stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta 0, ?_⟩
      refine ⟨0, ?_, rfl⟩
      constructor
      · show (0 : ℝ) ≤ 0
        exact le_rfl
      · show 0 < saddleBeta
        exact saddle_beta_pos
    · rintro z ⟨t, ht, rfl⟩
      calc
        stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta t ≤
            stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta saddleBeta :=
          stockOwnLeast_mono_beta saddleGammaH_pos (by simpa using saddleTheta_pos)
            (by norm_num) ht.1 ht.2.le
        _ = 25 / 34 := saddle_least_critical
        _ ≤ 3 / 4 := by norm_num
  · unfold rightLimitOn
    refine le_csInf ?_ ?_
    · refine ⟨stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta (saddleBeta + 1), ?_⟩
      refine ⟨saddleBeta + 1, ?_, rfl⟩
      constructor
      · show (0 : ℝ) ≤ saddleBeta + 1
        linarith [saddle_beta_pos]
      · show saddleBeta < saddleBeta + 1
        linarith
    · rintro z ⟨t, ht, rfl⟩
      exact (saddle_least_gt_three_quarters ht.2).le

/-- The filled least branch is **not** contained in the fixed-point set `S`:
the saddle-node's completed vertical section contains a non-fixed point. -/
theorem saddle_completedGraph_not_subset_stockOwnS :
    ¬ completedGraphOn
        (fun β => stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β) (Ici 0) ⊆
      stockOwnS saddleGammaH 1 (17 / 10) saddleTheta := by
  intro hsub
  have hm := hsub saddle_completedGraph_membership
  exact saddle_not_fixed_three_quarters hm.2.2.2

end SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph
