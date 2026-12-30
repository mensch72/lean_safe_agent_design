import Trial.Power.Axioms.TwoRatesStockOwnFilledGraph
import Trial.Power.Axioms.TwoRatesStockOwnGammaR

/-!
# Completed graphs need not lie in the closure of the original graph

Filling the vertical section at a jump adds points which are generally not
limits of points of the original graph.  We give an explicit monotone step
example, while proving that the two one-sided endpoints themselves always
belong to the graph closure on `univ`.  For the own-reference fixed-point
relation we also prove that the bounded fixed-point set is closed;
consequently the saddle-node point in the completed least branch is not even
a limit of fixed points.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.M4Closure

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SaddleNode
open SafeAgents.StockChain.OwnFixedPoint.BetaContinuity
open SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph
open SafeAgents.StockChain.OwnFixedPoint.GammaRHomotopy
open Filter Set
open scoped Topology

/-- The ordinary graph of `L` restricted to a domain `s`. -/
def graphOn (L : ℝ → ℝ) (s : Set ℝ) : Set (ℝ × ℝ) :=
  (fun x => (x, L x)) '' s

/-- The bounded own-reference fixed-point set is closed.  The proof uses the
joint closed-graph theorem for `stockOwnFixedPoint`; all four defining bounds
are preserved by limits. -/
theorem isClosed_stockOwnS {γh ζ γr η : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    IsClosed (stockOwnS γh ζ γr η) := by
  rw [← closure_eq_iff_isClosed]
  apply Subset.antisymm
  · intro p hp
    rw [mem_closure_iff_seq_limit] at hp
    rcases hp with ⟨q, hq, hlim⟩
    have hfst : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := by
      simpa only [Function.comp_def] using
        (continuous_fst.tendsto p).comp hlim
    have hsnd : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := by
      simpa only [Function.comp_def] using
        (continuous_snd.tendsto p).comp hlim
    have hfix : ∀ᶠ n in atTop,
        stockOwnFixedPoint γh ζ γr η (q n).1 (q n).2 :=
      Filter.Eventually.of_forall fun n => (hq n).2.2.2
    have hpfix : stockOwnFixedPoint γh ζ γr η p.1 p.2 :=
      stockOwnFixedPoint_of_tendsto_of_tendsto hγh hγr hfst hsnd hfix
    have hp0 : 0 ≤ p.1 :=
      ge_of_tendsto hfst (Filter.Eventually.of_forall fun n => (hq n).1)
    have hphalf : 1 / 2 ≤ p.2 :=
      ge_of_tendsto hsnd (Filter.Eventually.of_forall fun n => (hq n).2.1)
    have hp1 : p.2 ≤ 1 :=
      le_of_tendsto hsnd (Filter.Eventually.of_forall fun n => (hq n).2.2.1)
    exact ⟨hp0, hphalf, hp1, hpfix⟩
  · exact subset_closure

/-- The midpoint of the filled vertical section of the explicit monotone step
belongs to the completed graph on `univ`. -/
theorem monotoneStep_completedGraph_membership :
    ((1, 1 / 2) : ℝ × ℝ) ∈ completedGraphOn monotoneStep univ := by
  refine ⟨mem_univ _, ?_, ?_⟩
  · unfold leftLimitOn
    refine csSup_le ?_ ?_
    · refine ⟨monotoneStep 0, ⟨0, ?_, rfl⟩⟩
      exact ⟨mem_univ _, by norm_num⟩
    · rintro z ⟨t, ht, rfl⟩
      have ht1 : t < 1 := by simpa using ht.2
      norm_num [monotoneStep, ht1]
  · unfold rightLimitOn
    refine le_csInf ?_ ?_
    · refine ⟨monotoneStep 2, ⟨2, ?_, rfl⟩⟩
      exact ⟨mem_univ _, by norm_num⟩
    · rintro z ⟨t, ht, rfl⟩
      have ht1 : 1 < t := by simpa using ht.2
      have ht1' : ¬t < 1 := by linarith
      norm_num [monotoneStep, ht1']

/-- Every point of the explicit step graph has second coordinate zero or one. -/
theorem monotoneStepGraphOn_subset_snd :
    graphOn monotoneStep univ ⊆ Prod.snd ⁻¹' (({0} ∪ {1} : Set ℝ)) := by
  rintro p ⟨x, _, rfl⟩
  change monotoneStep x = 0 ∨ monotoneStep x = 1
  by_cases h : x < 1
  · exact Or.inl (by simp [monotoneStep, h])
  · exact Or.inr (by simp [monotoneStep, h])

/-- The filled midpoint `(1, 1/2)` is not a limit of ordinary step-graph
points: every graph-closure point still has second coordinate zero or one. -/
theorem monotoneStep_midpoint_not_mem_closure_graphOn :
    ((1, 1 / 2) : ℝ × ℝ) ∉ closure (graphOn monotoneStep univ) := by
  intro hm
  have hfinite : IsClosed (({0} ∪ {1} : Set ℝ)) :=
    isClosed_singleton.union isClosed_singleton
  have hclosed : IsClosed (Prod.snd ⁻¹' (({0} ∪ {1} : Set ℝ))) :=
    hfinite.preimage (continuous_snd (X := ℝ) (Y := ℝ))
  have hcl : closure (graphOn monotoneStep univ) ⊆
      Prod.snd ⁻¹' (({0} ∪ {1} : Set ℝ)) :=
    closure_minimal monotoneStepGraphOn_subset_snd hclosed
  have hs := hcl hm
  change (1 / 2 : ℝ) ∈ ({0} ∪ {1} : Set ℝ) at hs
  norm_num at hs

/-- **A completed monotone graph need not lie in the closure of its graph.** -/
theorem completedGraph_monotoneStep_not_subset_closure_graphOn :
    ¬completedGraphOn monotoneStep univ ⊆ closure (graphOn monotoneStep univ) := by
  intro hsub
  exact monotoneStep_midpoint_not_mem_closure_graphOn
    (hsub monotoneStep_completedGraph_membership)

/-- This is a non-vacuous counterexample with an explicit monotonicity proof. -/
theorem exists_monotone_completedGraph_not_subset_closure_graphOn :
    ∃ L : ℝ → ℝ, Monotone L ∧
      ¬completedGraphOn L univ ⊆ closure (graphOn L univ) :=
  ⟨monotoneStep, monotone_monotoneStep,
    completedGraph_monotoneStep_not_subset_closure_graphOn⟩

/-- The saddle-node point `(saddleBeta, 3/4)` is outside the closure of the
bounded fixed-point set, since that set is closed and the point is not fixed. -/
theorem saddle_three_quarters_not_mem_closure_stockOwnS :
    ((saddleBeta, 3 / 4) : ℝ × ℝ) ∉
      closure (stockOwnS saddleGammaH 1 (17 / 10) saddleTheta) := by
  intro hm
  have hclosed : IsClosed (stockOwnS saddleGammaH 1 (17 / 10) saddleTheta) :=
    isClosed_stockOwnS saddleGammaH_pos.le (by norm_num)
  rw [hclosed.closure_eq] at hm
  exact saddle_not_fixed_three_quarters hm.2.2.2

/-- **The saddle-node completion adds a point outside the closure of the
fixed-point set.**  In particular, connectedness of a completed graph cannot
be used to infer a connected fixed-point branch through all of its points. -/
theorem saddle_completedGraph_not_subset_closure_stockOwnS :
    ¬completedGraphOn
        (fun β => stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β) (Ici 0) ⊆
      closure (stockOwnS saddleGammaH 1 (17 / 10) saddleTheta) := by
  intro hsub
  exact saddle_three_quarters_not_mem_closure_stockOwnS
    (hsub saddle_completedGraph_membership)

/-- The left one-sided endpoint of a completed vertical fibre is a limit of
ordinary graph points. -/
theorem leftLimitOn_mem_closure_graphOn (L : ℝ → ℝ) (hL : Monotone L) (x : ℝ) :
    (x, leftLimitOn L univ x) ∈ closure (graphOn L univ) := by
  have hlim : Tendsto L (𝓝[<] x) (𝓝 (leftLimitOn L univ x)) := by
    simpa [leftLimitOn] using hL.tendsto_nhdsLT x
  have hx : Tendsto (fun t : ℝ => t) (𝓝[<] x) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun t => (t, L t)) (𝓝[<] x)
      (𝓝 (x, leftLimitOn L univ x)) := hx.prodMk_nhds hlim
  refine mem_closure_of_tendsto hp ?_
  exact Filter.Eventually.of_forall fun t => ⟨t, mem_univ t, rfl⟩

/-- The right one-sided endpoint of a completed vertical fibre is a limit of
ordinary graph points. -/
theorem rightLimitOn_mem_closure_graphOn (L : ℝ → ℝ) (hL : Monotone L) (x : ℝ) :
    (x, rightLimitOn L univ x) ∈ closure (graphOn L univ) := by
  have hlim : Tendsto L (𝓝[>] x) (𝓝 (rightLimitOn L univ x)) := by
    simpa [rightLimitOn] using hL.tendsto_nhdsGT x
  have hx : Tendsto (fun t : ℝ => t) (𝓝[>] x) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun t => (t, L t)) (𝓝[>] x)
      (𝓝 (x, rightLimitOn L univ x)) := hx.prodMk_nhds hlim
  refine mem_closure_of_tendsto hp ?_
  exact Filter.Eventually.of_forall fun t => ⟨t, mem_univ t, rfl⟩

end SafeAgents.StockChain.OwnFixedPoint.M4Closure
