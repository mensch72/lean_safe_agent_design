import Trial.Power.OwnReference.StockOwnScaling

/-!
# Scaling invariance of stock-own parameter slices and components

The scaling symmetry leaves `β`, `γr`, and the fixed-point coordinate `x`
unchanged.  Consequently the original and scaled parameter slices are not merely
homeomorphic: they are the same subset of `ℝ × ℝ`.  This file records the
resulting equalities for connected components and their first projections, and
transfers failure of component projection across scaling and normalization.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Scaling

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.AbstractParameterHomotopy
open Set Filter
open scoped Topology

variable {γh ζ γr η β x y c a b : ℝ}

/-- The compact `γr` parameter slice is literally invariant under scaling. -/
theorem stockOwnSγrIcc_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnSγrIcc β (γh ^ c) (ζ / c) (η / c) a b =
      stockOwnSγrIcc β γh ζ η a b := by
  ext p
  simp only [stockOwnSγrIcc, Set.mem_ofPred_eq]
  rw [stockOwnFixedPoint_scale hγh hc]

/-- The full nonnegative `γr` parameter slice is literally invariant under scaling. -/
theorem stockOwnSγr_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnSγr β (γh ^ c) (ζ / c) (η / c) =
      stockOwnSγr β γh ζ η := by
  ext p
  simp only [stockOwnSγr, Set.mem_ofPred_eq]
  rw [stockOwnFixedPoint_scale hγh hc]

/-- Membership in a compact parameter slice transfers across scaling. -/
theorem mem_stockOwnSγrIcc_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) {p : ℝ × ℝ} :
    p ∈ stockOwnSγrIcc β (γh ^ c) (ζ / c) (η / c) a b ↔
      p ∈ stockOwnSγrIcc β γh ζ η a b := by
  rw [stockOwnSγrIcc_scale hγh hc]

/-- Membership in the full parameter slice transfers across scaling. -/
theorem mem_stockOwnSγr_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) {p : ℝ × ℝ} :
    p ∈ stockOwnSγr β (γh ^ c) (ζ / c) (η / c) ↔
      p ∈ stockOwnSγr β γh ζ η := by
  rw [stockOwnSγr_scale hγh hc]

/-- Connected components in corresponding compact slices are equal. -/
theorem connectedComponentIn_stockOwnSγrIcc_scale
    (hγh : 0 ≤ γh) (hc : c ≠ 0) (p : ℝ × ℝ) :
    connectedComponentIn (stockOwnSγrIcc β (γh ^ c) (ζ / c) (η / c) a b) p =
      connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) p := by
  rw [stockOwnSγrIcc_scale hγh hc]

/-- Connected components in the full parameter slices are equal. -/
theorem connectedComponentIn_stockOwnSγr_scale
    (hγh : 0 ≤ γh) (hc : c ≠ 0) (p : ℝ × ℝ) :
    connectedComponentIn (stockOwnSγr β (γh ^ c) (ζ / c) (η / c)) p =
      connectedComponentIn (stockOwnSγr β γh ζ η) p := by
  rw [stockOwnSγr_scale hγh hc]

/-- The first projection of a component of a compact slice is scaling invariant. -/
theorem fst_connectedComponentIn_stockOwnSγrIcc_scale
    (hγh : 0 ≤ γh) (hc : c ≠ 0) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn
        (stockOwnSγrIcc β (γh ^ c) (ζ / c) (η / c) a b) p =
      Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) p := by
  rw [connectedComponentIn_stockOwnSγrIcc_scale hγh hc]

/-- The first projection of a component of the full slice is scaling invariant. -/
theorem fst_connectedComponentIn_stockOwnSγr_scale
    (hγh : 0 ≤ γh) (hc : c ≠ 0) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn
        (stockOwnSγr β (γh ^ c) (ζ / c) (η / c)) p =
      Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η) p := by
  rw [connectedComponentIn_stockOwnSγr_scale hγh hc]

/-- Failure of a compact-slice component to project onto the whole parameter
interval transfers in both directions across scaling. -/
theorem fst_connectedComponentIn_stockOwnSγrIcc_ne_Icc_scale
    (hγh : 0 ≤ γh) (hc : c ≠ 0) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn
        (stockOwnSγrIcc β (γh ^ c) (ζ / c) (η / c) a b) p ≠ Set.Icc a b ↔
      Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) p ≠
        Set.Icc a b := by
  rw [fst_connectedComponentIn_stockOwnSγrIcc_scale hγh hc]

/-- Failure of a full-slice component to project onto `γr ≥ 0` transfers in both
directions across scaling. -/
theorem fst_connectedComponentIn_stockOwnSγr_ne_Ici_scale
    (hγh : 0 ≤ γh) (hc : c ≠ 0) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn
        (stockOwnSγr β (γh ^ c) (ζ / c) (η / c)) p ≠ Set.Ici 0 ↔
      Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η) p ≠ Set.Ici 0 := by
  rw [fst_connectedComponentIn_stockOwnSγr_scale hγh hc]

/-- Connectedness of the full parameter slice is scaling invariant. -/
theorem isConnected_stockOwnSγr_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    IsConnected (stockOwnSγr β (γh ^ c) (ζ / c) (η / c)) ↔
      IsConnected (stockOwnSγr β γh ζ η) := by
  rw [stockOwnSγr_scale hγh hc]

/-! ## Canonical normalization `ζ = 1` -/

/-- The compact parameter slice is unchanged by canonical normalization. -/
theorem stockOwnSγrIcc_normalize (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnSγrIcc β (γh ^ ζ) 1 (η / ζ) a b =
      stockOwnSγrIcc β γh ζ η a b := by
  simpa only [div_self hζ.ne'] using
    (stockOwnSγrIcc_scale (γh := γh) (ζ := ζ) (η := η) (β := β)
      (a := a) (b := b) (c := ζ) hγh hζ.ne')

/-- The full parameter slice is unchanged by canonical normalization. -/
theorem stockOwnSγr_normalize (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnSγr β (γh ^ ζ) 1 (η / ζ) = stockOwnSγr β γh ζ η := by
  simpa only [div_self hζ.ne'] using
    (stockOwnSγr_scale (γh := γh) (ζ := ζ) (η := η) (β := β)
      (c := ζ) hγh hζ.ne')

/-- Connected components in compact slices are unchanged by normalization. -/
theorem connectedComponentIn_stockOwnSγrIcc_normalize
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (p : ℝ × ℝ) :
    connectedComponentIn (stockOwnSγrIcc β (γh ^ ζ) 1 (η / ζ) a b) p =
      connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) p := by
  rw [stockOwnSγrIcc_normalize hγh hζ]

/-- Connected components in full slices are unchanged by normalization. -/
theorem connectedComponentIn_stockOwnSγr_normalize
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (p : ℝ × ℝ) :
    connectedComponentIn (stockOwnSγr β (γh ^ ζ) 1 (η / ζ)) p =
      connectedComponentIn (stockOwnSγr β γh ζ η) p := by
  rw [stockOwnSγr_normalize hγh hζ]

/-- Component projections of compact slices are unchanged by normalization. -/
theorem fst_connectedComponentIn_stockOwnSγrIcc_normalize
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn
        (stockOwnSγrIcc β (γh ^ ζ) 1 (η / ζ) a b) p =
      Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) p := by
  rw [connectedComponentIn_stockOwnSγrIcc_normalize hγh hζ]

/-- Component projections of full slices are unchanged by normalization. -/
theorem fst_connectedComponentIn_stockOwnSγr_normalize
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β (γh ^ ζ) 1 (η / ζ)) p =
      Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η) p := by
  rw [connectedComponentIn_stockOwnSγr_normalize hγh hζ]

/-- A compact-slice projection counterexample at normalized parameters gives one
at the original parameters, and conversely. -/
theorem fst_connectedComponentIn_stockOwnSγrIcc_ne_Icc_normalize
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn
        (stockOwnSγrIcc β (γh ^ ζ) 1 (η / ζ) a b) p ≠ Set.Icc a b ↔
      Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) p ≠
        Set.Icc a b := by
  rw [fst_connectedComponentIn_stockOwnSγrIcc_normalize hγh hζ]

/-- A full-slice projection counterexample at normalized parameters gives one at
the original parameters, and conversely. -/
theorem fst_connectedComponentIn_stockOwnSγr_ne_Ici_normalize
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (p : ℝ × ℝ) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β (γh ^ ζ) 1 (η / ζ)) p ≠
        Set.Ici 0 ↔
      Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η) p ≠ Set.Ici 0 := by
  rw [fst_connectedComponentIn_stockOwnSγr_normalize hγh hζ]

/-! ## The packaged subtype map -/

section PackagedMap

/-- The packaged map on `γr ≥ 0` and `[1/2,1]` is unchanged by scaling.  The
scaled positivity proofs are explicit because they are arguments of `gammaRMap`;
proof irrelevance makes the particular choices immaterial. -/
theorem gammaRMap_scale
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) (hc : c ≠ 0)
    (hγh' : 0 < γh ^ c) (hθ' : 0 < (η / c) / (ζ / c))
    (γr : GammaRParameter) (y : StockOwnFibre) :
    gammaRMap (γh ^ c) (ζ / c) (η / c) β hγh' hθ' hβ γr y =
      gammaRMap γh ζ η β hγh hθ hβ γr y := by
  apply Subtype.ext
  exact stockOwnNext_scale hγh.le hc

/-- The abstract fixed-point graph of the packaged map is scaling invariant. -/
theorem fixedPointGraph_gammaRMap_scale
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) (hc : c ≠ 0)
    (hγh' : 0 < γh ^ c) (hθ' : 0 < (η / c) / (ζ / c)) :
    fixedPointGraph (gammaRMap (γh ^ c) (ζ / c) (η / c) β hγh' hθ' hβ) =
      fixedPointGraph (gammaRMap γh ζ η β hγh hθ hβ) := by
  ext p
  simp only [fixedPointGraph, Set.mem_ofPred_eq]
  rw [gammaRMap_scale hγh hθ hβ hc hγh' hθ']

/-- Fibre-wise existence and uniqueness for the packaged map transfers across
scaling. -/
theorem gammaRMap_existsUnique_scale
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) (hc : c ≠ 0)
    (hγh' : 0 < γh ^ c) (hθ' : 0 < (η / c) / (ζ / c)) :
    (∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap (γh ^ c) (ζ / c) (η / c) β hγh' hθ' hβ γr y = y) ↔
    (∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y) := by
  simp only [gammaRMap_scale hγh hθ hβ hc hγh' hθ']

/-- Connectedness of the abstract packaged fixed-point graph is scaling invariant. -/
theorem isConnected_fixedPointGraph_gammaRMap_scale
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) (hc : c ≠ 0)
    (hγh' : 0 < γh ^ c) (hθ' : 0 < (η / c) / (ζ / c)) :
    IsConnected (fixedPointGraph
      (gammaRMap (γh ^ c) (ζ / c) (η / c) β hγh' hθ' hβ)) ↔
    IsConnected (fixedPointGraph (gammaRMap γh ζ η β hγh hθ hβ)) := by
  rw [fixedPointGraph_gammaRMap_scale hγh hθ hβ hc hγh' hθ']

end PackagedMap

end SafeAgents.StockChain.OwnFixedPoint.Scaling
