import Trial.Power.OwnReference.CompactExhaustion
import Trial.Power.OwnReference.StockOwnEtaGeneralProjection

/-!
# Exhaustion of the full nonnegative `η` slice

The zero-exponent fixed point `(0, 1/2)` belongs to every compact slice
`[0,T]`.  The general compact projection theorem therefore applies to the
union of these slices and gives the projection of the corresponding component
in the full nonnegative `η` slice, without any uniqueness or small-strength
hypothesis.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralEtaStrengthExhaustion

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.GeneralEtaStrengthProjection
open SafeAgents.StockChain.OwnFixedPoint.CompactExhaustion

/-- The raw own-reference fixed-point slice over all nonnegative `η`. -/
noncomputable def stockOwnSηNonneg (β γh ζ γr : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ici 0 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh ζ γr p.1 β p.2}

/-- A compact nonnegative `η` slice is contained in the full nonnegative slice. -/
theorem stockOwnSηIcc_subset_stockOwnSηNonneg
    {β γh ζ γr a b : ℝ} (ha : 0 ≤ a) :
    stockOwnSηIcc β γh ζ γr a b ⊆ stockOwnSηNonneg β γh ζ γr := by
  intro q hq
  exact ⟨ha.trans hq.1.1, hq.2.1, hq.2.2⟩

/-- The unique zero-exponent fixed point belongs to every compact slice starting
at zero. -/
theorem mem_stockOwnSηIcc_zero_half (γh ζ γr β : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (0, 1 / 2) ∈ stockOwnSηIcc β γh ζ γr 0 T := by
  refine ⟨⟨le_rfl, hT⟩, by norm_num, ?_⟩
  exact (stockOwnFixedPoint_zero_eta_iff γh ζ γr β (1 / 2)).2 rfl

/-- The unique zero-exponent fixed point belongs to the full nonnegative slice. -/
theorem mem_stockOwnSηNonneg_zero_half (γh ζ γr β : ℝ) :
    (0, 1 / 2) ∈ stockOwnSηNonneg β γh ζ γr := by
  refine ⟨Set.mem_Ici.mpr le_rfl, by norm_num, ?_⟩
  exact (stockOwnFixedPoint_zero_eta_iff γh ζ γr β (1 / 2)).2 rfl

/-- The union of the compact zero-based `η` components is preconnected. -/
theorem isPreconnected_iUnion_connectedComponentIn_stockOwnSηIcc_zero
    (γh ζ γr β : ℝ) :
    IsPreconnected (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSηIcc β γh ζ γr 0 t) (0, 1 / 2)) := by
  apply isPreconnected_iUnion_connectedComponentIn
  intro t
  exact mem_stockOwnSηIcc_zero_half γh ζ γr β t.2

/-- The union of the compact zero-based `η` components is connected. -/
theorem isConnected_iUnion_connectedComponentIn_stockOwnSηIcc_zero
    (γh ζ γr β : ℝ) :
    IsConnected (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSηIcc β γh ζ γr 0 t) (0, 1 / 2)) := by
  apply isConnected_iUnion_connectedComponentIn
  intro t
  exact mem_stockOwnSηIcc_zero_half γh ζ γr β t.2

/-- The compact zero-based components already have union projection `[0,∞)`. -/
theorem fst_iUnion_connectedComponentIn_stockOwnSηIcc_zero
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    Prod.fst '' (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSηIcc β γh ζ γr 0 t) (0, 1 / 2)) =
        Set.Ici 0 := by
  apply image_iUnion_connectedComponentIn_eq
    (S := stockOwnSηNonneg β γh ζ γr) (f := Prod.fst) (A := Set.Ici 0)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · intro t
    exact stockOwnSηIcc_subset_stockOwnSηNonneg (le_refl 0)
  · intro r hr
    refine ⟨⟨r, hr⟩, ?_⟩
    change r ∈ Prod.fst '' connectedComponentIn
      (stockOwnSηIcc β γh ζ γr 0 r) (0, 1 / 2)
    rw [fst_connectedComponentIn_stockOwnSηIcc_zero_of_general
      γh ζ γr β hγh hζ hγr hβ hr]
    exact ⟨hr, le_rfl⟩

/-- Exhaustion proof of the full general-strength nonnegative `η` projection.
No small-strength or fixed-point uniqueness assumption is needed. -/
theorem fst_connectedComponentIn_stockOwnSηNonneg_zero_of_compact_exhaustion
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    Prod.fst '' connectedComponentIn (stockOwnSηNonneg β γh ζ γr) (0, 1 / 2) =
      Set.Ici 0 := by
  apply image_connectedComponentIn_eq_of_compact_exhaustion
    (S := stockOwnSηNonneg β γh ζ γr)
    (T := fun t : Set.Ici (0 : ℝ) => stockOwnSηIcc β γh ζ γr 0 t)
    (p := (0, 1 / 2)) (f := Prod.fst) (A := Set.Ici 0)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · intro t
    exact mem_stockOwnSηIcc_zero_half γh ζ γr β t.2
  · intro t
    exact stockOwnSηIcc_subset_stockOwnSηNonneg (le_refl 0)
  · intro r hr
    refine ⟨⟨r, hr⟩, ?_⟩
    change r ∈ Prod.fst '' connectedComponentIn
      (stockOwnSηIcc β γh ζ γr 0 r) (0, 1 / 2)
    rw [fst_connectedComponentIn_stockOwnSηIcc_zero_of_general
      γh ζ γr β hγh hζ hγr hβ hr]
    exact ⟨hr, le_rfl⟩

end SafeAgents.StockChain.OwnFixedPoint.GeneralEtaStrengthExhaustion
