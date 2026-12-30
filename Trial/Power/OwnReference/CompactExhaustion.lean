import Trial.Power.OwnReference.StockOwnGeneralBetaProjection
import Trial.Power.OwnReference.StockOwnBetaGeneralProjection

/-!
# Compact exhaustion of connected fixed-point components

A connected component in a compact slice need not be a connected component in
the full slice.  It is, however, a preconnected subset of the full slice.  If
such compact components share a basepoint, their union is therefore
preconnected and lies in one component of the full slice.  When their
projections exhaust the parameter set, that full component has the same
projection.  No uniqueness or continuity of a selected fixed-point branch is
needed.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.CompactExhaustion

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaProjection
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaStrengthProjection

section General

variable {X ι Y : Type*} [TopologicalSpace X]

/-- A family of slice components with a common basepoint has preconnected
union, even when the index type is empty. -/
theorem isPreconnected_iUnion_connectedComponentIn
    {T : ι → Set X} {p : X} (hp : ∀ i, p ∈ T i) :
    IsPreconnected (⋃ i, connectedComponentIn (T i) p) := by
  apply isPreconnected_iUnion
  · exact ⟨p, Set.mem_iInter.mpr fun i => mem_connectedComponentIn (hp i)⟩
  · intro i
    exact isPreconnected_connectedComponentIn

/-- With a nonempty index type, the same union is connected. -/
theorem isConnected_iUnion_connectedComponentIn [Nonempty ι]
    {T : ι → Set X} {p : X} (hp : ∀ i, p ∈ T i) :
    IsConnected (⋃ i, connectedComponentIn (T i) p) := by
  refine ⟨⟨p, Set.mem_iUnion.mpr ⟨Classical.arbitrary ι,
    mem_connectedComponentIn (hp _)⟩⟩, ?_⟩
  exact isPreconnected_iUnion_connectedComponentIn hp

/-- Every compact-slice component through the common basepoint lies in the
component of that basepoint in the full slice. -/
theorem iUnion_connectedComponentIn_subset_connectedComponentIn
    {S : Set X} {T : ι → Set X} {p : X}
    (hp : ∀ i, p ∈ T i) (hTS : ∀ i, T i ⊆ S) :
    (⋃ i, connectedComponentIn (T i) p) ⊆ connectedComponentIn S p := by
  intro q hq
  rcases Set.mem_iUnion.mp hq with ⟨i, hqi⟩
  exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hp i))
    ((connectedComponentIn_subset (T i) p).trans (hTS i))) hqi

/-- If slice components through a common basepoint exhaust a target projection,
their union has exactly that projection. -/
theorem image_iUnion_connectedComponentIn_eq
    {S : Set X} {T : ι → Set X} {p : X} {f : X → Y} {A : Set Y}
    (hfS : f '' S ⊆ A) (hTS : ∀ i, T i ⊆ S)
    (hexhaust : ∀ y ∈ A, ∃ i, y ∈ f '' connectedComponentIn (T i) p) :
    f '' (⋃ i, connectedComponentIn (T i) p) = A := by
  apply Set.Subset.antisymm
  · rintro y ⟨q, hq, rfl⟩
    rcases Set.mem_iUnion.mp hq with ⟨i, hqi⟩
    apply hfS
    exact ⟨q, hTS i (connectedComponentIn_subset (T i) p hqi), rfl⟩
  · intro y hy
    obtain ⟨i, q, hqi, hqy⟩ := hexhaust y hy
    exact ⟨q, Set.mem_iUnion.mpr ⟨i, hqi⟩, hqy⟩

/-- Compact-slice components through a common basepoint exhaust the projection
of their component in the full slice.  This is the form used for the stock
parameter slices. -/
theorem image_connectedComponentIn_eq_of_compact_exhaustion
    {S : Set X} {T : ι → Set X} {p : X} {f : X → Y} {A : Set Y}
    (hfS : f '' S ⊆ A) (hp : ∀ i, p ∈ T i) (hTS : ∀ i, T i ⊆ S)
    (hexhaust : ∀ y ∈ A, ∃ i, y ∈ f '' connectedComponentIn (T i) p) :
    f '' connectedComponentIn S p = A := by
  apply Set.Subset.antisymm
  · rintro y ⟨q, hq, rfl⟩
    exact hfS ⟨q, connectedComponentIn_subset S p hq, rfl⟩
  · rw [← image_iUnion_connectedComponentIn_eq hfS hTS hexhaust]
    exact Set.image_mono (iUnion_connectedComponentIn_subset_connectedComponentIn hp hTS)

end General

section GammaRExhaustion

/-- A compact nonnegative `γr` slice is contained in the full nonnegative
slice. -/
theorem stockOwnSγrIcc_subset_stockOwnSγr
    {β γh ζ η a b : ℝ} (ha : 0 ≤ a) :
    stockOwnSγrIcc β γh ζ η a b ⊆ stockOwnSγr β γh ζ η := by
  intro q hq
  exact ⟨ha.trans hq.1.1, hq.2.1.1, hq.2.1.2, hq.2.2⟩

/-- The zero-discount logistic fixed point belongs to every compact `γr` slice
starting at zero. -/
theorem mem_stockOwnSγrIcc_zero_logistic
    (γh ζ η β : ℝ) (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {T : ℝ} (hT : 0 ≤ T) :
    (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) ∈
      stockOwnSγrIcc β γh ζ η 0 T := by
  have hfix : stockOwnFixedPoint γh ζ 0 η β
      (stockLogistic (β * stockHoldAfter γh ζ 0 η)) := by
    exact stockOwnFixedPoint_zero_discount hγh hθ β
  exact ⟨⟨le_rfl, hT⟩,
    ⟨stockOwnFixedPoint_ge_half hγh hθ (le_refl 0) hβ hfix,
      (stockLogistic_lt_one _).le⟩, hfix⟩

/-- The union of all compact zero-based `γr` components is preconnected. -/
theorem isPreconnected_iUnion_connectedComponentIn_stockOwnSγrIcc
    (γh ζ η β : ℝ) (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    IsPreconnected (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSγrIcc β γh ζ η 0 t)
        (0, stockLogistic (β * stockHoldAfter γh ζ 0 η))) := by
  apply isPreconnected_iUnion_connectedComponentIn
  intro t
  exact mem_stockOwnSγrIcc_zero_logistic γh ζ η β hγh hθ hβ t.2

/-- Since the nonnegative parameter index is nonempty, the zero-based `γr`
exhaustion union is connected. -/
theorem isConnected_iUnion_connectedComponentIn_stockOwnSγrIcc
    (γh ζ η β : ℝ) (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    IsConnected (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSγrIcc β γh ζ η 0 t)
        (0, stockLogistic (β * stockHoldAfter γh ζ 0 η))) := by
  apply isConnected_iUnion_connectedComponentIn
  intro t
  exact mem_stockOwnSγrIcc_zero_logistic γh ζ η β hγh hθ hβ t.2

/-- The compact zero-based `γr` components exhaust `[0,∞)` already before
passing to their component in the full slice. -/
theorem fst_iUnion_connectedComponentIn_stockOwnSγrIcc
    (γh ζ η β : ℝ) (hγh : 0 < γh) (_hζ : 0 < ζ)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    Prod.fst '' (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSγrIcc β γh ζ η 0 t)
        (0, stockLogistic (β * stockHoldAfter γh ζ 0 η))) = Set.Ici 0 := by
  apply image_iUnion_connectedComponentIn_eq
    (S := stockOwnSγr β γh ζ η) (f := Prod.fst) (A := Set.Ici 0)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · intro t
    exact stockOwnSγrIcc_subset_stockOwnSγr (le_refl 0)
  · intro r hr
    refine ⟨⟨r, hr⟩, ?_⟩
    change r ∈ Prod.fst '' connectedComponentIn
      (stockOwnSγrIcc β γh ζ η 0 r)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η))
    rw [fst_connectedComponentIn_stockOwnSγrIcc_of_general_beta
      γh ζ η β hγh _hζ hθ hβ hr]
    exact ⟨hr, le_rfl⟩

/-- Exhaustion proof of the full general-strength `γr` projection. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_compact_exhaustion
    (γh ζ η β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Ici 0 := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (stockOwnSγr β γh ζ η) _ hq).1
  · rw [← fst_iUnion_connectedComponentIn_stockOwnSγrIcc
      γh ζ η β hγh hζ hθ hβ]
    apply Set.image_mono
    apply iUnion_connectedComponentIn_subset_connectedComponentIn
    · intro t
      exact mem_stockOwnSγrIcc_zero_logistic γh ζ η β hγh hθ hβ t.2
    · intro t
      exact stockOwnSγrIcc_subset_stockOwnSγr (le_refl 0)

end GammaRExhaustion

section BetaExhaustion

/-- A compact nonnegative strength slice is contained in the full nonnegative
strength slice. -/
theorem stockOwnSβIcc_subset_stockOwnSβ
    {γh ζ γr η a b : ℝ} (ha : 0 ≤ a) :
    stockOwnSβIcc γh ζ γr η a b ⊆ M9FilledGraph.stockOwnS γh ζ γr η := by
  intro q hq
  exact ⟨ha.trans hq.1.1, hq.2.1.1, hq.2.1.2, hq.2.2⟩

/-- The zero-strength fixed point `1/2` belongs to every compact strength slice
starting at zero. -/
theorem mem_stockOwnSβIcc_zero_half (γh ζ γr η : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (0, 1 / 2) ∈ stockOwnSβIcc γh ζ γr η 0 T := by
  refine ⟨⟨le_rfl, hT⟩, by norm_num, ?_⟩
  exact (stockOwnFixedPoint_zero_beta_iff γh ζ γr η (1 / 2)).2 rfl

/-- The union of all compact zero-based strength components is preconnected. -/
theorem isPreconnected_iUnion_connectedComponentIn_stockOwnSβIcc_zero
    (γh ζ γr η : ℝ) :
    IsPreconnected (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSβIcc γh ζ γr η 0 t) (0, 1 / 2)) := by
  apply isPreconnected_iUnion_connectedComponentIn
  intro t
  exact mem_stockOwnSβIcc_zero_half γh ζ γr η t.2

/-- Since the nonnegative strength index is nonempty, the zero-based β
exhaustion union is connected. -/
theorem isConnected_iUnion_connectedComponentIn_stockOwnSβIcc_zero
    (γh ζ γr η : ℝ) :
    IsConnected (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSβIcc γh ζ γr η 0 t) (0, 1 / 2)) := by
  apply isConnected_iUnion_connectedComponentIn
  intro t
  exact mem_stockOwnSβIcc_zero_half γh ζ γr η t.2

/-- The compact zero-based strength components exhaust `[0,∞)` already before
passing to their component in the full slice. -/
theorem fst_iUnion_connectedComponentIn_stockOwnSβIcc_zero
    (γh ζ γr η : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Prod.fst '' (⋃ t : Set.Ici (0 : ℝ),
      connectedComponentIn (stockOwnSβIcc γh ζ γr η 0 t) (0, 1 / 2)) =
        Set.Ici 0 := by
  apply image_iUnion_connectedComponentIn_eq
    (S := M9FilledGraph.stockOwnS γh ζ γr η) (f := Prod.fst) (A := Set.Ici 0)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · intro t
    exact stockOwnSβIcc_subset_stockOwnSβ (le_refl 0)
  · intro r hr
    refine ⟨⟨r, hr⟩, ?_⟩
    change r ∈ Prod.fst '' connectedComponentIn
      (stockOwnSβIcc γh ζ γr η 0 r) (0, 1 / 2)
    rw [fst_connectedComponentIn_stockOwnSβIcc_zero_of_general
      γh ζ γr η hγh hζ hθ hγr (T := r) hr]
    exact ⟨hr, le_rfl⟩

/-- Exhaustion proof of the full general-strength β projection. -/
theorem fst_connectedComponentIn_stockOwnSβ_zero_of_compact_exhaustion
    (γh ζ γr η : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Prod.fst '' connectedComponentIn (M9FilledGraph.stockOwnS γh ζ γr η)
      (0, 1 / 2) = Set.Ici 0 := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (M9FilledGraph.stockOwnS γh ζ γr η) _ hq).1
  · rw [← fst_iUnion_connectedComponentIn_stockOwnSβIcc_zero
      γh ζ γr η hγh hζ hθ hγr]
    apply Set.image_mono
    apply iUnion_connectedComponentIn_subset_connectedComponentIn
    · intro t
      exact mem_stockOwnSβIcc_zero_half γh ζ γr η t.2
    · intro t
      exact stockOwnSβIcc_subset_stockOwnSβ (le_refl 0)

end BetaExhaustion

end SafeAgents.StockChain.OwnFixedPoint.CompactExhaustion
