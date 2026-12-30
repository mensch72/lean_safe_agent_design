import Trial.Power.OwnReference.CompactExhaustion
import Trial.Power.OwnReference.StockOwnZetaGeneralProjection
import Trial.Power.OwnReference.StockOwnZetaSlice
import Trial.Power.OwnReference.StockOwnParameterEndpoints
import Trial.Power.OwnReference.StockOwnNoDiscount

/-!
# General-strength projection of unbounded `ζ` slices

The compact positive-`ζ` projection theorem has a common basepoint on every
interval `[a,b]` with fixed left endpoint `a`.  Compact exhaustion therefore
gives the full half-line `[a,∞)`, without any uniqueness assumption.  If one
positive fibre has a unique fixed point, that point is also a common basepoint
for intervals on both sides, and the same argument covers all of `(0,∞)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralZetaExhaustion

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.GeneralZetaStrengthProjection
open SafeAgents.StockChain.OwnFixedPoint.CompactExhaustion
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.ZetaSlice

/-- The raw own-reference fixed-point slice over all positive `ζ`. -/
noncomputable def stockOwnSζPositive (β γh γr η : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioi 0 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh p.1 γr η β p.2}

/-- The least fixed point at the left endpoint belongs to its compact slice. -/
theorem mem_stockOwnSζIcc_least_left
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (a, stockOwnLeast γh a γr η β) ∈ stockOwnSζIcc β γh γr η a b := by
  have hθ : 0 < η / a := div_pos hη ha
  exact ⟨⟨le_rfl, hab⟩, stockOwnLeast_mem hγh hθ hγr hβ,
    stockOwnLeast_fixedPoint hγh hθ hγr hβ⟩

/-- The least fixed point at `a` belongs to the full slice over `[a,∞)`. -/
theorem mem_stockOwnSζIci_least_left
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) :
    (a, stockOwnLeast γh a γr η β) ∈ stockOwnSζIci β γh η γr a := by
  have hθ : 0 < η / a := div_pos hη ha
  exact ⟨Set.mem_Ici.mpr le_rfl, stockOwnLeast_mem hγh hθ hγr hβ,
    stockOwnLeast_fixedPoint hγh hθ hγr hβ⟩

/-- A compact positive `ζ` slice starting at `a` lies in the full half-line
slice starting at `a`. -/
theorem stockOwnSζIcc_subset_stockOwnSζIci
    {β γh γr η a b : ℝ} :
    stockOwnSζIcc β γh γr η a b ⊆ stockOwnSζIci β γh η γr a := by
  intro q hq
  exact ⟨hq.1.1, hq.2.1, hq.2.2⟩

/-- A compact positive `ζ` slice lies in the full positive slice. -/
theorem stockOwnSζIcc_subset_stockOwnSζPositive
    {β γh γr η a b : ℝ} (ha : 0 < a) :
    stockOwnSζIcc β γh γr η a b ⊆ stockOwnSζPositive β γh γr η := by
  intro q hq
  exact ⟨ha.trans_le hq.1.1, hq.2.1, hq.2.2⟩

/-- The component through the least fixed point at `a` projects onto the whole
unbounded slice `ζ ≥ a`, at arbitrary nonnegative strength. -/
theorem fst_connectedComponentIn_stockOwnSζIci_least_left_of_general
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) :
    Prod.fst '' connectedComponentIn (stockOwnSζIci β γh η γr a)
      (a, stockOwnLeast γh a γr η β) = Set.Ici a := by
  apply image_connectedComponentIn_eq_of_compact_exhaustion
    (S := stockOwnSζIci β γh η γr a)
    (T := fun t : Set.Ici a => stockOwnSζIcc β γh γr η a t.1)
    (p := (a, stockOwnLeast γh a γr η β)) (f := Prod.fst) (A := Set.Ici a)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · intro t
    exact mem_stockOwnSζIcc_least_left γh γr η β hγh hη hγr hβ ha t.2
  · intro t
    exact stockOwnSζIcc_subset_stockOwnSζIci
  · intro r hr
    refine ⟨⟨r, hr⟩, ?_⟩
    change r ∈ Prod.fst '' connectedComponentIn
      (stockOwnSζIcc β γh γr η a r) (a, stockOwnLeast γh a γr η β)
    rw [fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
      γh γr η β hγh hη hγr hβ ha hr]
    exact ⟨hr, le_rfl⟩

/-- Every positive `a` has a component in the full `ζ ≥ a` slice projecting
onto `[a,∞)`, with no small-strength or uniqueness hypothesis. -/
theorem exists_stockOwnSζIci_component_projection_of_general
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) :
    ∃ p : ℝ × ℝ, p ∈ stockOwnSζIci β γh η γr a ∧
      Prod.fst '' connectedComponentIn (stockOwnSζIci β γh η γr a) p =
        Set.Ici a := by
  refine ⟨(a, stockOwnLeast γh a γr η β),
    mem_stockOwnSζIci_least_left γh γr η β hγh hη hγr hβ ha, ?_⟩
  exact fst_connectedComponentIn_stockOwnSζIci_least_left_of_general
    γh γr η β hγh hη hγr hβ ha

/-- If the right endpoint of a compact `ζ` interval has a unique fixed point,
that point lies in the component through the least fixed point at the left
endpoint. -/
theorem mem_connectedComponentIn_stockOwnSζIcc_of_unique_right
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh b γr η β y ↔ y = x) :
    (b, x) ∈ connectedComponentIn (stockOwnSζIcc β γh γr η a b)
      (a, stockOwnLeast γh a γr η β) := by
  have hproj := fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
    γh γr η β hγh hη hγr hβ ha hab
  have hbmem : b ∈ Prod.fst '' connectedComponentIn
      (stockOwnSζIcc β γh γr η a b) (a, stockOwnLeast γh a γr η β) := by
    rw [hproj]
    exact ⟨hab, le_rfl⟩
  rcases hbmem with ⟨q, hq, hqb⟩
  have hqS : q ∈ stockOwnSζIcc β γh γr η a b :=
    connectedComponentIn_subset _ _ hq
  have hqfix : stockOwnFixedPoint γh b γr η β q.2 := by
    have hfix := hqS.2.2
    rwa [hqb] at hfix
  have hqx : q.2 = x := (hunique q.2).1 hqfix
  have hqp : q = (b, x) := Prod.ext hqb hqx
  rwa [hqp] at hq

/-- At a unique left endpoint, the component through that unique fixed point
projects onto the whole compact interval. -/
theorem fst_connectedComponentIn_stockOwnSζIcc_of_unique_left
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh a γr η β y ↔ y = x) :
    Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b) (a, x) =
      Set.Icc a b := by
  have hleast : stockOwnLeast γh a γr η β = x :=
    (hunique _).1 (stockOwnLeast_fixedPoint hγh (div_pos hη ha) hγr hβ)
  simpa only [hleast] using
    (fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
      γh γr η β hγh hη hγr hβ ha hab)

/-- At a unique right endpoint, the component through that unique fixed point
projects onto the whole compact interval. -/
theorem fst_connectedComponentIn_stockOwnSζIcc_of_unique_right
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh b γr η β y ↔ y = x) :
    Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b) (b, x) =
      Set.Icc a b := by
  have hmem := mem_connectedComponentIn_stockOwnSζIcc_of_unique_right
    γh γr η β hγh hη hγr hβ ha hab hunique
  have hproj := fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
    γh γr η β hγh hη hγr hβ ha hab
  rwa [connectedComponentIn_eq hmem] at hproj

end SafeAgents.StockChain.OwnFixedPoint.GeneralZetaExhaustion
