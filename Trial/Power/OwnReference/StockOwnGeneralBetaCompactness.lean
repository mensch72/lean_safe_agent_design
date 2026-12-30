import Trial.Power.OwnReference.StockOwnCompletedClosure
import Trial.Power.OwnReference.StockOwnParameterInfrastructure

/-!
# Compact fixed-point graphs without uniqueness

The first section records general compactness and closed-projection lemmas for
fixed-point graphs.  The second applies them to the stock own-reference equation
on a compact strength interval.  No small-strength or fibre-wise uniqueness
assumption is used.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness

open Set Filter
open scoped Topology

open SafeAgents.AbstractParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph

/-! ## General compact graphs -/

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A compact subset of a product has closed first projection, regarded as a map
from its subtype.  This is just the closed-map theorem for a compact domain. -/
theorem isClosedMap_fst_subtype_of_isCompact [T2Space X] {s : Set (X × Y)}
    (hs : IsCompact s) :
    IsClosedMap (fun p : s => (p.1.1 : X)) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  intro t ht
  have hcont : Continuous (fun p : s => (p.1.1 : X)) := by fun_prop
  exact (ht.isCompact.image hcont).isClosed

/-- A connected component of a compact set is compact. -/
theorem isCompact_connectedComponentIn_of_isCompact {s : Set X} (hs : IsCompact s)
    {x : X} (hx : x ∈ s) : IsCompact (connectedComponentIn s x) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- The first projection of a connected component is preconnected. -/
theorem isPreconnected_fst_connectedComponentIn {s : Set (X × Y)} (x : X × Y) :
    IsPreconnected (Prod.fst '' connectedComponentIn s x) := by
  apply isPreconnected_connectedComponentIn.image
  exact continuous_fst.continuousOn.mono (connectedComponentIn_subset s x)

/-- Intermediate values between two parameters in a component projection again
belong to that component projection. -/
theorem Icc_subset_fst_connectedComponentIn {Y : Type*} [TopologicalSpace Y]
    {s : Set (ℝ × Y)} {p : ℝ × Y} {a b : ℝ}
    (ha : a ∈ Prod.fst '' connectedComponentIn s p)
    (hb : b ∈ Prod.fst '' connectedComponentIn s p) :
    Set.Icc a b ⊆ Prod.fst '' connectedComponentIn s p :=
  (isPreconnected_fst_connectedComponentIn p).Icc_subset ha hb

/-- The fixed-point graph of a jointly continuous family over compact parameter
and fibre spaces is compact. -/
theorem isCompact_fixedPointGraph [CompactSpace X] [CompactSpace Y] [T2Space Y]
    {F : X → Y → Y} (hF : Continuous (fun p : X × Y => F p.1 p.2)) :
    IsCompact (fixedPointGraph F) :=
  (isClosed_fixedPointGraph hF).isCompact

/-- The first projection from a compact fixed-point graph is a closed map. -/
theorem isClosedMap_fst_fixedPointGraph [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2)) :
    IsClosedMap (fun p : fixedPointGraph F => (p.1.1 : X)) :=
  isClosedMap_fst_subtype_of_isCompact (isCompact_fixedPointGraph hF)

end General

/-! ## The stock strength slice on a compact interval -/

/-- The own-reference fixed-point slice over `β ∈ [a,b]`, with the hold
probability restricted to its compact physical fibre. -/
def stockOwnSβIcc (γh ζ γr η a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh ζ γr η p.1 p.2}

/-- The compact-interval slice is the intersection of the full nonnegative
strength slice with a compact rectangle. -/
theorem stockOwnSβIcc_eq_inter {γh ζ γr η a b : ℝ} (ha : 0 ≤ a) :
    stockOwnSβIcc γh ζ γr η a b =
      stockOwnS γh ζ γr η ∩
        (Set.Icc a b ×ˢ Set.Icc (1 / 2 : ℝ) 1) := by
  ext p
  simp only [stockOwnSβIcc, stockOwnS, mem_ofPred_eq, mem_inter_iff, mem_prod,
    mem_Icc]
  constructor
  · rintro ⟨⟨hpa, hpb⟩, ⟨hphalf, hp1⟩, hfix⟩
    exact ⟨⟨ha.trans hpa, hphalf, hp1, hfix⟩, ⟨hpa, hpb⟩, hphalf, hp1⟩
  · rintro ⟨⟨-, hphalf, hp1, hfix⟩, ⟨hpa, hpb⟩, -, -⟩
    exact ⟨⟨hpa, hpb⟩, ⟨hphalf, hp1⟩, hfix⟩

/-- The compact strength slice is closed, with no uniqueness hypothesis. -/
theorem isClosed_stockOwnSβIcc {γh ζ γr η a b : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (ha : 0 ≤ a) :
    IsClosed (stockOwnSβIcc γh ζ γr η a b) := by
  rw [stockOwnSβIcc_eq_inter ha]
  exact (SafeAgents.StockChain.OwnFixedPoint.M4Closure.isClosed_stockOwnS hγh hγr).inter
    (isClosed_Icc.prod isClosed_Icc)

/-- The compact strength slice is compact for arbitrary strength, including
parameters where the fixed point is not unique. -/
theorem isCompact_stockOwnSβIcc {γh ζ γr η a b : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (ha : 0 ≤ a) :
    IsCompact (stockOwnSβIcc γh ζ γr η a b) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc)
    (isClosed_stockOwnSβIcc hγh hγr ha)
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

/-- Every parameter in the compact strength interval has a fixed point in the
slice.  This uses only the general existence theorem, not small `β`. -/
theorem fst_stockOwnSβIcc {γh ζ γr η a b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (ha : 0 ≤ a) :
    Prod.fst '' stockOwnSβIcc γh ζ γr η a b = Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro β hβ
    have hβ0 : 0 ≤ β := ha.trans hβ.1
    obtain ⟨x, hx, hxhalf, hx1⟩ :=
      exists_stockOwnFixedPoint hγh hζ hθ hγr hβ0
    exact ⟨(β, x), ⟨hβ, ⟨hxhalf, hx1.le⟩, hx⟩, rfl⟩

/-- Each strength fibre of the compact slice is compact. -/
theorem isCompact_stockOwnβFibre {γh ζ γr η a b β : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (ha : 0 ≤ a) :
    IsCompact {x : ℝ | (β, x) ∈ stockOwnSβIcc γh ζ γr η a b} := by
  have hclosed : IsClosed {x : ℝ | (β, x) ∈ stockOwnSβIcc γh ζ γr η a b} := by
    exact (isClosed_stockOwnSβIcc (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (a := a) (b := b) hγh hγr ha).preimage
        (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  exact hx.2.1

/-- Each fibre over the parameter interval is nonempty and compact. -/
theorem nonempty_isCompact_stockOwnβFibre {γh ζ γr η a b β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (ha : 0 ≤ a) (hβ : β ∈ Set.Icc a b) :
    ({x : ℝ | (β, x) ∈ stockOwnSβIcc γh ζ γr η a b}).Nonempty ∧
      IsCompact {x : ℝ | (β, x) ∈ stockOwnSβIcc γh ζ γr η a b} := by
  constructor
  · have hβ0 : 0 ≤ β := ha.trans hβ.1
    obtain ⟨x, hx, hxhalf, hx1⟩ :=
      exists_stockOwnFixedPoint hγh hζ hθ hγr hβ0
    exact ⟨x, hβ, ⟨hxhalf, hx1.le⟩, hx⟩
  · exact isCompact_stockOwnβFibre hγh.le hγr ha

/-- The first projection from the compact stock slice is a closed map. -/
theorem isClosedMap_fst_stockOwnSβIcc {γh ζ γr η a b : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (ha : 0 ≤ a) :
    IsClosedMap (fun p : stockOwnSβIcc γh ζ γr η a b => (p.1.1 : ℝ)) :=
  isClosedMap_fst_subtype_of_isCompact (isCompact_stockOwnSβIcc hγh hγr ha)

/-- A component of the compact stock slice has compact first projection. -/
theorem isCompact_fst_connectedComponentIn_stockOwnSβIcc {γh ζ γr η a b : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSβIcc γh ζ γr η a b) :
    IsCompact (Prod.fst '' connectedComponentIn
      (stockOwnSβIcc γh ζ γr η a b) p) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSβIcc hγh hγr ha) hp).image continuous_fst

/-- A component of the compact stock slice has preconnected first projection. -/
theorem isPreconnected_fst_connectedComponentIn_stockOwnSβIcc
    {γh ζ γr η a b : ℝ} (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn
      (stockOwnSβIcc γh ζ γr η a b) p) :=
  isPreconnected_fst_connectedComponentIn p

/-- The parameter projection of every component is a closed bounded interval
`[sInf,sSup]`; in particular it cannot have gaps. -/
theorem fst_connectedComponentIn_stockOwnSβIcc_eq_Icc {γh ζ γr η a b : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSβIcc γh ζ γr η a b) :
    Prod.fst '' connectedComponentIn (stockOwnSβIcc γh ζ γr η a b) p =
      Set.Icc (sInf (Prod.fst '' connectedComponentIn
        (stockOwnSβIcc γh ζ γr η a b) p))
        (sSup (Prod.fst '' connectedComponentIn
          (stockOwnSβIcc γh ζ γr η a b) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_stockOwnSβIcc p
  · exact isCompact_fst_connectedComponentIn_stockOwnSβIcc hγh hγr ha hp

/-- If one component meets both endpoint fibres, its projection is the whole
parameter interval.  This is the intermediate-value consequence that remains
valid when uniqueness fails. -/
theorem fst_connectedComponentIn_stockOwnSβIcc_of_endpoints {γh ζ γr η a b : ℝ}
    {x₀ x₁ : ℝ} (hp₀ : (a, x₀) ∈ stockOwnSβIcc γh ζ γr η a b)
    (hp₁ : (b, x₁) ∈ connectedComponentIn
      (stockOwnSβIcc γh ζ γr η a b) (a, x₀)) :
    Prod.fst '' connectedComponentIn (stockOwnSβIcc γh ζ γr η a b) (a, x₀) =
      Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (stockOwnSβIcc γh ζ γr η a b) (a, x₀) hq).1
  · apply (isPreconnected_fst_connectedComponentIn_stockOwnSβIcc
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) (a := a) (b := b) (a, x₀)).Icc_subset
    · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
    · exact ⟨(b, x₁), hp₁, rfl⟩

end SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness


/-! ## The stock `γr` slice on a compact interval at fixed arbitrary `β` -/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness

open Set Filter
open scoped Topology

open SafeAgents.AbstractParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

/-- The packaged own-reference map restricted to a compact nonnegative `γr`
interval. -/
noncomputable def gammaRIntervalMap (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    (γr : Set.Icc a b) (y : StockOwnFibre) : StockOwnFibre :=
  gammaRMap γh ζ η β hγh hθ hβ ⟨γr.1, ha.trans γr.2.1⟩ y

/-- Restriction to a compact parameter interval preserves joint continuity. -/
theorem continuous_gammaRIntervalMap (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a) :
    Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      gammaRIntervalMap γh ζ η β hγh hθ hβ ha p.1 p.2) := by
  let γrOf : Set.Icc a b → GammaRParameter :=
    fun r => ⟨r.1, ha.trans r.2.1⟩
  have hincl : Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      (γrOf p.1, p.2)) := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_fst
    · exact continuous_snd
  have h := (continuous_gammaRMap γh ζ η β hγh hθ hβ).comp hincl
  simpa only [gammaRIntervalMap, γrOf, Function.comp_def] using h

/-- Fixed points of the restricted subtype map are exactly the scalar fixed
points. -/
theorem gammaRIntervalMap_eq_self_iff (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    {γr : Set.Icc a b} {y : StockOwnFibre} :
    gammaRIntervalMap γh ζ η β hγh hθ hβ ha γr y = y ↔
      stockOwnFixedPoint γh ζ γr.1 η β y.1 := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change stockOwnNext γh ζ (γr : ℝ) η β (y : ℝ) = (y : ℝ) at hval
    exact hval.symm
  · intro h
    apply Subtype.ext
    change stockOwnNext γh ζ (γr : ℝ) η β (y : ℝ) = (y : ℝ)
    change (y : ℝ) = stockOwnNext γh ζ (γr : ℝ) η β (y : ℝ) at h
    exact h.symm

/-- The ambient own-reference fixed-point slice over `γr ∈ [a,b]`, at fixed
`β`. -/
def stockOwnSγrIcc (β γh ζ η a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh ζ p.1 η β p.2}

/-- The ambient slice is the image of the restricted subtype fixed-point graph
under the continuous inclusion into the plane. -/
theorem image_fixedPointGraph_gammaRIntervalMap (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a) :
    (fun p : Set.Icc a b × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (gammaRIntervalMap γh ζ η β hγh hθ hβ ha) =
      stockOwnSγrIcc β γh ζ η a b := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨γr, y⟩
    change gammaRIntervalMap γh ζ η β hγh hθ hβ ha γr y = y at hp
    exact ⟨γr.2, y.2,
      (gammaRIntervalMap_eq_self_iff γh ζ η β hγh hθ hβ ha).1 hp⟩
  · intro hq
    rcases q with ⟨γr, y⟩
    rcases hq with ⟨hγr, hy, hfix⟩
    let γr' : Set.Icc a b := ⟨γr, hγr⟩
    let y' : StockOwnFibre := ⟨y, hy⟩
    refine ⟨(γr', y'), ?_, rfl⟩
    exact (gammaRIntervalMap_eq_self_iff γh ζ η β hγh hθ hβ ha).2 hfix

/-- The compact `γr` slice is compact for every fixed nonnegative `β`; no
uniqueness or small-strength bound is needed. -/
theorem isCompact_stockOwnSγrIcc (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a) :
    IsCompact (stockOwnSγrIcc β γh ζ η a b) := by
  rw [← image_fixedPointGraph_gammaRIntervalMap γh ζ η β hγh hθ hβ ha]
  exact (isCompact_fixedPointGraph
    (continuous_gammaRIntervalMap γh ζ η β hγh hθ hβ ha)).image (by fun_prop)

/-- The compact `γr` slice is closed. -/
theorem isClosed_stockOwnSγrIcc (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a) :
    IsClosed (stockOwnSγrIcc β γh ζ η a b) :=
  (isCompact_stockOwnSγrIcc γh ζ η β hγh hθ hβ ha).isClosed

/-- Every `γr` in the compact interval occurs in the slice, by the general
fixed-point existence theorem alone. -/
theorem fst_stockOwnSγrIcc (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    Prod.fst '' stockOwnSγrIcc β γh ζ η a b = Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro r hr
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh hζ hθ
      (ha.trans hr.1) hβ
    exact ⟨(r, x), ⟨hr, ⟨hxhalf, hx1.le⟩, hx⟩, rfl⟩

/-- Each `γr` fibre of the compact slice is compact. -/
theorem isCompact_stockOwnγrFibre (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b γr : ℝ} (ha : 0 ≤ a) :
    IsCompact {x : ℝ | (γr, x) ∈ stockOwnSγrIcc β γh ζ η a b} := by
  have hclosed : IsClosed {x : ℝ | (γr, x) ∈ stockOwnSγrIcc β γh ζ η a b} := by
    exact (isClosed_stockOwnSγrIcc γh ζ η β hγh hθ hβ ha).preimage
      (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  exact hx.2.1

/-- Every fibre over the interval is nonempty and compact. -/
theorem nonempty_isCompact_stockOwnγrFibre (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {a b γr : ℝ} (ha : 0 ≤ a) (hγr : γr ∈ Set.Icc a b) :
    ({x : ℝ | (γr, x) ∈ stockOwnSγrIcc β γh ζ η a b}).Nonempty ∧
      IsCompact {x : ℝ | (γr, x) ∈ stockOwnSγrIcc β γh ζ η a b} := by
  constructor
  · obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh hζ hθ
      (ha.trans hγr.1) hβ
    exact ⟨x, hγr, ⟨hxhalf, hx1.le⟩, hx⟩
  · exact isCompact_stockOwnγrFibre γh ζ η β hγh hθ hβ ha

/-- The first projection from the compact `γr` slice is a closed map. -/
theorem isClosedMap_fst_stockOwnSγrIcc (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a) :
    IsClosedMap (fun p : stockOwnSγrIcc β γh ζ η a b => (p.1.1 : ℝ)) :=
  isClosedMap_fst_subtype_of_isCompact
    (isCompact_stockOwnSγrIcc γh ζ η β hγh hθ hβ ha)

/-- A component of the compact `γr` slice has compact first projection. -/
theorem isCompact_fst_connectedComponentIn_stockOwnSγrIcc (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSγrIcc β γh ζ η a b) :
    IsCompact (Prod.fst '' connectedComponentIn
      (stockOwnSγrIcc β γh ζ η a b) p) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSγrIcc γh ζ η β hγh hθ hβ ha) hp).image continuous_fst

/-- A component of the compact `γr` slice has preconnected first projection. -/
theorem isPreconnected_fst_connectedComponentIn_stockOwnSγrIcc
    {β γh ζ η a b : ℝ} (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn
      (stockOwnSγrIcc β γh ζ η a b) p) :=
  isPreconnected_fst_connectedComponentIn p

/-- Every component of the compact `γr` slice projects onto a closed bounded
interval, with no gaps, even when its fibres have multiple fixed points. -/
theorem fst_connectedComponentIn_stockOwnSγrIcc_eq_Icc (γh ζ η β : ℝ)
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSγrIcc β γh ζ η a b) :
    Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) p =
      Set.Icc (sInf (Prod.fst '' connectedComponentIn
        (stockOwnSγrIcc β γh ζ η a b) p))
        (sSup (Prod.fst '' connectedComponentIn
          (stockOwnSγrIcc β γh ζ η a b) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_stockOwnSγrIcc p
  · exact isCompact_fst_connectedComponentIn_stockOwnSγrIcc
      γh ζ η β hγh hθ hβ ha hp

/-- If a component meets both endpoint fibres of the compact `γr` interval,
its projection is the entire interval. -/
theorem fst_connectedComponentIn_stockOwnSγrIcc_of_endpoints {β γh ζ η a b : ℝ}
    {x₀ x₁ : ℝ} (hp₀ : (a, x₀) ∈ stockOwnSγrIcc β γh ζ η a b)
    (hp₁ : (b, x₁) ∈ connectedComponentIn
      (stockOwnSγrIcc β γh ζ η a b) (a, x₀)) :
    Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η a b) (a, x₀) =
      Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (stockOwnSγrIcc β γh ζ η a b) (a, x₀) hq).1
  · apply (isPreconnected_fst_connectedComponentIn_stockOwnSγrIcc
      (β := β) (γh := γh) (ζ := ζ) (η := η) (a := a) (b := b) (a, x₀)).Icc_subset
    · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
    · exact ⟨(b, x₁), hp₁, rfl⟩

end SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
