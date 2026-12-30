import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnEtaSlice
import Trial.Power.OwnReference.StockOwnJointContinuity

/-!
# General-strength compactness for the `η` and `ζ` slices

The compactness and closed-projection arguments used for the strength and `γr`
slices are extended here to the human-stock exponent `η` and the elasticity `ζ`,
at arbitrary strength `β ≥ 0` (no small-strength uniqueness is assumed).

A generic construction `graphSlice f F` packages the plane image of the
fixed-point graph of a continuously parametrized self-map of the compact fibre
`[1/2,1]` over a compact parameter space.  Specializing to `η ∈ [a,b]` and to
`ζ ∈ [a,b]` (with `a > 0`) yields compactness, surjectivity onto the parameter
interval, compact nonempty fibres, and the no-gap property: every connected
component projects onto a closed interval, and a component meeting both endpoint
fibres projects onto the whole interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta

open Set Filter
open scoped Topology

open SafeAgents.AbstractParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity

/-! ## Compact graph slices -/

section GraphSlice

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- The plane image of the fixed-point graph of a family over a compact
parameter space. -/
def graphSlice (f : P → ℝ) (F : P → StockOwnFibre → StockOwnFibre) : Set (ℝ × ℝ) :=
  (fun p : P × StockOwnFibre => (f p.1, (p.2 : ℝ))) '' fixedPointGraph F

/-- Membership in a graph slice, unwrapped to the parameter and fibre
coordinates. -/
theorem mem_graphSlice_iff {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    {p : ℝ × ℝ} :
    p ∈ graphSlice f F ↔
      ∃ q : P × StockOwnFibre,
        f q.1 = p.1 ∧ (q.2 : ℝ) = p.2 ∧ F q.1 q.2 = q.2 := by
  constructor
  · rintro ⟨q, hq, hpq⟩
    exact ⟨q, (Prod.mk.inj hpq).1, (Prod.mk.inj hpq).2, hq⟩
  · rintro ⟨q, h1, h2, hq⟩
    exact ⟨q, hq, Prod.ext h1 h2⟩

/-- The graph slice of a continuous family over a compact parameter space is
compact. -/
theorem isCompact_graphSlice {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    (hf : Continuous f)
    (hF : Continuous (fun p : P × StockOwnFibre => F p.1 p.2)) :
    IsCompact (graphSlice f F) := by
  exact (isCompact_fixedPointGraph hF).image (by
    apply Continuous.prodMk
    · exact hf.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd)

/-- A graph slice is closed. -/
theorem isClosed_graphSlice {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    (hf : Continuous f)
    (hF : Continuous (fun p : P × StockOwnFibre => F p.1 p.2)) :
    IsClosed (graphSlice f F) :=
  (isCompact_graphSlice hf hF).isClosed

/-- Every fibre of a graph slice is compact. -/
theorem isCompact_fibre_graphSlice {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    (hf : Continuous f)
    (hF : Continuous (fun p : P × StockOwnFibre => F p.1 p.2)) (t : ℝ) :
    IsCompact {x : ℝ | (t, x) ∈ graphSlice f F} := by
  have hclosed : IsClosed {x : ℝ | (t, x) ∈ graphSlice f F} :=
    (isClosed_graphSlice hf hF).preimage (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  obtain ⟨q, -, h2, -⟩ := mem_graphSlice_iff.1 hx
  exact h2 ▸ q.2.2

/-- The first projection from a graph slice is a closed map. -/
theorem isClosedMap_fst_graphSlice {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    (hf : Continuous f)
    (hF : Continuous (fun p : P × StockOwnFibre => F p.1 p.2)) :
    IsClosedMap (fun p : graphSlice f F => (p.1.1 : ℝ)) :=
  isClosedMap_fst_subtype_of_isCompact (isCompact_graphSlice hf hF)

/-- A component of a graph slice has compact first projection. -/
theorem isCompact_fst_connectedComponentIn_graphSlice
    {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    (hf : Continuous f)
    (hF : Continuous (fun p : P × StockOwnFibre => F p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ graphSlice f F) :
    IsCompact (Prod.fst '' connectedComponentIn (graphSlice f F) p) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_graphSlice hf hF) hp).image continuous_fst

/-- A component of a graph slice has preconnected first projection. -/
theorem isPreconnected_fst_connectedComponentIn_graphSlice
    (f : P → ℝ) (F : P → StockOwnFibre → StockOwnFibre) (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn (graphSlice f F) p) :=
  isPreconnected_fst_connectedComponentIn p

/-- The parameter projection of every component of a graph slice is the closed
bounded interval with its infimum and supremum as endpoints; it has no gaps. -/
theorem fst_connectedComponentIn_graphSlice_eq_Icc
    {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    (hf : Continuous f)
    (hF : Continuous (fun p : P × StockOwnFibre => F p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ graphSlice f F) :
    Prod.fst '' connectedComponentIn (graphSlice f F) p =
      Set.Icc (sInf (Prod.fst '' connectedComponentIn (graphSlice f F) p))
        (sSup (Prod.fst '' connectedComponentIn (graphSlice f F) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_graphSlice f F p
  · exact isCompact_fst_connectedComponentIn_graphSlice hf hF hp

/-- Intermediate parameters between two values attained by the same component
of a graph slice are attained by that component. -/
theorem Icc_subset_fst_connectedComponentIn_graphSlice
    {f : P → ℝ} {F : P → StockOwnFibre → StockOwnFibre}
    {a x₀ b x₁ : ℝ}
    (hp₀ : (a, x₀) ∈ graphSlice f F)
    (hp₁ : (b, x₁) ∈ connectedComponentIn (graphSlice f F) (a, x₀)) :
    Set.Icc a b ⊆ Prod.fst '' connectedComponentIn (graphSlice f F) (a, x₀) := by
  apply (isPreconnected_fst_connectedComponentIn_graphSlice f F (a, x₀)).Icc_subset
  · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
  · exact ⟨(b, x₁), hp₁, rfl⟩

end GraphSlice

/-! ## The `η` slice on a compact interval -/

section EtaIccSlice

/-- The packaged own-reference map restricted to `η ∈ [a,b]`, for `a > 0`. -/
noncomputable def etaIccMap (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    (η : Set.Icc a b) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh ζ γr (η : ℝ) β (y : ℝ),
    stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh
        (div_pos (lt_of_lt_of_le ha η.2.1) hζ) hγr).le (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr)
      (η := (η : ℝ)) (β := β) (x := (y : ℝ))).le⟩

/-- Restriction to a compact `η` interval preserves joint continuity. -/
theorem continuous_etaIccMap (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) :
    Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      etaIccMap γh ζ γr β hγh hζ hγr hβ ha p.1 p.2) := by
  apply Continuous.subtype_mk
  have hfst : Continuous (fun p : Set.Icc a b × StockOwnFibre => ((p.1 : Set.Icc a b) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous (fun p : Set.Icc a b × StockOwnFibre => ((p.2 : StockOwnFibre) : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have htuple : Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      (γh, ζ, γr, (p.1 : ℝ), β, (p.2 : ℝ))) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (hfst.prodMk (continuous_const.prodMk hsnd))))
  have hmem : ∀ p : Set.Icc a b × StockOwnFibre,
      (γh, ζ, γr, (p.1 : ℝ), β, (p.2 : ℝ)) ∈ stockOwnJointDomain := by
    intro p
    exact ⟨hγh, hζ, hγr, lt_of_lt_of_le ha p.1.2.1,
      ⟨by linarith [p.2.2.1], p.2.2.2⟩⟩
  have hcont := continuous_stockOwnJointNext_comp htuple hmem
  simpa only [stockOwnJointNext, etaIccMap] using hcont

/-- Fixed points of the restricted subtype map are exactly the scalar fixed
points. -/
theorem etaIccMap_eq_self_iff (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    {η : Set.Icc a b} {y : StockOwnFibre} :
    etaIccMap γh ζ γr β hγh hζ hγr hβ ha η y = y ↔
      stockOwnFixedPoint γh ζ γr η.1 β y.1 := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change stockOwnNext γh ζ γr (η : ℝ) β (y : ℝ) = (y : ℝ) at hval
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    apply Subtype.ext
    change stockOwnNext γh ζ γr (η : ℝ) β (y : ℝ) = (y : ℝ)
    unfold stockOwnFixedPoint at h
    exact h.symm

/-- The ambient own-reference fixed-point slice over `η ∈ [a,b]`, at fixed
`β`. -/
def stockOwnSηIcc (β γh ζ γr a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh ζ γr p.1 β p.2}

/-- The ambient `η` slice is the image of the restricted subtype fixed-point
graph under the continuous inclusion into the plane. -/
theorem image_fixedPointGraph_etaIccMap (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    (fun p : Set.Icc a b × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (etaIccMap γh ζ γr β hγh hζ hγr hβ ha) =
      stockOwnSηIcc β γh ζ γr a b := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨η, y⟩
    change etaIccMap γh ζ γr β hγh hζ hγr hβ ha η y = y at hp
    exact ⟨η.2, y.2,
      (etaIccMap_eq_self_iff γh ζ γr β hγh hζ hγr hβ ha).1 hp⟩
  · intro hq
    rcases q with ⟨η, y⟩
    rcases hq with ⟨hη, hy, hfix⟩
    let η' : Set.Icc a b := ⟨η, hη⟩
    let y' : StockOwnFibre := ⟨y, hy⟩
    refine ⟨(η', y'), ?_, rfl⟩
    exact (etaIccMap_eq_self_iff γh ζ γr β hγh hζ hγr hβ ha).2 hfix

/-- The compact `η` slice is compact for arbitrary strength; no uniqueness or
small-strength bound is needed. -/
theorem isCompact_stockOwnSηIcc (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    IsCompact (stockOwnSηIcc β γh ζ γr a b) := by
  rw [← image_fixedPointGraph_etaIccMap γh ζ γr β hγh hζ hγr hβ ha]
  exact (isCompact_fixedPointGraph
    (continuous_etaIccMap γh ζ γr β hγh hζ hγr hβ ha)).image (by fun_prop)

/-- The compact `η` slice is closed. -/
theorem isClosed_stockOwnSηIcc (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    IsClosed (stockOwnSηIcc β γh ζ γr a b) :=
  (isCompact_stockOwnSηIcc γh ζ γr β hγh hζ hγr hβ ha).isClosed

/-- Every `η` in the compact interval occurs in the slice, by the general
fixed-point existence theorem alone. -/
theorem fst_stockOwnSηIcc (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    Prod.fst '' stockOwnSηIcc β γh ζ γr a b = Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro η hη
    have hηpos : 0 < η := lt_of_lt_of_le ha hη.1
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh hζ
      (div_pos hηpos hζ) hγr hβ
    exact ⟨(η, x), ⟨hη, ⟨hxhalf, hx1.le⟩, hx⟩, rfl⟩

/-- Each `η` fibre of the compact slice is compact. -/
theorem isCompact_stockOwnηFibre (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b η : ℝ} (ha : 0 < a) :
    IsCompact {x : ℝ | (η, x) ∈ stockOwnSηIcc β γh ζ γr a b} := by
  have hclosed : IsClosed {x : ℝ | (η, x) ∈ stockOwnSηIcc β γh ζ γr a b} :=
    (isClosed_stockOwnSηIcc γh ζ γr β hγh hζ hγr hβ ha).preimage
      (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  exact hx.2.1

/-- Every `η` fibre over the compact interval is nonempty and compact. -/
theorem nonempty_isCompact_stockOwnηFibre (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b η : ℝ} (ha : 0 < a) (hη : η ∈ Set.Icc a b) :
    ({x : ℝ | (η, x) ∈ stockOwnSηIcc β γh ζ γr a b}).Nonempty ∧
      IsCompact {x : ℝ | (η, x) ∈ stockOwnSηIcc β γh ζ γr a b} := by
  constructor
  · have hηpos : 0 < η := lt_of_lt_of_le ha hη.1
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh hζ
      (div_pos hηpos hζ) hγr hβ
    exact ⟨x, hη, ⟨hxhalf, hx1.le⟩, hx⟩
  · exact isCompact_stockOwnηFibre γh ζ γr β hγh hζ hγr hβ ha

/-- The first projection from the compact `η` slice is a closed map. -/
theorem isClosedMap_fst_stockOwnSηIcc (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    IsClosedMap (fun p : stockOwnSηIcc β γh ζ γr a b => (p.1.1 : ℝ)) :=
  isClosedMap_fst_subtype_of_isCompact
    (isCompact_stockOwnSηIcc γh ζ γr β hγh hζ hγr hβ ha)

/-- A component of the compact `η` slice has compact first projection. -/
theorem isCompact_fst_connectedComponentIn_stockOwnSηIcc
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSηIcc β γh ζ γr a b) :
    IsCompact (Prod.fst '' connectedComponentIn
      (stockOwnSηIcc β γh ζ γr a b) p) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSηIcc γh ζ γr β hγh hζ hγr hβ ha) hp).image continuous_fst

/-- A component of the compact `η` slice has preconnected first projection. -/
theorem isPreconnected_fst_connectedComponentIn_stockOwnSηIcc
    {β γh ζ γr a b : ℝ} (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn
      (stockOwnSηIcc β γh ζ γr a b) p) :=
  isPreconnected_fst_connectedComponentIn p

/-- Every component of the compact `η` slice projects onto a closed bounded
interval, with no gaps, even when its fibres have multiple fixed points. -/
theorem fst_connectedComponentIn_stockOwnSηIcc_eq_Icc
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSηIcc β γh ζ γr a b) :
    Prod.fst '' connectedComponentIn (stockOwnSηIcc β γh ζ γr a b) p =
      Set.Icc (sInf (Prod.fst '' connectedComponentIn
        (stockOwnSηIcc β γh ζ γr a b) p))
        (sSup (Prod.fst '' connectedComponentIn
          (stockOwnSηIcc β γh ζ γr a b) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_stockOwnSηIcc p
  · exact isCompact_fst_connectedComponentIn_stockOwnSηIcc
      γh ζ γr β hγh hζ hγr hβ ha hp

/-- If a component of the compact `η` slice meets both endpoint fibres, its
projection is the whole interval. -/
theorem fst_connectedComponentIn_stockOwnSηIcc_of_endpoints
    {β γh ζ γr a b x₀ x₁ : ℝ}
    (hp₀ : (a, x₀) ∈ stockOwnSηIcc β γh ζ γr a b)
    (hp₁ : (b, x₁) ∈ connectedComponentIn
      (stockOwnSηIcc β γh ζ γr a b) (a, x₀)) :
    Prod.fst '' connectedComponentIn (stockOwnSηIcc β γh ζ γr a b) (a, x₀) =
      Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (stockOwnSηIcc β γh ζ γr a b) (a, x₀) hq).1
  · apply (isPreconnected_fst_connectedComponentIn_stockOwnSηIcc
      (β := β) (γh := γh) (ζ := ζ) (γr := γr) (a := a) (b := b) (a, x₀)).Icc_subset
    · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
    · exact ⟨(b, x₁), hp₁, rfl⟩

end EtaIccSlice

/-! ## The `ζ` slice on a compact interval -/

section ZetaIccSlice

/-- The packaged own-reference map restricted to `ζ ∈ [a,b]`, for `a > 0`. -/
noncomputable def zetaIccMap (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    (ζ : Set.Icc a b) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh (ζ : ℝ) γr η β (y : ℝ),
    stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh
        (div_pos hη (lt_of_lt_of_le ha ζ.2.1)) hγr).le (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := (ζ : ℝ)) (γr := γr)
      (η := η) (β := β) (x := (y : ℝ))).le⟩

/-- Restriction to a compact `ζ` interval preserves joint continuity. -/
theorem continuous_zetaIccMap (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) :
    Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      zetaIccMap γh γr η β hγh hη hγr hβ ha p.1 p.2) := by
  apply Continuous.subtype_mk
  have hfst : Continuous (fun p : Set.Icc a b × StockOwnFibre => ((p.1 : Set.Icc a b) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous (fun p : Set.Icc a b × StockOwnFibre => ((p.2 : StockOwnFibre) : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have htuple : Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      (γh, (p.1 : ℝ), γr, η, β, (p.2 : ℝ))) :=
    continuous_const.prodMk (hfst.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk hsnd))))
  have hmem : ∀ p : Set.Icc a b × StockOwnFibre,
      (γh, (p.1 : ℝ), γr, η, β, (p.2 : ℝ)) ∈ stockOwnJointDomain := by
    intro p
    exact ⟨hγh, lt_of_lt_of_le ha p.1.2.1, hγr, hη,
      ⟨by linarith [p.2.2.1], p.2.2.2⟩⟩
  have hcont := continuous_stockOwnJointNext_comp htuple hmem
  simpa only [stockOwnJointNext, zetaIccMap] using hcont

/-- Fixed points of the restricted subtype map are exactly the scalar fixed
points. -/
theorem zetaIccMap_eq_self_iff (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    {ζ : Set.Icc a b} {y : StockOwnFibre} :
    zetaIccMap γh γr η β hγh hη hγr hβ ha ζ y = y ↔
      stockOwnFixedPoint γh ζ.1 γr η β y.1 := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change stockOwnNext γh (ζ : ℝ) γr η β (y : ℝ) = (y : ℝ) at hval
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    apply Subtype.ext
    change stockOwnNext γh (ζ : ℝ) γr η β (y : ℝ) = (y : ℝ)
    unfold stockOwnFixedPoint at h
    exact h.symm

/-- The ambient own-reference fixed-point slice over `ζ ∈ [a,b]`, at fixed
`β`. -/
def stockOwnSζIcc (β γh γr η a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh p.1 γr η β p.2}

/-- The ambient `ζ` slice is the image of the restricted subtype fixed-point
graph under the continuous inclusion into the plane. -/
theorem image_fixedPointGraph_zetaIccMap (γh γr η β : ℝ)
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    (fun p : Set.Icc a b × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (zetaIccMap γh γr η β hγh hη hγr hβ ha) =
      stockOwnSζIcc β γh γr η a b := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨ζ, y⟩
    change zetaIccMap γh γr η β hγh hη hγr hβ ha ζ y = y at hp
    exact ⟨ζ.2, y.2,
      (zetaIccMap_eq_self_iff γh γr η β hγh hη hγr hβ ha).1 hp⟩
  · intro hq
    rcases q with ⟨ζ, y⟩
    rcases hq with ⟨hζ, hy, hfix⟩
    let ζ' : Set.Icc a b := ⟨ζ, hζ⟩
    let y' : StockOwnFibre := ⟨y, hy⟩
    refine ⟨(ζ', y'), ?_, rfl⟩
    exact (zetaIccMap_eq_self_iff γh γr η β hγh hη hγr hβ ha).2 hfix

/-- The compact `ζ` slice is compact for arbitrary strength; no uniqueness or
small-strength bound is needed. -/
theorem isCompact_stockOwnSζIcc (γh γr η β : ℝ)
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    IsCompact (stockOwnSζIcc β γh γr η a b) := by
  rw [← image_fixedPointGraph_zetaIccMap γh γr η β hγh hη hγr hβ ha]
  exact (isCompact_fixedPointGraph
    (continuous_zetaIccMap γh γr η β hγh hη hγr hβ ha)).image (by fun_prop)

/-- The compact `ζ` slice is closed. -/
theorem isClosed_stockOwnSζIcc (γh γr η β : ℝ)
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    IsClosed (stockOwnSζIcc β γh γr η a b) :=
  (isCompact_stockOwnSζIcc γh γr η β hγh hη hγr hβ ha).isClosed

/-- Every `ζ` in the compact interval occurs in the slice, by the general
fixed-point existence theorem alone. -/
theorem fst_stockOwnSζIcc (γh γr η β : ℝ)
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    Prod.fst '' stockOwnSζIcc β γh γr η a b = Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro ζ hζ
    have hζpos : 0 < ζ := lt_of_lt_of_le ha hζ.1
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh hζpos
      (div_pos hη hζpos) hγr hβ
    exact ⟨(ζ, x), ⟨hζ, ⟨hxhalf, hx1.le⟩, hx⟩, rfl⟩

/-- Each `ζ` fibre of the compact slice is compact. -/
theorem isCompact_stockOwnζFibre (γh γr η β : ℝ)
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b ζ : ℝ} (ha : 0 < a) :
    IsCompact {x : ℝ | (ζ, x) ∈ stockOwnSζIcc β γh γr η a b} := by
  have hclosed : IsClosed {x : ℝ | (ζ, x) ∈ stockOwnSζIcc β γh γr η a b} :=
    (isClosed_stockOwnSζIcc γh γr η β hγh hη hγr hβ ha).preimage
      (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  exact hx.2.1

/-- Every `ζ` fibre over the compact interval is nonempty and compact. -/
theorem nonempty_isCompact_stockOwnζFibre (γh γr η β : ℝ)
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b ζ : ℝ} (ha : 0 < a) (hζ : ζ ∈ Set.Icc a b) :
    ({x : ℝ | (ζ, x) ∈ stockOwnSζIcc β γh γr η a b}).Nonempty ∧
      IsCompact {x : ℝ | (ζ, x) ∈ stockOwnSζIcc β γh γr η a b} := by
  constructor
  · have hζpos : 0 < ζ := lt_of_lt_of_le ha hζ.1
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh hζpos
      (div_pos hη hζpos) hγr hβ
    exact ⟨x, hζ, ⟨hxhalf, hx1.le⟩, hx⟩
  · exact isCompact_stockOwnζFibre γh γr η β hγh hη hγr hβ ha

/-- The first projection from the compact `ζ` slice is a closed map. -/
theorem isClosedMap_fst_stockOwnSζIcc (γh γr η β : ℝ)
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 < a) :
    IsClosedMap (fun p : stockOwnSζIcc β γh γr η a b => (p.1.1 : ℝ)) :=
  isClosedMap_fst_subtype_of_isCompact
    (isCompact_stockOwnSζIcc γh γr η β hγh hη hγr hβ ha)

/-- A component of the compact `ζ` slice has compact first projection. -/
theorem isCompact_fst_connectedComponentIn_stockOwnSζIcc
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζIcc β γh γr η a b) :
    IsCompact (Prod.fst '' connectedComponentIn
      (stockOwnSζIcc β γh γr η a b) p) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSζIcc γh γr η β hγh hη hγr hβ ha) hp).image continuous_fst

/-- A component of the compact `ζ` slice has preconnected first projection. -/
theorem isPreconnected_fst_connectedComponentIn_stockOwnSζIcc
    {β γh γr η a b : ℝ} (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn
      (stockOwnSζIcc β γh γr η a b) p) :=
  isPreconnected_fst_connectedComponentIn p

/-- Every component of the compact `ζ` slice projects onto a closed bounded
interval, with no gaps, even when its fibres have multiple fixed points. -/
theorem fst_connectedComponentIn_stockOwnSζIcc_eq_Icc
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζIcc β γh γr η a b) :
    Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b) p =
      Set.Icc (sInf (Prod.fst '' connectedComponentIn
        (stockOwnSζIcc β γh γr η a b) p))
        (sSup (Prod.fst '' connectedComponentIn
          (stockOwnSζIcc β γh γr η a b) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_stockOwnSζIcc p
  · exact isCompact_fst_connectedComponentIn_stockOwnSζIcc
      γh γr η β hγh hη hγr hβ ha hp

/-- If a component of the compact `ζ` slice meets both endpoint fibres, its
projection is the whole interval. -/
theorem fst_connectedComponentIn_stockOwnSζIcc_of_endpoints
    {β γh γr η a b x₀ x₁ : ℝ}
    (hp₀ : (a, x₀) ∈ stockOwnSζIcc β γh γr η a b)
    (hp₁ : (b, x₁) ∈ connectedComponentIn
      (stockOwnSζIcc β γh γr η a b) (a, x₀)) :
    Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b) (a, x₀) =
      Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (stockOwnSζIcc β γh γr η a b) (a, x₀) hq).1
  · apply (isPreconnected_fst_connectedComponentIn_stockOwnSζIcc
      (β := β) (γh := γh) (γr := γr) (η := η) (a := a) (b := b) (a, x₀)).Icc_subset
    · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
    · exact ⟨(b, x₁), hp₁, rfl⟩

end ZetaIccSlice

/-! ## Consistency with the existing `η` slice notation -/

/-- The general-strength compact slice agrees definitionally with the
`EtaSlice` slice over a compact interval. -/
theorem stockOwnSηIcc_eq_EtaSlice (β γh ζ γr a b : ℝ) :
    stockOwnSηIcc β γh ζ γr a b =
      SafeAgents.StockChain.OwnFixedPoint.EtaSlice.stockOwnSη
        β γh ζ γr a b := rfl

end SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
