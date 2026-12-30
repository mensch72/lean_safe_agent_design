import Trial.Power.OwnReference.StockOwnJointContinuity
import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnEtaZetaSmallStrength

/-!
# Joint parameter slices for the stock own-reference map

This file studies the stock own-reference fixed-point set when the human-stock
exponent `η` and the stock exponent `ζ` vary simultaneously, possibly together
with an outer parameter `t`.  At arbitrary nonnegative strength `β` we obtain
compact slices over compact paths in the `(η, ζ)`-plane, closed coordinate
projections and the usual no-gap interval statements for components.  Under
the small-strength threshold evaluated at the corner `(η₂, ζ₁)` we obtain a
genuinely joint connectedness theorem on the whole rectangle `(0, η₂] × [ζ₁, ∞)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.JointSlice

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.AbstractParameterHomotopy

variable {γh γr β : ℝ}

/-- The own-reference map with `η` and `ζ` supplied by functions of an outer
parameter `t`, as a self-map of the compact fibre `[1/2, 1]`. -/
noncomputable def jointOwnNext (γh γr β : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {T : Type*} (η ζ : T → ℝ) (hη : ∀ t, 0 < η t)
    (hζ : ∀ t, 0 < ζ t) (t : T) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh (ζ t) γr (η t) β (y : ℝ),
    stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh (div_pos (hη t) (hζ t)) hγr).le (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := ζ t) (γr := γr) (η := η t)
      (β := β) (y : ℝ)).le⟩

/-- Fixed points of the lifted map are exactly the scalar fixed points. -/
theorem jointOwnNext_eq_self_iff (γh γr β : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {T : Type*} (η ζ : T → ℝ) (hη : ∀ t, 0 < η t)
    (hζ : ∀ t, 0 < ζ t) {t : T} {y : StockOwnFibre} :
    jointOwnNext γh γr β hγh hγr hβ η ζ hη hζ t y = y ↔
      stockOwnFixedPoint γh (ζ t) γr (η t) β (y : ℝ) := by
  constructor
  · intro h
    have hval := congrArg (fun z : StockOwnFibre => (z : ℝ)) h
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    unfold stockOwnFixedPoint at h
    apply Subtype.ext
    exact h.symm

/-- Joint continuity of the lifted map on `T × [1/2, 1]` when `η` and `ζ` are
continuous and positive. -/
theorem continuous_jointOwnNext (γh γr β : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {T : Type*} [TopologicalSpace T] {η ζ : T → ℝ}
    (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) :
    Continuous (fun p : T × StockOwnFibre =>
      jointOwnNext γh γr β hγh hγr hβ η ζ hη hζ p.1 p.2) := by
  apply Continuous.subtype_mk
  have hζp : Continuous (fun p : T × StockOwnFibre => ζ p.1) :=
    hζc.comp continuous_fst
  have hηp : Continuous (fun p : T × StockOwnFibre => η p.1) :=
    hηc.comp continuous_fst
  have hxp : Continuous (fun p : T × StockOwnFibre => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have htuple : Continuous (fun p : T × StockOwnFibre =>
      (γh, ζ p.1, γr, η p.1, β, (p.2 : ℝ))) :=
    continuous_const.prodMk (hζp.prodMk (continuous_const.prodMk
      (hηp.prodMk (continuous_const.prodMk hxp))))
  have hmem : ∀ p : T × StockOwnFibre,
      (γh, ζ p.1, γr, η p.1, β, (p.2 : ℝ)) ∈ stockOwnJointDomain := by
    intro p
    refine ⟨hγh, hζ p.1, hγr, hη p.1, ?_⟩
    exact ⟨by linarith [p.2.property.1], p.2.property.2⟩
  have hcomp := continuous_stockOwnJointNext_comp htuple hmem
  simpa only [Function.comp_def, stockOwnJointNext, jointOwnNext] using hcomp


/-! ## Compact path slices in `(η, ζ)` at arbitrary strength -/

section Path

variable {η ζ : ℝ → ℝ}

/-- The joint `(η, ζ)` slice along a path `t ↦ (η t, ζ t)` over the compact
interval `[a, b]`, with hold probability in `[1/2, 1]`. -/
noncomputable def stockOwnSJointPath (β γh γr : ℝ) (η ζ : ℝ → ℝ) (a b : ℝ) :
    Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh (ζ p.1) γr (η p.1) β p.2}

/-- The path slice is the image of the subtype fixed-point graph. -/
theorem stockOwnSJointPath_eq_image (β γh γr : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) (a b : ℝ) :
    let X := Set.Icc a b
    let ηX : X → ℝ := fun t => η t.1
    let ζX : X → ℝ := fun t => ζ t.1
    (fun p : X × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (jointOwnNext γh γr β hγh hγr hβ ηX ζX
          (fun t => hη t.1) (fun t => hζ t.1)) =
      stockOwnSJointPath β γh γr η ζ a b := by
  intro X ηX ζX
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨t, y⟩
    have hfix : stockOwnFixedPoint γh (ζX t) γr (ηX t) β (y : ℝ) :=
      (jointOwnNext_eq_self_iff γh γr β hγh hγr hβ ηX ζX
        (fun t => hη t.1) (fun t => hζ t.1)).1 hp
    exact ⟨t.2, y.2, hfix⟩
  · rintro ⟨hq, hy, hfix⟩
    let t : X := ⟨q.1, hq⟩
    let y : StockOwnFibre := ⟨q.2, hy⟩
    refine ⟨(t, y), ?_, rfl⟩
    exact (jointOwnNext_eq_self_iff γh γr β hγh hγr hβ ηX ζX
      (fun t => hη t.1) (fun t => hζ t.1)).2 hfix

/-- A compact path slice is compact at arbitrary nonnegative strength. -/
theorem isCompact_stockOwnSJointPath (β γh γr : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) (a b : ℝ) :
    IsCompact (stockOwnSJointPath β γh γr η ζ a b) := by
  let X := Set.Icc a b
  let ηX : X → ℝ := fun t => η t.1
  let ζX : X → ℝ := fun t => ζ t.1
  have hηXc : Continuous ηX := hηc.comp continuous_subtype_val
  have hζXc : Continuous ζX := hζc.comp continuous_subtype_val
  have hF : Continuous (fun p : X × StockOwnFibre =>
      jointOwnNext γh γr β hγh hγr hβ ηX ζX (fun t => hη t.1)
        (fun t => hζ t.1) p.1 p.2) :=
    continuous_jointOwnNext γh γr β hγh hγr hβ hηXc hζXc
      (fun t => hη t.1) (fun t => hζ t.1)
  have hcomp := hF
  rw [show stockOwnSJointPath β γh γr η ζ a b =
      (fun p : X × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (jointOwnNext γh γr β hγh hγr hβ ηX ζX
          (fun t => hη t.1) (fun t => hζ t.1)) by
    exact (stockOwnSJointPath_eq_image β γh γr hγh hγr hβ hηc hζc hη hζ a b).symm]
  exact (isCompact_fixedPointGraph hcomp).image (by fun_prop)

/-- A compact path slice is closed. -/
theorem isClosed_stockOwnSJointPath (β γh γr : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) (a b : ℝ) :
    IsClosed (stockOwnSJointPath β γh γr η ζ a b) :=
  (isCompact_stockOwnSJointPath β γh γr hγh hγr hβ hηc hζc hη hζ a b).isClosed

/-- Every parameter in `[a, b]` occurs in the path slice. -/
theorem fst_stockOwnSJointPath (β γh γr : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) (a b : ℝ) :
    Prod.fst '' stockOwnSJointPath β γh γr η ζ a b = Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · intro t ht
    obtain ⟨x, hx, hxhalf, hx1⟩ :=
      exists_stockOwnFixedPoint hγh (hζ t) (div_pos (hη t) (hζ t)) hγr hβ
    exact ⟨(t, x), ⟨ht, ⟨hxhalf, hx1.le⟩, hx⟩, rfl⟩

/-- Each fibre of the path slice is compact. -/
theorem isCompact_stockOwnJointPathFibre (β γh γr : ℝ) (hγh : 0 < γh)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) {a b t : ℝ} :
    IsCompact {x : ℝ | (t, x) ∈ stockOwnSJointPath β γh γr η ζ a b} := by
  have hclosed : IsClosed {x : ℝ | (t, x) ∈ stockOwnSJointPath β γh γr η ζ a b} :=
    (isClosed_stockOwnSJointPath β γh γr hγh hγr hβ hηc hζc hη hζ a b).preimage
      (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  exact hx.2.1

/-- Every parameter fibre of a compact path slice is nonempty and compact. -/
theorem nonempty_isCompact_stockOwnJointPathFibre (β γh γr : ℝ) (hγh : 0 < γh)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) {a b t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ({x : ℝ | (t, x) ∈ stockOwnSJointPath β γh γr η ζ a b}).Nonempty ∧
      IsCompact {x : ℝ | (t, x) ∈ stockOwnSJointPath β γh γr η ζ a b} := by
  constructor
  · obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh (hζ t)
      (div_pos (hη t) (hζ t)) hγr hβ
    exact ⟨x, ht, ⟨hxhalf, hx1.le⟩, hx⟩
  · exact isCompact_stockOwnJointPathFibre β γh γr hγh hγr hβ
      hηc hζc hη hζ

/-- Component projections of a compact path slice are preconnected. -/
theorem isPreconnected_fst_connectedComponentIn_stockOwnSJointPath
    (β γh γr : ℝ) (η ζ : ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn
      (stockOwnSJointPath β γh γr η ζ a b) p) :=
  isPreconnected_fst_connectedComponentIn p

/-- Component projections of a compact path slice are compact. -/
theorem isCompact_fst_connectedComponentIn_stockOwnSJointPath
    (β γh γr : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) (a b : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSJointPath β γh γr η ζ a b) :
    IsCompact (Prod.fst '' connectedComponentIn
      (stockOwnSJointPath β γh γr η ζ a b) p) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSJointPath β γh γr hγh hγr hβ hηc hζc hη hζ a b) hp).image
      continuous_fst

/-- Every component of a compact path slice projects onto a closed interval. -/
theorem fst_connectedComponentIn_stockOwnSJointPath_eq_Icc
    (β γh γr : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) (a b : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSJointPath β γh γr η ζ a b) :
    Prod.fst '' connectedComponentIn
        (stockOwnSJointPath β γh γr η ζ a b) p =
      Set.Icc (sInf (Prod.fst '' connectedComponentIn
        (stockOwnSJointPath β γh γr η ζ a b) p))
        (sSup (Prod.fst '' connectedComponentIn
          (stockOwnSJointPath β γh γr η ζ a b) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_stockOwnSJointPath β γh γr η ζ a b p
  · exact isCompact_fst_connectedComponentIn_stockOwnSJointPath β γh γr hγh hγr hβ
      hηc hζc hη hζ a b hp

/-- A component of the path slice meeting both endpoint fibres projects onto
the whole parameter interval. -/
theorem fst_connectedComponentIn_stockOwnSJointPath_of_endpoints
    (β γh γr : ℝ) (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hηc : Continuous η) (hζc : Continuous ζ)
    (hη : ∀ t, 0 < η t) (hζ : ∀ t, 0 < ζ t) (a b : ℝ)
    {x₀ x₁ : ℝ}
    (hp₀ : (a, x₀) ∈ stockOwnSJointPath β γh γr η ζ a b)
    (hp₁ : (b, x₁) ∈ connectedComponentIn
      (stockOwnSJointPath β γh γr η ζ a b) (a, x₀)) :
    Prod.fst '' connectedComponentIn
      (stockOwnSJointPath β γh γr η ζ a b) (a, x₀) = Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset _ _ hq).1
  · apply (isPreconnected_fst_connectedComponentIn_stockOwnSJointPath
      β γh γr η ζ a b (a, x₀)).Icc_subset
    · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
    · exact ⟨(b, x₁), hp₁, rfl⟩

end Path


/-! ## The compact `(η, ζ)` rectangle at arbitrary strength -/

section Box

/-- The ambient joint fixed-point slice over the rectangle
`[η₁, η₂] × [ζ₁, ζ₂]`, with the first pair coordinate equal to `(η, ζ)` and
the second equal to the hold probability `x`. -/
noncomputable def stockOwnSηζBox (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ) :
    Set ((ℝ × ℝ) × ℝ) :=
  {q | q.1.1 ∈ Set.Icc η₁ η₂ ∧ q.1.2 ∈ Set.Icc ζ₁ ζ₂ ∧
    q.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh q.1.2 γr q.1.1 β q.2}

/-- The box slice is the continuous image of the subtype fixed-point graph over
the product of the two parameter intervals. -/
theorem stockOwnSηζBox_eq_image (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) :
    let X := Set.Icc η₁ η₂ × Set.Icc ζ₁ ζ₂
    let ηX : X → ℝ := fun p => p.1.1
    let ζX : X → ℝ := fun p => p.2.1
    (fun p : X × StockOwnFibre =>
        (((p.1.1 : ℝ), (p.1.2 : ℝ)), (p.2 : ℝ))) ''
        fixedPointGraph (jointOwnNext γh γr β hγh hγr hβ ηX ζX
          (fun p => lt_of_lt_of_le hη₁ p.1.2.1)
          (fun p => lt_of_lt_of_le hζ₁ p.2.2.1)) =
      stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ := by
  intro X ηX ζX
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨t, y⟩
    have hfix : stockOwnFixedPoint γh (ζX t) γr (ηX t) β (y : ℝ) :=
      (jointOwnNext_eq_self_iff γh γr β hγh hγr hβ ηX ζX
        (fun p => lt_of_lt_of_le hη₁ p.1.2.1)
        (fun p => lt_of_lt_of_le hζ₁ p.2.2.1)).1 hp
    exact ⟨t.1.2, t.2.2, y.2, hfix⟩
  · rintro ⟨hηmem, hζmem, hymem, hfix⟩
    let t : X := (⟨q.1.1, hηmem⟩, ⟨q.1.2, hζmem⟩)
    let y : StockOwnFibre := ⟨q.2, hymem⟩
    refine ⟨(t, y), ?_, rfl⟩
    exact (jointOwnNext_eq_self_iff γh γr β hγh hγr hβ ηX ζX
      (fun p => lt_of_lt_of_le hη₁ p.1.2.1)
      (fun p => lt_of_lt_of_le hζ₁ p.2.2.1)).2 hfix

/-- The compact `(η, ζ)` box slice is compact at arbitrary strength. -/
theorem isCompact_stockOwnSηζBox (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) :
    IsCompact (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) := by
  let X := Set.Icc η₁ η₂ × Set.Icc ζ₁ ζ₂
  let ηX : X → ℝ := fun p => p.1.1
  let ζX : X → ℝ := fun p => p.2.1
  have hηXc : Continuous ηX :=
    continuous_subtype_val.comp continuous_fst
  have hζXc : Continuous ζX :=
    continuous_subtype_val.comp continuous_snd
  have hF : Continuous (fun p : X × StockOwnFibre =>
      jointOwnNext γh γr β hγh hγr hβ ηX ζX
        (fun p => lt_of_lt_of_le hη₁ p.1.2.1)
        (fun p => lt_of_lt_of_le hζ₁ p.2.2.1) p.1 p.2) :=
    continuous_jointOwnNext γh γr β hγh hγr hβ hηXc hζXc
      (fun p => lt_of_lt_of_le hη₁ p.1.2.1)
      (fun p => lt_of_lt_of_le hζ₁ p.2.2.1)
  rw [show stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ =
      (fun p : X × StockOwnFibre =>
        (((p.1.1 : ℝ), (p.1.2 : ℝ)), (p.2 : ℝ))) ''
        fixedPointGraph (jointOwnNext γh γr β hγh hγr hβ ηX ζX
          (fun p => lt_of_lt_of_le hη₁ p.1.2.1)
          (fun p => lt_of_lt_of_le hζ₁ p.2.2.1)) by
    exact (stockOwnSηζBox_eq_image β γh γr η₁ η₂ ζ₁ ζ₂
      hγh hγr hβ hη₁ hζ₁).symm]
  exact (isCompact_fixedPointGraph hF).image
    (((hηXc.comp continuous_fst).prodMk (hζXc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- The box slice is closed. -/
theorem isClosed_stockOwnSηζBox (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) :
    IsClosed (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) :=
  (isCompact_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂
    hγh hγr hβ hη₁ hζ₁).isClosed

/-- The box slice projects onto the whole parameter rectangle. -/
theorem fst_stockOwnSηζBox (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) :
    (fun q : (ℝ × ℝ) × ℝ => q.1) '' stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ =
      Set.Icc η₁ η₂ ×ˢ Set.Icc ζ₁ ζ₂ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hq.1, hq.2.1⟩
  · rintro ⟨η, ζ⟩ ⟨hηmem, hζmem⟩
    have hηpos : 0 < η := lt_of_lt_of_le hη₁ hηmem.1
    have hζpos : 0 < ζ := lt_of_lt_of_le hζ₁ hζmem.1
    obtain ⟨x, hx, hxhalf, hx1⟩ :=
      exists_stockOwnFixedPoint hγh hζpos (div_pos hηpos hζpos) hγr hβ
    exact ⟨((η, ζ), x), ⟨hηmem, hζmem, ⟨hxhalf, hx1.le⟩, hx⟩, rfl⟩

/-- The first coordinate projection of the box slice is the whole `η` interval. -/
theorem fst_coord_stockOwnSηζBox (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) (hζ₂ : ζ₁ ≤ ζ₂) :
    (fun q : (ℝ × ℝ) × ℝ => q.1.1) '' stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ =
      Set.Icc η₁ η₂ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  · intro η hηmem
    have hζmem : ζ₁ ∈ Set.Icc ζ₁ ζ₂ := ⟨le_rfl, hζ₂⟩
    have h := (Set.ext_iff.mp
      (fst_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ hγh hγr hβ hη₁ hζ₁))
      (η, ζ₁)
    have hpair : (η, ζ₁) ∈ (fun q : (ℝ × ℝ) × ℝ => q.1) ''
        stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ := by
      rw [fst_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ hγh hγr hβ hη₁ hζ₁]
      exact ⟨hηmem, hζmem⟩
    rcases hpair with ⟨q, hq, hqeq⟩
    refine ⟨q, hq, ?_⟩
    have := congrArg Prod.fst hqeq
    simpa using this

/-- The second coordinate projection of the box slice is the whole `ζ` interval. -/
theorem snd_coord_stockOwnSηζBox (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) (hη₂ : η₁ ≤ η₂) :
    (fun q : (ℝ × ℝ) × ℝ => q.1.2) '' stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ =
      Set.Icc ζ₁ ζ₂ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.1
  · intro ζ hζmem
    have hηmem : η₁ ∈ Set.Icc η₁ η₂ := ⟨le_rfl, hη₂⟩
    have hpair : (η₁, ζ) ∈ (fun q : (ℝ × ℝ) × ℝ => q.1) ''
        stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ := by
      rw [fst_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ hγh hγr hβ hη₁ hζ₁]
      exact ⟨hηmem, hζmem⟩
    rcases hpair with ⟨q, hq, hqeq⟩
    refine ⟨q, hq, ?_⟩
    have := congrArg Prod.snd hqeq
    simpa using this

/-- Each fibre of the box slice is compact. -/
theorem isCompact_stockOwnSηζFibre (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) {η ζ : ℝ} :
    IsCompact {x : ℝ | ((η, ζ), x) ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂} := by
  have hclosed : IsClosed
      {x : ℝ | ((η, ζ), x) ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂} :=
    (isClosed_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂
      hγh hγr hβ hη₁ hζ₁).preimage
      (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  exact hx.2.2.1

/-- Every parameter fibre of the compact box slice is nonempty and compact. -/
theorem nonempty_isCompact_stockOwnSηζFibre (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) {η ζ : ℝ}
    (hη : η ∈ Set.Icc η₁ η₂) (hζ : ζ ∈ Set.Icc ζ₁ ζ₂) :
    ({x : ℝ | ((η, ζ), x) ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂}).Nonempty ∧
      IsCompact {x : ℝ | ((η, ζ), x) ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂} := by
  constructor
  · have hηpos : 0 < η := lt_of_lt_of_le hη₁ hη.1
    have hζpos : 0 < ζ := lt_of_lt_of_le hζ₁ hζ.1
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint hγh hζpos
      (div_pos hηpos hζpos) hγr hβ
    exact ⟨x, hη, hζ, ⟨hxhalf, hx1.le⟩, hx⟩
  · exact isCompact_stockOwnSηζFibre β γh γr η₁ η₂ ζ₁ ζ₂
      hγh hγr hβ hη₁ hζ₁

/-- The parameter projection from the box slice is a closed map. -/
theorem isClosedMap_fst_stockOwnSηζBox (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) :
    IsClosedMap (fun q : stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ =>
      (((q.1.1.1 : ℝ), (q.1.1.2 : ℝ)) : ℝ × ℝ)) :=
  isClosedMap_fst_subtype_of_isCompact
    (isCompact_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ hγh hγr hβ hη₁ hζ₁)

/-- A component of the box slice has compact `η`-coordinate projection. -/
theorem isCompact_fst_coord_connectedComponentIn_stockOwnSηζBox
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) :
    IsCompact ((fun q : (ℝ × ℝ) × ℝ => q.1.1) '' connectedComponentIn
      (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂
      hγh hγr hβ hη₁ hζ₁) hq).image (by fun_prop)

/-- A component of the box slice has compact `ζ`-coordinate projection. -/
theorem isCompact_snd_coord_connectedComponentIn_stockOwnSηζBox
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) :
    IsCompact ((fun q : (ℝ × ℝ) × ℝ => q.1.2) '' connectedComponentIn
      (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂
      hγh hγr hβ hη₁ hζ₁) hq).image (by fun_prop)

/-- A component projection of the box slice is preconnected. -/
theorem isPreconnected_connectedComponentIn_stockOwnSηζBox
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ) (f : (ℝ × ℝ) × ℝ → ℝ) (hf : Continuous f)
    (q : (ℝ × ℝ) × ℝ) :
    IsPreconnected (f '' connectedComponentIn
      (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q) :=
  isPreconnected_connectedComponentIn.image f
    (hf.continuousOn.mono (connectedComponentIn_subset _ _))

/-- The `η`-coordinate projection of every component of the box slice is a
closed interval with no gaps. -/
theorem fst_coord_connectedComponentIn_stockOwnSηζBox_eq_Icc
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) :
    (fun q : (ℝ × ℝ) × ℝ => q.1.1) '' connectedComponentIn
        (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q =
      Set.Icc
        (sInf ((fun q : (ℝ × ℝ) × ℝ => q.1.1) '' connectedComponentIn
          (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q))
        (sSup ((fun q : (ℝ × ℝ) × ℝ => q.1.1) '' connectedComponentIn
          (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨q.1.1, ⟨q, mem_connectedComponentIn hq, rfl⟩⟩, ?_⟩
    exact isPreconnected_connectedComponentIn_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂
      (fun q : (ℝ × ℝ) × ℝ => q.1.1) (by fun_prop) q
  · exact isCompact_fst_coord_connectedComponentIn_stockOwnSηζBox
      β γh γr η₁ η₂ ζ₁ ζ₂ hγh hγr hβ hη₁ hζ₁ hq

/-- The `ζ`-coordinate projection of every component of the box slice is a
closed interval with no gaps. -/
theorem snd_coord_connectedComponentIn_stockOwnSηζBox_eq_Icc
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) :
    (fun q : (ℝ × ℝ) × ℝ => q.1.2) '' connectedComponentIn
        (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q =
      Set.Icc
        (sInf ((fun q : (ℝ × ℝ) × ℝ => q.1.2) '' connectedComponentIn
          (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q))
        (sSup ((fun q : (ℝ × ℝ) × ℝ => q.1.2) '' connectedComponentIn
          (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨q.1.2, ⟨q, mem_connectedComponentIn hq, rfl⟩⟩, ?_⟩
    exact isPreconnected_connectedComponentIn_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂
      (fun q : (ℝ × ℝ) × ℝ => q.1.2) (by fun_prop) q
  · exact isCompact_snd_coord_connectedComponentIn_stockOwnSηζBox
      β γh γr η₁ η₂ ζ₁ ζ₂ hγh hγr hβ hη₁ hζ₁ hq

end Box

/-! ## Joint small-strength uniqueness and connectedness -/

section SmallStrength

/-- The product of the two compact parameter intervals, as a type. -/
abbrev EtaZetaBoxParameter (η₁ η₂ ζ₁ ζ₂ : ℝ) : Type :=
  Set.Icc η₁ η₂ × Set.Icc ζ₁ ζ₂

/-- The own-reference map packaged over the product parameter rectangle. -/
noncomputable def etaZetaBoxOwnNext (γh γr β : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {η₁ η₂ ζ₁ ζ₂ : ℝ} (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    (p : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂) (y : StockOwnFibre) : StockOwnFibre :=
  jointOwnNext γh γr β hγh hγr hβ
    (fun q : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂ => (q.1 : ℝ))
    (fun q => (q.2 : ℝ))
    (fun q => lt_of_lt_of_le hη₁ q.1.2.1)
    (fun q => lt_of_lt_of_le hζ₁ q.2.2.1) p y

/-- The packaged rectangle map is jointly continuous. -/
theorem continuous_etaZetaBoxOwnNext (γh γr β : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {η₁ η₂ ζ₁ ζ₂ : ℝ} (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) :
    Continuous (fun q : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂ × StockOwnFibre =>
      etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁ q.1 q.2) := by
  unfold etaZetaBoxOwnNext
  exact continuous_jointOwnNext γh γr β hγh hγr hβ
    (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
    (fun p => lt_of_lt_of_le hη₁ p.1.2.1)
    (fun p => lt_of_lt_of_le hζ₁ p.2.2.1)

/-- Fixed points of the packaged rectangle map are the scalar fixed points. -/
theorem etaZetaBoxOwnNext_eq_self_iff (γh γr β : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {η₁ η₂ ζ₁ ζ₂ : ℝ} (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    {p : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂} {y : StockOwnFibre} :
    etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁ p y = y ↔
      stockOwnFixedPoint γh (p.2 : ℝ) γr (p.1 : ℝ) β (y : ℝ) := by
  simpa only [etaZetaBoxOwnNext] using
    (jointOwnNext_eq_self_iff γh γr β hγh hγr hβ
      (fun q : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂ => (q.1 : ℝ))
      (fun q => (q.2 : ℝ))
      (fun q => lt_of_lt_of_le hη₁ q.1.2.1)
      (fun q => lt_of_lt_of_le hζ₁ q.2.2.1))

/-- The ambient rectangle slice is the image of the packaged fixed-point graph. -/
theorem image_fixedPointGraph_etaZetaBoxOwnNext
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁) :
    (fun p : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂ × StockOwnFibre =>
      (((p.1.1 : ℝ), (p.1.2 : ℝ)), (p.2 : ℝ))) ''
        fixedPointGraph (etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁) =
      stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨t, y⟩
    exact ⟨t.1.2, t.2.2, y.2,
      (etaZetaBoxOwnNext_eq_self_iff γh γr β hγh hγr hβ hη₁ hζ₁).1 hp⟩
  · rintro ⟨hηmem, hζmem, hymem, hfix⟩
    let t : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂ :=
      (⟨q.1.1, hηmem⟩, ⟨q.1.2, hζmem⟩)
    let y : StockOwnFibre := ⟨q.2, hymem⟩
    refine ⟨(t, y), ?_, rfl⟩
    exact (etaZetaBoxOwnNext_eq_self_iff γh γr β hγh hγr hβ hη₁ hζ₁).2 hfix

/-- Continuous inclusion of the packaged rectangle graph into ambient space. -/
theorem continuous_etaZetaBoxInclusion {η₁ η₂ ζ₁ ζ₂ : ℝ} :
    Continuous (fun p : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂ × StockOwnFibre =>
      (((p.1.1 : ℝ), (p.1.2 : ℝ)), (p.2 : ℝ))) := by
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · exact continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    · exact continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  · exact continuous_subtype_val.comp continuous_snd

/-- On a rectangle, the loss-gap ratio is largest at the corner with maximal
`η` and minimal `ζ`. -/
theorem stockLossRatio_le_joint_corner
    {γh ζ γr η η₂ ζ₁ : ℝ}
    (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hη : 0 < η) (hζ : 0 < ζ) (hζ₁ : 0 < ζ₁)
    (hηle : η ≤ η₂) (hζle : ζ₁ ≤ ζ) :
    (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η ≤
      (stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂ := by
  calc
    (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η ≤
      (stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂ :=
      stockLossRatio_le_right_of_eta_le hγh hζ hγr hη hηle
    _ ≤ (stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂ :=
      stockLossRatio_le_left_of_zeta_le hγh (hη.trans_le hηle) hγr hζ₁ hζle

/-- The corner threshold gives existence and uniqueness at every point of the
joint rectangle. -/
theorem existsUnique_stockOwnFixedPoint_of_joint_small
    {γh ζ γr η η₂ ζ₁ β : ℝ}
    (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hη : 0 < η) (hηle : η ≤ η₂)
    (hζ₁ : 0 < ζ₁) (hζle : ζ₁ ≤ ζ) (hβ : 0 ≤ β)
    (hsmall : β *
        ((stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
          stockHoldLoss γh ζ₁ γr η₂) ≤ 4 * Real.log 2) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  have hζ : 0 < ζ := hζ₁.trans_le hζle
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr
  have hsmall' : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η :=
    small_beta_of_stockLossRatio_le hH hβ
      (stockLossRatio_le_joint_corner hγh hγr hη hζ hζ₁ hηle hζle) hsmall
  obtain ⟨x, hx, -, -⟩ := exists_stockOwnFixedPoint hγh hζ hθ hγr hβ
  exact ⟨x, hx, fun y hy =>
    SafeAgents.StockChain.OwnFixedPoint.SmallBeta.stockOwnFixedPoint_unique_of_small_beta
      hγh hθ hγr hβ hsmall' hy hx⟩

/-- Fibre-wise existence and uniqueness for the packaged rectangle map under
the single corner threshold. -/
theorem existsUnique_etaZetaBoxOwnNext (γh γr β : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {η₁ η₂ ζ₁ ζ₂ : ℝ} (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    (hsmall : β *
      ((stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂) ≤ 4 * Real.log 2)
    (p : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂) :
    ∃! y : StockOwnFibre,
      etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁ p y = y := by
  have hη : 0 < (p.1 : ℝ) := lt_of_lt_of_le hη₁ p.1.2.1
  have hζ : 0 < (p.2 : ℝ) := lt_of_lt_of_le hζ₁ p.2.2.1
  obtain ⟨z, hz, hzu⟩ := existsUnique_stockOwnFixedPoint_of_joint_small
    (γh := γh) (ζ := (p.2 : ℝ)) (γr := γr) (η := (p.1 : ℝ))
    (η₂ := η₂) (ζ₁ := ζ₁) (β := β) hγh hγr hη p.1.2.2 hζ₁ p.2.2.1 hβ hsmall
  have hzhalf : 1 / 2 ≤ z :=
    stockOwnFixedPoint_ge_half hγh (div_pos hη hζ) hγr hβ hz
  have hz1 : z ≤ 1 := (stockOwnFixedPoint_bounds hz).2.le
  let y : StockOwnFibre := ⟨z, hzhalf, hz1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh (p.2 : ℝ) γr (p.1 : ℝ) β z = z
    exact hz.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh (p.2 : ℝ) γr (p.1 : ℝ) β y'.1 :=
      (etaZetaBoxOwnNext_eq_self_iff γh γr β hγh hγr hβ hη₁ hζ₁).1 hy'
    simpa only [y] using hzu y'.1 hy''

/-- A continuous fixed-point selection on the whole product parameter space. -/
theorem exists_continuous_etaZetaBoxFixedPointSelection (γh γr β : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {η₁ η₂ ζ₁ ζ₂ : ℝ} (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    (hsmall : β *
      ((stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂) ≤ 4 * Real.log 2) :
    ∃ f : EtaZetaBoxParameter η₁ η₂ ζ₁ ζ₂ → StockOwnFibre, Continuous f ∧
      (∀ p, etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁ p (f p) = f p) ∧
      ∀ p y, etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁ p y = y → y = f p :=
  exists_continuous_fixedPointSelection
    (continuous_etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁)
    (existsUnique_etaZetaBoxOwnNext γh γr β hγh hγr hβ hη₁ hζ₁ hsmall)

/-- The packaged fixed-point graph is connected when both parameter intervals
are nonempty and the corner threshold holds. -/
theorem isConnected_etaZetaBoxFixedPointGraph (γh γr β : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {η₁ η₂ ζ₁ ζ₂ : ℝ} (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    (hηle : η₁ ≤ η₂) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β *
      ((stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂) ≤ 4 * Real.log 2) :
    IsConnected (fixedPointGraph
      (etaZetaBoxOwnNext (η₁ := η₁) (η₂ := η₂) (ζ₁ := ζ₁) (ζ₂ := ζ₂)
        γh γr β hγh hγr hβ hη₁ hζ₁)) := by
  letI : ConnectedSpace (Set.Icc η₁ η₂) :=
    Subtype.connectedSpace (isConnected_Icc hηle)
  letI : ConnectedSpace (Set.Icc ζ₁ ζ₂) :=
    Subtype.connectedSpace (isConnected_Icc hζle)
  exact isConnected_fixedPointGraph
    (continuous_etaZetaBoxOwnNext (η₁ := η₁) (η₂ := η₂) (ζ₁ := ζ₁) (ζ₂ := ζ₂)
      γh γr β hγh hγr hβ hη₁ hζ₁)
    (existsUnique_etaZetaBoxOwnNext (η₁ := η₁) (η₂ := η₂) (ζ₁ := ζ₁) (ζ₂ := ζ₂)
      γh γr β hγh hγr hβ hη₁ hζ₁ hsmall)

/-- Under the joint corner threshold, the ambient rectangle slice is connected
at arbitrary nonnegative strength, with no separate one-parameter argument. -/
theorem isConnected_stockOwnSηζBox_of_small
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    (hηle : η₁ ≤ η₂) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β *
      ((stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂) ≤ 4 * Real.log 2) :
    IsConnected (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) := by
  rw [← image_fixedPointGraph_etaZetaBoxOwnNext β γh γr η₁ η₂ ζ₁ ζ₂
    hγh hγr hβ hη₁ hζ₁]
  exact (isConnected_etaZetaBoxFixedPointGraph γh γr β hγh hγr hβ hη₁ hζ₁
    hηle hζle hsmall).image _ continuous_etaZetaBoxInclusion.continuousOn

/-- Every component of a small-strength rectangle slice is the whole slice. -/
theorem connectedComponentIn_stockOwnSηζBox_of_small
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    (hηle : η₁ ≤ η₂) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β *
      ((stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂) ≤ 4 * Real.log 2)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) :
    connectedComponentIn (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q =
      stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ :=
  (isConnected_stockOwnSηζBox_of_small β γh γr η₁ η₂ ζ₁ ζ₂
    hγh hγr hβ hη₁ hζ₁ hηle hζle hsmall).2.connectedComponentIn hq

/-- The component projection onto the joint parameter rectangle is surjective
under the corner threshold. -/
theorem fst_connectedComponentIn_stockOwnSηζBox_of_small
    (β γh γr η₁ η₂ ζ₁ ζ₂ : ℝ)
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hζ₁ : 0 < ζ₁)
    (hηle : η₁ ≤ η₂) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β *
      ((stockUseLoss γh ζ₁ γr η₂ - stockHoldLoss γh ζ₁ γr η₂) /
        stockHoldLoss γh ζ₁ γr η₂) ≤ 4 * Real.log 2)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) :
    (fun q : (ℝ × ℝ) × ℝ => q.1) ''
        connectedComponentIn (stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂) q =
      Set.Icc η₁ η₂ ×ˢ Set.Icc ζ₁ ζ₂ := by
  rw [connectedComponentIn_stockOwnSηζBox_of_small β γh γr η₁ η₂ ζ₁ ζ₂
    hγh hγr hβ hη₁ hζ₁ hηle hζle hsmall hq]
  exact fst_stockOwnSηζBox β γh γr η₁ η₂ ζ₁ ζ₂ hγh hγr hβ hη₁ hζ₁

end SmallStrength

end SafeAgents.StockChain.OwnFixedPoint.JointSlice
