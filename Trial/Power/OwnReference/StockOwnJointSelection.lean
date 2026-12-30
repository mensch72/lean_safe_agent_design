import Trial.Power.OwnReference.StockOwnJointSlice

/-!
# Joint unique fixed-point selection for the stock own reference

All five parameters may vary continuously over an arbitrary topological space.
On the physical parameter domain, fibre-wise uniqueness gives a continuous
selection in the compact fibre `[1/2, 1]`.  The ambient fixed-point graph is
connected (respectively path-connected) whenever the parameter space is.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.JointSelection

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.AbstractParameterHomotopy

variable {T : Type*} [TopologicalSpace T]
variable (γh ζ γr η β : T → ℝ)

/-- The own-reference map packaged over an arbitrary parameter space, with all
five parameters supplied by real-valued functions. -/
noncomputable def parameterOwnNext
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t) (t : T) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext (γh t) (ζ t) (γr t) (η t) (β t) (y : ℝ),
    stockOwnNext_ge_half (hβ t)
      (stockHoldAfter_gt_stockUseAfter (hγh t) (div_pos (hη t) (hζ t)) (hγr t)).le
      (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := γh t) (ζ := ζ t) (γr := γr t)
      (η := η t) (β := β t) (x := (y : ℝ))).le⟩

omit [TopologicalSpace T] in
/-- Fixed points of the packaged map are exactly the scalar fixed points. -/
theorem parameterOwnNext_eq_self_iff
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t) {t : T} {y : StockOwnFibre} :
    parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ t y = y ↔
      stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) (y : ℝ) := by
  constructor
  · intro h
    have hval := congrArg (fun z : StockOwnFibre => (z : ℝ)) h
    exact hval.symm
  · intro h
    apply Subtype.ext
    exact h.symm

/-- Joint continuity of the packaged map when all five parameter functions are
continuous and satisfy the physical bounds. -/
theorem continuous_parameterOwnNext
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β) :
    Continuous (fun p : T × StockOwnFibre =>
      parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ p.1 p.2) := by
  apply Continuous.subtype_mk
  have hγhp : Continuous (fun p : T × StockOwnFibre => γh p.1) :=
    hγhc.comp continuous_fst
  have hζp : Continuous (fun p : T × StockOwnFibre => ζ p.1) :=
    hζc.comp continuous_fst
  have hγrp : Continuous (fun p : T × StockOwnFibre => γr p.1) :=
    hγrc.comp continuous_fst
  have hηp : Continuous (fun p : T × StockOwnFibre => η p.1) :=
    hηc.comp continuous_fst
  have hβp : Continuous (fun p : T × StockOwnFibre => β p.1) :=
    hβc.comp continuous_fst
  have hxp : Continuous (fun p : T × StockOwnFibre => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have htuple : Continuous (fun p : T × StockOwnFibre =>
      (γh p.1, ζ p.1, γr p.1, η p.1, β p.1, (p.2 : ℝ))) :=
    hγhp.prodMk (hζp.prodMk (hγrp.prodMk (hηp.prodMk (hβp.prodMk hxp))))
  have hmem : ∀ p : T × StockOwnFibre,
      (γh p.1, ζ p.1, γr p.1, η p.1, β p.1, (p.2 : ℝ)) ∈
        stockOwnJointDomain := by
    intro p
    refine ⟨hγh p.1, hζ p.1, hγr p.1, hη p.1, ?_⟩
    exact ⟨by linarith [p.2.property.1], p.2.property.2⟩
  have hcomp := continuous_stockOwnJointNext_comp htuple hmem
  simpa only [Function.comp_def, stockOwnJointNext, parameterOwnNext] using hcomp

/-- The ambient fixed-point graph over an arbitrary parameter space. -/
def parameterFixedPointSet : Set (T × ℝ) :=
  {p | stockOwnFixedPoint (γh p.1) (ζ p.1) (γr p.1) (η p.1) (β p.1) p.2}

omit [TopologicalSpace T] in
/-- The ambient graph is the image of the packaged subtype graph. -/
theorem image_fixedPointGraph_parameterOwnNext
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t) :
    (fun p : T × StockOwnFibre => (p.1, (p.2 : ℝ))) ''
        fixedPointGraph (parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ) =
      parameterFixedPointSet γh ζ γr η β := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨t, y⟩
    exact (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).1 hp
  · intro hq
    rcases q with ⟨t, x⟩
    change stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x at hq
    have hθ : 0 < η t / ζ t := div_pos (hη t) (hζ t)
    have hxhalf : 1 / 2 ≤ x :=
      stockOwnFixedPoint_ge_half (hγh t) hθ (hγr t) (hβ t) hq
    have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hq).2.le
    let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
    refine ⟨(t, y), ?_, rfl⟩
    exact (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).2 hq

omit [TopologicalSpace T] in
/-- Scalar existence and uniqueness in every fibre give the same statement for
the packaged map on `[1/2,1]`. -/
theorem existsUnique_parameterOwnNext_of_scalar
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hunique : ∀ t, ∃! x : ℝ,
      stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x) (t : T) :
    ∃! y : StockOwnFibre,
      parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ t y = y := by
  obtain ⟨x, hx, hxu⟩ := hunique t
  have hθ : 0 < η t / ζ t := div_pos (hη t) (hζ t)
  have hxhalf : 1 / 2 ≤ x :=
    stockOwnFixedPoint_ge_half (hγh t) hθ (hγr t) (hβ t) hx
  have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hx).2.le
  let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
  refine ⟨y, (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).2 hx, ?_⟩
  intro z hz
  apply Subtype.ext
  have hzfix : stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) (z : ℝ) :=
    (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).1 hz
  simpa only [y] using hxu (z : ℝ) hzfix

/-- A continuous real-valued selection of the unique fixed point, jointly in
all five parameters. -/
theorem exists_continuous_parameterFixedPointSelection
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hunique : ∀ t, ∃! x : ℝ,
      stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x) :
    ∃ f : T → StockOwnFibre, Continuous f ∧
      (∀ t, stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) (f t : ℝ)) ∧
      ∀ t x, stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x →
        x = (f t : ℝ) := by
  obtain ⟨f, hf, hfix, hfu⟩ := exists_continuous_fixedPointSelection
    (F := parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ)
    (continuous_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ
      hγhc hζc hγrc hηc hβc)
    (existsUnique_parameterOwnNext_of_scalar γh ζ γr η β hγh hζ hγr hη hβ hunique)
  refine ⟨f, hf, ?_, ?_⟩
  · intro t
    exact (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).1 (hfix t)
  · intro t x hx
    have hθ : 0 < η t / ζ t := div_pos (hη t) (hζ t)
    have hxhalf : 1 / 2 ≤ x :=
      stockOwnFixedPoint_ge_half (hγh t) hθ (hγr t) (hβ t) hx
    have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hx).2.le
    let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
    have hy : parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ t y = y :=
      (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).2 hx
    simpa only [y] using congrArg (fun z : StockOwnFibre => (z : ℝ)) (hfu t y hy)

/-- Fibre-wise uniqueness makes the packaged graph connected over a connected
parameter space. -/
theorem isConnected_parameterFixedPointGraph [ConnectedSpace T]
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hunique : ∀ t, ∃! x : ℝ,
      stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x) :
    IsConnected (fixedPointGraph
      (parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ)) :=
  isConnected_fixedPointGraph
    (continuous_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ
      hγhc hζc hγrc hηc hβc)
    (existsUnique_parameterOwnNext_of_scalar γh ζ γr η β hγh hζ hγr hη hβ hunique)

/-- The path-connected analogue for the packaged graph. -/
theorem isPathConnected_parameterFixedPointGraph [PathConnectedSpace T]
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hunique : ∀ t, ∃! x : ℝ,
      stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x) :
    IsPathConnected (fixedPointGraph
      (parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ)) :=
  isPathConnected_fixedPointGraph
    (continuous_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ
      hγhc hζc hγrc hηc hβc)
    (existsUnique_parameterOwnNext_of_scalar γh ζ γr η β hγh hζ hγr hη hβ hunique)

/-- The ambient fixed-point graph is connected over a connected parameter space
whenever every parameter fibre has a unique scalar fixed point. -/
theorem isConnected_parameterFixedPointSet [ConnectedSpace T]
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hunique : ∀ t, ∃! x : ℝ,
      stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x) :
    IsConnected (parameterFixedPointSet γh ζ γr η β) := by
  have hincl : Continuous (fun p : T × StockOwnFibre => (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  rw [← image_fixedPointGraph_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ]
  exact (isConnected_parameterFixedPointGraph γh ζ γr η β hγh hζ hγr hη hβ
    hγhc hζc hγrc hηc hβc hunique).image _ hincl.continuousOn

/-- The ambient fixed-point graph is path-connected over a path-connected
parameter space whenever every parameter fibre has a unique scalar fixed point. -/
theorem isPathConnected_parameterFixedPointSet [PathConnectedSpace T]
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hunique : ∀ t, ∃! x : ℝ,
      stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x) :
    IsPathConnected (parameterFixedPointSet γh ζ γr η β) := by
  have hincl : Continuous (fun p : T × StockOwnFibre => (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  rw [← image_fixedPointGraph_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ]
  exact (isPathConnected_parameterFixedPointGraph γh ζ γr η β hγh hζ hγr hη hβ
    hγhc hζc hγrc hηc hβc hunique).image hincl

/-- The universal small-strength bound used by the own-reference uniqueness
theorem, packaged as a predicate on one parameter fibre. -/
def stockOwnSmallStrength (γh ζ γr η β : ℝ) : Prop :=
  β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
    4 * Real.log 2 * stockHoldLoss γh ζ γr η

omit [TopologicalSpace T] in
/-- The pointwise small-strength bound gives scalar existence and uniqueness in
every parameter fibre. -/
theorem existsUnique_parameterFixedPoint_of_small
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hsmall : ∀ t, stockOwnSmallStrength (γh t) (ζ t) (γr t) (η t) (β t)) (t : T) :
    ∃! x : ℝ, stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x := by
  unfold stockOwnSmallStrength at hsmall
  exact SafeAgents.StockChain.OwnFixedPoint.SmallBeta.existsUnique_stockOwnFixedPoint_of_small_beta
    (γh := γh t) (ζ := ζ t) (γr := γr t) (η := η t) (β := β t)
    (hγh t) (hζ t) (div_pos (hη t) (hζ t)) (hγr t) (hβ t) (hsmall t)

/-- Under the pointwise small-strength bound, the unique fixed point depends
continuously on all five parameters jointly. -/
theorem exists_continuous_parameterFixedPointSelection_of_small
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hsmall : ∀ t, stockOwnSmallStrength (γh t) (ζ t) (γr t) (η t) (β t)) :
    ∃ f : T → StockOwnFibre, Continuous f ∧
      (∀ t, stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) (f t : ℝ)) ∧
      ∀ t x, stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x →
        x = (f t : ℝ) :=
  exists_continuous_parameterFixedPointSelection γh ζ γr η β hγh hζ hγr hη hβ
    hγhc hζc hγrc hηc hβc
    (existsUnique_parameterFixedPoint_of_small γh ζ γr η β hγh hζ hγr hη hβ hsmall)

/-- Under the pointwise small-strength bound, the ambient fixed-point graph is
connected over every connected parameter space. -/
theorem isConnected_parameterFixedPointSet_of_small [ConnectedSpace T]
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hsmall : ∀ t, stockOwnSmallStrength (γh t) (ζ t) (γr t) (η t) (β t)) :
    IsConnected (parameterFixedPointSet γh ζ γr η β) :=
  isConnected_parameterFixedPointSet γh ζ γr η β hγh hζ hγr hη hβ
    hγhc hζc hγrc hηc hβc
    (existsUnique_parameterFixedPoint_of_small γh ζ γr η β hγh hζ hγr hη hβ hsmall)

/-- Under the pointwise small-strength bound, the ambient fixed-point graph is
path-connected over every path-connected parameter space. -/
theorem isPathConnected_parameterFixedPointSet_of_small [PathConnectedSpace T]
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β)
    (hsmall : ∀ t, stockOwnSmallStrength (γh t) (ζ t) (γr t) (η t) (β t)) :
    IsPathConnected (parameterFixedPointSet γh ζ γr η β) :=
  isPathConnected_parameterFixedPointSet γh ζ γr η β hγh hζ hγr hη hβ
    hγhc hζc hγrc hηc hβc
    (existsUnique_parameterFixedPoint_of_small γh ζ γr η β hγh hζ hγr hη hβ hsmall)

end SafeAgents.StockChain.OwnFixedPoint.JointSelection
