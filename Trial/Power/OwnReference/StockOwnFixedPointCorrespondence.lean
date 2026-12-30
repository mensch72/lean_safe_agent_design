import Trial.Power.OwnReference.StockOwnJointSelection

/-!
# Compact fibres and upper hemicontinuity of fixed-point correspondences

The fixed-point graph of a jointly continuous family is closed.  When the
fibre is compact, its vertical sections are compact and the resulting
set-valued fixed-point correspondence is upper hemicontinuous.  No compactness
of the parameter space and no uniqueness of fixed points are needed.
-/

namespace SafeAgents.AbstractParameterHomotopy

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fixed points in one parameter fibre. -/
def fixedPointFibre (F : X → Y → Y) (x : X) : Set Y :=
  {y | F x y = y}

/-- A vertical section of the fixed-point graph is closed. -/
theorem isClosed_fixedPointFibre [T2Space Y] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2)) (x : X) :
    IsClosed (fixedPointFibre F x) := by
  have h := (isClosed_fixedPointGraph hF).preimage
    (continuous_const.prodMk continuous_id : Continuous (fun y : Y => (x, y)))
  convert h using 1
  ext y
  simp [fixedPointFibre, fixedPointGraph]

/-- Every fixed-point fibre is compact when the ambient fibre is compact. -/
theorem isCompact_fixedPointFibre [CompactSpace Y] [T2Space Y] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2)) (x : X) :
    IsCompact (fixedPointFibre F x) :=
  (isClosed_fixedPointFibre hF x).isCompact

/-- The fixed-point correspondence is upper hemicontinuous for a compact
fibre.  This is the set-valued form of the closed-graph argument; unlike the
usual continuous-selection theorem, it allows multiple fixed points. -/
theorem upperHemicontinuous_fixedPointFibre [CompactSpace Y] [T2Space Y]
    {F : X → Y → Y} (hF : Continuous (fun p : X × Y => F p.1 p.2)) :
    UpperHemicontinuous (fixedPointFibre F) := by
  classical
  rw [upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl]
  intro u hu
  have hclosed : IsClosed (Prod.fst '' (fixedPointGraph F ∩ (univ ×ˢ u))) :=
    isClosedMap_fst_of_compactSpace _
      ((isClosed_fixedPointGraph hF).inter (isClosed_univ.prod hu))
  have heq : (fixedPointFibre F ⁻¹' Iic uᶜ)ᶜ =
      Prod.fst '' (fixedPointGraph F ∩ (univ ×ˢ u)) := by
    ext x
    constructor
    · intro hx
      change ¬fixedPointFibre F x ⊆ uᶜ at hx
      by_contra hno
      apply hx
      intro y hy
      by_contra hyu
      apply hno
      have hyu' : y ∈ u := by simpa only [mem_compl_iff, not_not] using hyu
      exact ⟨(x, y), ⟨hy, mem_univ _, hyu'⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases p with ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_univ, true_and, fixedPointGraph,
        mem_ofPred_eq] at hp
      change ¬fixedPointFibre F x ⊆ uᶜ
      intro hsub
      exact (hsub hp.1) hp.2
  rw [heq]
  exact hclosed

/-- Upper hemicontinuity is preserved by taking images under a continuous map. -/
theorem upperHemicontinuous_image {Z : Type*} [TopologicalSpace Z]
    {f : X → Set Y} {e : Y → Z} (hf : UpperHemicontinuous f)
    (he : Continuous e) :
    UpperHemicontinuous (fun x => e '' f x) := by
  rw [upperHemicontinuous_iff_forall_isOpen] at hf ⊢
  intro x u hu hxe
  have hpre : f x ⊆ e ⁻¹' u := by
    intro y hy
    exact hxe ⟨y, hy, rfl⟩
  filter_upwards [hf x (e ⁻¹' u) (hu.preimage he) hpre] with x' hx'
  rintro z ⟨y, hy, rfl⟩
  exact hx' hy

end SafeAgents.AbstractParameterHomotopy

/-! ## The stock own-reference family

The packaged map on `StockOwnFibre` inherits all of the general results.  The
raw real fibre is the image of the packaged fibre under the subtype coercion,
so the same conclusions apply to `stockOwnFixedPoint` itself.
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

/-- The raw real fixed-point fibre at a parameter. -/
def parameterFixedPointFibre (t : T) : Set ℝ :=
  {x | stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x}

/-- Every packaged stock fixed-point fibre is compact. -/
theorem isCompact_parameterOwnNextFixedPointFibre
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β) (t : T) :
    IsCompact (fixedPointFibre
      (parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ) t) :=
  isCompact_fixedPointFibre
    (continuous_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ
      hγhc hζc hγrc hηc hβc) t

/-- The packaged stock fixed-point correspondence is upper hemicontinuous,
including at parameters with several fixed points. -/
theorem upperHemicontinuous_parameterOwnNextFixedPointFibre
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β) :
    UpperHemicontinuous (fixedPointFibre
      (parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ)) :=
  upperHemicontinuous_fixedPointFibre
    (continuous_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ
      hγhc hζc hγrc hηc hβc)

omit [TopologicalSpace T] in
/-- Every raw stock fixed-point fibre is nonempty on the physical domain. -/
theorem nonempty_parameterFixedPointFibre
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t) (t : T) :
    (parameterFixedPointFibre γh ζ γr η β t).Nonempty := by
  obtain ⟨x, hx, -, -⟩ := exists_stockOwnFixedPoint (hγh t) (hζ t)
    (div_pos (hη t) (hζ t)) (hγr t) (hβ t)
  exact ⟨x, hx⟩

omit [TopologicalSpace T] in
/-- The raw real fibre is the image of the packaged fibre. -/
theorem image_fixedPointFibre_parameterOwnNext
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t) (t : T) :
    (fun y : StockOwnFibre => (y : ℝ)) ''
        fixedPointFibre (parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ) t =
      parameterFixedPointFibre γh ζ γr η β t := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) (y : ℝ)
    apply (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).1
    exact hy
  · intro hx
    change stockOwnFixedPoint (γh t) (ζ t) (γr t) (η t) (β t) x at hx
    have hxhalf : 1 / 2 ≤ x := stockOwnFixedPoint_ge_half (hγh t)
      (div_pos (hη t) (hζ t)) (hγr t) (hβ t) hx
    have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hx).2.le
    let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
    refine ⟨y, ?_, rfl⟩
    apply (parameterOwnNext_eq_self_iff γh ζ γr η β hγh hζ hγr hη hβ).2
    exact hx

/-- Every raw real stock fixed-point fibre is compact. -/
theorem isCompact_parameterFixedPointFibre
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β) (t : T) :
    IsCompact (parameterFixedPointFibre γh ζ γr η β t) := by
  rw [← image_fixedPointFibre_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ t]
  exact (isCompact_parameterOwnNextFixedPointFibre γh ζ γr η β hγh hζ hγr hη hβ
    hγhc hζc hγrc hηc hβc t).image continuous_subtype_val

/-- The raw real stock fixed-point correspondence is upper hemicontinuous.
Thus fixed points can disappear or coalesce at a parameter, but they cannot
jump into a previously separated region. -/
theorem upperHemicontinuous_parameterFixedPointFibre
    (hγh : ∀ t, 0 < γh t) (hζ : ∀ t, 0 < ζ t)
    (hγr : ∀ t, 0 ≤ γr t) (hη : ∀ t, 0 < η t)
    (hβ : ∀ t, 0 ≤ β t)
    (hγhc : Continuous γh) (hζc : Continuous ζ) (hγrc : Continuous γr)
    (hηc : Continuous η) (hβc : Continuous β) :
    UpperHemicontinuous (parameterFixedPointFibre γh ζ γr η β) := by
  have hfun : parameterFixedPointFibre γh ζ γr η β =
      (fun t => (fun y : StockOwnFibre => (y : ℝ)) ''
        fixedPointFibre (parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ) t) := by
    funext t
    exact (image_fixedPointFibre_parameterOwnNext γh ζ γr η β hγh hζ hγr hη hβ t).symm
  rw [hfun]
  exact upperHemicontinuous_image
    (upperHemicontinuous_parameterOwnNextFixedPointFibre γh ζ γr η β hγh hζ hγr hη hβ
      hγhc hζc hγrc hηc hβc)
    (continuous_subtype_val : Continuous (fun y : StockOwnFibre => (y : ℝ)))

end SafeAgents.StockChain.OwnFixedPoint.JointSelection
