import Trial.Power.OwnReference.StockOwnEtaZetaSmallStrength
import Trial.Power.OwnReference.StockOwnOrder
import Trial.Power.OwnReference.StockOwnParameterInfrastructure

/-!
# Small-strength fixed-point branches in the human-stock exponent `η`

This file mirrors the γh-slice and γr-slice parameter homotopies for the
parameter `η > 0`.  The own-reference map is jointly continuous in `(η, x)`
because both negative powers are exponentials of affine functions of `η` and
the two bases are positive.  Once the small-strength uniqueness theorem
`existsUnique_stockOwnFixedPoint_of_eta_le` is applied at the right endpoint
`η₂`, the abstract fixed-point selection theorem produces a connected slice
over every interval contained in `(0, η₂]`; in particular the slice over the
compact interval `[η₁, η₂]` (with `0 < η₁`) and over `(0, η₂]`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.EtaSlice

open Set Filter
open scoped Topology

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.AbstractParameterHomotopy

variable {γh ζ γr η η₂ β x y : ℝ}

/-- The positive human-stock exponent domain. -/
abbrev EtaParameter := Set.Ioi (0 : ℝ)

/-- Joint continuity of the first negative power in the human-stock exponent. -/
theorem continuous_eta_rpow_stockStartCount (hγh : 0 < γh) (_hζ : 0 < ζ) :
    Continuous (fun η : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ))) := by
  have hpos : 0 < stockStartCount γh ζ := stockStartCount_pos hγh.le
  have hrewrite : (fun η : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ))) =
      fun η : ℝ => Real.exp (Real.log (stockStartCount γh ζ) * (-(η / ζ))) := by
    ext η
    exact Real.rpow_def_of_pos hpos _
  rw [hrewrite]
  exact Real.continuous_exp.comp (by fun_prop)

/-- Joint continuity of the second negative power in the human-stock exponent. -/
theorem continuous_eta_rpow_two (_hζ : 0 < ζ) :
    Continuous (fun η : ℝ => (2 : ℝ) ^ (-(η / ζ))) := by
  have hrewrite : (fun η : ℝ => (2 : ℝ) ^ (-(η / ζ))) =
      fun η : ℝ => Real.exp (Real.log 2 * (-(η / ζ))) := by
    ext η
    exact Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _
  rw [hrewrite]
  exact Real.continuous_exp.comp (by fun_prop)

/-- Joint continuity of the own-reference map in `η` and the hold probability
on `[1/2, 1]`. -/
theorem continuous_stockOwnNext_eta_unit (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (β : ℝ) :
    Continuous (fun p : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnNext γh ζ γr p.1 β p.2.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hηcont : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 => q.1) p := by
    fun_prop
  have hxcont : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 => q.2.1) p := by
    fun_prop
  have hS : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      (stockStartCount γh ζ) ^ (-(q.1 / ζ))) p := by
    have h := (continuous_eta_rpow_stockStartCount hγh hζ).continuousAt.comp hηcont
    simpa only [Function.comp_def] using h
  have hc : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      (2 : ℝ) ^ (-(q.1 / ζ))) p := by
    have h := (continuous_eta_rpow_two hζ).continuousAt.comp hηcont
    simpa only [Function.comp_def] using h
  have hTail : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldTailLoss γh ζ γr q.1) p := by
    unfold stockHoldTailLoss
    exact hS.add (continuousAt_const.mul hc)
  have hH : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldLoss γh ζ γr q.1) p := by
    unfold stockHoldLoss
    exact hS.add (continuousAt_const.mul hTail)
  have hU : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseLoss γh ζ γr q.1) p := by
    unfold stockUseLoss stockUseTailLoss
    exact hS.add continuousAt_const
  have hLoss : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnLoss γh ζ γr q.1 q.2.1) p := by
    unfold stockOwnLoss
    exact (hxcont.mul hH).add ((continuousAt_const.sub hxcont).mul hU)
  have hxunit : p.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [p.2.2.1], p.2.2.2⟩
  have hLoss_ne : stockOwnLoss γh ζ γr p.1 p.2.1 ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγh.le hγr hxunit).ne'
  have href : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnRef γh ζ γr q.1 q.2.1) p := by
    unfold stockOwnRef
    exact (hLoss.logb hLoss_ne).neg
  have hTail_ne : stockHoldTailLoss γh ζ γr p.1 ≠ 0 :=
    (stockHoldTailLoss_pos hγh.le hγr).ne'
  have hHoldAfter : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldAfter γh ζ γr q.1) p := by
    unfold stockHoldAfter
    exact (hTail.logb hTail_ne).neg
  have hUseAfter : ContinuousAt (fun _ : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseAfter γr) p := continuousAt_const
  have hscoreH : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef γh ζ γr q.1 q.2.1)
        (stockHoldAfter γh ζ γr q.1)) p := by
    have hsub : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef γh ζ γr q.1 q.2.1 - stockHoldAfter γh ζ γr q.1) p :=
      href.sub hHoldAfter
    have hmax : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef γh ζ γr q.1 q.2.1 - stockHoldAfter γh ζ γr q.1)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  have hscoreU : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef γh ζ γr q.1 q.2.1)
        (stockUseAfter γr)) p := by
    have hsub : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef γh ζ γr q.1 q.2.1 - stockUseAfter γr) p :=
      href.sub hUseAfter
    have hmax : ContinuousAt (fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef γh ζ γr q.1 q.2.1 - stockUseAfter γr)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  unfold stockOwnNext
  exact hscoreH.rexp.div (hscoreH.rexp.add hscoreU.rexp) (by positivity)

/-- Joint continuity of the own-reference map on `η > 0` and the fibre
`[1/2, 1]`. -/
theorem continuous_stockOwnNext_eta_ioi (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (β : ℝ) :
    Continuous (fun p : EtaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnNext γh ζ γr (p.1 : ℝ) β p.2.1) := by
  have hmap : Continuous (fun p : EtaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hcomp := Continuous.comp
    (g := fun q : ℝ × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnNext γh ζ γr q.1 β q.2.1)
    (f := fun p : EtaParameter × Set.Icc (1 / 2 : ℝ) 1 => ((p.1 : ℝ), p.2))
    (continuous_stockOwnNext_eta_unit (γh := γh) (ζ := ζ) (γr := γr) (β := β)
      hγh hζ hγr) hmap
  simpa only [Function.comp_def] using hcomp

/-- The own-reference map as a self-map of `[1/2, 1]`, parameterized by
positive `η`. -/
noncomputable def etaOwnNext {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (η : EtaParameter) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh ζ γr (η : ℝ) β (y : ℝ),
    stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh (div_pos η.2 hζ) hγr).le (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr)
      (η := (η : ℝ)) (β := β) (y : ℝ)).le⟩

/-- Fixed points of the subtype-valued map are exactly the scalar fixed
points. -/
theorem etaOwnNext_eq_self_iff {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {η : EtaParameter} {y : StockOwnFibre} :
    etaOwnNext hγh hζ hγr hβ η y = y ↔
      stockOwnFixedPoint γh ζ γr (η : ℝ) β (y : ℝ) := by
  constructor
  · intro h
    have hval := congrArg (fun z : StockOwnFibre => (z : ℝ)) h
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    unfold stockOwnFixedPoint at h
    apply Subtype.ext
    exact h.symm

/-- Joint continuity of the subtype-valued own-reference map in `η > 0`. -/
theorem continuous_etaOwnNext {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    Continuous (fun p : EtaParameter × StockOwnFibre =>
      etaOwnNext hγh hζ hγr hβ p.1 p.2) := by
  apply Continuous.subtype_mk
  exact continuous_stockOwnNext_eta_ioi hγh hζ hγr β

/-- The own-reference map as a self-map of `[1/2, 1]` over an arbitrary
parameter set `s ⊆ (0, ∞)`. -/
noncomputable def etaOwnNextOn {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (η : s) (y : StockOwnFibre) : StockOwnFibre :=
  etaOwnNext hγh hζ hγr hβ ⟨η.1, hs η.1 η.2⟩ y

/-- Fixed points of the restricted subtype map. -/
theorem etaOwnNextOn_eq_self_iff {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) {η : s} {y : StockOwnFibre} :
    etaOwnNextOn hγh hζ hγr hβ hs η y = y ↔
      stockOwnFixedPoint γh ζ γr η.1 β y.1 := by
  simpa only [etaOwnNextOn] using
    (etaOwnNext_eq_self_iff (γh := γh) (ζ := ζ) (γr := γr) (β := β)
      hγh hζ hγr hβ (η := (⟨η.1, hs η.1 η.2⟩ : EtaParameter)) (y := y))

/-- Joint continuity of the restricted subtype-valued map. -/
theorem continuous_etaOwnNextOn {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    Continuous (fun p : s × StockOwnFibre =>
      etaOwnNextOn hγh hζ hγr hβ hs p.1 p.2) := by
  have hmap : Continuous (fun p : s × StockOwnFibre =>
      ((⟨(p.1 : ℝ), hs p.1.1 p.1.2⟩ : EtaParameter), p.2)) := by
    refine Continuous.prodMk ?_ continuous_snd
    exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
      (fun p => hs p.1.1 p.1.2)
  have hcont := (continuous_etaOwnNext (γh := γh) (ζ := ζ) (γr := γr)
    (β := β) hγh hζ hγr hβ).comp hmap
  simpa only [Function.comp_def, etaOwnNextOn] using hcont

/-- Fibre-wise existence and uniqueness for the subtype-valued map under the
small-strength threshold evaluated at the right endpoint `η₂`. -/
theorem existsUnique_etaOwnNextOn {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hsle : ∀ a ∈ s, a ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    (η : s) :
    ∃! y : StockOwnFibre, etaOwnNextOn hγh hζ hγr hβ hs η y = y := by
  obtain ⟨z, hz, hzu⟩ := existsUnique_stockOwnFixedPoint_of_eta_le
    (γh := γh) (ζ := ζ) (γr := γr) (η := η.1) (η₂ := η₂) (β := β)
    hγh hζ hγr (hs η.1 η.2) (hsle η.1 η.2) hβ hsmall
  have hzhalf : 1 / 2 ≤ z :=
    stockOwnFixedPoint_ge_half hγh (div_pos (hs η.1 η.2) hζ) hγr hβ hz
  have hz1 : z ≤ 1 := (stockOwnFixedPoint_bounds hz).2.le
  let y : StockOwnFibre := ⟨z, hzhalf, hz1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh ζ γr η.1 β z = z
    exact hz.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh ζ γr η.1 β y'.1 :=
      (etaOwnNextOn_eq_self_iff hγh hζ hγr hβ hs).1 hy'
    simpa only [y] using hzu y'.1 hy''

/-- Fibre-wise existence and uniqueness for the subtype-valued map on
`η > 0` below a fixed threshold endpoint `η₂`. -/
theorem existsUnique_etaOwnNext {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    (η : EtaParameter) (hηle : (η : ℝ) ≤ η₂) :
    ∃! y : StockOwnFibre, etaOwnNext hγh hζ hγr hβ η y = y := by
  obtain ⟨z, hz, hzu⟩ := existsUnique_stockOwnFixedPoint_of_eta_le
    (γh := γh) (ζ := ζ) (γr := γr) (η := η.1) (η₂ := η₂) (β := β)
    hγh hζ hγr η.2 hηle hβ hsmall
  have hzhalf : 1 / 2 ≤ z :=
    stockOwnFixedPoint_ge_half hγh (div_pos η.2 hζ) hγr hβ hz
  have hz1 : z ≤ 1 := (stockOwnFixedPoint_bounds hz).2.le
  let y : StockOwnFibre := ⟨z, hzhalf, hz1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh ζ γr η.1 β z = z
    exact hz.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh ζ γr η.1 β y'.1 :=
      (etaOwnNext_eq_self_iff hγh hζ hγr hβ).1 hy'
    simpa only [y] using hzu y'.1 hy''

/-- The restricted subtype fixed-point graph is connected whenever the
parameter set is connected. -/
theorem isConnected_eta_fixedPointGraphOn {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsle : ∀ a ∈ s, a ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2) :
    IsConnected (fixedPointGraph (etaOwnNextOn hγh hζ hγr hβ hs)) := by
  letI : ConnectedSpace s := Subtype.connectedSpace hconn
  exact isConnected_fixedPointGraph
    (continuous_etaOwnNextOn hγh hζ hγr hβ hs)
    (existsUnique_etaOwnNextOn hγh hζ hγr hβ hs hsle hsmall)

/-- The restricted subtype fixed-point graph projects onto the whole
parameter set (without any uniqueness assumption). -/
theorem fst_eta_fixedPointGraphOn {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    Prod.fst '' fixedPointGraph (etaOwnNextOn hγh hζ hγr hβ hs) = univ := by
  ext η
  constructor
  · intro h
    exact mem_univ _
  · intro _
    obtain ⟨z, hz, hzhalf, hz1⟩ :=
      exists_stockOwnFixedPoint hγh hζ (div_pos (hs (η : ℝ) η.2) hζ) hγr hβ
    let y : StockOwnFibre := ⟨z, hzhalf, hz1.le⟩
    refine ⟨(η, y), ?_, rfl⟩
    change etaOwnNextOn hγh hζ hγr hβ hs η y = y
    exact (etaOwnNextOn_eq_self_iff hγh hζ hγr hβ hs).2 hz

/-- Continuous unique-fixed-point selection on any connected parameter set
`s ⊆ (0, ∞)` under the small-strength threshold. -/
theorem exists_continuous_eta_fixedPointSelectionOn {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a)
    (hsle : ∀ a ∈ s, a ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2) :
    ∃ f : s → StockOwnFibre, Continuous f ∧
      (∀ η, etaOwnNextOn hγh hζ hγr hβ hs η (f η) = f η) ∧
      ∀ η y, etaOwnNextOn hγh hζ hγr hβ hs η y = y → y = f η := by
  exact exists_continuous_fixedPointSelection
    (continuous_etaOwnNextOn hγh hζ hγr hβ hs)
    (existsUnique_etaOwnNextOn hγh hζ hγr hβ hs hsle hsmall)

/-- The ambient `(η, x)` fixed-point slice over an arbitrary parameter set
`s ⊆ (0, ∞)`. -/
noncomputable def stockOwnSηOn (s : Set ℝ) (β γh ζ γr : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ s ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh ζ γr p.1 β p.2}

/-- The subtype-to-ambient coercion from `s × [1/2,1]` to the plane. -/
theorem continuous_stockOwnFibre_pair (s : Set ℝ) :
    Continuous (fun p : s × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The ambient slice is exactly the image of the subtype fixed-point graph. -/
theorem stockOwnSηOn_eq_image_fixedPointGraph {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    stockOwnSηOn s β γh ζ γr =
      (fun p : s × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (etaOwnNextOn hγh hζ hγr hβ hs) := by
  ext q
  constructor
  · rintro ⟨hqs, hqy, hqfix⟩
    let η' : s := ⟨q.1, hqs⟩
    let y : StockOwnFibre := ⟨q.2, hqy⟩
    refine ⟨(η', y), ?_, rfl⟩
    change etaOwnNextOn hγh hζ hγr hβ hs η' y = y
    exact (etaOwnNextOn_eq_self_iff hγh hζ hγr hβ hs).2 hqfix
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨η', y⟩
    change etaOwnNextOn hγh hζ hγr hβ hs η' y = y at hp
    exact ⟨η'.2, y.2, (etaOwnNextOn_eq_self_iff hγh hζ hγr hβ hs).1 hp⟩

/-- Under the small-strength threshold at `η₂`, the ambient slice over a
connected parameter set `s ⊆ (0, η₂]` is connected. -/
theorem isConnected_stockOwnSηOn {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsle : ∀ a ∈ s, a ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2) :
    IsConnected (stockOwnSηOn s β γh ζ γr) := by
  rw [stockOwnSηOn_eq_image_fixedPointGraph hγh hζ hγr hβ hs]
  exact (isConnected_eta_fixedPointGraphOn hγh hζ hγr hβ hs hconn hsle hsmall).image _
    (continuous_stockOwnFibre_pair s).continuousOn

/-- The ambient slice over `s` projects onto `s` (without uniqueness). -/
theorem fst_stockOwnSηOn {γh ζ γr β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    Prod.fst '' stockOwnSηOn s β γh ζ γr = s := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · intro a ha
    obtain ⟨z, hz, hzhalf, hz1⟩ :=
      exists_stockOwnFixedPoint hγh hζ (div_pos (hs a ha) hζ) hγr hβ
    exact ⟨(a, z), ⟨ha, ⟨hzhalf, hz1.le⟩, hz⟩, rfl⟩

/-- Every component of the ambient slice over `s` is the whole slice. -/
theorem connectedComponentIn_stockOwnSηOn {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsle : ∀ a ∈ s, a ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSηOn s β γh ζ γr) :
    connectedComponentIn (stockOwnSηOn s β γh ζ γr) p =
      stockOwnSηOn s β γh ζ γr :=
  (isConnected_stockOwnSηOn hγh hζ hγr hβ hs hconn hsle hsmall).2.connectedComponentIn hp

/-- Every component of the ambient slice over `s` projects onto `s`. -/
theorem fst_connectedComponentIn_stockOwnSηOn {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsle : ∀ a ∈ s, a ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSηOn s β γh ζ γr) :
    Prod.fst '' connectedComponentIn (stockOwnSηOn s β γh ζ γr) p = s := by
  rw [connectedComponentIn_stockOwnSηOn hγh hζ hγr hβ hs hconn hsle hsmall hp]
  exact fst_stockOwnSηOn hγh hζ hγr hβ hs

/-! ## The compact interval `[η₁, η₂]` and the half-open interval `(0, η₂]` -/

/-- The ambient `(η, x)` fixed-point slice over the compact interval
`[η₁, η₂]`. -/
noncomputable def stockOwnSη (β γh ζ γr η₁ η₂ : ℝ) : Set (ℝ × ℝ) :=
  stockOwnSηOn (Set.Icc η₁ η₂) β γh ζ γr

/-- The ambient `(η, x)` fixed-point slice over `(0, η₂]`. -/
noncomputable def stockOwnSηIoc (β γh ζ γr η₂ : ℝ) : Set (ℝ × ℝ) :=
  stockOwnSηOn (Set.Ioc 0 η₂) β γh ζ γr

/-- The compact-interval slice is connected under the small-strength
threshold at the right endpoint `η₂`. -/
theorem isConnected_stockOwnSη {γh ζ γr η₁ η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hηle : η₁ ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2) :
    IsConnected (stockOwnSη β γh ζ γr η₁ η₂) := by
  unfold stockOwnSη
  exact isConnected_stockOwnSηOn hγh hζ hγr hβ
    (fun a ha => lt_of_lt_of_le hη₁ ha.1) (isConnected_Icc hηle)
    (fun a ha => ha.2) hsmall

/-- The compact-interval slice projects onto the whole interval `[η₁, η₂]`. -/
theorem fst_stockOwnSη {γh ζ γr η₁ η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) :
    Prod.fst '' stockOwnSη β γh ζ γr η₁ η₂ = Set.Icc η₁ η₂ := by
  unfold stockOwnSη
  exact fst_stockOwnSηOn hγh hζ hγr hβ (fun a ha => lt_of_lt_of_le hη₁ ha.1)

/-- Every component of the compact-interval slice is the whole slice. -/
theorem connectedComponentIn_stockOwnSη {γh ζ γr η₁ η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hηle : η₁ ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSη β γh ζ γr η₁ η₂) :
    connectedComponentIn (stockOwnSη β γh ζ γr η₁ η₂) p =
      stockOwnSη β γh ζ γr η₁ η₂ :=
  (isConnected_stockOwnSη hγh hζ hγr hβ hη₁ hηle hsmall).2.connectedComponentIn hp

/-- Every component of the compact-interval slice projects onto `[η₁, η₂]`. -/
theorem fst_connectedComponentIn_stockOwnSη {γh ζ γr η₁ η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hηle : η₁ ≤ η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSη β γh ζ γr η₁ η₂) :
    Prod.fst '' connectedComponentIn (stockOwnSη β γh ζ γr η₁ η₂) p =
      Set.Icc η₁ η₂ := by
  rw [connectedComponentIn_stockOwnSη hγh hζ hγr hβ hη₁ hηle hsmall hp]
  exact fst_stockOwnSη hγh hζ hγr hβ hη₁

/-- The half-open slice `(0, η₂]` is connected under the small-strength
threshold at `η₂`. -/
theorem isConnected_stockOwnSηIoc {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₂ : 0 < η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2) :
    IsConnected (stockOwnSηIoc β γh ζ γr η₂) := by
  unfold stockOwnSηIoc
  exact isConnected_stockOwnSηOn hγh hζ hγr hβ
    (fun a ha => ha.1) (isConnected_Ioc hη₂) (fun a ha => ha.2) hsmall

/-- The half-open slice projects onto `(0, η₂]`. -/
theorem fst_stockOwnSηIoc {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    Prod.fst '' stockOwnSηIoc β γh ζ γr η₂ = Set.Ioc 0 η₂ := by
  unfold stockOwnSηIoc
  exact fst_stockOwnSηOn hγh hζ hγr hβ (fun a ha => ha.1)

/-- Every component of the half-open slice is the whole slice. -/
theorem connectedComponentIn_stockOwnSηIoc {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₂ : 0 < η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSηIoc β γh ζ γr η₂) :
    connectedComponentIn (stockOwnSηIoc β γh ζ γr η₂) p =
      stockOwnSηIoc β γh ζ γr η₂ :=
  (isConnected_stockOwnSηIoc hγh hζ hγr hβ hη₂ hsmall).2.connectedComponentIn hp

/-- Every component of the half-open slice projects onto `(0, η₂]`. -/
theorem fst_connectedComponentIn_stockOwnSηIoc {γh ζ γr η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₂ : 0 < η₂)
    (hsmall : β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSηIoc β γh ζ γr η₂) :
    Prod.fst '' connectedComponentIn (stockOwnSηIoc β γh ζ γr η₂) p =
      Set.Ioc 0 η₂ := by
  rw [connectedComponentIn_stockOwnSηIoc hγh hζ hγr hβ hη₂ hsmall hp]
  exact fst_stockOwnSηIoc hγh hζ hγr hβ

/-! ## Explicit endpoint threshold in the two powers -/

/-- The ratio form and cross-multiplied form of the small-strength threshold
are equivalent at any positive hold loss. -/
theorem eta_small_threshold_ratio_iff {γh ζ γr η β : ℝ}
    (hH : 0 < stockHoldLoss γh ζ γr η) :
    β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) ≤ 4 * Real.log 2 ↔
      β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
        4 * Real.log 2 * stockHoldLoss γh ζ γr η := by
  rw [← mul_div_assoc, div_le_iff₀ hH]

/-- The explicit small-strength threshold at the right endpoint `η₂`, written
with the two negative powers `S = (1 + γh^ζ)^(-η₂/ζ)` and
`c = 2^(-η₂/ζ)`. -/
theorem eta_small_threshold_explicit_at_endpoint {γh ζ γr η₂ β : ℝ}
    (hH : 0 < stockHoldLoss γh ζ γr η₂)
    (hsmall : β * (γr * (1 - (stockStartCount γh ζ) ^ (-(η₂ / ζ))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η₂ / ζ)))) ≤
      4 * Real.log 2 * ((stockStartCount γh ζ) ^ (-(η₂ / ζ)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η₂ / ζ)))) :
    β * ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2 := by
  rw [eta_small_threshold_ratio_iff hH]
  rw [stockUseLoss_sub_stockHoldLoss_eq_powers, stockHoldLoss_eq_powers]
  exact hsmall

/-- Connectedness of the compact-interval `η` slice under the explicit
two-power threshold at `η₂`. -/
theorem isConnected_stockOwnSη_of_explicit_threshold {γh ζ γr η₁ η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη₁ : 0 < η₁) (hηle : η₁ ≤ η₂)
    (hsmall : β * (γr * (1 - (stockStartCount γh ζ) ^ (-(η₂ / ζ))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η₂ / ζ)))) ≤
      4 * Real.log 2 * ((stockStartCount γh ζ) ^ (-(η₂ / ζ)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η₂ / ζ)))) :
    IsConnected (stockOwnSη β γh ζ γr η₁ η₂) := by
  have hH : 0 < stockHoldLoss γh ζ γr η₂ := stockHoldLoss_pos hγh.le hγr
  exact isConnected_stockOwnSη hγh hζ hγr hβ hη₁ hηle
    (eta_small_threshold_explicit_at_endpoint hH hsmall)

end SafeAgents.StockChain.OwnFixedPoint.EtaSlice
