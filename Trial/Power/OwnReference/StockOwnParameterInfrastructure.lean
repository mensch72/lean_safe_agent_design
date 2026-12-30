import Trial.Power.OwnReference.StockOwnGammaR
import Trial.Power.OwnReference.AbstractFixedPointSelection

/-!
# Infrastructure for parameter homotopies of the stock own-reference map

This file packages the stock map as a self-map of the compact fibre `[1/2, 1]`
over the parameter half-line `γr ≥ 0`.  It proves joint continuity and identifies
the image of the abstract fixed-point graph with the raw real slice.  No
uniqueness estimate is needed for these lemmas.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.AbstractParameterHomotopy
open Set Filter
open scoped Topology

/-- The nonnegative robot-discount parameter half-line. -/
abbrev GammaRParameter := Set.Ici (0 : ℝ)

/-- The compact fibre containing every physically relevant fixed point. -/
noncomputable abbrev StockOwnFibre := Set.Icc (1 / 2 : ℝ) 1

/-- The nonnegative real half-line is connected as a subtype. -/
instance connectedSpace_gammaRParameter : ConnectedSpace GammaRParameter :=
  Subtype.connectedSpace isConnected_Ici

/-- The stock own-reference map as a self-map of `[1/2,1]`, over `γr ≥ 0`. -/
noncomputable def gammaRMap (γh ζ η β : ℝ) (hγh : 0 < γh)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    (γr : GammaRParameter) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh ζ γr η β y,
    stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh hθ γr.property).le y,
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := (γr : ℝ))
      (η := η) (β := β) (y : ℝ)).le⟩

/-- The raw `γr`-slice of the stock own-reference fixed-point set. -/
noncomputable def stockOwnSγr (β γh ζ η : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
    stockOwnFixedPoint γh ζ p.1 η β p.2}

/-- Joint continuity in robot discount and hold probability at any point where
the mixed loss and the two continuation losses are nonzero. -/
theorem continuousAt_stockOwnNext_gammaR_pair {γh ζ η β γr y : ℝ}
    (hloss : stockOwnLoss γh ζ γr η y ≠ 0)
    (hhold : stockHoldTailLoss γh ζ γr η ≠ 0)
    (huse : stockUseTailLoss γr ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => stockOwnNext γh ζ p.1 η β p.2) (γr, y) := by
  have hH : ContinuousAt (fun p : ℝ × ℝ => stockHoldLoss γh ζ p.1 η) (γr, y) := by
    unfold stockHoldLoss stockHoldTailLoss
    fun_prop
  have hU : ContinuousAt (fun p : ℝ × ℝ => stockUseLoss γh ζ p.1 η) (γr, y) := by
    unfold stockUseLoss stockUseTailLoss
    fun_prop
  have hL : ContinuousAt (fun p : ℝ × ℝ => stockOwnLoss γh ζ p.1 η p.2) (γr, y) := by
    unfold stockOwnLoss
    exact (continuousAt_snd.mul hH).add
      ((continuousAt_const.sub continuousAt_snd).mul hU)
  have hr : ContinuousAt (fun p : ℝ × ℝ => stockOwnRef γh ζ p.1 η p.2) (γr, y) := by
    unfold stockOwnRef
    exact (hL.logb (b := 2) hloss).neg
  have hth : ContinuousAt
      (fun p : ℝ × ℝ => stockHoldTailLoss γh ζ p.1 η) (γr, y) := by
    unfold stockHoldTailLoss
    fun_prop
  have hha : ContinuousAt (fun p : ℝ × ℝ => stockHoldAfter γh ζ p.1 η) (γr, y) := by
    unfold stockHoldAfter
    exact (hth.logb (b := 2) hhold).neg
  have htu : ContinuousAt (fun p : ℝ × ℝ => stockUseTailLoss p.1) (γr, y) := by
    unfold stockUseTailLoss
    fun_prop
  have hua : ContinuousAt (fun p : ℝ × ℝ => stockUseAfter p.1) (γr, y) := by
    unfold stockUseAfter
    exact (htu.logb (b := 2) huse).neg
  have hs (ℓ : ℝ × ℝ → ℝ) (hℓ : ContinuousAt ℓ (γr, y)) :
      ContinuousAt (fun p => stockPowerScore β
        (stockOwnRef γh ζ p.1 η p.2) (ℓ p)) (γr, y) := by
    have hsub : ContinuousAt (fun p => stockOwnRef γh ζ p.1 η p.2 - ℓ p) (γr, y) :=
      hr.sub hℓ
    have hmax : ContinuousAt
        (fun p => max 0 (stockOwnRef γh ζ p.1 η p.2 - ℓ p)) (γr, y) :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  have he (ℓ : ℝ × ℝ → ℝ) (hℓ : ContinuousAt ℓ (γr, y)) :
      ContinuousAt (fun p => Real.exp (stockPowerScore β
        (stockOwnRef γh ζ p.1 η p.2) (ℓ p))) (γr, y) := by
    simpa only [Function.comp_def] using
      Real.continuous_exp.continuousAt.comp (hs ℓ hℓ)
  have hsh := he (fun p : ℝ × ℝ => stockHoldAfter γh ζ p.1 η) hha
  have hsu := he (fun p : ℝ × ℝ => stockUseAfter p.1) hua
  unfold stockOwnNext
  exact hsh.div (hsh.add hsu) (by positivity)

/-- The packaged stock map is jointly continuous on `γr ≥ 0` and `[1/2,1]`. -/
theorem continuous_gammaRMap (γh ζ η β : ℝ) (hγh : 0 < γh)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    Continuous (fun p : GammaRParameter × StockOwnFibre =>
      gammaRMap γh ζ η β hγh hθ hβ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine tendsto_subtype_rng.2 ?_
  have hγr : 0 ≤ (p.1 : ℝ) := p.1.property
  have hyunit : (p.2 : ℝ) ∈ Set.Icc 0 1 :=
    ⟨by linarith [p.2.property.1], p.2.property.2⟩
  have hloss : stockOwnLoss γh ζ (p.1 : ℝ) η (p.2 : ℝ) ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγh.le hγr hyunit).ne'
  have hhold : stockHoldTailLoss γh ζ (p.1 : ℝ) η ≠ 0 :=
    (stockHoldTailLoss_pos hγh.le hγr).ne'
  have huse : stockUseTailLoss (p.1 : ℝ) ≠ 0 :=
    (stockUseTailLoss_pos hγr).ne'
  have hout := continuousAt_stockOwnNext_gammaR_pair
    (γh := γh) (ζ := ζ) (η := η) (β := β)
    (γr := (p.1 : ℝ)) (y := (p.2 : ℝ)) hloss hhold huse
  have hin : ContinuousAt (fun q : GammaRParameter × StockOwnFibre =>
      ((q.1 : ℝ), (q.2 : ℝ))) p := by
    fun_prop
  have hc := hout.comp
    (f := fun q : GammaRParameter × StockOwnFibre => ((q.1 : ℝ), (q.2 : ℝ)))
    (x := p) hin
  change ContinuousAt (fun x : GammaRParameter × StockOwnFibre =>
    stockOwnNext γh ζ (x.1 : ℝ) η β (x.2 : ℝ)) p
  simpa only [Function.comp_def] using hc

/-- The raw real slice is exactly the image of the abstract subtype graph under
the continuous inclusion into `ℝ × ℝ`. -/
theorem image_fixedPointGraph_gammaRMap (γh ζ η β : ℝ) (hγh : 0 < γh)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    (fun p : GammaRParameter × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (gammaRMap γh ζ η β hγh hθ hβ) =
      stockOwnSγr β γh ζ η := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change gammaRMap γh ζ η β hγh hθ hβ p.1 p.2 = p.2 at hp
    have hval := congrArg Subtype.val hp
    change stockOwnNext γh ζ (p.1 : ℝ) η β (p.2 : ℝ) = (p.2 : ℝ) at hval
    refine ⟨p.1.property, p.2.property.1, p.2.property.2, ?_⟩
    exact hval.symm
  · intro hq
    rcases q with ⟨γr, y⟩
    change 0 ≤ γr ∧ 1 / 2 ≤ y ∧ y ≤ 1 ∧
      stockOwnFixedPoint γh ζ γr η β y at hq
    rcases hq with ⟨hγr, hyhalf, hy1, hfix⟩
    let γr' : GammaRParameter := ⟨γr, hγr⟩
    let y' : StockOwnFibre := ⟨y, hyhalf, hy1⟩
    refine ⟨(γr', y'), ?_, rfl⟩
    change gammaRMap γh ζ η β hγh hθ hβ γr' y' = y'
    apply Subtype.ext
    change stockOwnNext γh ζ γr η β y = y
    change y = stockOwnNext γh ζ γr η β y at hfix
    exact hfix.symm

/-- Fibre-wise uniqueness gives a continuous real-valued fixed-point selection
on the nonnegative `γr` half-line. -/
theorem exists_continuous_stockOwnFixedPointSelection_gammaR_of_unique
    (γh ζ η β : ℝ) (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    (hunique : ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y) :
    ∃ f : GammaRParameter → ℝ, Continuous f ∧
      (∀ γr : GammaRParameter, 1 / 2 ≤ f γr ∧ f γr ≤ 1 ∧
        stockOwnFixedPoint γh ζ (γr : ℝ) η β (f γr)) ∧
      ∀ (γr : GammaRParameter) (y : ℝ),
        stockOwnFixedPoint γh ζ (γr : ℝ) η β y → y = f γr := by
  obtain ⟨f, hf, hfix, hu⟩ := exists_continuous_fixedPointSelection
    (continuous_gammaRMap γh ζ η β hγh hθ hβ) hunique
  refine ⟨fun γr => (f γr : ℝ), hf.subtype_val, ?_, ?_⟩
  · intro γr
    have hval := congrArg Subtype.val (hfix γr)
    change stockOwnNext γh ζ (γr : ℝ) η β (f γr : ℝ) = (f γr : ℝ) at hval
    exact ⟨(f γr).property.1, (f γr).property.2, hval.symm⟩
  · intro γr y hy
    have hyhalf : 1 / 2 ≤ y :=
      stockOwnFixedPoint_ge_half hγh hθ γr.property hβ hy
    have hy1 : y ≤ 1 := (stockOwnFixedPoint_bounds hy).2.le
    let y' : StockOwnFibre := ⟨y, hyhalf, hy1⟩
    have hy' : gammaRMap γh ζ η β hγh hθ hβ γr y' = y' := by
      apply Subtype.ext
      change stockOwnNext γh ζ (γr : ℝ) η β y = y
      change y = stockOwnNext γh ζ (γr : ℝ) η β y at hy
      exact hy.symm
    have heq := hu γr y' hy'
    simpa only [y'] using congrArg Subtype.val heq

/-- Fibre-wise uniqueness makes the raw `γr`-slice connected. -/
theorem isConnected_stockOwnSγr_of_unique (γh ζ η β : ℝ) (hγh : 0 < γh)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    (hunique : ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y) :
    IsConnected (stockOwnSγr β γh ζ η) := by
  rw [← image_fixedPointGraph_gammaRMap γh ζ η β hγh hθ hβ]
  have hgraph : IsConnected
      (fixedPointGraph (gammaRMap γh ζ η β hγh hθ hβ)) :=
    isConnected_fixedPointGraph
      (continuous_gammaRMap γh ζ η β hγh hθ hβ) hunique
  have hincl : Continuous (fun p : GammaRParameter × StockOwnFibre =>
      ((p.1 : ℝ), (p.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact hgraph.image _ hincl.continuousOn

/-- Every nonnegative robot discount occurs in the raw slice, without any
uniqueness or small-strength assumption. -/
theorem fst_stockOwnSγr (γh ζ η β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    Prod.fst '' stockOwnSγr β γh ζ η = Set.Ici 0 := by
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro r hr
    obtain ⟨x, hx, hxhalf, hx1⟩ :=
      exists_stockOwnFixedPoint hγh hζ hθ hr hβ
    exact ⟨(r, x), ⟨hr, hxhalf, hx1.le, hx⟩, rfl⟩

/-- Under fibre-wise uniqueness, the component through any starting fixed point
in `[1/2,1]` projects onto the whole nonnegative `γr` half-line. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_unique
    (γh ζ η β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    (hunique : ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y)
    {x₀ : ℝ} (hx₀ : stockOwnFixedPoint γh ζ 0 η β x₀)
    (hx₀half : 1 / 2 ≤ x₀) (hx₀1 : x₀ ≤ 1) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η) (0, x₀) = Set.Ici 0 := by
  have hconn : IsConnected (stockOwnSγr β γh ζ η) :=
    isConnected_stockOwnSγr_of_unique γh ζ η β hγh hθ hβ hunique
  have hpoint : (0, x₀) ∈ stockOwnSγr β γh ζ η :=
    ⟨le_rfl, hx₀half, hx₀1, hx₀⟩
  rw [hconn.2.connectedComponentIn hpoint]
  exact fst_stockOwnSγr γh ζ η β hγh hζ hθ hβ

end SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
