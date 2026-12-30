import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnJointContinuity
import Trial.Power.OwnReference.StockOwnEtaZetaSmallStrength
import Trial.Power.OwnReference.StockOwnOrder
import Trial.Power.OwnReference.StockOwnSmallBeta

/-!
# The small-strength `β` homotopy of the stock own-reference fixed point

The losses do not depend on the strength `β`, and their gap `U - H` is
nonnegative on the physical parameter domain.  Consequently a small-strength
bound at the right endpoint `b` implies the same bound at every `β ∈ [0,b]`.
The abstract unique-fixed-point selection theorem therefore gives a continuous
branch on the whole compact strength interval.  This file packages that branch
and identifies its fixed-point graph with the ambient slice
`stockOwnSβIcc γh ζ γr η 0 b`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BetaSlice

open Set Filter
open scoped Topology

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.AbstractParameterHomotopy

/-- The compact strength interval `[0,b]`, used as a parameter subtype. -/
abbrev BetaInterval (b : ℝ) := Set.Icc (0 : ℝ) b

/-- The own-reference map as a self-map of `[1/2,1]`, parameterized by strength
in `[0,b]`. -/
noncomputable def betaOwnNext {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (β : BetaInterval b) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh ζ γr η β.1 y.1,
    stockOwnNext_ge_half β.property.1
      (stockHoldAfter_gt_stockUseAfter hγh (div_pos hη hζ) hγr).le y.1,
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (β := β.1) y.1).le⟩

/-- Fixed points of the subtype-valued map are exactly the scalar fixed points. -/
theorem betaOwnNext_eq_self_iff {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    {β : BetaInterval b} {y : StockOwnFibre} :
    betaOwnNext hγh hζ hη hγr β y = y ↔
      stockOwnFixedPoint γh ζ γr η β.1 y.1 := by
  constructor
  · intro h
    have hval := congrArg (fun z : StockOwnFibre => z.1) h
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    unfold stockOwnFixedPoint at h
    apply Subtype.ext
    exact h.symm

/-- Joint continuity of the subtype-valued own-reference map in strength and
hold probability. -/
theorem continuous_betaOwnNext {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) :
    Continuous (fun p : BetaInterval b × StockOwnFibre =>
      betaOwnNext hγh hζ hη hγr p.1 p.2) := by
  apply Continuous.subtype_mk
  let f : (BetaInterval b × StockOwnFibre) → StockOwnJointTuple :=
    fun p => (γh, ζ, γr, η, p.1.1, p.2.1)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hfmem : ∀ p, f p ∈ stockOwnJointDomain := by
    intro p
    dsimp [f, stockOwnJointDomain]
    refine ⟨hγh, hζ, hγr, hη, ?_⟩
    exact ⟨by linarith [p.2.property.1], p.2.property.2⟩
  have hcont := continuous_stockOwnJointNext_comp hf hfmem
  simpa only [f, stockOwnJointNext, Function.comp_def, betaOwnNext] using hcont

/-- A cross-multiplied small-strength bound at `b` gives existence and
uniqueness at every strength `β ∈ [0,b]`. -/
theorem existsUnique_stockOwnFixedPoint_of_small_beta_interval
    {γh ζ γr η b β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : β ∈ Set.Icc 0 b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hΔ : 0 ≤ stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_nonneg.mpr (stockHoldLoss_le_useLoss hγh.le hθ hγr)
  apply existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ hθ hγr hβ.1
  exact (mul_le_mul_of_nonneg_right hβ.2 hΔ).trans hsmall

/-- Fibre-wise existence and uniqueness for the subtype-valued strength map
under the endpoint bound at `b`. -/
theorem existsUnique_betaOwnNext {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η)
    (β : BetaInterval b) :
    ∃! y : StockOwnFibre, betaOwnNext hγh hζ hη hγr β y = y := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_stockOwnFixedPoint_of_small_beta_interval
    hγh hζ hη hγr β.property hsmall
  have hxhalf : 1 / 2 ≤ x :=
    stockOwnFixedPoint_ge_half hγh (div_pos hη hζ) hγr β.property.1 hx
  have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hx).2.le
  let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
  refine ⟨y, ?_, ?_⟩
  · exact (betaOwnNext_eq_self_iff hγh hζ hη hγr).2 hx
  · intro z hz
    apply Subtype.ext
    have hz' : stockOwnFixedPoint γh ζ γr η β.1 z.1 :=
      (betaOwnNext_eq_self_iff hγh hζ hη hγr).1 hz
    simpa only [y] using huniq z.1 hz'

/-- The small-strength strength family has a continuous unique-fixed-point
selection on `[0,b]`. -/
theorem exists_continuous_beta_fixedPointSelection {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    ∃ f : BetaInterval b → StockOwnFibre, Continuous f ∧
      (∀ β, betaOwnNext hγh hζ hη hγr β (f β) = f β) ∧
      ∀ β y, betaOwnNext hγh hζ hη hγr β y = y → y = f β := by
  exact exists_continuous_fixedPointSelection
    (continuous_betaOwnNext hγh hζ hη hγr)
    (existsUnique_betaOwnNext hγh hζ hη hγr hsmall)

/-- Real-valued form of the continuous fixed-point selection, including the
physical bounds and uniqueness among all scalar fixed points. -/
theorem exists_continuous_stockOwnFixedPointSelection_beta {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    ∃ f : BetaInterval b → ℝ, Continuous f ∧
      (∀ β, 1 / 2 ≤ f β ∧ f β ≤ 1 ∧
        stockOwnFixedPoint γh ζ γr η β.1 (f β)) ∧
      ∀ β y, stockOwnFixedPoint γh ζ γr η β.1 y → y = f β := by
  obtain ⟨f, hf, hfix, hu⟩ :=
    exists_continuous_beta_fixedPointSelection hγh hζ hη hγr hsmall
  refine ⟨fun β => (f β : ℝ), hf.subtype_val, ?_, ?_⟩
  · intro β
    have hval := congrArg Subtype.val (hfix β)
    change stockOwnNext γh ζ γr η β.1 (f β : ℝ) = (f β : ℝ) at hval
    exact ⟨(f β).property.1, (f β).property.2, hval.symm⟩
  · intro β y hy
    have hyhalf : 1 / 2 ≤ y :=
      stockOwnFixedPoint_ge_half hγh (div_pos hη hζ) hγr β.property.1 hy
    have hy1 : y ≤ 1 := (stockOwnFixedPoint_bounds hy).2.le
    let y' : StockOwnFibre := ⟨y, hyhalf, hy1⟩
    have hy' : betaOwnNext hγh hζ hη hγr β y' = y' :=
      (betaOwnNext_eq_self_iff hγh hζ hη hγr).2 hy
    have heq := hu β y' hy'
    simpa only [y'] using congrArg Subtype.val heq

/-- The ambient compact strength slice is exactly the image of the subtype
fixed-point graph under the continuous inclusion into the plane. -/
theorem stockOwnSβIcc_zero_eq_image_fixedPointGraph {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) :
    GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b =
      (fun p : BetaInterval b × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (betaOwnNext hγh hζ hη hγr) := by
  ext q
  rcases q with ⟨a, x⟩
  constructor
  · rintro ⟨ha, hx, hfix⟩
    let β : BetaInterval b := ⟨a, ha⟩
    let y : StockOwnFibre := ⟨x, hx⟩
    refine ⟨(β, y), ?_, rfl⟩
    change betaOwnNext hγh hζ hη hγr β y = y
    exact (betaOwnNext_eq_self_iff hγh hζ hη hγr).2 hfix
  · rintro ⟨p, hp, hpq⟩
    rcases p with ⟨β, y⟩
    change betaOwnNext hγh hζ hη hγr β y = y at hp
    rw [← hpq]
    exact ⟨β.property, y.property,
      (betaOwnNext_eq_self_iff hγh hζ hη hγr).1 hp⟩

/-- The subtype fixed-point graph is connected under the endpoint bound. -/
theorem isConnected_beta_fixedPointGraph {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    IsConnected (fixedPointGraph (betaOwnNext (b := b) hγh hζ hη hγr)) := by
  letI : ConnectedSpace (BetaInterval b) :=
    Subtype.connectedSpace (isConnected_Icc hb)
  exact isConnected_fixedPointGraph
    (continuous_betaOwnNext hγh hζ hη hγr)
    (existsUnique_betaOwnNext hγh hζ hη hγr hsmall)

/-- The subtype fixed-point graph is path-connected under the endpoint bound. -/
theorem isPathConnected_beta_fixedPointGraph {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    IsPathConnected (fixedPointGraph (betaOwnNext (b := b) hγh hζ hη hγr)) := by
  letI : PathConnectedSpace (BetaInterval b) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) b).isPathConnected ⟨0, ⟨le_rfl, hb⟩⟩)
  exact isPathConnected_fixedPointGraph
    (continuous_betaOwnNext hγh hζ hη hγr)
    (existsUnique_betaOwnNext hγh hζ hη hγr hsmall)

/-- The ambient compact strength slice is connected under the endpoint bound,
even though the general compactness theorem alone needs no uniqueness. -/
theorem isConnected_stockOwnSβIcc_of_small_beta {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    IsConnected (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) := by
  have hincl : Continuous (fun p : BetaInterval b × StockOwnFibre =>
      ((p.1 : ℝ), (p.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  rw [stockOwnSβIcc_zero_eq_image_fixedPointGraph hγh hζ hη hγr]
  exact (isConnected_beta_fixedPointGraph hγh hζ hη hγr hb hsmall).image _
    hincl.continuousOn

/-- The ambient compact strength slice is path-connected under the endpoint
bound; this is the actual continuous-homotopy form of the branch. -/
theorem isPathConnected_stockOwnSβIcc_of_small_beta {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    IsPathConnected (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) := by
  have hincl : Continuous (fun p : BetaInterval b × StockOwnFibre =>
      ((p.1 : ℝ), (p.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  rw [stockOwnSβIcc_zero_eq_image_fixedPointGraph hγh hζ hη hγr]
  exact (isPathConnected_beta_fixedPointGraph hγh hζ hη hγr hb hsmall).image hincl

/-- Every component of the small-strength compact slice is the whole slice. -/
theorem connectedComponentIn_stockOwnSβIcc_of_small_beta {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η)
    {p : ℝ × ℝ}
    (hp : p ∈ GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) :
    connectedComponentIn (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) p =
      GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b :=
  (isConnected_stockOwnSβIcc_of_small_beta hγh hζ hη hγr hb hsmall).2.connectedComponentIn hp

/-- Every path component of the small-strength compact slice is also the whole
slice. -/
theorem pathComponentIn_stockOwnSβIcc_of_small_beta {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η)
    {p : ℝ × ℝ}
    (hp : p ∈ GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) :
    pathComponentIn (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) p =
      GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b := by
  apply Set.Subset.antisymm pathComponentIn_subset
  exact (isPathConnected_stockOwnSβIcc_of_small_beta hγh hζ hη hγr hb hsmall).subset_pathComponentIn
    hp Subset.rfl

/-- Every path component of the small-strength compact slice projects onto
`[0,b]`. -/
theorem fst_pathComponentIn_stockOwnSβIcc_of_small_beta {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η)
    {p : ℝ × ℝ}
    (hp : p ∈ GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) :
    Prod.fst '' pathComponentIn
        (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) p = Set.Icc 0 b := by
  rw [pathComponentIn_stockOwnSβIcc_of_small_beta hγh hζ hη hγr hb hsmall hp]
  exact GeneralBetaCompactness.fst_stockOwnSβIcc
    hγh hζ (div_pos hη hζ) hγr (le_refl 0)

/-- Every component of the small-strength compact slice projects onto `[0,b]`. -/
theorem fst_connectedComponentIn_stockOwnSβIcc_of_small_beta {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η)
    {p : ℝ × ℝ}
    (hp : p ∈ GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) :
    Prod.fst '' connectedComponentIn
        (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) p = Set.Icc 0 b := by
  rw [connectedComponentIn_stockOwnSβIcc_of_small_beta hγh hζ hη hγr hb hsmall hp]
  exact GeneralBetaCompactness.fst_stockOwnSβIcc
    hγh hζ (div_pos hη hζ) hγr (le_refl 0)

/-- At zero strength the own-reference map is constant `1/2`, so its only fixed
point is `1/2`, independently of the other parameters. -/
theorem stockOwnFixedPoint_zero_strength_iff (γh ζ γr η x : ℝ) :
    stockOwnFixedPoint γh ζ γr η 0 x ↔ x = 1 / 2 := by
  norm_num [stockOwnFixedPoint, stockOwnNext, stockPowerScore]

/-- The canonical zero-strength point belongs to every compact slice `[0,b]`
with `b ≥ 0`. -/
theorem zero_strength_mem_stockOwnSβIcc {γh ζ γr η b : ℝ} (hb : 0 ≤ b) :
    (0, 1 / 2) ∈ GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b := by
  refine ⟨⟨le_rfl, hb⟩, by norm_num, ?_⟩
  exact (stockOwnFixedPoint_zero_strength_iff γh ζ γr η (1 / 2)).2 rfl

/-- The component through the canonical zero-strength fixed point projects onto
the entire small-strength interval. -/
theorem fst_connectedComponentIn_stockOwnSβIcc_zero_of_small_beta
    {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    Prod.fst '' connectedComponentIn
        (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) (0, 1 / 2) =
      Set.Icc 0 b :=
  fst_connectedComponentIn_stockOwnSβIcc_of_small_beta hγh hζ hη hγr hb hsmall
    (zero_strength_mem_stockOwnSβIcc hb)

/-- The ratio and cross-multiplied forms of the strength threshold are
equivalent at positive hold loss. -/
theorem beta_small_threshold_ratio_iff {γh ζ γr η b : ℝ}
    (hH : 0 < stockHoldLoss γh ζ γr η) :
    b * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) ≤ 4 * Real.log 2 ↔
      b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
        4 * Real.log 2 * stockHoldLoss γh ζ γr η := by
  rw [← mul_div_assoc, div_le_iff₀ hH]

/-- The explicit small-strength threshold at `b`, written using
`S = (1 + γh^ζ)^(-η/ζ)` and `c = 2^(-η/ζ)`. -/
theorem beta_small_threshold_explicit_at_endpoint {γh ζ γr η b : ℝ}
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hsmall : b * (γr * (1 - (stockStartCount γh ζ) ^ (-(η / ζ))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η / ζ)))) ≤
      4 * Real.log 2 * ((stockStartCount γh ζ) ^ (-(η / ζ)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η / ζ)))) :
    b * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) ≤ 4 * Real.log 2 := by
  rw [beta_small_threshold_ratio_iff hH]
  rw [stockUseLoss_sub_stockHoldLoss_eq_powers, stockHoldLoss_eq_powers]
  exact hsmall

/-- Connectedness of the compact strength slice under the explicit two-power
threshold at `b`. -/
theorem isConnected_stockOwnSβIcc_of_explicit_threshold {γh ζ γr η b : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hb : 0 ≤ b)
    (hsmall : b * (γr * (1 - (stockStartCount γh ζ) ^ (-(η / ζ))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η / ζ)))) ≤
      4 * Real.log 2 * ((stockStartCount γh ζ) ^ (-(η / ζ)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η / ζ)))) :
    IsConnected (GeneralBetaCompactness.stockOwnSβIcc γh ζ γr η 0 b) := by
  apply isConnected_stockOwnSβIcc_of_small_beta hγh hζ hη hγr hb
  rw [stockUseLoss_sub_stockHoldLoss_eq_powers, stockHoldLoss_eq_powers]
  exact hsmall

end SafeAgents.StockChain.OwnFixedPoint.BetaSlice
