import Trial.Power.OwnReference.StockOwnEtaZetaGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnJointContinuity

/-!
# General-strength compactness for the `γh` slice

For fixed positive `ζ` and `η`, nonnegative `γr`, and arbitrary `β ≥ 0`, the
own-reference fixed-point graph over a compact interval `γh ∈ [a,b]` with
`a ≥ 0` is compact. No uniqueness or small-strength assumption is needed.
Every component has a closed-interval parameter projection, and a component
meeting both endpoint fibres projects onto the whole interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralBetaGammah

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open Set Filter
open scoped Topology

open SafeAgents.AbstractParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity

variable {γh ζ γr η β x : ℝ}

/-- At `γh = 0`, the hold tail loss is at most the use tail loss. -/
theorem stockHoldTailLoss_zero_le_useTailLoss (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) :
    stockHoldTailLoss 0 ζ γr η ≤ stockUseTailLoss γr := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hc : (2 : ℝ) ^ (-(η / ζ)) ≤ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hθ)).le
  have hmul : γr * (2 : ℝ) ^ (-(η / ζ)) ≤ γr * 1 :=
    mul_le_mul_of_nonneg_left hc hγr
  simpa [stockHoldTailLoss, stockUseTailLoss, stockStartCount,
    Real.zero_rpow hζ.ne'] using hmul

/-- The continuation power after use is at most that after hold at `γh = 0`. -/
theorem stockUseAfter_le_stockHoldAfter_zero (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) :
    stockUseAfter γr ≤ stockHoldAfter 0 ζ γr η := by
  unfold stockHoldAfter stockUseAfter
  have hH : 0 < stockHoldTailLoss 0 ζ γr η :=
    stockHoldTailLoss_pos (le_refl 0) hγr
  have hU : 0 < stockUseTailLoss γr := stockUseTailLoss_pos hγr
  rw [neg_le_neg_iff, Real.logb_le_logb (by norm_num) hH hU]
  exact stockHoldTailLoss_zero_le_useTailLoss hζ hη hγr

/-- The continuation-power comparison needed for the half-fibre bound holds for
every nonnegative `γh`, including the boundary. -/
theorem stockUseAfter_le_stockHoldAfter_of_nonneg (hγh : 0 ≤ γh)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) :
    stockUseAfter γr ≤ stockHoldAfter γh ζ γr η := by
  rcases hγh.eq_or_lt with rfl | hγhpos
  · exact stockUseAfter_le_stockHoldAfter_zero hζ hη hγr
  · exact (stockHoldAfter_gt_stockUseAfter hγhpos (div_pos hη hζ) hγr).le

/-- Every fixed point lies in the upper half fibre, also when `γh = 0`. -/
theorem stockOwnFixedPoint_ge_half_of_nonneg (hγh : 0 ≤ γh)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx : stockOwnFixedPoint γh ζ γr η β x) : 1 / 2 ≤ x := by
  rw [stockOwnFixedPoint] at hx
  rw [hx]
  exact stockOwnNext_ge_half hβ
    (stockUseAfter_le_stockHoldAfter_of_nonneg hγh hζ hη hγr) x

/-- General fixed-point existence remains valid at `γh = 0`. -/
theorem exists_stockOwnFixedPoint_of_nonneg (hγh : 0 ≤ γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    ∃ x : ℝ, stockOwnFixedPoint γh ζ γr η β x ∧ 1 / 2 ≤ x ∧ x < 1 := by
  obtain ⟨p, hp⟩ := stock_obeys_own_exists (γh := γh) (ζ := ζ) (γr := γr)
    (η := η) (b := powerStrengths β) continuous_const hγh hζ hγr
  have hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s) := fun s hs => (hp s hs).1
  have hfix : stockOwnFixedPoint γh ζ γr η β (p .s0 .hold) :=
    (stock_obeys_own_iff_fixedPoint hlaws hγh hζ hγr).1 hp
  exact ⟨p .s0 .hold, hfix,
    stockOwnFixedPoint_ge_half_of_nonneg hγh hζ hη hγr hβ hfix,
    (stockOwnFixedPoint_bounds hfix).2⟩

/-- Joint continuity in nonnegative `γh` and the hold probability on
`[1/2,1]`.  The positive exponent `ζ` makes `γh ^ ζ` continuous at zero. -/
theorem continuous_stockOwnNext_gammah_nonneg_unit {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    Continuous (fun p : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnNext p.1.1 ζ γr η β p.2.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hγhnonneg : 0 ≤ p.1.1 := p.1.2
  have hγhcont : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      q.1.1) p := by fun_prop
  have hxcont : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      q.2.1) p := by fun_prop
  have hpow : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      q.1.1 ^ ζ) p := hγhcont.rpow_const (Or.inr hζ.le)
  have hstart : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockStartCount q.1.1 ζ) p := by
    unfold stockStartCount
    exact continuousAt_const.add hpow
  have hS : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      (stockStartCount q.1.1 ζ) ^ (-(η / ζ))) p :=
    hstart.rpow_const (Or.inl (stockStartCount_pos hγhnonneg).ne')
  have hTail : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldTailLoss q.1.1 ζ γr η) p := by
    unfold stockHoldTailLoss
    exact hS.add continuousAt_const
  have hH : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldLoss q.1.1 ζ γr η) p := by
    unfold stockHoldLoss
    exact hS.add (continuousAt_const.mul hTail)
  have hU : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseLoss q.1.1 ζ γr η) p := by
    unfold stockUseLoss stockUseTailLoss
    exact hS.add continuousAt_const
  have hLoss : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnLoss q.1.1 ζ γr η q.2.1) p := by
    unfold stockOwnLoss
    exact (hxcont.mul hH).add ((continuousAt_const.sub hxcont).mul hU)
  have hxunit : p.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [p.2.2.1], p.2.2.2⟩
  have hLoss_ne : stockOwnLoss p.1.1 ζ γr η p.2.1 ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγhnonneg hγr hxunit).ne'
  have href : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnRef q.1.1 ζ γr η q.2.1) p := by
    unfold stockOwnRef
    exact (hLoss.logb hLoss_ne).neg
  have hTail_ne : stockHoldTailLoss p.1.1 ζ γr η ≠ 0 :=
    (stockHoldTailLoss_pos hγhnonneg hγr).ne'
  have hHoldAfter : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldAfter q.1.1 ζ γr η) p := by
    unfold stockHoldAfter
    exact (hTail.logb hTail_ne).neg
  have hUseAfter : ContinuousAt (fun _ : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseAfter γr) p := continuousAt_const
  have hscoreH : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef q.1.1 ζ γr η q.2.1)
        (stockHoldAfter q.1.1 ζ γr η)) p := by
    have hsub : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef q.1.1 ζ γr η q.2.1 - stockHoldAfter q.1.1 ζ γr η) p :=
      href.sub hHoldAfter
    have hmax : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef q.1.1 ζ γr η q.2.1 - stockHoldAfter q.1.1 ζ γr η)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  have hscoreU : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef q.1.1 ζ γr η q.2.1) (stockUseAfter γr)) p := by
    have hsub : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef q.1.1 ζ γr η q.2.1 - stockUseAfter γr) p :=
      href.sub hUseAfter
    have hmax : ContinuousAt (fun q : Set.Ici (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef q.1.1 ζ γr η q.2.1 - stockUseAfter γr)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  unfold stockOwnNext
  exact hscoreH.rexp.div (hscoreH.rexp.add hscoreU.rexp) (by positivity)


/-- The packaged own-reference map restricted to `γh ∈ [a,b]`, for `a ≥ 0`. -/
noncomputable def gammahIccMap (ζ γr η β : ℝ) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    (γh : Set.Icc a b) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext (γh : ℝ) ζ γr η β (y : ℝ),
    stockOwnNext_ge_half hβ
      (stockUseAfter_le_stockHoldAfter_of_nonneg (ha.trans γh.2.1)
        hζ hη hγr) (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := (γh : ℝ)) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (x := (y : ℝ))).le⟩

/-- Restriction to a compact nonnegative `γh` interval preserves joint continuity. -/
theorem continuous_gammahIccMap (ζ γr η β : ℝ) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a) :
    Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      gammahIccMap ζ γr η β hζ hη hγr hβ ha p.1 p.2) := by
  apply Continuous.subtype_mk
  have hincl : Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      ((⟨(p.1 : ℝ), ha.trans p.1.2.1⟩ : Set.Ici (0 : ℝ)), p.2)) := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_fst
    · exact continuous_snd
  have hcont := (continuous_stockOwnNext_gammah_nonneg_unit
    (ζ := ζ) (γr := γr) (η := η) (β := β) hζ hγr).comp hincl
  simpa only [gammahIccMap, Function.comp_def] using hcont

/-- Fixed points of the restricted subtype map are exactly the scalar fixed
points. -/
theorem gammahIccMap_eq_self_iff (ζ γr η β : ℝ) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    {γh : Set.Icc a b} {y : StockOwnFibre} :
    gammahIccMap ζ γr η β hζ hη hγr hβ ha γh y = y ↔
      stockOwnFixedPoint γh.1 ζ γr η β y.1 := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change stockOwnNext (γh : ℝ) ζ γr η β (y : ℝ) = (y : ℝ) at hval
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    apply Subtype.ext
    change stockOwnNext (γh : ℝ) ζ γr η β (y : ℝ) = (y : ℝ)
    unfold stockOwnFixedPoint at h
    exact h.symm

/-- The ambient own-reference fixed-point slice over `γh ∈ [a,b]`, at fixed
arbitrary strength `β`. -/
def stockOwnSγhIcc (β ζ γr η a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint p.1 ζ γr η β p.2}

/-- The ambient slice is the image of the restricted subtype fixed-point graph
under the continuous inclusion into the plane. -/
theorem image_fixedPointGraph_gammahIccMap (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    (fun p : Set.Icc a b × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (gammahIccMap ζ γr η β hζ hη hγr hβ ha) =
      stockOwnSγhIcc β ζ γr η a b := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨γh, y⟩
    change gammahIccMap ζ γr η β hζ hη hγr hβ ha γh y = y at hp
    exact ⟨γh.2, y.2,
      (gammahIccMap_eq_self_iff ζ γr η β hζ hη hγr hβ ha).1 hp⟩
  · intro hq
    rcases q with ⟨γh, y⟩
    rcases hq with ⟨hγh, hy, hfix⟩
    let γh' : Set.Icc a b := ⟨γh, hγh⟩
    let y' : StockOwnFibre := ⟨y, hy⟩
    refine ⟨(γh', y'), ?_, rfl⟩
    exact (gammahIccMap_eq_self_iff ζ γr η β hζ hη hγr hβ ha).2 hfix

/-- The compact `γh` slice is compact for arbitrary strength; no uniqueness or
small-strength bound is needed. -/
theorem isCompact_stockOwnSγhIcc (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    IsCompact (stockOwnSγhIcc β ζ γr η a b) := by
  rw [← image_fixedPointGraph_gammahIccMap ζ γr η β hζ hη hγr hβ ha]
  exact (isCompact_fixedPointGraph
    (continuous_gammahIccMap ζ γr η β hζ hη hγr hβ ha)).image (by fun_prop)

/-- The compact `γh` slice is closed. -/
theorem isClosed_stockOwnSγhIcc (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    IsClosed (stockOwnSγhIcc β ζ γr η a b) :=
  (isCompact_stockOwnSγhIcc ζ γr η β hζ hη hγr hβ ha).isClosed

/-- Every `γh` in the compact interval occurs in the slice, by general
fixed-point existence alone. -/
theorem fst_stockOwnSγhIcc (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    Prod.fst '' stockOwnSγhIcc β ζ γr η a b = Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro γh hγh
    have hγhnonneg : 0 ≤ γh := ha.trans hγh.1
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint_of_nonneg hγhnonneg hζ
      hη hγr hβ
    exact ⟨(γh, x), ⟨hγh, ⟨hxhalf, hx1.le⟩, hx⟩, rfl⟩

/-- Each `γh` fibre of the compact slice is compact. -/
theorem isCompact_stockOwnγhFibre (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b γh : ℝ} (ha : 0 ≤ a) :
    IsCompact {x : ℝ | (γh, x) ∈ stockOwnSγhIcc β ζ γr η a b} := by
  have hclosed : IsClosed {x : ℝ | (γh, x) ∈ stockOwnSγhIcc β ζ γr η a b} :=
    (isClosed_stockOwnSγhIcc ζ γr η β hζ hη hγr hβ ha).preimage
      (continuous_const.prodMk continuous_id)
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro x hx
  exact hx.2.1

/-- Every `γh` fibre over the compact interval is nonempty and compact. -/
theorem nonempty_isCompact_stockOwnγhFibre (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b γh : ℝ} (ha : 0 ≤ a) (hγh : γh ∈ Set.Icc a b) :
    ({x : ℝ | (γh, x) ∈ stockOwnSγhIcc β ζ γr η a b}).Nonempty ∧
      IsCompact {x : ℝ | (γh, x) ∈ stockOwnSγhIcc β ζ γr η a b} := by
  constructor
  · have hγhnonneg : 0 ≤ γh := ha.trans hγh.1
    obtain ⟨x, hx, hxhalf, hx1⟩ := exists_stockOwnFixedPoint_of_nonneg hγhnonneg hζ
      hη hγr hβ
    exact ⟨x, hγh, ⟨hxhalf, hx1.le⟩, hx⟩
  · exact isCompact_stockOwnγhFibre ζ γr η β hζ hη hγr hβ ha

/-- The first projection from the compact `γh` slice is a closed map. -/
theorem isClosedMap_fst_stockOwnSγhIcc (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    IsClosedMap (fun p : stockOwnSγhIcc β ζ γr η a b => (p.1.1 : ℝ)) :=
  isClosedMap_fst_subtype_of_isCompact
    (isCompact_stockOwnSγhIcc ζ γr η β hζ hη hγr hβ ha)

/-- A component of the compact `γh` slice has compact first projection. -/
theorem isCompact_fst_connectedComponentIn_stockOwnSγhIcc
    (ζ γr η β : ℝ) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSγhIcc β ζ γr η a b) :
    IsCompact (Prod.fst '' connectedComponentIn
      (stockOwnSγhIcc β ζ γr η a b) p) :=
  (isCompact_connectedComponentIn_of_isCompact
    (isCompact_stockOwnSγhIcc ζ γr η β hζ hη hγr hβ ha) hp).image continuous_fst

/-- A component of the compact `γh` slice has preconnected first projection. -/
theorem isPreconnected_fst_connectedComponentIn_stockOwnSγhIcc
    {β ζ γr η a b : ℝ} (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn
      (stockOwnSγhIcc β ζ γr η a b) p) :=
  isPreconnected_fst_connectedComponentIn p

/-- Every component of the compact `γh` slice projects onto a closed bounded
interval, with no gaps, even when its fibres have multiple fixed points. -/
theorem fst_connectedComponentIn_stockOwnSγhIcc_eq_Icc
    (ζ γr η β : ℝ) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSγhIcc β ζ γr η a b) :
    Prod.fst '' connectedComponentIn (stockOwnSγhIcc β ζ γr η a b) p =
      Set.Icc (sInf (Prod.fst '' connectedComponentIn
        (stockOwnSγhIcc β ζ γr η a b) p))
        (sSup (Prod.fst '' connectedComponentIn
          (stockOwnSγhIcc β ζ γr η a b) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_stockOwnSγhIcc p
  · exact isCompact_fst_connectedComponentIn_stockOwnSγhIcc
      ζ γr η β hζ hη hγr hβ ha hp

/-- If a component of the compact `γh` slice meets both endpoint fibres, its
projection is the whole interval. -/
theorem fst_connectedComponentIn_stockOwnSγhIcc_of_endpoints
    {β ζ γr η a b x₀ x₁ : ℝ}
    (hp₀ : (a, x₀) ∈ stockOwnSγhIcc β ζ γr η a b)
    (hp₁ : (b, x₁) ∈ connectedComponentIn
      (stockOwnSγhIcc β ζ γr η a b) (a, x₀)) :
    Prod.fst '' connectedComponentIn (stockOwnSγhIcc β ζ γr η a b) (a, x₀) =
      Set.Icc a b := by
  apply Set.Subset.antisymm
  · rintro r ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (stockOwnSγhIcc β ζ γr η a b) (a, x₀) hq).1
  · apply (isPreconnected_fst_connectedComponentIn_stockOwnSγhIcc
      (β := β) (ζ := ζ) (γr := γr) (η := η) (a := a) (b := b) (a, x₀)).Icc_subset
    · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
    · exact ⟨(b, x₁), hp₁, rfl⟩

/-- Specialization to a slice starting at the boundary `γh = 0`: its parameter
projection is all of `[0,b]`. -/
theorem fst_stockOwnSγhIcc_zero_left (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {b : ℝ} :
    Prod.fst '' stockOwnSγhIcc β ζ γr η 0 b = Set.Icc 0 b :=
  fst_stockOwnSγhIcc ζ γr η β hζ hη hγr hβ (a := 0) (b := b) (le_refl 0)

/-- The boundary fibre at `γh = 0` is nonempty and compact whenever it belongs
to the slice interval `[0,b]`. -/
theorem nonempty_isCompact_stockOwnγhZeroFibre (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 ≤ b) :
    ({x : ℝ | (0, x) ∈ stockOwnSγhIcc β ζ γr η 0 b}.Nonempty) ∧
      IsCompact {x : ℝ | (0, x) ∈ stockOwnSγhIcc β ζ γr η 0 b} :=
  nonempty_isCompact_stockOwnγhFibre ζ γr η β hζ hη hγr hβ
    (a := 0) (b := b) (γh := 0) (le_refl 0) ⟨le_refl 0, hb⟩

end SafeAgents.StockChain.OwnFixedPoint.GeneralBetaGammah
