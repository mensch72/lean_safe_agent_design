import Trial.Power.OwnReference.StockOwnEtaZetaSmallStrength
import Trial.Power.OwnReference.StockOwnOrder
import Trial.Power.OwnReference.StockOwnParameterInfrastructure

/-!
# Small-strength fixed-point branches in the stock-chain exponent `ζ`

The own-reference map is jointly continuous in `(ζ, x)` on `ζ > 0` and
`x ∈ [1/2,1]`.  Both negative powers are continuous there, including the power
whose base `1 + γh^ζ` also varies.  The loss-gap/hold-loss ratio is largest at
the left endpoint of a ζ-interval, so the small-strength hypothesis at `ζ₁`
gives a unique continuous fixed-point branch on every connected subset of
`[ζ₁,∞)`.  This file packages that branch and its ambient fixed-point slices.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZetaSlice

open Set Filter
open scoped Topology

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.AbstractParameterHomotopy

variable {γh ζ γr η β x y : ℝ}

/-- The positive stock-chain exponent domain. -/
abbrev ZetaParameter := Set.Ioi (0 : ℝ)

/-- Continuity of the varying base `1 + γh^ζ` on positive `ζ`. -/
theorem continuous_zeta_stockStartCount (hγh : 0 < γh) :
    Continuous (fun ζ : ZetaParameter => stockStartCount γh (ζ : ℝ)) := by
  have hrewrite : (fun ζ : ZetaParameter => stockStartCount γh (ζ : ℝ)) =
      fun ζ : ZetaParameter => 1 + Real.exp (Real.log γh * (ζ : ℝ)) := by
    ext ζ
    simp only [stockStartCount]
    rw [Real.rpow_def_of_pos hγh]
  rw [hrewrite]
  fun_prop

/-- Continuity of `(1 + γh^ζ)^(-η/ζ)` when both its base and exponent vary. -/
theorem continuous_zeta_rpow_stockStartCount (hγh : 0 < γh) (η : ℝ) :
    Continuous (fun ζ : ZetaParameter =>
      (stockStartCount γh (ζ : ℝ)) ^ (-(η / (ζ : ℝ)))) := by
  have hrewrite : (fun ζ : ZetaParameter =>
      (stockStartCount γh (ζ : ℝ)) ^ (-(η / (ζ : ℝ)))) =
      fun ζ : ZetaParameter => Real.exp
        (Real.log (stockStartCount γh (ζ : ℝ)) * (-(η / (ζ : ℝ)))) := by
    ext ζ
    exact Real.rpow_def_of_pos (stockStartCount_pos hγh.le) _
  rw [hrewrite, continuous_iff_continuousAt]
  intro ζ
  apply Real.continuous_exp.continuousAt.comp
  have hbase : ContinuousAt (fun z : ZetaParameter => stockStartCount γh (z : ℝ)) ζ :=
    (continuous_zeta_stockStartCount hγh).continuousAt
  have hlog : ContinuousAt
      (fun z : ZetaParameter => Real.log (stockStartCount γh (z : ℝ))) ζ :=
    hbase.log (stockStartCount_pos hγh.le).ne'
  have hdiv : ContinuousAt (fun z : ZetaParameter => η / (z : ℝ)) ζ :=
    continuousAt_const.div continuous_subtype_val.continuousAt ζ.2.ne'
  exact hlog.mul hdiv.neg

/-- Continuity of `2^(-η/ζ)` on positive `ζ`. -/
theorem continuous_zeta_rpow_two (η : ℝ) :
    Continuous (fun ζ : ZetaParameter => (2 : ℝ) ^ (-(η / (ζ : ℝ)))) := by
  have hrewrite : (fun ζ : ZetaParameter => (2 : ℝ) ^ (-(η / (ζ : ℝ)))) =
      fun ζ : ZetaParameter => Real.exp (Real.log 2 * (-(η / (ζ : ℝ)))) := by
    ext ζ
    exact Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _
  rw [hrewrite, continuous_iff_continuousAt]
  intro ζ
  apply Real.continuous_exp.continuousAt.comp
  have hdiv : ContinuousAt (fun z : ZetaParameter => η / (z : ℝ)) ζ :=
    continuousAt_const.div continuous_subtype_val.continuousAt ζ.2.ne'
  exact continuousAt_const.mul hdiv.neg

/-- Joint continuity of the own-reference map in positive `ζ` and the hold
probability on `[1/2,1]`. -/
theorem continuous_stockOwnNext_zeta_ioi (hγh : 0 < γh) (_hη : 0 < η)
    (hγr : 0 ≤ γr) (β : ℝ) :
    Continuous (fun p : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnNext γh (p.1 : ℝ) γr η β p.2.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hζcont : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      q.1) p := by
    fun_prop
  have hxcont : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      q.2.1) p := by
    fun_prop
  have hS : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      (stockStartCount γh (q.1 : ℝ)) ^ (-(η / (q.1 : ℝ)))) p := by
    have h := (continuous_zeta_rpow_stockStartCount hγh η).continuousAt.comp hζcont
    simpa only [Function.comp_def] using h
  have hc : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      (2 : ℝ) ^ (-(η / (q.1 : ℝ)))) p := by
    have h := (continuous_zeta_rpow_two η).continuousAt.comp hζcont
    simpa only [Function.comp_def] using h
  have hTail : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldTailLoss γh (q.1 : ℝ) γr η) p := by
    unfold stockHoldTailLoss
    exact hS.add (continuousAt_const.mul hc)
  have hH : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldLoss γh (q.1 : ℝ) γr η) p := by
    unfold stockHoldLoss
    exact hS.add (continuousAt_const.mul hTail)
  have hU : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseLoss γh (q.1 : ℝ) γr η) p := by
    unfold stockUseLoss stockUseTailLoss
    exact hS.add continuousAt_const
  have hLoss : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnLoss γh (q.1 : ℝ) γr η q.2.1) p := by
    unfold stockOwnLoss
    exact (hxcont.mul hH).add ((continuousAt_const.sub hxcont).mul hU)
  have hxunit : p.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [p.2.2.1], p.2.2.2⟩
  have hLoss_ne : stockOwnLoss γh (p.1 : ℝ) γr η p.2.1 ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγh.le hγr hxunit).ne'
  have href : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnRef γh (q.1 : ℝ) γr η q.2.1) p := by
    unfold stockOwnRef
    exact (hLoss.logb hLoss_ne).neg
  have hTail_ne : stockHoldTailLoss γh (p.1 : ℝ) γr η ≠ 0 :=
    (stockHoldTailLoss_pos hγh.le hγr).ne'
  have hHoldAfter : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldAfter γh (q.1 : ℝ) γr η) p := by
    unfold stockHoldAfter
    exact (hTail.logb hTail_ne).neg
  have hUseAfter : ContinuousAt (fun _ : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseAfter γr) p := continuousAt_const
  have hscoreH : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef γh (q.1 : ℝ) γr η q.2.1)
        (stockHoldAfter γh (q.1 : ℝ) γr η)) p := by
    have hsub : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef γh (q.1 : ℝ) γr η q.2.1 -
          stockHoldAfter γh (q.1 : ℝ) γr η) p := href.sub hHoldAfter
    have hmax : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef γh (q.1 : ℝ) γr η q.2.1 -
          stockHoldAfter γh (q.1 : ℝ) γr η)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  have hscoreU : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef γh (q.1 : ℝ) γr η q.2.1)
        (stockUseAfter γr)) p := by
    have hsub : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef γh (q.1 : ℝ) γr η q.2.1 - stockUseAfter γr) p :=
      href.sub hUseAfter
    have hmax : ContinuousAt (fun q : ZetaParameter × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef γh (q.1 : ℝ) γr η q.2.1 - stockUseAfter γr)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  unfold stockOwnNext
  exact hscoreH.rexp.div (hscoreH.rexp.add hscoreU.rexp) (by positivity)

/-- The own-reference map as a self-map of `[1/2,1]`, parameterized by `ζ > 0`. -/
noncomputable def zetaOwnNext {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (ζ : ZetaParameter) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh (ζ : ℝ) γr η β (y : ℝ),
    stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh (div_pos hη ζ.2) hγr).le (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := (ζ : ℝ)) (γr := γr)
      (η := η) (β := β) (x := (y : ℝ))).le⟩

/-- Fixed points of the subtype-valued map are exactly the scalar fixed points. -/
theorem zetaOwnNext_eq_self_iff {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {ζ : ZetaParameter} {y : StockOwnFibre} :
    zetaOwnNext hγh hη hγr hβ ζ y = y ↔
      stockOwnFixedPoint γh (ζ : ℝ) γr η β (y : ℝ) := by
  constructor
  · intro h
    have hval := congrArg (fun z : StockOwnFibre => (z : ℝ)) h
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    unfold stockOwnFixedPoint at h
    apply Subtype.ext
    exact h.symm

/-- Joint continuity of the subtype-valued own-reference map in `ζ > 0`. -/
theorem continuous_zetaOwnNext {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    Continuous (fun p : ZetaParameter × StockOwnFibre =>
      zetaOwnNext hγh hη hγr hβ p.1 p.2) := by
  apply Continuous.subtype_mk
  exact continuous_stockOwnNext_zeta_ioi hγh hη hγr β

/-- The own-reference map over an arbitrary parameter set `s ⊆ (0,∞)`. -/
noncomputable def zetaOwnNextOn {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (ζ : s) (y : StockOwnFibre) : StockOwnFibre :=
  zetaOwnNext hγh hη hγr hβ ⟨ζ.1, hs ζ.1 ζ.2⟩ y

/-- Fixed points of the restricted subtype map. -/
theorem zetaOwnNextOn_eq_self_iff {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) {ζ : s} {y : StockOwnFibre} :
    zetaOwnNextOn hγh hη hγr hβ hs ζ y = y ↔
      stockOwnFixedPoint γh ζ.1 γr η β y.1 := by
  simpa only [zetaOwnNextOn] using
    (zetaOwnNext_eq_self_iff (γh := γh) (γr := γr) (η := η) (β := β)
      hγh hη hγr hβ (ζ := (⟨ζ.1, hs ζ.1 ζ.2⟩ : ZetaParameter)) (y := y))

/-- Joint continuity of the restricted subtype-valued map. -/
theorem continuous_zetaOwnNextOn {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    Continuous (fun p : s × StockOwnFibre =>
      zetaOwnNextOn hγh hη hγr hβ hs p.1 p.2) := by
  have hmap : Continuous (fun p : s × StockOwnFibre =>
      ((⟨(p.1 : ℝ), hs p.1.1 p.1.2⟩ : ZetaParameter), p.2)) := by
    refine Continuous.prodMk ?_ continuous_snd
    exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
      (fun p => hs p.1.1 p.1.2)
  have hcont := (continuous_zetaOwnNext (γh := γh) (γr := γr)
    (η := η) (β := β) hγh hη hγr hβ).comp hmap
  simpa only [Function.comp_def, zetaOwnNextOn] using hcont

/-- Fibre-wise existence and uniqueness on `s ⊆ [ζ₁,∞)`, with the threshold
 evaluated only at the left endpoint `ζ₁`. -/
theorem existsUnique_zetaOwnNextOn {γh ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a)
    (hsge : ∀ a ∈ s, ζ₁ ≤ a)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    (ζ : s) :
    ∃! y : StockOwnFibre, zetaOwnNextOn hγh hη hγr hβ hs ζ y = y := by
  obtain ⟨z, hz, hzu⟩ := existsUnique_stockOwnFixedPoint_of_zeta_le
    (γh := γh) (ζ := ζ.1) (ζ₁ := ζ₁) (γr := γr) (η := η) (β := β)
    hγh hη hγr hζ₁ (hsge ζ.1 ζ.2) hβ hsmall
  have hzhalf : 1 / 2 ≤ z :=
    stockOwnFixedPoint_ge_half hγh (div_pos hη (hs ζ.1 ζ.2)) hγr hβ hz
  have hz1 : z ≤ 1 := (stockOwnFixedPoint_bounds hz).2.le
  let y : StockOwnFibre := ⟨z, hzhalf, hz1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh ζ.1 γr η β z = z
    exact hz.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh ζ.1 γr η β y'.1 :=
      (zetaOwnNextOn_eq_self_iff hγh hη hγr hβ hs).1 hy'
    simpa only [y] using hzu y'.1 hy''

/-- Fibre-wise existence and uniqueness on the positive ζ half-line above `ζ₁`. -/
theorem existsUnique_zetaOwnNext {γh ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    (ζ : ZetaParameter) (hζge : ζ₁ ≤ (ζ : ℝ)) :
    ∃! y : StockOwnFibre, zetaOwnNext hγh hη hγr hβ ζ y = y := by
  obtain ⟨z, hz, hzu⟩ := existsUnique_stockOwnFixedPoint_of_zeta_le
    (γh := γh) (ζ := (ζ : ℝ)) (ζ₁ := ζ₁) (γr := γr) (η := η) (β := β)
    hγh hη hγr hζ₁ hζge hβ hsmall
  have hzhalf : 1 / 2 ≤ z :=
    stockOwnFixedPoint_ge_half hγh (div_pos hη ζ.2) hγr hβ hz
  have hz1 : z ≤ 1 := (stockOwnFixedPoint_bounds hz).2.le
  let y : StockOwnFibre := ⟨z, hzhalf, hz1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh (ζ : ℝ) γr η β z = z
    exact hz.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh (ζ : ℝ) γr η β y'.1 :=
      (zetaOwnNext_eq_self_iff hγh hη hγr hβ).1 hy'
    simpa only [y] using hzu y'.1 hy''

/-- The restricted subtype fixed-point graph is connected whenever the
parameter set is connected and lies above the threshold endpoint. -/
theorem isConnected_zeta_fixedPointGraphOn {γh ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsge : ∀ a ∈ s, ζ₁ ≤ a)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2) :
    IsConnected (fixedPointGraph (zetaOwnNextOn hγh hη hγr hβ hs)) := by
  letI : ConnectedSpace s := Subtype.connectedSpace hconn
  exact isConnected_fixedPointGraph
    (continuous_zetaOwnNextOn hγh hη hγr hβ hs)
    (existsUnique_zetaOwnNextOn hγh hη hγr hβ hζ₁ hs hsge hsmall)

/-- The restricted subtype fixed-point graph projects onto the whole
parameter set, without any uniqueness assumption. -/
theorem fst_zeta_fixedPointGraphOn {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    Prod.fst '' fixedPointGraph (zetaOwnNextOn hγh hη hγr hβ hs) = univ := by
  ext ζ
  constructor
  · intro h
    exact mem_univ _
  · intro _
    obtain ⟨z, hz, hzhalf, hz1⟩ :=
      exists_stockOwnFixedPoint hγh (hs (ζ : ℝ) ζ.2)
        (div_pos hη (hs (ζ : ℝ) ζ.2)) hγr hβ
    let y : StockOwnFibre := ⟨z, hzhalf, hz1.le⟩
    refine ⟨(ζ, y), ?_, rfl⟩
    change zetaOwnNextOn hγh hη hγr hβ hs ζ y = y
    exact (zetaOwnNextOn_eq_self_iff hγh hη hγr hβ hs).2 hz

/-- Continuous unique-fixed-point selection on a connected parameter set
`s ⊆ [ζ₁,∞)`, under the small-strength threshold at `ζ₁`. -/
theorem exists_continuous_zeta_fixedPointSelectionOn {γh ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a)
    (hsge : ∀ a ∈ s, ζ₁ ≤ a)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2) :
    ∃ f : s → StockOwnFibre, Continuous f ∧
      (∀ ζ, zetaOwnNextOn hγh hη hγr hβ hs ζ (f ζ) = f ζ) ∧
      ∀ ζ y, zetaOwnNextOn hγh hη hγr hβ hs ζ y = y → y = f ζ := by
  exact exists_continuous_fixedPointSelection
    (continuous_zetaOwnNextOn hγh hη hγr hβ hs)
    (existsUnique_zetaOwnNextOn hγh hη hγr hβ hζ₁ hs hsge hsmall)

/-- The ambient `(ζ, x)` fixed-point slice over `s ⊆ (0,∞)`. -/
noncomputable def stockOwnSζOn (s : Set ℝ) (β γh η γr : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ s ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh p.1 γr η β p.2}

/-- The subtype-to-ambient coercion from `s × [1/2,1]` to the plane. -/
theorem continuous_stockOwnFibre_pair_zeta (s : Set ℝ) :
    Continuous (fun p : s × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The ambient slice is exactly the image of the subtype fixed-point graph. -/
theorem stockOwnSζOn_eq_image_fixedPointGraph {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    stockOwnSζOn s β γh η γr =
      (fun p : s × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (zetaOwnNextOn hγh hη hγr hβ hs) := by
  ext q
  constructor
  · rintro ⟨hqs, hqy, hqfix⟩
    let ζ' : s := ⟨q.1, hqs⟩
    let y : StockOwnFibre := ⟨q.2, hqy⟩
    refine ⟨(ζ', y), ?_, rfl⟩
    change zetaOwnNextOn hγh hη hγr hβ hs ζ' y = y
    exact (zetaOwnNextOn_eq_self_iff hγh hη hγr hβ hs).2 hqfix
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨ζ', y⟩
    change zetaOwnNextOn hγh hη hγr hβ hs ζ' y = y at hp
    exact ⟨ζ'.2, y.2, (zetaOwnNextOn_eq_self_iff hγh hη hγr hβ hs).1 hp⟩

/-- Under the left-endpoint small-strength threshold, the ambient slice over
a connected parameter set `s ⊆ [ζ₁,∞)` is connected. -/
theorem isConnected_stockOwnSζOn {γh ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsge : ∀ a ∈ s, ζ₁ ≤ a)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2) :
    IsConnected (stockOwnSζOn s β γh η γr) := by
  rw [stockOwnSζOn_eq_image_fixedPointGraph hγh hη hγr hβ hs]
  exact (isConnected_zeta_fixedPointGraphOn hγh hη hγr hβ hζ₁ hs hconn hsge hsmall).image _
    (continuous_stockOwnFibre_pair_zeta s).continuousOn

/-- The ambient slice over `s` projects onto `s`, without uniqueness. -/
theorem fst_stockOwnSζOn {γh γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) :
    Prod.fst '' stockOwnSζOn s β γh η γr = s := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · intro a ha
    obtain ⟨z, hz, hzhalf, hz1⟩ :=
      exists_stockOwnFixedPoint hγh (hs a ha) (div_pos hη (hs a ha)) hγr hβ
    exact ⟨(a, z), ⟨ha, ⟨hzhalf, hz1.le⟩, hz⟩, rfl⟩

/-- Every component of the ambient slice over `s` is the whole slice. -/
theorem connectedComponentIn_stockOwnSζOn {γh ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsge : ∀ a ∈ s, ζ₁ ≤ a)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζOn s β γh η γr) :
    connectedComponentIn (stockOwnSζOn s β γh η γr) p =
      stockOwnSζOn s β γh η γr :=
  (isConnected_stockOwnSζOn hγh hη hγr hβ hζ₁ hs hconn hsge hsmall).2.connectedComponentIn hp

/-- Every component of the ambient slice over `s` projects onto `s`. -/
theorem fst_connectedComponentIn_stockOwnSζOn {γh ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) {s : Set ℝ} (hs : ∀ a ∈ s, 0 < a) (hconn : IsConnected s)
    (hsge : ∀ a ∈ s, ζ₁ ≤ a)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζOn s β γh η γr) :
    Prod.fst '' connectedComponentIn (stockOwnSζOn s β γh η γr) p = s := by
  rw [connectedComponentIn_stockOwnSζOn hγh hη hγr hβ hζ₁ hs hconn hsge hsmall hp]
  exact fst_stockOwnSζOn hγh hη hγr hβ hs

/-! ## The compact interval `[ζ₁,ζ₂]` and the right-unbounded interval `[ζ₁,∞)` -/

/-- The ambient `(ζ, x)` fixed-point slice over `[ζ₁,ζ₂]`. -/
noncomputable def stockOwnSζ (β γh η γr ζ₁ ζ₂ : ℝ) : Set (ℝ × ℝ) :=
  stockOwnSζOn (Set.Icc ζ₁ ζ₂) β γh η γr

/-- The ambient `(ζ, x)` fixed-point slice over `[ζ₁,∞)`. -/
noncomputable def stockOwnSζIci (β γh η γr ζ₁ : ℝ) : Set (ℝ × ℝ) :=
  stockOwnSζOn (Set.Ici ζ₁) β γh η γr

/-- The compact-interval slice is connected under the small-strength
threshold at its left endpoint `ζ₁`. -/
theorem isConnected_stockOwnSζ {γh γr η ζ₁ ζ₂ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2) :
    IsConnected (stockOwnSζ β γh η γr ζ₁ ζ₂) := by
  unfold stockOwnSζ
  exact isConnected_stockOwnSζOn hγh hη hγr hβ hζ₁
    (fun a ha => lt_of_lt_of_le hζ₁ ha.1) (isConnected_Icc hζle)
    (fun a ha => ha.1) hsmall

/-- The compact-interval slice projects onto all of `[ζ₁,ζ₂]`, without any
uniqueness assumption. -/
theorem fst_stockOwnSζ {γh γr η ζ₁ ζ₂ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) :
    Prod.fst '' stockOwnSζ β γh η γr ζ₁ ζ₂ = Set.Icc ζ₁ ζ₂ := by
  unfold stockOwnSζ
  exact fst_stockOwnSζOn hγh hη hγr hβ (fun a ha => lt_of_lt_of_le hζ₁ ha.1)

/-- Every component of the compact-interval slice is the whole slice. -/
theorem connectedComponentIn_stockOwnSζ {γh γr η ζ₁ ζ₂ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζ β γh η γr ζ₁ ζ₂) :
    connectedComponentIn (stockOwnSζ β γh η γr ζ₁ ζ₂) p =
      stockOwnSζ β γh η γr ζ₁ ζ₂ :=
  (isConnected_stockOwnSζ hγh hη hγr hβ hζ₁ hζle hsmall).2.connectedComponentIn hp

/-- Every component of the compact-interval slice projects onto `[ζ₁,ζ₂]`. -/
theorem fst_connectedComponentIn_stockOwnSζ {γh γr η ζ₁ ζ₂ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζ β γh η γr ζ₁ ζ₂) :
    Prod.fst '' connectedComponentIn (stockOwnSζ β γh η γr ζ₁ ζ₂) p =
      Set.Icc ζ₁ ζ₂ := by
  rw [connectedComponentIn_stockOwnSζ hγh hη hγr hβ hζ₁ hζle hsmall hp]
  exact fst_stockOwnSζ hγh hη hγr hβ hζ₁

/-- The right-unbounded slice `[ζ₁,∞)` is connected under the small-strength
threshold at `ζ₁`. -/
theorem isConnected_stockOwnSζIci {γh γr η ζ₁ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2) :
    IsConnected (stockOwnSζIci β γh η γr ζ₁) := by
  unfold stockOwnSζIci
  exact isConnected_stockOwnSζOn hγh hη hγr hβ hζ₁
    (fun a ha => lt_of_lt_of_le hζ₁ ha) isConnected_Ici
    (fun a ha => ha) hsmall

/-- The right-unbounded slice projects onto `[ζ₁,∞)`, without uniqueness. -/
theorem fst_stockOwnSζIci {γh γr η ζ₁ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) :
    Prod.fst '' stockOwnSζIci β γh η γr ζ₁ = Set.Ici ζ₁ := by
  unfold stockOwnSζIci
  exact fst_stockOwnSζOn hγh hη hγr hβ (fun a ha => lt_of_lt_of_le hζ₁ ha)

/-- Every component of the right-unbounded slice is the whole slice. -/
theorem connectedComponentIn_stockOwnSζIci {γh γr η ζ₁ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζIci β γh η γr ζ₁) :
    connectedComponentIn (stockOwnSζIci β γh η γr ζ₁) p =
      stockOwnSζIci β γh η γr ζ₁ :=
  (isConnected_stockOwnSζIci hγh hη hγr hβ hζ₁ hsmall).2.connectedComponentIn hp

/-- Every component of the right-unbounded slice projects onto `[ζ₁,∞)`. -/
theorem fst_connectedComponentIn_stockOwnSζIci {γh γr η ζ₁ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁)
    (hsmall : β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSζIci β γh η γr ζ₁) :
    Prod.fst '' connectedComponentIn (stockOwnSζIci β γh η γr ζ₁) p =
      Set.Ici ζ₁ := by
  rw [connectedComponentIn_stockOwnSζIci hγh hη hγr hβ hζ₁ hsmall hp]
  exact fst_stockOwnSζIci hγh hη hγr hβ hζ₁

/-! ## Explicit endpoint threshold in the two powers -/

/-- The ratio and cross-multiplied forms of the small-strength threshold are
equivalent at positive hold loss. -/
theorem zeta_small_threshold_ratio_iff {γh ζ γr η β : ℝ}
    (hH : 0 < stockHoldLoss γh ζ γr η) :
    β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) ≤ 4 * Real.log 2 ↔
      β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
        4 * Real.log 2 * stockHoldLoss γh ζ γr η := by
  rw [← mul_div_assoc, div_le_iff₀ hH]

/-- The explicit small-strength threshold at the left endpoint `ζ₁`, with
`S = (1 + γh^ζ₁)^(-η/ζ₁)` and `c = 2^(-η/ζ₁)`. -/
theorem zeta_small_threshold_explicit_at_endpoint {γh ζ₁ γr η β : ℝ}
    (hH : 0 < stockHoldLoss γh ζ₁ γr η)
    (hsmall : β * (γr * (1 - (stockStartCount γh ζ₁) ^ (-(η / ζ₁))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η / ζ₁)))) ≤
      4 * Real.log 2 * ((stockStartCount γh ζ₁) ^ (-(η / ζ₁)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η / ζ₁)))) :
    β * ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2 := by
  rw [zeta_small_threshold_ratio_iff hH]
  rw [stockUseLoss_sub_stockHoldLoss_eq_powers, stockHoldLoss_eq_powers]
  exact hsmall

/-- Connectedness of the compact ζ-slice under the explicit two-power
threshold `S = (1 + γh^ζ₁)^(-η/ζ₁)`, `c = 2^(-η/ζ₁)` at `ζ₁`. -/
theorem isConnected_stockOwnSζ_of_explicit_threshold {γh γr η ζ₁ ζ₂ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁) (hζle : ζ₁ ≤ ζ₂)
    (hsmall : β * (γr * (1 - (stockStartCount γh ζ₁) ^ (-(η / ζ₁))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η / ζ₁)))) ≤
      4 * Real.log 2 * ((stockStartCount γh ζ₁) ^ (-(η / ζ₁)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η / ζ₁)))) :
    IsConnected (stockOwnSζ β γh η γr ζ₁ ζ₂) := by
  have hH : 0 < stockHoldLoss γh ζ₁ γr η := stockHoldLoss_pos hγh.le hγr
  exact isConnected_stockOwnSζ hγh hη hγr hβ hζ₁ hζle
    (zeta_small_threshold_explicit_at_endpoint hH hsmall)

/-- Connectedness of the right-unbounded ζ-slice under the explicit two-power
threshold at its left endpoint `ζ₁`. -/
theorem isConnected_stockOwnSζIci_of_explicit_threshold {γh γr η ζ₁ β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hζ₁ : 0 < ζ₁)
    (hsmall : β * (γr * (1 - (stockStartCount γh ζ₁) ^ (-(η / ζ₁))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η / ζ₁)))) ≤
      4 * Real.log 2 * ((stockStartCount γh ζ₁) ^ (-(η / ζ₁)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η / ζ₁)))) :
    IsConnected (stockOwnSζIci β γh η γr ζ₁) := by
  have hH : 0 < stockHoldLoss γh ζ₁ γr η := stockHoldLoss_pos hγh.le hγr
  exact isConnected_stockOwnSζIci hγh hη hγr hβ hζ₁
    (zeta_small_threshold_explicit_at_endpoint hH hsmall)

end SafeAgents.StockChain.OwnFixedPoint.ZetaSlice
