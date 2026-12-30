import Trial.Power.Axioms.TwoRatesStockOwnSmallBeta
import Trial.Power.Axioms.TwoRatesStockOwnLimit
import Trial.Power.Axioms.TwoRatesStockOwnOrder
import Trial.Power.Axioms.AbstractFixedPointSelection

/-!
# Small-strength fixed-point branches in the human-stock parameter

Throughout this file `ζ`, `η` and `γr` are positive and `β` is nonnegative.
The uniform bound is obtained by cross-multiplication; no limiting argument in
`γh` is needed.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammahSlice

open Set Filter
open scoped Topology

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

variable {γh ζ γr η β x y : ℝ}

/-- The pure hold loss as a quadratic polynomial in `γr`. -/
theorem stockHoldLoss_eq_gammah_quadratic (γh ζ γr η : ℝ) :
    stockHoldLoss γh ζ γr η =
      (stockStartCount γh ζ) ^ (-(η / ζ)) * (1 + γr) +
        (2 : ℝ) ^ (-(η / ζ)) * γr ^ 2 := by
  simp only [stockHoldLoss, stockHoldTailLoss]
  ring

/-- The use-minus-hold loss gap as a quadratic polynomial in `γr`. -/
theorem stockUseLoss_sub_stockHoldLoss_eq_gammah_quadratic (γh ζ γr η : ℝ) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      γr * (1 - (stockStartCount γh ζ) ^ (-(η / ζ))) +
        γr ^ 2 * (1 - (2 : ℝ) ^ (-(η / ζ))) := by
  simp only [stockUseLoss, stockHoldLoss, stockUseTailLoss, stockHoldTailLoss]
  ring

/-- The second negative power lies strictly between zero and one. -/
theorem two_rpow_neg_div_pos_lt_one_gammahSlice {ζ η : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) :
    0 < (2 : ℝ) ^ (-(η / ζ)) ∧ (2 : ℝ) ^ (-(η / ζ)) < 1 := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hθ)⟩

/-- The first negative power lies strictly between zero and one when `γh > 0`. -/
theorem stockStartCount_rpow_neg_div_pos_lt_one_gammahSlice {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) :
    0 < (stockStartCount γh ζ) ^ (-(η / ζ)) ∧
      (stockStartCount γh ζ) ^ (-(η / ζ)) < 1 := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hpow : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
  have hA : 1 < stockStartCount γh ζ := by
    unfold stockStartCount
    linarith
  exact ⟨Real.rpow_pos_of_pos (stockStartCount_pos hγh.le) _,
    Real.rpow_lt_one_of_one_lt_of_neg hA (neg_neg_of_pos hθ)⟩

/-- Cross-multiplied form of the uniform `S → 0` loss-ratio bound. -/
theorem gammah_loss_cross_bound {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    (2 : ℝ) ^ (-(η / ζ)) * γr ^ 2 *
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      (γr + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr ^ 2) *
        stockHoldLoss γh ζ γr η := by
  let S := (stockStartCount γh ζ) ^ (-(η / ζ))
  let c := (2 : ℝ) ^ (-(η / ζ))
  let N := γr + (1 - c) * γr ^ 2
  have hS : 0 < S :=
    (stockStartCount_rpow_neg_div_pos_lt_one_gammahSlice hγh hζ hη).1
  have hc : 0 < c := (two_rpow_neg_div_pos_lt_one_gammahSlice hζ hη).1
  have hc1 : c ≤ 1 := (two_rpow_neg_div_pos_lt_one_gammahSlice hζ hη).2.le
  have hN : 0 ≤ N := by
    exact add_nonneg hγr.le
      (mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg γr))
  rw [stockUseLoss_sub_stockHoldLoss_eq_gammah_quadratic,
    stockHoldLoss_eq_gammah_quadratic]
  change c * γr ^ 2 * (γr * (1 - S) + γr ^ 2 * (1 - c)) ≤
    N * (S * (1 + γr) + c * γr ^ 2)
  have hfactor : N * (S * (1 + γr) + c * γr ^ 2) -
      c * γr ^ 2 * (γr * (1 - S) + γr ^ 2 * (1 - c)) =
      S * (N * (1 + γr) + c * γr ^ 3) := by
    dsimp [N]
    ring
  have hnonneg : 0 ≤ S * (N * (1 + γr) + c * γr ^ 3) := by
    apply mul_nonneg hS.le
    exact add_nonneg (mul_nonneg hN (by linarith))
      (mul_nonneg hc.le (pow_nonneg hγr.le 3))
  have hdiff : 0 ≤ N * (S * (1 + γr) + c * γr ^ 2) -
      c * γr ^ 2 * (γr * (1 - S) + γr ^ 2 * (1 - c)) := by
    rw [hfactor]
    exact hnonneg
  linarith

/-- The two explicit forms of the uniform loss-ratio constant agree. -/
theorem gammah_loss_ratio_constant_eq {γr c : ℝ} (hγr : 0 < γr) (hc : 0 < c) :
    (γr + (1 - c) * γr ^ 2) / (c * γr ^ 2) =
      (1 + (1 - c) * γr) / (c * γr) := by
  field_simp [hc.ne', hγr.ne']

/-- Uniform bound on the loss gap over all positive `γh`, with fixed positive
`ζ`, `η` and `γr`. -/
theorem stockUseLoss_sub_stockHoldLoss_le_gammah_ratio {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      ((1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) /
        ((2 : ℝ) ^ (-(η / ζ)) * γr)) * stockHoldLoss γh ζ γr η := by
  let c := (2 : ℝ) ^ (-(η / ζ))
  let N := γr + (1 - c) * γr ^ 2
  have hc : 0 < c := (two_rpow_neg_div_pos_lt_one_gammahSlice hζ hη).1
  have hcross := gammah_loss_cross_bound hγh hζ hη hγr
  have hratio : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      (N / (c * γr ^ 2)) * stockHoldLoss γh ζ γr η := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc (pow_pos hγr 2))]
    convert hcross using 1 <;> ring
  rw [show (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) /
      ((2 : ℝ) ^ (-(η / ζ)) * γr) = N / (c * γr ^ 2) by
    exact (gammah_loss_ratio_constant_eq hγr hc).symm]
  exact hratio

/-- The explicit small-strength hypothesis implies the universal loss form of
the small-beta criterion, uniformly in positive `γh`. -/
theorem gammah_small_beta_implies_loss_bound {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr)) :
    β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η := by
  let c := (2 : ℝ) ^ (-(η / ζ))
  let K := (1 + (1 - c) * γr) / (c * γr)
  have hc : 0 < c := (two_rpow_neg_div_pos_lt_one_gammahSlice hζ hη).1
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hD := stockUseLoss_sub_stockHoldLoss_le_gammah_ratio hγh hζ hη hγr
  have hβK : β * K ≤ 4 * Real.log 2 := by
    rw [show β * K = (β * (1 + (1 - c) * γr)) / (c * γr) by
      dsimp [K]
      ring]
    exact (div_le_iff₀ (mul_pos hc hγr)).2 (by simpa [c, mul_assoc] using hsmall)
  change β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤ _
  calc
    β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)
        ≤ β * (K * stockHoldLoss γh ζ γr η) :=
      mul_le_mul_of_nonneg_left (by simpa [K, c] using hD) hβ
    _ = (β * K) * stockHoldLoss γh ζ γr η := by ring
    _ ≤ (4 * Real.log 2) * stockHoldLoss γh ζ γr η :=
      mul_le_mul_of_nonneg_right hβK hH.le
    _ = 4 * Real.log 2 * stockHoldLoss γh ζ γr η := by ring

/-- Uniform uniqueness for every positive `γh` under the explicit small-strength
threshold. -/
theorem stockOwnFixedPoint_unique_of_gammah_small_beta {γh ζ γr η β x y : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr))
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y) : x = y := by
  exact SmallBeta.stockOwnFixedPoint_unique_of_small_beta hγh (div_pos hη hζ)
    hγr.le hβ (gammah_small_beta_implies_loss_bound hγh hζ hη hγr hβ hsmall) hx hy

/-- Existence and uniqueness for every positive `γh` under the explicit
small-strength threshold. -/
theorem existsUnique_stockOwnFixedPoint_of_gammah_small_beta {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr)) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact SmallBeta.existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ
    (div_pos hη hζ) hγr.le hβ
    (gammah_small_beta_implies_loss_bound hγh hζ hη hγr hβ hsmall)

/-- Joint continuity in positive `γh` and the hold probability on `[1/2,1]`. -/
theorem continuous_stockOwnNext_gammah_unit {ζ γr η β : ℝ} (hγr : 0 < γr) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnNext p.1.1 ζ γr η β p.2.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hγhpos : 0 < p.1.1 := p.1.2
  have hγhcont : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      q.1.1) p := by fun_prop
  have hxcont : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      q.2.1) p := by fun_prop
  have hpow : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      q.1.1 ^ ζ) p := hγhcont.rpow_const (Or.inl hγhpos.ne')
  have hstart : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockStartCount q.1.1 ζ) p := by
    unfold stockStartCount
    exact continuousAt_const.add hpow
  have hS : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      (stockStartCount q.1.1 ζ) ^ (-(η / ζ))) p :=
    hstart.rpow_const (Or.inl (stockStartCount_pos (ζ := ζ) hγhpos.le).ne')
  have hTail : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldTailLoss q.1.1 ζ γr η) p := by
    unfold stockHoldTailLoss
    exact hS.add continuousAt_const
  have hH : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldLoss q.1.1 ζ γr η) p := by
    unfold stockHoldLoss
    exact hS.add (continuousAt_const.mul hTail)
  have hU : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseLoss q.1.1 ζ γr η) p := by
    unfold stockUseLoss stockUseTailLoss
    exact hS.add continuousAt_const
  have hLoss : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnLoss q.1.1 ζ γr η q.2.1) p := by
    unfold stockOwnLoss
    exact (hxcont.mul hH).add ((continuousAt_const.sub hxcont).mul hU)
  have hxunit : p.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [p.2.2.1], p.2.2.2⟩
  have hLoss_ne : stockOwnLoss p.1.1 ζ γr η p.2.1 ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγhpos.le hγr.le hxunit).ne'
  have href : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockOwnRef q.1.1 ζ γr η q.2.1) p := by
    unfold stockOwnRef
    exact (hLoss.logb hLoss_ne).neg
  have hTail_ne : stockHoldTailLoss p.1.1 ζ γr η ≠ 0 :=
    (stockHoldTailLoss_pos hγhpos.le hγr.le).ne'
  have hHoldAfter : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockHoldAfter q.1.1 ζ γr η) p := by
    unfold stockHoldAfter
    exact (hTail.logb hTail_ne).neg
  have hUseAfter : ContinuousAt (fun _ : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockUseAfter γr) p := continuousAt_const
  have hscoreH : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef q.1.1 ζ γr η q.2.1)
        (stockHoldAfter q.1.1 ζ γr η)) p := by
    have hsub : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef q.1.1 ζ γr η q.2.1 - stockHoldAfter q.1.1 ζ γr η) p :=
      href.sub hHoldAfter
    have hmax : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef q.1.1 ζ γr η q.2.1 - stockHoldAfter q.1.1 ζ γr η)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  have hscoreU : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      stockPowerScore β (stockOwnRef q.1.1 ζ γr η q.2.1) (stockUseAfter γr)) p := by
    have hsub : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        stockOwnRef q.1.1 ζ γr η q.2.1 - stockUseAfter γr) p :=
      href.sub hUseAfter
    have hmax : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
        max 0 (stockOwnRef q.1.1 ζ γr η q.2.1 - stockUseAfter γr)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_const.mul hmax
  unfold stockOwnNext
  exact hscoreH.rexp.div (hscoreH.rexp.add hscoreU.rexp) (by positivity)

/-- The own-reference map as a self-map of `[1/2,1]`, parameterized by positive `γh`. -/
noncomputable def gammahOwnNext {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (γh : Set.Ioi (0 : ℝ)) (y : Set.Icc (1 / 2 : ℝ) 1) :
    Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨stockOwnNext γh.1 ζ γr η β y.1,
    stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter γh.2 (div_pos hη hζ) hγr.le).le y.1,
    (Order.stockOwnNext_lt_one (γh := γh.1) (ζ := ζ) (γr := γr) (η := η)
      (β := β) y.1).le⟩

/-- Fixed points of the subtype-valued map are exactly the scalar fixed points. -/
theorem gammahOwnNext_eq_self_iff {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    {γh : Set.Ioi (0 : ℝ)} {y : Set.Icc (1 / 2 : ℝ) 1} :
    gammahOwnNext hζ hη hγr hβ γh y = y ↔
      stockOwnFixedPoint γh.1 ζ γr η β y.1 := by
  constructor
  · intro h
    have hval := congrArg (fun z : Set.Icc (1 / 2 : ℝ) 1 => z.1) h
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    unfold stockOwnFixedPoint at h
    apply Subtype.ext
    exact h.symm

/-- Joint continuity of the subtype-valued own-reference map. -/
theorem continuous_gammahOwnNext {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 =>
      gammahOwnNext hζ hη hγr hβ p.1 p.2) := by
  apply Continuous.subtype_mk
  exact continuous_stockOwnNext_gammah_unit hγr

/-- Fibre-wise existence and uniqueness for the subtype-valued map. -/
theorem existsUnique_gammahOwnNext {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr))
    (γh : Set.Ioi (0 : ℝ)) :
    ∃! y : Set.Icc (1 / 2 : ℝ) 1, gammahOwnNext hζ hη hγr hβ γh y = y := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_stockOwnFixedPoint_of_gammah_small_beta
    γh.2 hζ hη hγr hβ hsmall
  have hxmem : x ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨stockOwnFixedPoint_ge_half γh.2 (div_pos hη hζ) hγr.le hβ hx,
      (stockOwnFixedPoint_bounds hx).2.le⟩
  let y : Set.Icc (1 / 2 : ℝ) 1 := ⟨x, hxmem⟩
  refine ⟨y, (gammahOwnNext_eq_self_iff hζ hη hγr hβ).2 hx, ?_⟩
  intro z hz
  have hz' : stockOwnFixedPoint γh.1 ζ γr η β z.1 :=
    (gammahOwnNext_eq_self_iff hζ hη hγr hβ).1 hz
  apply Subtype.ext
  exact huniq z.1 hz'

/-- The small-strength γh family has a continuous unique-fixed-point selection. -/
theorem exists_continuous_gammah_fixedPointSelection {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr)) :
    ∃ f : Set.Ioi (0 : ℝ) → Set.Icc (1 / 2 : ℝ) 1,
      Continuous f ∧
      (∀ γh, gammahOwnNext hζ hη hγr hβ γh (f γh) = f γh) ∧
      ∀ γh y, gammahOwnNext hζ hη hγr hβ γh y = y → y = f γh := by
  exact SafeAgents.AbstractParameterHomotopy.exists_continuous_fixedPointSelection
    (continuous_gammahOwnNext hζ hη hγr hβ)
    (existsUnique_gammahOwnNext hζ hη hγr hβ hsmall)

/-- The full subtype fixed-point graph is connected. -/
theorem isConnected_gammah_fixedPointGraph {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr)) :
    IsConnected (SafeAgents.AbstractParameterHomotopy.fixedPointGraph
      (gammahOwnNext hζ hη hγr hβ)) := by
  letI : ConnectedSpace (Set.Ioi (0 : ℝ)) := Subtype.connectedSpace isConnected_Ioi
  exact SafeAgents.AbstractParameterHomotopy.isConnected_fixedPointGraph
    (continuous_gammahOwnNext hζ hη hγr hβ)
    (existsUnique_gammahOwnNext hζ hη hγr hβ hsmall)

/-- Every connected component through a point of the subtype fixed-point graph
is the whole graph. -/
theorem connectedComponentIn_gammah_fixedPointGraph {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr))
    {p : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1}
    (hp : p ∈ SafeAgents.AbstractParameterHomotopy.fixedPointGraph
      (gammahOwnNext hζ hη hγr hβ)) :
    connectedComponentIn (SafeAgents.AbstractParameterHomotopy.fixedPointGraph
      (gammahOwnNext hζ hη hγr hβ)) p =
        SafeAgents.AbstractParameterHomotopy.fixedPointGraph
          (gammahOwnNext hζ hη hγr hβ) := by
  letI : ConnectedSpace (Set.Ioi (0 : ℝ)) := Subtype.connectedSpace isConnected_Ioi
  exact (SafeAgents.AbstractParameterHomotopy.isConnected_fixedPointGraph
    (continuous_gammahOwnNext hζ hη hγr hβ)
    (existsUnique_gammahOwnNext hζ hη hγr hβ hsmall)).2.connectedComponentIn hp

/-- The subtype fixed-point graph and each of its components project onto all
positive `γh`. -/
theorem fst_connectedComponentIn_gammah_fixedPointGraph {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr))
    {p : Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1}
    (hp : p ∈ SafeAgents.AbstractParameterHomotopy.fixedPointGraph
      (gammahOwnNext hζ hη hγr hβ)) :
    Prod.fst '' connectedComponentIn
      (SafeAgents.AbstractParameterHomotopy.fixedPointGraph
        (gammahOwnNext hζ hη hγr hβ)) p = Set.univ := by
  rw [connectedComponentIn_gammah_fixedPointGraph hζ hη hγr hβ hsmall hp]
  exact SafeAgents.AbstractParameterHomotopy.fst_fixedPointGraph
    (existsUnique_gammahOwnNext hζ hη hγr hβ hsmall)

/-- The ambient `(γh, x)` fixed-point slice over positive `γh`. -/
def stockOwnSγh (β ζ γr η : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint p.1 ζ γr η β p.2}

/-- Coercion from subtype coordinates to the ambient plane. -/
def gammahFixedPointCoe :
    Set.Ioi (0 : ℝ) × Set.Icc (1 / 2 : ℝ) 1 → ℝ × ℝ :=
  fun p => (p.1.1, p.2.1)

/-- The subtype-to-ambient coercion is continuous. -/
theorem continuous_gammahFixedPointCoe : Continuous gammahFixedPointCoe := by
  unfold gammahFixedPointCoe
  fun_prop

/-- The ambient slice is exactly the image of the subtype fixed-point graph. -/
theorem stockOwnSγh_eq_image_gammah_fixedPointGraph {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β) :
    stockOwnSγh β ζ γr η = gammahFixedPointCoe ''
      (SafeAgents.AbstractParameterHomotopy.fixedPointGraph
        (gammahOwnNext hζ hη hγr hβ)) := by
  ext p
  constructor
  · rintro ⟨hpγh, hpy, hfix⟩
    let γh : Set.Ioi (0 : ℝ) := ⟨p.1, hpγh⟩
    let y : Set.Icc (1 / 2 : ℝ) 1 := ⟨p.2, hpy⟩
    refine ⟨(γh, y), ?_, rfl⟩
    change gammahOwnNext hζ hη hγr hβ γh y = y
    exact (gammahOwnNext_eq_self_iff hζ hη hγr hβ).2 hfix
  · rintro ⟨q, hq, rfl⟩
    rcases q with ⟨γh, y⟩
    change gammahOwnNext hζ hη hγr hβ γh y = y at hq
    exact ⟨γh.2, y.2, (gammahOwnNext_eq_self_iff hζ hη hγr hβ).1 hq⟩

/-- Under the uniform small-strength threshold, the ambient γh slice is connected. -/
theorem isConnected_stockOwnSγh {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr)) :
    IsConnected (stockOwnSγh β ζ γr η) := by
  rw [stockOwnSγh_eq_image_gammah_fixedPointGraph hζ hη hγr hβ]
  exact (isConnected_gammah_fixedPointGraph hζ hη hγr hβ hsmall).image _
    continuous_gammahFixedPointCoe.continuousOn

/-- The ambient γh slice projects onto all positive `γh`. -/
theorem fst_stockOwnSγh {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr)) :
    Prod.fst '' stockOwnSγh β ζ γr η = Set.Ioi 0 := by
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro ha
    have hapos : 0 < a := ha
    let γh : Set.Ioi (0 : ℝ) := ⟨a, hapos⟩
    obtain ⟨y, hy, _⟩ := existsUnique_gammahOwnNext hζ hη hγr hβ hsmall γh
    have hfix : stockOwnFixedPoint a ζ γr η β (y : ℝ) :=
      (gammahOwnNext_eq_self_iff (ζ := ζ) (γr := γr) (η := η) (β := β)
        hζ hη hγr hβ (γh := γh) (y := y)).1 hy
    exact ⟨(a, (y : ℝ)), ⟨hapos, y.2, hfix⟩, rfl⟩

/-- Every component through a point of the small-strength ambient slice is the
whole slice. -/
theorem connectedComponentIn_stockOwnSγh {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr))
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSγh β ζ γr η) :
    connectedComponentIn (stockOwnSγh β ζ γr η) p = stockOwnSγh β ζ γr η :=
  (isConnected_stockOwnSγh hζ hη hγr hβ hsmall).2.connectedComponentIn hp

/-- The connected component through any point of the small-strength ambient
γh slice projects onto `(0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnSγh {ζ γr η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) (hβ : 0 ≤ β)
    (hsmall : β * (1 + (1 - (2 : ℝ) ^ (-(η / ζ))) * γr) ≤
      4 * Real.log 2 * ((2 : ℝ) ^ (-(η / ζ)) * γr))
    {p : ℝ × ℝ} (hp : p ∈ stockOwnSγh β ζ γr η) :
    Prod.fst '' connectedComponentIn (stockOwnSγh β ζ γr η) p = Set.Ioi 0 := by
  rw [connectedComponentIn_stockOwnSγh hζ hη hγr hβ hsmall hp]
  exact fst_stockOwnSγh hζ hη hγr hβ hsmall

end SafeAgents.StockChain.OwnFixedPoint.GammahSlice
