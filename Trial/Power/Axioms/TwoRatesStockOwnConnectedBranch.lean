import Trial.Power.Axioms.TwoRatesStockOwnFilledGraph

/-!
# The connected fixed-point component through `(0, 1 / 2)`

The own-reference fixed-point equation can be solved for the strength whenever
the kink difference is nonzero.  If the reference at `1 / 2` is above the use
power, monotonicity of the reference makes the kink difference negative on the
whole interval `[1 / 2, 1)`.  The resulting strength-parametrized graph is a
connected subset of the fixed-point set.  Otherwise `1 / 2` is a fixed point at
every strength, and the horizontal half-line supplies the connected branch.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.M3ConnectedBranch

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph
open SafeAgents.StockChain.OwnFixedPoint.SaddleNode
open Filter Set
open scoped Topology

/-- The strength obtained by solving the logarithmic fixed-point equation for
`β`, at a point where the kink difference is nonzero. -/
noncomputable def branchStrength (γh ζ γr η x : ℝ) : ℝ :=
  Real.log ((1 - x) / x) / stockOwnDelta γh ζ γr η x

/-- The point on the strength-parametrized fixed-point curve with second
coordinate `x`. -/
noncomputable def branchPoint (γh ζ γr η x : ℝ) : ℝ × ℝ :=
  (branchStrength γh ζ γr η x, x)

/-- The continuous candidate fixed-point branch over `[1 / 2, 1)`. -/
noncomputable def fixedPointBranch (γh ζ γr η : ℝ) : Set (ℝ × ℝ) :=
  branchPoint γh ζ γr η '' Set.Ico (1 / 2) 1

/-- Above-use reference at `1 / 2` propagates to a strictly negative kink
throughout `[1 / 2, 1)`. -/
lemma delta_neg_of_mem_Ico {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ico (1 / 2) 1) :
    stockOwnDelta γh ζ γr η x < 0 := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr
  have hxunit : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
  have hhalfunit : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hr : stockOwnRef γh ζ γr η (1 / 2) ≤ stockOwnRef γh ζ γr η x :=
    stockOwnRef_monotoneOn_unit hγh hθ hγr hhalfunit hxunit hx.1
  have hrx : stockUseAfter γr < stockOwnRef γh ζ γr η x := href.trans_le hr
  have hne : stockOwnDelta γh ζ γr η x ≠ 0 := by
    intro hzero
    have hle := (stockOwnDelta_eq_zero_iff (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (x := x) hℓ).mp hzero
    linarith
  exact lt_of_le_of_ne
    (stockOwnDelta_nonpos (γh := γh) (ζ := ζ) (γr := γr) (η := η) (x := x) hℓ.le)
    hne

/-- The strength coordinate of the candidate branch is nonnegative. -/
lemma branchStrength_nonneg {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ico (1 / 2) 1) :
    0 ≤ branchStrength γh ζ γr η x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hratio0 : 0 ≤ (1 - x) / x := (div_pos (by linarith [hx.2]) hx0).le
  have hratio1 : (1 - x) / x ≤ 1 := (div_le_iff₀ hx0).2 (by linarith [hx.1])
  exact div_nonneg_of_nonpos (Real.log_nonpos hratio0 hratio1)
    (delta_neg_of_mem_Ico hγh hθ hγr href hx).le

/-- Every point of the candidate branch is an own-reference fixed point. -/
lemma fixedPoint_branchStrength {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ico (1 / 2) 1) :
    stockOwnFixedPoint γh ζ γr η (branchStrength γh ζ γr η x) x := by
  rw [stockOwnFixedPoint_iff_log]
  refine ⟨by linarith [hx.1], hx.2, ?_⟩
  have hδ := delta_neg_of_mem_Ico hγh hθ hγr href hx
  simpa only [branchStrength] using
    (div_mul_cancel₀ (Real.log ((1 - x) / x)) hδ.ne)

/-- The strength coordinate is continuous on `[1 / 2, 1)` in the above-use
reference regime. -/
lemma continuousOn_branchStrength {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    ContinuousOn (branchStrength γh ζ γr η) (Set.Ico (1 / 2) 1) := by
  have hsub : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.le⟩
  have hδcont : ContinuousOn (stockOwnDelta γh ζ γr η) (Set.Ico (1 / 2) 1) :=
    (stockOwnDelta_continuousOn (ζ := ζ) (η := η) hγh.le hγr).mono hsub
  have hδne : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, stockOwnDelta γh ζ γr η x ≠ 0 :=
    fun _ hx => (delta_neg_of_mem_Ico hγh hθ hγr href hx).ne
  have hratio : ContinuousOn (fun x : ℝ => (1 - x) / x) (Set.Ico (1 / 2) 1) := by
    apply ContinuousOn.div (continuousOn_const.sub continuousOn_id) continuousOn_id
    intro x hx
    change x ≠ 0
    linarith [hx.1]
  have hlog : ContinuousOn (fun x : ℝ => Real.log ((1 - x) / x))
      (Set.Ico (1 / 2) 1) := by
    apply hratio.log
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact (div_pos (by linarith [hx.2]) hx0).ne'
  change ContinuousOn (fun x : ℝ =>
    Real.log ((1 - x) / x) / stockOwnDelta γh ζ γr η x) (Set.Ico (1 / 2) 1)
  simpa only [Pi.div_def] using hlog.div hδcont hδne

/-- The candidate branch is preconnected: it is a continuous image of an
interval. -/
lemma isPreconnected_fixedPointBranch {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    IsPreconnected (fixedPointBranch γh ζ γr η) := by
  apply isPreconnected_Ico.image
  exact (continuousOn_branchStrength hγh hθ hγr href).prodMk continuousOn_id

/-- The candidate branch starts at `(0, 1 / 2)`. -/
lemma zero_half_mem_fixedPointBranch (γh ζ γr η : ℝ) :
    (0, 1 / 2) ∈ fixedPointBranch γh ζ γr η := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  norm_num [branchPoint, fixedPointBranch, branchStrength]

/-- In the above-use reference regime, the candidate branch lies in `stockOwnS`. -/
lemma fixedPointBranch_subset_stockOwnS {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    fixedPointBranch γh ζ γr η ⊆ stockOwnS γh ζ γr η := by
  rintro p ⟨x, hx, rfl⟩
  exact ⟨branchStrength_nonneg hγh hθ hγr href hx, hx.1, hx.2.le,
    fixedPoint_branchStrength hγh hθ hγr href hx⟩

/-- **Global connected fixed-point branch.**  For positive stock parameters,
the connected component of `stockOwnS` through `(0, 1 / 2)` meets every
nonnegative strength.  In particular, its strength projection contains
`[0, ∞)`, even when the least fixed-point branch has a jump. -/
theorem ici_zero_subset_fst_connectedComponentIn_stockOwnS
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Set.Ici 0 ⊆ Prod.fst ''
      connectedComponentIn (stockOwnS γh ζ γr η) (0, 1 / 2) := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr
  by_cases href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)
  · have hcomp : fixedPointBranch γh ζ γr η ⊆
        connectedComponentIn (stockOwnS γh ζ γr η) (0, 1 / 2) :=
      (isPreconnected_fixedPointBranch hγh hθ hγr href).subset_connectedComponentIn
        (zero_half_mem_fixedPointBranch γh ζ γr η)
        (fixedPointBranch_subset_stockOwnS hγh hθ hγr href)
    intro β hβ
    obtain ⟨x, hfix, hxhalf, hx1⟩ :=
      exists_stockOwnFixedPoint hγh hζ hθ hγr hβ
    have hx : x ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hxhalf, hx1⟩
    have hδ := delta_neg_of_mem_Ico hγh hθ hγr href hx
    have hlog := (stockOwnFixedPoint_iff_log.mp hfix).2.2
    have hβeq : β = branchStrength γh ζ γr η x := by
      simpa only [branchStrength] using (eq_div_iff hδ.ne).2 hlog
    refine ⟨branchPoint γh ζ γr η x, hcomp ⟨x, hx, rfl⟩, ?_⟩
    simpa only [branchPoint] using hβeq.symm
  · have hrefle : stockOwnRef γh ζ γr η (1 / 2) ≤ stockUseAfter γr :=
      le_of_not_gt href
    have hcont : Continuous (fun β : ℝ => (β, (1 / 2 : ℝ))) :=
      continuous_id.prodMk continuous_const
    have hpre : IsPreconnected ((fun β : ℝ => (β, (1 / 2 : ℝ))) '' Set.Ici (0 : ℝ)) :=
      isPreconnected_Ici.image _ hcont.continuousOn
    have hcomp : (fun β : ℝ => (β, 1 / 2)) '' Set.Ici 0 ⊆
        connectedComponentIn (stockOwnS γh ζ γr η) (0, 1 / 2) := by
      apply hpre.subset_connectedComponentIn
      · exact ⟨0, by norm_num, by norm_num⟩
      · rintro p ⟨β, hβ, rfl⟩
        exact ⟨hβ, by norm_num, by norm_num,
          stockOwnFixedPoint_half hℓ.le hrefle⟩
    intro β hβ
    exact ⟨(β, 1 / 2), hcomp ⟨β, hβ, rfl⟩, rfl⟩

/-- The strength projection of this connected component is exactly `[0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnS {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Prod.fst '' connectedComponentIn (stockOwnS γh ζ γr η) (0, 1 / 2) =
      Set.Ici 0 := by
  apply Set.Subset.antisymm
  · rintro β ⟨p, hp, rfl⟩
    exact (connectedComponentIn_subset (stockOwnS γh ζ γr η) (0, 1 / 2) hp).1
  · exact ici_zero_subset_fst_connectedComponentIn_stockOwnS hγh hζ hθ hγr

/-- The general component theorem is non-vacuous at the exact saddle-node
parameters, where the least branch is discontinuous. -/
theorem ici_zero_subset_fst_connectedComponentIn_stockOwnS_saddle :
    Set.Ici 0 ⊆ Prod.fst ''
      connectedComponentIn
        (stockOwnS saddleGammaH 1 (17 / 10) saddleTheta) (0, 1 / 2) := by
  exact ici_zero_subset_fst_connectedComponentIn_stockOwnS
    saddleGammaH_pos (by norm_num) (by simpa using saddleTheta_pos) (by norm_num)

end SafeAgents.StockChain.OwnFixedPoint.M3ConnectedBranch
