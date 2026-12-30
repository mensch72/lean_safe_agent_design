import Trial.Power.OwnReference.MonotoneParameterProjection
import Trial.Power.OwnReference.StockOwnEtaSlice

/-!
# General-strength projection of the zero-`η` component

At `η = 0` the hold and use continuation losses coincide, so the own-reference
map is constant `1/2` on the whole fibre.  Since it is nondecreasing in `η`
for `η ≥ 0`, the monotone-parameter zero-set projection theorem connects
`(0, 1/2)` to the least fixed point at every compact endpoint `T ≥ 0`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralEtaStrengthProjection

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
open SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.AbstractParameterHomotopy

/-! ## The degenerate exponent `η = 0` -/

/-- At `η = 0` the hold-tail loss equals the use-tail loss. -/
theorem stockHoldTailLoss_zero_eta (γh ζ γr : ℝ) :
    stockHoldTailLoss γh ζ γr 0 = stockUseTailLoss γr := by
  unfold stockHoldTailLoss stockUseTailLoss
  simp [Real.rpow_zero]

/-- At `η = 0` the full hold loss equals the full use loss. -/
theorem stockHoldLoss_zero_eta (γh ζ γr : ℝ) :
    stockHoldLoss γh ζ γr 0 = stockUseLoss γh ζ γr 0 := by
  simp only [stockHoldLoss, stockUseLoss, stockHoldTailLoss_zero_eta]

/-- At `η = 0` the hold continuation power equals the use continuation power. -/
theorem stockHoldAfter_zero_eta (γh ζ γr : ℝ) :
    stockHoldAfter γh ζ γr 0 = stockUseAfter γr := by
  unfold stockHoldAfter stockUseAfter
  rw [stockHoldTailLoss_zero_eta]

/-- At `η = 0` the own-reference map is identically `1/2`. -/
theorem stockOwnNext_zero_eta (γh ζ γr β x : ℝ) :
    stockOwnNext γh ζ γr 0 β x = 1 / 2 := by
  unfold stockOwnNext
  rw [stockHoldAfter_zero_eta]
  set E : ℝ :=
    Real.exp (stockPowerScore β (stockOwnRef γh ζ γr 0 x) (stockUseAfter γr))
  have hE : E ≠ 0 := Real.exp_ne_zero _
  change E / (E + E) = 1 / 2
  field_simp [hE]
  ring

/-- The fixed points at `η = 0` are exactly the midpoint `1/2`. -/
theorem stockOwnFixedPoint_zero_eta_iff (γh ζ γr β x : ℝ) :
    stockOwnFixedPoint γh ζ γr 0 β x ↔ x = 1 / 2 := by
  unfold stockOwnFixedPoint
  rw [stockOwnNext_zero_eta]

/-- For nonnegative `η`, the own-reference map stays above `1/2`. -/
theorem stockOwnNext_ge_half_of_eta_nonneg {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hη : 0 ≤ η) (x : ℝ) :
    1 / 2 ≤ stockOwnNext γh ζ γr η β x := by
  by_cases hη0 : η = 0
  · subst η
    rw [stockOwnNext_zero_eta]
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    exact stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh (div_pos hηpos hζ) hγr).le x

/-! ## The compact `η` slice from `0` to an arbitrary nonnegative endpoint -/

/-- The packaged own-reference map restricted to `η ∈ [a,b]`, for `a ≥ 0`. -/
noncomputable def etaIccMapNonneg (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 ≤ a)
    (η : Set.Icc a b) (y : StockOwnFibre) : StockOwnFibre :=
  ⟨stockOwnNext γh ζ γr (η : ℝ) β (y : ℝ),
    stockOwnNext_ge_half_of_eta_nonneg hγh hζ hγr hβ (ha.trans η.2.1) (y : ℝ),
    (Order.stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr)
      (η := (η : ℝ)) (β := β) (x := (y : ℝ))).le⟩

/-- Restriction to a compact nonnegative `η` interval preserves joint continuity. -/
theorem continuous_etaIccMapNonneg (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      etaIccMapNonneg γh ζ γr β hγh hζ hγr hβ ha p.1 p.2) := by
  apply Continuous.subtype_mk
  have hmap : Continuous (fun p : Set.Icc a b × StockOwnFibre =>
      ((p.1 : ℝ), (p.2 : StockOwnFibre))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hcont := (EtaSlice.continuous_stockOwnNext_eta_unit
    (γh := γh) (ζ := ζ) (γr := γr) (β := β) hγh hζ hγr).comp hmap
  simpa only [Function.comp_def] using hcont

/-- Fixed points of the restricted subtype map are exactly the scalar fixed points. -/
theorem etaIccMapNonneg_eq_self_iff (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) {η : Set.Icc a b} {y : StockOwnFibre} :
    etaIccMapNonneg γh ζ γr β hγh hζ hγr hβ ha η y = y ↔
      stockOwnFixedPoint γh ζ γr η.1 β y.1 := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change stockOwnNext γh ζ γr (η : ℝ) β (y : ℝ) = (y : ℝ) at hval
    unfold stockOwnFixedPoint
    exact hval.symm
  · intro h
    apply Subtype.ext
    change stockOwnNext γh ζ γr (η : ℝ) β (y : ℝ) = (y : ℝ)
    unfold stockOwnFixedPoint at h
    exact h.symm

/-- The ambient `η` slice over `[a,b]` is the image of the restricted subtype
fixed-point graph, for `a ≥ 0`. -/
theorem image_fixedPointGraph_etaIccMapNonneg (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    (fun p : Set.Icc a b × StockOwnFibre => ((p.1 : ℝ), (p.2 : ℝ))) ''
        fixedPointGraph (etaIccMapNonneg γh ζ γr β hγh hζ hγr hβ ha) =
      stockOwnSηIcc β γh ζ γr a b := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨η, y⟩
    change etaIccMapNonneg γh ζ γr β hγh hζ hγr hβ ha η y = y at hp
    exact ⟨η.2, y.2,
      (etaIccMapNonneg_eq_self_iff γh ζ γr β hγh hζ hγr hβ ha).1 hp⟩
  · intro hq
    rcases q with ⟨η, y⟩
    rcases hq with ⟨hη, hy, hfix⟩
    let η' : Set.Icc a b := ⟨η, hη⟩
    let y' : StockOwnFibre := ⟨y, hy⟩
    refine ⟨(η', y'), ?_, rfl⟩
    exact (etaIccMapNonneg_eq_self_iff γh ζ γr β hγh hζ hγr hβ ha).2 hfix

/-- The compact `η` slice over any nonnegative interval is compact. -/
theorem isCompact_stockOwnSηIcc_nonneg (γh ζ γr β : ℝ)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {a b : ℝ} (ha : 0 ≤ a) :
    IsCompact (stockOwnSηIcc β γh ζ γr a b) := by
  rw [← image_fixedPointGraph_etaIccMapNonneg γh ζ γr β hγh hζ hγr hβ ha]
  exact (isCompact_fixedPointGraph
    (continuous_etaIccMapNonneg γh ζ γr β hγh hζ hγr hβ ha)).image (by fun_prop)

/-! ## Projection of the zero-exponent component -/

set_option maxHeartbeats 800000 in
/-- The component through `(0, 1/2)` of the compact `η` slice over `[0,T]`
projects onto the whole interval, at arbitrary strength `β ≥ 0`. -/
theorem fst_connectedComponentIn_stockOwnSηIcc_zero_of_general
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {T : ℝ} (hT : 0 ≤ T) :
    Prod.fst '' connectedComponentIn (stockOwnSηIcc β γh ζ γr 0 T) (0, 1 / 2) =
      Set.Icc 0 T := by
  by_cases hT0 : T = 0
  · subst T
    have hS : stockOwnSηIcc β γh ζ γr 0 0 = {(0, (1 / 2 : ℝ))} := by
      ext p
      constructor
      · rintro ⟨hp1, hp2, hfix⟩
        have hp1' : p.1 = 0 := by
          have h1 := hp1.1
          have h2 := hp1.2
          linarith
        have hfix' : stockOwnFixedPoint γh ζ γr 0 β p.2 := by
          rw [← hp1']
          exact hfix
        have hp2' : p.2 = 1 / 2 :=
          (stockOwnFixedPoint_zero_eta_iff γh ζ γr β p.2).1 hfix'
        exact Set.mem_singleton_iff.2 (Prod.ext hp1' hp2')
      · intro hp
        rw [Set.mem_singleton_iff] at hp
        rcases hp with rfl
        refine ⟨⟨le_rfl, le_rfl⟩, by norm_num, ?_⟩
        unfold stockOwnFixedPoint
        rw [stockOwnNext_zero_eta]
    have hmem0 : (0, (1 / 2 : ℝ)) ∈ stockOwnSηIcc β γh ζ γr 0 0 := by
      refine ⟨⟨le_rfl, le_rfl⟩, by norm_num, ?_⟩
      unfold stockOwnFixedPoint
      rw [stockOwnNext_zero_eta]
    apply Set.Subset.antisymm
    · rintro r ⟨p, hp, rfl⟩
      have hpS : p ∈ stockOwnSηIcc β γh ζ γr 0 0 :=
        connectedComponentIn_subset _ _ hp
      rw [hS] at hpS
      rw [Set.mem_singleton_iff] at hpS
      rcases hpS with rfl
      exact ⟨le_rfl, le_rfl⟩
    · intro r hr
      have hr0 : r = 0 := by
        have h1 := hr.1
        have h2 := hr.2
        linarith
      subst r
      exact ⟨(0, (1 / 2 : ℝ)), mem_connectedComponentIn hmem0, rfl⟩
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hθT : 0 < T / ζ := div_pos hTpos hζ
    let yT : ℝ := stockOwnLeast γh ζ γr T β
    let g : ℝ → ℝ → ℝ := fun t x => stockOwnNext γh ζ γr t β x - x
    let S : Set (ℝ × ℝ) := stockOwnSηIcc β γh ζ γr 0 T
    change Prod.fst '' connectedComponentIn S (0, 1 / 2) = Set.Icc 0 T
    have hyTfix : stockOwnFixedPoint γh ζ γr T β yT := by
      simpa only [yT] using stockOwnLeast_fixedPoint hγh hθT hγr hβ
    have hyTmem : yT ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      simpa only [yT, Set.mem_Icc] using stockOwnLeast_mem hγh hθT hγr hβ
    have hScompact : IsCompact S :=
      isCompact_stockOwnSηIcc_nonneg γh ζ γr β hγh hζ hγr hβ
        (a := 0) (b := T) (le_refl 0)
    have hbase : S ⊆ Set.Icc 0 T ×ˢ Set.Icc (1 / 2 : ℝ) 1 := by
      intro p hp
      exact ⟨hp.1, hp.2.1⟩
    have hzero : ∀ p ∈ S, g p.1 p.2 = 0 := by
      intro p hp
      have hfix := hp.2.2
      unfold stockOwnFixedPoint at hfix
      dsimp only [g]
      linarith
    have hofzero : ∀ t x : ℝ, t ∈ Set.Icc 0 T → x ∈ Set.Icc (1 / 2 : ℝ) 1 →
        g t x = 0 → (t, x) ∈ S := by
      intro t x ht hx hg
      refine ⟨ht, hx, ?_⟩
      unfold stockOwnFixedPoint
      dsimp only [g] at hg
      linarith
    have hcont_prod : Continuous (fun q : Set.Icc (0 : ℝ) T × StockOwnFibre =>
        stockOwnNext γh ζ γr (q.1 : ℝ) β (q.2 : ℝ)) := by
      have hmap : Continuous (fun q : Set.Icc (0 : ℝ) T × StockOwnFibre =>
          ((q.1 : ℝ), (q.2 : StockOwnFibre))) :=
        (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      have h := (EtaSlice.continuous_stockOwnNext_eta_unit
        (γh := γh) (ζ := ζ) (γr := γr) (β := β) hγh hζ hγr).comp hmap
      simpa only [Function.comp_def] using h
    have hgcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.Icc (1 / 2 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let φ : (Set.Icc (0 : ℝ) T ×ˢ (Set.Icc (1 / 2 : ℝ) 1) : Set (ℝ × ℝ)) →
          Set.Icc (0 : ℝ) T × StockOwnFibre :=
        fun q => ⟨⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩⟩
      have hφ : Continuous φ := by
        apply Continuous.prodMk
        · apply Continuous.subtype_mk
          exact continuous_fst.comp continuous_subtype_val
        · apply Continuous.subtype_mk
          exact continuous_snd.comp continuous_subtype_val
      have h1 : Continuous (fun q : (Set.Icc (0 : ℝ) T ×ˢ
          (Set.Icc (1 / 2 : ℝ) 1) : Set (ℝ × ℝ)) =>
          stockOwnNext γh ζ γr (q.1.1 : ℝ) β (q.1.2 : ℝ)) :=
        hcont_prod.comp (f := φ) hφ
      have h2 : Continuous (fun q : (Set.Icc (0 : ℝ) T ×ˢ
          (Set.Icc (1 / 2 : ℝ) 1) : Set (ℝ × ℝ)) => (q.1.2 : ℝ)) :=
        continuous_snd.comp continuous_subtype_val
      change Continuous (fun q : (Set.Icc (0 : ℝ) T ×ˢ
          (Set.Icc (1 / 2 : ℝ) 1) : Set (ℝ × ℝ)) =>
          stockOwnNext γh ζ γr (q.1.1 : ℝ) β (q.1.2 : ℝ) - (q.1.2 : ℝ))
      exact h1.sub h2
    have hg_mono : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT,
        ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
          t₁ ≤ t₂ → g t₁ x ≤ g t₂ x := by
      intro x hx t₁ ht₁ t₂ ht₂ hle
      have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hx.1], hx.2.trans hyTmem.2⟩
      dsimp only [g]
      apply sub_le_sub_right
      by_cases ht10 : t₁ = 0
      · subst t₁
        rw [stockOwnNext_zero_eta]
        exact stockOwnNext_ge_half_of_eta_nonneg hγh hζ hγr hβ ht₂.1 x
      · have ht1pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm ht10)
        exact stockOwnNext_le_of_eta_le hγh hζ ht1pos hle hγr hβ hxunit
    have hac : g 0 (1 / 2) = 0 := by
      dsimp only [g]
      rw [stockOwnNext_zero_eta]
      norm_num
    have hbd : g T yT = 0 := by
      dsimp only [g]
      have hfix' := hyTfix
      unfold stockOwnFixedPoint at hfix'
      linarith
    have ha_neg : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT, g 0 x ≤ 0 := by
      intro x hx
      dsimp only [g]
      rw [stockOwnNext_zero_eta]
      linarith [hx.1]
    have hb_pos : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT, 0 ≤ g T x := by
      intro x hx
      dsimp only [g]
      exact zero_le_stockOwnNext_sub_self_of_le_least hγh hθT hγr hβ hx
    exact fst_connectedComponentIn_of_isCompact_of_monotone_of_endpoint_signs
      hT hyTmem.1 hyTmem.2 hScompact hbase hzero hofzero hgcont hg_mono
      hac hbd ha_neg hb_pos

end SafeAgents.StockChain.OwnFixedPoint.GeneralEtaStrengthProjection
