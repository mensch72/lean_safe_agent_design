import Trial.Power.OwnReference.StockOwnGeneralStrengthSlices
import Trial.Power.OwnReference.StockOwnEtaGeneralProjection
import Trial.Power.OwnReference.CompactExhaustion

/-!
# General-strength projection of the zero-`γh` component

At `γh = 0` the first negative power is one.  On the unit fibre the own loss is
then at least the use-tail loss, so the clipped reference gap vanishes and the
own-reference map is constantly `1/2`.  Monotonicity in nonnegative `γh` and the
least fixed point at a positive right endpoint give the endpoint signs for the
monotone-parameter projection theorem.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralGammahStrengthProjection

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaGammah
open SafeAgents.StockChain.OwnFixedPoint.GeneralStrengthSlices
open SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
open SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.AbstractParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.CompactExhaustion

/-! ## The degenerate boundary `γh = 0` -/

/-- The first negative power is one at zero human stock. -/
theorem stockStartCount_rpow_neg_div_zero_gammah {ζ η : ℝ} (hζ : 0 < ζ) :
    (stockStartCount 0 ζ) ^ (-(η / ζ)) = 1 := by
  simp [stockStartCount, Real.zero_rpow hζ.ne']

/-- At `γh = 0`, the own loss is the use-tail loss plus a nonnegative quadratic
term on the unit fibre. -/
theorem stockUseTailLoss_le_stockOwnLoss_zero_gammah {ζ γr η x : ℝ}
    (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockUseTailLoss γr ≤ stockOwnLoss 0 ζ γr η x := by
  have hc : 0 ≤ (2 : ℝ) ^ (-(η / ζ)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hfactor : 0 ≤ 1 - x + x * (2 : ℝ) ^ (-(η / ζ)) :=
    add_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hx.1 hc)
  calc
    stockUseTailLoss γr ≤ stockUseTailLoss γr +
        γr ^ 2 * (1 - x + x * (2 : ℝ) ^ (-(η / ζ))) :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg γr) hfactor)
    _ = stockOwnLoss 0 ζ γr η x := by
      rw [stockOwnLoss_eq_expanded, stockStartCount_rpow_neg_div_zero_gammah hζ]
      unfold stockUseTailLoss
      ring

/-- At `γh = 0`, the own reference is below the use continuation power on the
unit fibre. -/
theorem stockOwnRef_le_useAfter_zero_gammah {ζ γr η x : ℝ}
    (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockOwnRef 0 ζ γr η x ≤ stockUseAfter γr := by
  have hle := stockUseTailLoss_le_stockOwnLoss_zero_gammah (η := η) hζ hγr hx
  have hU : 0 < stockUseTailLoss γr := stockUseTailLoss_pos hγr
  have hL : 0 < stockOwnLoss 0 ζ γr η x := hU.trans_le hle
  unfold stockOwnRef stockUseAfter
  rw [neg_le_neg_iff]
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hU hL).2 hle

/-- The own-reference map is identically `1/2` on the unit fibre at `γh = 0`. -/
theorem stockOwnNext_zero_gammah {ζ γr η β x : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockOwnNext 0 ζ γr η β x = 1 / 2 := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter 0 ζ γr η :=
    stockUseAfter_le_stockHoldAfter_zero hζ hη hγr
  have hr := stockOwnRef_le_useAfter_zero_gammah (η := η) (x := x) hζ hγr hx
  rw [stockOwnNext_eq_stockLogistic_gap, stockRefGap_eq_zero_of_le hℓ hr,
    mul_zero, stockLogistic_zero]

/-- The only fixed point at `γh = 0` is `1/2`, for every strength. -/
theorem stockOwnFixedPoint_zero_gammah_iff {ζ γr η β x : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) :
    stockOwnFixedPoint 0 ζ γr η β x ↔ x = 1 / 2 := by
  constructor
  · intro hfix
    have hx := stockOwnFixedPoint_bounds hfix
    have hnext := stockOwnNext_zero_gammah (β := β) (x := x) hζ hη hγr
      ⟨hx.1.le, hx.2.le⟩
    unfold stockOwnFixedPoint at hfix
    exact hfix.trans hnext
  · rintro rfl
    unfold stockOwnFixedPoint
    exact (stockOwnNext_zero_gammah (β := β) (x := (1 / 2 : ℝ)) hζ hη hγr
      (by norm_num)).symm

/-- For nonnegative `γh`, the own-reference map stays above `1/2`. -/
theorem stockOwnNext_ge_half_of_gammah_nonneg {γh ζ γr η β : ℝ}
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (x : ℝ) : 1 / 2 ≤ stockOwnNext γh ζ γr η β x :=
  stockOwnNext_ge_half hβ
    (stockUseAfter_le_stockHoldAfter_of_nonneg hγh hζ hη hγr) x

/-! ## Projection of the zero-`γh` component -/

set_option maxHeartbeats 800000 in
/-- The component through `(0, 1/2)` of the compact `γh` slice over `[0,T]`
projects onto the whole interval, at arbitrary strength `β ≥ 0`. -/
theorem fst_connectedComponentIn_stockOwnSγhIcc_zero_of_general
    (ζ γr η β : ℝ) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {T : ℝ} (hT : 0 ≤ T) :
    Prod.fst '' connectedComponentIn (stockOwnSγhIcc β ζ γr η 0 T) (0, 1 / 2) =
      Set.Icc 0 T := by
  by_cases hT0 : T = 0
  · subst T
    have hS : stockOwnSγhIcc β ζ γr η 0 0 = {(0, (1 / 2 : ℝ))} := by
      ext p
      constructor
      · rintro ⟨hp1, hp2, hfix⟩
        have hp1' : p.1 = 0 := by
          have h1 := hp1.1
          have h2 := hp1.2
          linarith
        have hfix' : stockOwnFixedPoint 0 ζ γr η β p.2 := by
          rw [← hp1']
          exact hfix
        have hp2' : p.2 = 1 / 2 :=
          (stockOwnFixedPoint_zero_gammah_iff (β := β) (x := p.2) hζ hη hγr).1 hfix'
        exact Set.mem_singleton_iff.2 (Prod.ext hp1' hp2')
      · intro hp
        rw [Set.mem_singleton_iff] at hp
        rcases hp with rfl
        refine ⟨⟨le_rfl, le_rfl⟩, by norm_num, ?_⟩
        exact (stockOwnFixedPoint_zero_gammah_iff (β := β) (x := (1 / 2 : ℝ))
          hζ hη hγr).2 rfl
    have hmem0 : (0, (1 / 2 : ℝ)) ∈ stockOwnSγhIcc β ζ γr η 0 0 := by
      refine ⟨⟨le_rfl, le_rfl⟩, by norm_num, ?_⟩
      exact (stockOwnFixedPoint_zero_gammah_iff (β := β) (x := (1 / 2 : ℝ))
        hζ hη hγr).2 rfl
    apply Set.Subset.antisymm
    · rintro r ⟨p, hp, rfl⟩
      have hpS : p ∈ stockOwnSγhIcc β ζ γr η 0 0 :=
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
    let yT : ℝ := stockOwnLeast T ζ γr η β
    let g : ℝ → ℝ → ℝ := fun t x => stockOwnNext t ζ γr η β x - x
    let S : Set (ℝ × ℝ) := stockOwnSγhIcc β ζ γr η 0 T
    change Prod.fst '' connectedComponentIn S (0, 1 / 2) = Set.Icc 0 T
    have hyTfix : stockOwnFixedPoint T ζ γr η β yT := by
      simpa only [yT] using stockOwnLeast_fixedPoint hTpos (div_pos hη hζ) hγr hβ
    have hyTmem : yT ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      simpa only [yT, Set.mem_Icc] using stockOwnLeast_mem hTpos (div_pos hη hζ) hγr hβ
    have hScompact : IsCompact S :=
      isCompact_stockOwnSγhIcc ζ γr η β hζ hη hγr hβ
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
        stockOwnNext (q.1 : ℝ) ζ γr η β (q.2 : ℝ)) := by
      have h := (continuous_gammahIccMap ζ γr η β hζ hη hγr hβ
        (a := 0) (b := T) (le_refl 0)).subtype_val
      simpa only [gammahIccMap] using h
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
          stockOwnNext (q.1.1 : ℝ) ζ γr η β (q.1.2 : ℝ)) :=
        hcont_prod.comp (f := φ) hφ
      have h2 : Continuous (fun q : (Set.Icc (0 : ℝ) T ×ˢ
          (Set.Icc (1 / 2 : ℝ) 1) : Set (ℝ × ℝ)) => (q.1.2 : ℝ)) :=
        continuous_snd.comp continuous_subtype_val
      change Continuous (fun q : (Set.Icc (0 : ℝ) T ×ˢ
          (Set.Icc (1 / 2 : ℝ) 1) : Set (ℝ × ℝ)) =>
          stockOwnNext (q.1.1 : ℝ) ζ γr η β (q.1.2 : ℝ) - (q.1.2 : ℝ))
      exact h1.sub h2
    have hg_mono : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT,
        ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
          t₁ ≤ t₂ → g t₁ x ≤ g t₂ x := by
      intro x hx t₁ ht₁ t₂ ht₂ hle
      have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hx.1], hx.2.trans hyTmem.2⟩
      dsimp only [g]
      apply sub_le_sub_right
      exact stockOwnNext_le_of_gammah_le_nonneg ht₁.1 hle hζ hη hγr hβ hxunit
    have hac : g 0 (1 / 2) = 0 := by
      dsimp only [g]
      rw [stockOwnNext_zero_gammah hζ hη hγr (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]
      norm_num
    have hbd : g T yT = 0 := by
      dsimp only [g]
      have hfix' := hyTfix
      unfold stockOwnFixedPoint at hfix'
      linarith
    have ha_neg : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT, g 0 x ≤ 0 := by
      intro x hx
      have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hx.1], hx.2.trans hyTmem.2⟩
      dsimp only [g]
      rw [stockOwnNext_zero_gammah hζ hη hγr hxunit]
      linarith [hx.1]
    have hb_pos : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT, 0 ≤ g T x := by
      intro x hx
      dsimp only [g]
      exact zero_le_stockOwnNext_sub_self_of_le_least hTpos (div_pos hη hζ) hγr hβ hx
    exact fst_connectedComponentIn_of_isCompact_of_monotone_of_endpoint_signs
      hT hyTmem.1 hyTmem.2 hScompact hbase hzero hofzero hgcont hg_mono
      hac hbd ha_neg hb_pos

/-- The full own-reference fixed-point slice over nonnegative `γh`. -/
def stockOwnSγhNonneg (β ζ γr η : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ici 0 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint p.1 ζ γr η β p.2}

/-- The zero-boundary midpoint belongs to every compact zero-based `γh` slice. -/
theorem mem_stockOwnSγhIcc_zero_half (ζ γr η β : ℝ)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) {T : ℝ} (hT : 0 ≤ T) :
    (0, 1 / 2) ∈ stockOwnSγhIcc β ζ γr η 0 T := by
  refine ⟨⟨le_rfl, hT⟩, by norm_num, ?_⟩
  exact (stockOwnFixedPoint_zero_gammah_iff (β := β) (x := (1 / 2 : ℝ))
    hζ hη hγr).2 rfl

/-- A compact zero-based `γh` slice is contained in the full nonnegative slice. -/
theorem stockOwnSγhIcc_subset_stockOwnSγhNonneg {β ζ γr η T : ℝ} :
    stockOwnSγhIcc β ζ γr η 0 T ⊆ stockOwnSγhNonneg β ζ γr η := by
  intro q hq
  exact ⟨hq.1.1, hq.2.1, hq.2.2⟩

/-- The zero-boundary component in the full nonnegative `γh` slice projects
onto `[0,∞)`, at arbitrary strength. -/
theorem fst_connectedComponentIn_stockOwnSγhNonneg_zero_of_general
    (ζ γr η β : ℝ) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    Prod.fst '' connectedComponentIn (stockOwnSγhNonneg β ζ γr η) (0, 1 / 2) =
      Set.Ici 0 := by
  apply image_connectedComponentIn_eq_of_compact_exhaustion
    (S := stockOwnSγhNonneg β ζ γr η)
    (T := fun t : Set.Ici (0 : ℝ) => stockOwnSγhIcc β ζ γr η 0 t.1)
    (p := (0, 1 / 2)) (f := Prod.fst) (A := Set.Ici 0)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · intro t
    exact mem_stockOwnSγhIcc_zero_half ζ γr η β hζ hη hγr t.2
  · intro t
    exact stockOwnSγhIcc_subset_stockOwnSγhNonneg
  · intro r hr
    refine ⟨⟨r, hr⟩, ?_⟩
    change r ∈ Prod.fst '' connectedComponentIn
      (stockOwnSγhIcc β ζ γr η 0 r) (0, 1 / 2)
    rw [fst_connectedComponentIn_stockOwnSγhIcc_zero_of_general
      ζ γr η β hζ hη hγr hβ hr]
    exact ⟨hr, le_rfl⟩

end SafeAgents.StockChain.OwnFixedPoint.GeneralGammahStrengthProjection
