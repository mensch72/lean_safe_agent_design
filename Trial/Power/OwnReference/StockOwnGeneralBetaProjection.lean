import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness
import Trial.Power.OwnReference.ZeroSetProjection
import Trial.Power.OwnReference.StockOwnComparativeStatics
import Trial.Power.OwnReference.StockOwnParameterInfrastructure
import Mathlib.Topology.Connected.Clopen

/-!
# Projection of the initial own-reference component

The proof uses connected horizontal fibres, rather than trying to continue one
fixed-point branch through a fold.  A compact zero set whose second projection
is surjective and whose horizontal fibres are preconnected is connected.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralBetaProjection

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

/-- The initial component projects onto every compact nonnegative `γr` interval,
for arbitrary nonnegative strength. -/
theorem fst_connectedComponentIn_stockOwnSγrIcc_of_general_beta
    (γh ζ η β : ℝ) (hγh : 0 < γh) (_hζ : 0 < ζ) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {T : ℝ} (hT : 0 ≤ T) :
    Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η 0 T)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Icc 0 T := by
  let x₀ : ℝ := stockLogistic (β * stockHoldAfter γh ζ 0 η)
  let yT : ℝ := stockOwnGreatest γh ζ T η β
  let g : ℝ → ℝ → ℝ := fun r x => stockOwnNext γh ζ r η β x - x
  let S : Set (ℝ × ℝ) := stockOwnSγrIcc β γh ζ η 0 T
  let S' : Set (ℝ × ℝ) := S ∩ (Prod.snd ⁻¹' Set.Icc yT x₀)
  change Prod.fst '' connectedComponentIn S (0, x₀) = Set.Icc 0 T
  have hx₀fix : stockOwnFixedPoint γh ζ 0 η β x₀ := by
    simpa only [x₀] using stockOwnFixedPoint_zero_discount hγh hθ β
  have hyTfix : stockOwnFixedPoint γh ζ T η β yT := by
    simpa only [yT] using stockOwnGreatest_fixedPoint hγh hθ hT hβ
  have hyTmem : yT ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [yT, Set.mem_Icc] using stockOwnGreatest_mem hγh hθ hT hβ
  have hx₀mem : x₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor
    · exact stockOwnFixedPoint_ge_half hγh hθ (le_refl 0) hβ hx₀fix
    · exact (stockLogistic_lt_one _).le
  have fixed_of_g_zero {r x : ℝ} (h : g r x = 0) :
      stockOwnFixedPoint γh ζ r η β x := by
    rw [stockOwnFixedPoint]
    dsimp only [g] at h
    linarith
  have g_zero_of_fixed {r x : ℝ} (h : stockOwnFixedPoint γh ζ r η β x) :
      g r x = 0 := by
    rw [stockOwnFixedPoint] at h
    dsimp only [g]
    linarith
  have hg_zero (x : ℝ) : g 0 x = x₀ - x := by
    simp only [g, x₀, stockOwnNext_zero_discount hγh hθ]
  have hg_anti {x r₁ r₂ : ℝ} (hx : x ∈ Set.Icc 0 1)
      (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) : g r₂ x ≤ g r₁ x := by
    dsimp only [g]
    exact sub_le_sub_right
      (SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics.stockOwnNext_le_of_gammar_le
        hγh hθ hr₁ hr hβ hx) x
  have hyx : yT ≤ x₀ := by
    by_contra! hxy
    have hxunit : yT ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hyTmem.1], hyTmem.2⟩
    have hle := hg_anti hxunit (le_refl 0) hT
    rw [g_zero_of_fixed hyTfix, hg_zero] at hle
    linarith
  have hx_physical {x : ℝ} (hx : x ∈ Set.Icc yT x₀) :
      x ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨hyTmem.1.trans hx.1, hx.2.trans hx₀mem.2⟩
  have hx_unit {x : ℝ} (hx : x ∈ Set.Icc yT x₀) : x ∈ Set.Icc 0 1 :=
    ⟨by linarith [(hx_physical hx).1], (hx_physical hx).2⟩
  have hgcont_r {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
      ContinuousOn (fun r => g r x) (Set.Icc 0 T) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hxunit : x ∈ Set.Icc 0 1 := ⟨by linarith [hx.1], hx.2⟩
    have hloss : stockOwnLoss γh ζ r η x ≠ 0 :=
      (stockOwnLoss_pos_of_mem_Icc hγh.le hr0 hxunit).ne'
    have hhold : stockHoldTailLoss γh ζ r η ≠ 0 :=
      (stockHoldTailLoss_pos hγh.le hr0).ne'
    have huse : stockUseTailLoss r ≠ 0 := (stockUseTailLoss_pos hr0).ne'
    have hjoint := SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy.continuousAt_stockOwnNext_gammaR_pair
      (γh := γh) (ζ := ζ) (η := η) (β := β) (γr := r) (y := x) hloss hhold huse
    have hsub : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (r, x) := by
      dsimp only [g]
      exact hjoint.sub continuousAt_snd
    have hcomp := hsub.comp (f := fun r : ℝ => (r, x)) (x := r)
      (continuousAt_id.prodMk continuousAt_const)
    apply ContinuousAt.continuousWithinAt
    simpa only [Function.comp_def] using hcomp
  have hgcont_T : ContinuousOn (fun x => g T x) (Set.Icc 0 1) := by
    have h := continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := T) (η := η)
      hγh.le hT β
    exact h.sub continuousOn_id
  have hgT_neg {x : ℝ} (hx : x ∈ Set.Icc yT x₀) (hxy : yT < x) : g T x < 0 := by
    have hxunit : x ∈ Set.Icc 0 1 := hx_unit hx
    have hg1 : g T 1 < 0 := by
      have h := stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := T) (η := η) (β := β) 1
      dsimp only [g]
      linarith
    have hgne : g T x ≠ 0 := by
      intro hz
      have hle := le_stockOwnGreatest_of_fixedPoint hγh hθ hT hβ (fixed_of_g_zero hz)
      change x ≤ yT at hle
      exact (not_le_of_gt hxy) hle
    by_contra! hn
    have hcont : ContinuousOn (fun z => g T z) (Set.Icc x 1) :=
      hgcont_T.mono (fun z hz => ⟨by linarith [hxunit.1, hz.1], hz.2⟩)
    have hmem : (0 : ℝ) ∈ Set.Icc (g T 1) (g T x) := ⟨hg1.le, hn⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hxunit.2 hcont hmem
    have hle := le_stockOwnGreatest_of_fixedPoint hγh hθ hT hβ (fixed_of_g_zero hgz)
    change z ≤ yT at hle
    linarith [hz.1]

  have hT0 : (T, yT) ∈ S := by
    refine ⟨⟨hT, le_rfl⟩, hyTmem, hyTfix⟩
  have hzeroT : g T yT = 0 := g_zero_of_fixed hyTfix
  have hS'compact : IsCompact S' := by
    have hScomp : IsCompact S :=
      isCompact_stockOwnSγrIcc γh ζ η β hγh hθ hβ (a := 0) (b := T) (le_refl 0)
    exact IsCompact.inter_right hScomp (isClosed_Icc.preimage continuous_snd)
  have hsurj : ∀ x ∈ Set.Icc yT x₀, ∃ r : ℝ, (r, x) ∈ S' := by
    intro x hx
    by_cases hxx0 : x = x₀
    · subst x
      exact ⟨0, ⟨⟨⟨le_rfl, hT⟩, hx₀mem, hx₀fix⟩, ⟨hyx, le_rfl⟩⟩⟩
    · have hxx0le : x < x₀ := lt_of_le_of_ne hx.2 hxx0
      rcases lt_or_eq_of_le hx.1 with hxy | hyxeq
      · have hxphys := hx_physical hx
        have hg0 : 0 < g 0 x := by
          rw [hg_zero]
          linarith
        have hgT : g T x < 0 := hgT_neg hx hxy
        have hcont : ContinuousOn (fun r => g r x) (Set.Icc 0 T) := hgcont_r hxphys
        have hmem : (0 : ℝ) ∈ Set.Icc (g T x) (g 0 x) := ⟨hgT.le, hg0.le⟩
        obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hT hcont hmem
        refine ⟨r, ⟨?_, hx⟩⟩
        exact ⟨hr, hxphys, fixed_of_g_zero hgr⟩
      · subst x
        exact ⟨T, ⟨⟨⟨hT, le_rfl⟩, hyTmem, hyTfix⟩, ⟨le_rfl, hyx⟩⟩⟩
  have hfibre : ∀ x ∈ Set.Icc yT x₀, IsPreconnected {r : ℝ | (r, x) ∈ S'} := by
    intro x hx
    rw [isPreconnected_iff_ordConnected]
    refine ⟨?out⟩
    intro r₁ hr₁ r₂ hr₂ r hr₁r₂
    have hr₁r : r₁ ≤ r := hr₁r₂.1
    have hr₂r : r ≤ r₂ := hr₁r₂.2
    have hxu := hx_unit hx
    have hr1mem : r₁ ∈ Set.Icc 0 T := hr₁.1.1
    have hr2mem : r₂ ∈ Set.Icc 0 T := hr₂.1.1
    have hz1 : g r₁ x = 0 := g_zero_of_fixed hr₁.1.2.2
    have hz2 : g r₂ x = 0 := g_zero_of_fixed hr₂.1.2.2
    have hanti1 : g r x ≤ g r₁ x :=
      hg_anti hxu hr1mem.1 hr₁r
    have hanti2 : g r₂ x ≤ g r x :=
      hg_anti hxu (hr1mem.1.trans hr₁r) hr₂r
    have hz : g r x = 0 := le_antisymm (by linarith) (by linarith)
    have hr0T : r ∈ Set.Icc 0 T := ⟨hr1mem.1.trans hr₁r, hr₂r.trans hr2mem.2⟩
    exact ⟨⟨hr0T, hx_physical hx, fixed_of_g_zero hz⟩, hr₁.2⟩
  have hS'conn : IsConnected S' :=
    isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre
      hyx hS'compact (fun p hp => ⟨mem_univ _, hp.2⟩) hsurj hfibre
  have hS'mem : (0, x₀) ∈ S' :=
    ⟨⟨⟨le_rfl, hT⟩, hx₀mem, hx₀fix⟩, ⟨hyx, le_rfl⟩⟩
  have hS'sub : S' ⊆ S := inter_subset_left
  have hsub_comp : S' ⊆ connectedComponentIn S (0, x₀) :=
    hS'conn.isPreconnected.subset_connectedComponentIn hS'mem hS'sub
  have hfstS' : Prod.fst '' S' = Set.Icc 0 T := by
    apply Set.Subset.antisymm
    · rintro r ⟨p, hp, rfl⟩
      exact hp.1.1
    · have hpre : IsPreconnected (Prod.fst '' S') :=
        hS'conn.isPreconnected.image _ continuous_fst.continuousOn
      have h0 : (0 : ℝ) ∈ Prod.fst '' S' := ⟨(0, x₀), hS'mem, rfl⟩
      have hTmem' : (T, yT) ∈ S' := ⟨hT0, ⟨le_rfl, hyx⟩⟩
      have hTm : (T : ℝ) ∈ Prod.fst '' S' := ⟨(T, yT), hTmem', rfl⟩
      intro r hr
      exact hpre.Icc_subset h0 hTm hr
  have hfstC : Prod.fst '' connectedComponentIn S (0, x₀) = Set.Icc 0 T := by
    apply Set.Subset.antisymm
    · rintro r ⟨p, hp, rfl⟩
      exact (connectedComponentIn_subset S (0, x₀) hp).1
    · rw [← hfstS']
      exact Set.image_mono hsub_comp
  exact hfstC

/-- The component of the initial fixed point in the full `γr ≥ 0` slice projects
onto all of `[0, ∞)`, for arbitrary nonnegative strength. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_general_beta
    (γh ζ η β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Ici 0 := by
  set x₀ : ℝ := stockLogistic (β * stockHoldAfter γh ζ 0 η) with hx₀def
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact (connectedComponentIn_subset (stockOwnSγr β γh ζ η) (0, x₀) hp).1
  · intro r hr
    have hT : 0 ≤ r := hr
    have h := fst_connectedComponentIn_stockOwnSγrIcc_of_general_beta
      γh ζ η β hγh hζ hθ hβ (T := r) hT
    have hrmem : r ∈ Prod.fst '' connectedComponentIn (stockOwnSγrIcc β γh ζ η 0 r) (0, x₀) := by
      rw [h]
      exact ⟨hT, le_rfl⟩
    rcases hrmem with ⟨p, hp, hp1⟩
    have hx₀fix : stockOwnFixedPoint γh ζ 0 η β x₀ :=
      stockOwnFixedPoint_zero_discount hγh hθ β
    have hx₀half : 1 / 2 ≤ x₀ :=
      stockOwnFixedPoint_ge_half hγh hθ (le_refl 0) hβ hx₀fix
    have hx₀1 : x₀ ≤ 1 := (stockOwnFixedPoint_bounds hx₀fix).2.le
    have hsub : stockOwnSγrIcc β γh ζ η 0 r ⊆ stockOwnSγr β γh ζ η := by
      intro q hq
      exact ⟨hq.1.1, hq.2.1.1, hq.2.1.2, hq.2.2⟩
    have h0mem : (0, x₀) ∈ stockOwnSγrIcc β γh ζ η 0 r :=
      ⟨⟨le_rfl, hT⟩, ⟨hx₀half, hx₀1⟩, hx₀fix⟩
    have hcomp_sub : connectedComponentIn (stockOwnSγrIcc β γh ζ η 0 r) (0, x₀) ⊆
        connectedComponentIn (stockOwnSγr β γh ζ η) (0, x₀) :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn h0mem)
        (fun q hq => hsub (connectedComponentIn_subset _ _ hq))
    exact ⟨p, hcomp_sub hp, hp1⟩

end SafeAgents.StockChain.OwnFixedPoint.GeneralBetaProjection
