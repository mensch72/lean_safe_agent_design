import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness
import Trial.Power.OwnReference.ZeroSetProjection
import Trial.Power.OwnReference.StockOwnBetaStatics

/-!
# Projection of the zero-strength component in the strength slice

At arbitrary strength, monotonicity in `β` makes every horizontal fibre of the
fixed-point graph preconnected.  Below the least fixed point at the right
endpoint, the residual has opposite signs at the two endpoint strengths.  The
compact zero-set projection theorem therefore connects the zero-strength point
to the right endpoint without any uniqueness or small-strength assumption.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralBetaStrengthProjection

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection

/-- The component through the unique zero-strength fixed point projects onto
every compact nonnegative strength interval, at arbitrary strength. -/
theorem fst_connectedComponentIn_stockOwnSβIcc_zero_of_general
    (γh ζ γr η : ℝ) (hγh : 0 < γh) (_hζ : 0 < ζ) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) {T : ℝ} (hT : 0 ≤ T) :
    Prod.fst '' connectedComponentIn (stockOwnSβIcc γh ζ γr η 0 T) (0, 1 / 2) =
      Set.Icc 0 T := by
  let yT : ℝ := stockOwnLeast γh ζ γr η T
  let g : ℝ → ℝ → ℝ := fun r x => stockOwnNext γh ζ γr η r x - x
  let S : Set (ℝ × ℝ) := stockOwnSβIcc γh ζ γr η 0 T
  let S' : Set (ℝ × ℝ) := S ∩ (Prod.snd ⁻¹' Set.Icc (1 / 2 : ℝ) yT)
  change Prod.fst '' connectedComponentIn S (0, 1 / 2) = Set.Icc 0 T
  have hx₀fix : stockOwnFixedPoint γh ζ γr η 0 (1 / 2) :=
    (stockOwnFixedPoint_zero_beta_iff γh ζ γr η (1 / 2)).2 rfl
  have hyTfix : stockOwnFixedPoint γh ζ γr η T yT := by
    simpa only [yT] using stockOwnLeast_fixedPoint hγh hθ hγr hT
  have hyTmem : yT ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [yT, Set.mem_Icc] using stockOwnLeast_mem hγh hθ hγr hT
  have fixed_of_g_zero {r x : ℝ} (h : g r x = 0) :
      stockOwnFixedPoint γh ζ γr η r x := by
    rw [stockOwnFixedPoint]
    dsimp only [g] at h
    linarith
  have g_zero_of_fixed {r x : ℝ} (h : stockOwnFixedPoint γh ζ γr η r x) :
      g r x = 0 := by
    rw [stockOwnFixedPoint] at h
    dsimp only [g]
    linarith
  have hg_zero (x : ℝ) : g 0 x = 1 / 2 - x := by
    simp only [g, stockOwnNext_zero_beta]
  have hg_mono {x r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : g r₁ x ≤ g r₂ x := by
    dsimp only [g]
    exact sub_le_sub_right (stockOwnNext_monotone_beta_stock hγh hθ hγr x hr) x
  have hgcont_r (x : ℝ) : ContinuousOn (fun r => g r x) (Set.Icc 0 T) := by
    exact ((continuous_stockOwnNext_beta γh ζ γr η x).sub continuous_const).continuousOn
  have hgcont_T : ContinuousOn (fun x => g T x) (Set.Icc 0 1) := by
    have h := continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      hγh.le hγr T
    exact h.sub continuousOn_id
  have hgT_pos {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) yT) (hxy : x < yT) :
      0 < g T x := by
    have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], hx.2.trans hyTmem.2⟩
    have hg_half : 0 ≤ g T (1 / 2 : ℝ) := by
      dsimp only [g]
      have h := stockOwnNext_ge_half (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        hT (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le (1 / 2 : ℝ)
      linarith
    by_contra! hn
    have hgne : g T x ≠ 0 := by
      intro hz
      have hle := stockOwnLeast_le_of_fixedPoint hγh hθ hγr hT (fixed_of_g_zero hz)
      change yT ≤ x at hle
      exact (not_le_of_gt hxy) hle
    have hgneg : g T x < 0 := lt_of_le_of_ne hn hgne
    have hcont : ContinuousOn (fun z => g T z) (Set.Icc (1 / 2 : ℝ) x) :=
      hgcont_T.mono (fun z hz => ⟨by linarith [hz.1], hz.2.trans hxunit.2⟩)
    have hmem : (0 : ℝ) ∈ Set.Icc (g T x) (g T (1 / 2 : ℝ)) := ⟨hgneg.le, hg_half⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hx.1 hcont hmem
    have hle := stockOwnLeast_le_of_fixedPoint hγh hθ hγr hT (fixed_of_g_zero hgz)
    change yT ≤ z at hle
    linarith [hz.2]
  have hx_physical {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) yT) :
      x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.trans hyTmem.2⟩
  have hsurj : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT, ∃ r : ℝ, (r, x) ∈ S' := by
    intro x hx
    by_cases hxhalf : x = 1 / 2
    · subst x
      exact ⟨0, ⟨⟨⟨le_rfl, hT⟩, by norm_num, hx₀fix⟩, ⟨le_rfl, hyTmem.1⟩⟩⟩
    by_cases hxyT : x = yT
    · subst x
      exact ⟨T, ⟨⟨⟨hT, le_rfl⟩, hyTmem, hyTfix⟩, ⟨hyTmem.1, le_rfl⟩⟩⟩
    have hxhalf_lt : (1 / 2 : ℝ) < x := lt_of_le_of_ne hx.1 (Ne.symm hxhalf)
    have hxyT_lt : x < yT := lt_of_le_of_ne hx.2 hxyT
    have hg0 : g 0 x < 0 := by
      rw [hg_zero]
      linarith
    have hgT : 0 < g T x := hgT_pos hx hxyT_lt
    have hmem : (0 : ℝ) ∈ Set.Icc (g 0 x) (g T x) := ⟨hg0.le, hgT.le⟩
    obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc hT (hgcont_r x) hmem
    exact ⟨r, ⟨⟨hr, hx_physical hx, fixed_of_g_zero hgr⟩, hx⟩⟩
  have hfibre : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT,
      IsPreconnected {r : ℝ | (r, x) ∈ S'} := by
    intro x hx
    rw [isPreconnected_iff_ordConnected]
    refine ⟨?out⟩
    intro r₁ hr₁ r₂ hr₂ r hr₁r₂
    have hr₁r : r₁ ≤ r := hr₁r₂.1
    have hr₂r : r ≤ r₂ := hr₁r₂.2
    have hr1mem : r₁ ∈ Set.Icc 0 T := hr₁.1.1
    have hr2mem : r₂ ∈ Set.Icc 0 T := hr₂.1.1
    have hz1 : g r₁ x = 0 := g_zero_of_fixed hr₁.1.2.2
    have hz2 : g r₂ x = 0 := g_zero_of_fixed hr₂.1.2.2
    have hmono1 : g r₁ x ≤ g r x := hg_mono hr₁r
    have hmono2 : g r x ≤ g r₂ x := hg_mono hr₂r
    have hz : g r x = 0 := le_antisymm (by linarith) (by linarith)
    have hr0T : r ∈ Set.Icc 0 T := ⟨hr1mem.1.trans hr₁r, hr₂r.trans hr2mem.2⟩
    exact ⟨⟨hr0T, hx_physical hx, fixed_of_g_zero hz⟩, hr₁.2⟩
  have hS'compact : IsCompact S' := by
    have hScomp : IsCompact S :=
      isCompact_stockOwnSβIcc (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        hγh.le hγr (a := 0) (b := T) (le_refl 0)
    exact IsCompact.inter_right hScomp (isClosed_Icc.preimage continuous_snd)
  have hS'conn : IsConnected S' :=
    isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre
      hyTmem.1 hS'compact (fun p hp => ⟨mem_univ _, hp.2⟩) hsurj hfibre
  have hS'mem₀ : (0, (1 / 2 : ℝ)) ∈ S' :=
    ⟨⟨⟨le_rfl, hT⟩, by norm_num, hx₀fix⟩, ⟨le_rfl, hyTmem.1⟩⟩
  have hS'memT : (T, yT) ∈ S' :=
    ⟨⟨⟨hT, le_rfl⟩, hyTmem, hyTfix⟩, ⟨hyTmem.1, le_rfl⟩⟩
  have hS'sub : S' ⊆ S := inter_subset_left
  have hsub_comp : S' ⊆ connectedComponentIn S (0, (1 / 2 : ℝ)) :=
    hS'conn.isPreconnected.subset_connectedComponentIn hS'mem₀ hS'sub
  apply fst_connectedComponentIn_stockOwnSβIcc_of_endpoints
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (a := 0) (b := T)
    (x₀ := 1 / 2) (x₁ := yT) (by exact hS'mem₀.1) (hsub_comp hS'memT)

/-- The component of the zero-strength fixed point in the full nonnegative
strength slice projects onto `[0, ∞)`, with no small-strength hypothesis. -/
theorem fst_connectedComponentIn_stockOwnS_zero_of_general
    (γh ζ γr η : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) :
    Prod.fst '' connectedComponentIn (M9FilledGraph.stockOwnS γh ζ γr η) (0, 1 / 2) =
      Set.Ici 0 := by
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact (connectedComponentIn_subset (M9FilledGraph.stockOwnS γh ζ γr η)
      (0, 1 / 2) hp).1
  · intro r hr
    have hT : 0 ≤ r := hr
    have h := fst_connectedComponentIn_stockOwnSβIcc_zero_of_general
      γh ζ γr η hγh hζ hθ hγr (T := r) hT
    have hrmem : r ∈ Prod.fst '' connectedComponentIn
        (stockOwnSβIcc γh ζ γr η 0 r) (0, 1 / 2) := by
      rw [h]
      exact ⟨hT, le_rfl⟩
    rcases hrmem with ⟨p, hp, hp1⟩
    have hx₀fix : stockOwnFixedPoint γh ζ γr η 0 (1 / 2) :=
      (stockOwnFixedPoint_zero_beta_iff γh ζ γr η (1 / 2)).2 rfl
    have hsub : stockOwnSβIcc γh ζ γr η 0 r ⊆ M9FilledGraph.stockOwnS γh ζ γr η := by
      intro q hq
      exact ⟨hq.1.1, hq.2.1.1, hq.2.1.2, hq.2.2⟩
    have h0mem : (0, (1 / 2 : ℝ)) ∈ stockOwnSβIcc γh ζ γr η 0 r :=
      ⟨⟨le_rfl, hT⟩, by norm_num, hx₀fix⟩
    have hcomp_sub : connectedComponentIn (stockOwnSβIcc γh ζ γr η 0 r) (0, 1 / 2) ⊆
        connectedComponentIn (M9FilledGraph.stockOwnS γh ζ γr η) (0, 1 / 2) :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn h0mem)
        (fun q hq => hsub (connectedComponentIn_subset _ _ hq))
    exact ⟨p, hcomp_sub hp, hp1⟩

end SafeAgents.StockChain.OwnFixedPoint.GeneralBetaStrengthProjection
