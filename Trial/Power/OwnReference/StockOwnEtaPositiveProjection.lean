import Mathlib.Topology.Order.ProjIcc
import Trial.Power.OwnReference.CompactExhaustion
import Trial.Power.OwnReference.StockOwnEtaGeneralProjection
import Trial.Power.OwnReference.StockOwnParameterEndpoints
import Trial.Power.OwnReference.StockOwnNoDiscount

/-!
# Projection of a component in the full positive `η` slice

For positive robot discount, the explicit small-`η` endpoint gives an interval
on which `1/2` is the unique fixed point.  A basepoint in that interval serves
both sides of a compact exhaustion: to its left the slice is a horizontal
segment, and to its right the monotone-parameter projection theorem applies.
The no-discount case is treated separately using its explicit unique branch.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralEtaPositiveProjection

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.GeneralEtaStrengthProjection
open SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.CompactExhaustion
open SafeAgents.AbstractParameterHomotopy

/-- The raw own-reference fixed-point slice over all positive `η`. -/
noncomputable def stockOwnSηPositive (β γh ζ γr : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioi 0 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh ζ γr p.1 β p.2}

/-- A compact positive `η` slice is contained in the full positive slice. -/
theorem stockOwnSηIcc_subset_stockOwnSηPositive
    {β γh ζ γr a b : ℝ} (ha : 0 < a) :
    stockOwnSηIcc β γh ζ γr a b ⊆ stockOwnSηPositive β γh ζ γr := by
  intro q hq
  exact ⟨ha.trans_le hq.1.1, hq.2.1, hq.2.2⟩

/-- Joint continuity of the residual on a compact nonnegative `η` band. -/
theorem continuousOn_stockOwnNext_sub_self_eta
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr)
    {a b : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ =>
      stockOwnNext γh ζ γr p.1 β p.2 - p.2)
      (Set.Icc a b ×ˢ Set.Icc (1 / 2 : ℝ) 1) := by
  let hhalf : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let proj : ℝ × ℝ → ℝ × Set.Icc (1 / 2 : ℝ) 1 := fun p =>
    (p.1, Set.projIcc (1 / 2 : ℝ) 1 hhalf p.2)
  have hproj : Continuous proj :=
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have hext : Continuous (fun p : ℝ × ℝ =>
      stockOwnNext γh ζ γr p.1 β (Set.projIcc (1 / 2 : ℝ) 1 hhalf p.2 : ℝ)) := by
    have h := (EtaSlice.continuous_stockOwnNext_eta_unit
      (γh := γh) (ζ := ζ) (γr := γr) (β := β) hγh hζ hγr).comp hproj
    simpa only [proj, Function.comp_def] using h
  apply ContinuousOn.sub _ continuousOn_snd
  apply hext.continuousOn.congr
  intro p hp
  change stockOwnNext γh ζ γr p.1 β p.2 =
    stockOwnNext γh ζ γr p.1 β (Set.projIcc (1 / 2 : ℝ) 1 hhalf p.2 : ℝ)
  rw [Set.projIcc_of_mem hhalf hp.2]

/-- If `1/2` is the unique fixed point at the positive left endpoint, the
component through that endpoint projects onto the whole compact `η` interval. -/
theorem fst_connectedComponentIn_stockOwnSηIcc_half_left_of_unique
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr a β y ↔ y = 1 / 2) :
    Prod.fst '' connectedComponentIn (stockOwnSηIcc β γh ζ γr a b) (a, 1 / 2) =
      Set.Icc a b := by
  let yT : ℝ := stockOwnLeast γh ζ γr b β
  let g : ℝ → ℝ → ℝ := fun t x => stockOwnNext γh ζ γr t β x - x
  let S : Set (ℝ × ℝ) := stockOwnSηIcc β γh ζ γr a b
  change Prod.fst '' connectedComponentIn S (a, 1 / 2) = Set.Icc a b
  have hbpos : 0 < b := ha.trans_le hab
  have hθb : 0 < b / ζ := div_pos hbpos hζ
  have hyTfix : stockOwnFixedPoint γh ζ γr b β yT := by
    simpa only [yT] using stockOwnLeast_fixedPoint hγh hθb hγr hβ
  have hyTmem : yT ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [yT, Set.mem_Icc] using stockOwnLeast_mem hγh hθb hγr hβ
  have hScompact : IsCompact S :=
    isCompact_stockOwnSηIcc_nonneg γh ζ γr β hγh hζ hγr hβ ha.le
  have hbase : S ⊆ Set.Icc a b ×ˢ Set.Icc (1 / 2 : ℝ) 1 := by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hzero : ∀ p ∈ S, g p.1 p.2 = 0 := by
    intro p hp
    have hfix := hp.2.2
    unfold stockOwnFixedPoint at hfix
    dsimp only [g]
    linarith
  have hofzero : ∀ t x : ℝ, t ∈ Set.Icc a b → x ∈ Set.Icc (1 / 2 : ℝ) 1 →
      g t x = 0 → (t, x) ∈ S := by
    intro t x ht hx hg
    refine ⟨ht, hx, ?_⟩
    unfold stockOwnFixedPoint
    dsimp only [g] at hg
    linarith
  have hgcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (1 / 2 : ℝ) 1) := by
    simpa only [g] using
      (continuousOn_stockOwnNext_sub_self_eta γh ζ γr β hγh hζ hγr (a := a) (b := b))
  have hg_mono : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT,
      ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
        t₁ ≤ t₂ → g t₁ x ≤ g t₂ x := by
    intro x hx t₁ ht₁ t₂ ht₂ hle
    have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], hx.2.trans hyTmem.2⟩
    have ht₁pos : 0 < t₁ := ha.trans_le ht₁.1
    dsimp only [g]
    apply sub_le_sub_right
    exact stockOwnNext_le_of_eta_le hγh hζ ht₁pos hle hγr hβ hxunit
  have hac : g a (1 / 2) = 0 := by
    have hfix : stockOwnFixedPoint γh ζ γr a β (1 / 2) := (hunique _).2 rfl
    unfold stockOwnFixedPoint at hfix
    dsimp only [g]
    linarith
  have hbd : g b yT = 0 := by
    unfold stockOwnFixedPoint at hyTfix
    dsimp only [g]
    linarith
  have ha_neg : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT, g a x ≤ 0 := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.trans hyTmem.2⟩
    simpa only [g] using
      (stockOwnNext_sub_self_le_zero_of_unique_half hγh hγr hunique hx')
  have hb_pos : ∀ x ∈ Set.Icc (1 / 2 : ℝ) yT, 0 ≤ g b x := by
    intro x hx
    simpa only [g] using
      (zero_le_stockOwnNext_sub_self_of_le_least hγh hθb hγr hβ hx)
  exact fst_connectedComponentIn_of_isCompact_of_monotone_of_endpoint_signs
    hab hyTmem.1 hyTmem.2 hScompact hbase hzero hofzero hgcont hg_mono
    hac hbd ha_neg hb_pos

/-- On a compact interval where `1/2` is always the unique fixed point, the
component through the right endpoint projects onto the whole interval. -/
theorem fst_connectedComponentIn_stockOwnSηIcc_right_half_of_uniqueOn
    (γh ζ γr β : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hunique : ∀ η ∈ Set.Icc a b, ∀ y : ℝ,
      stockOwnFixedPoint γh ζ γr η β y ↔ y = 1 / 2) :
    Prod.fst '' connectedComponentIn (stockOwnSηIcc β γh ζ γr a b) (b, 1 / 2) =
      Set.Icc a b := by
  let f : ℝ → ℝ × ℝ := fun η => (η, 1 / 2)
  have hS : stockOwnSηIcc β γh ζ γr a b = f '' Set.Icc a b := by
    ext p
    constructor
    · intro hp
      refine ⟨p.1, hp.1, ?_⟩
      dsimp only [f]
      exact Prod.ext rfl ((hunique p.1 hp.1 p.2).1 hp.2.2).symm
    · rintro ⟨η, hη, rfl⟩
      refine ⟨hη, by norm_num, (hunique η hη (1 / 2)).2 rfl⟩
  have hconn : IsConnected (stockOwnSηIcc β γh ζ γr a b) := by
    rw [hS]
    exact (isConnected_Icc hab).image f
      (continuous_id.prodMk continuous_const).continuousOn
  have hbmem : (b, 1 / 2) ∈ stockOwnSηIcc β γh ζ γr a b := by
    rw [hS]
    exact ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  rw [hconn.2.connectedComponentIn hbmem]
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro r hr
    refine ⟨(r, 1 / 2), ?_, rfl⟩
    rw [hS]
    exact ⟨r, hr, rfl⟩

/-- A small-`η` uniqueness interval provides a basepoint whose component in
the full positive slice projects onto all of `(0,∞)`. -/
theorem fst_connectedComponentIn_stockOwnSηPositive_half_of_unique_near_zero
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {E e : ℝ} (he : e ∈ Set.Ioo 0 E)
    (hunique : ∀ η ∈ Set.Ioo 0 E, ∀ y : ℝ,
      stockOwnFixedPoint γh ζ γr η β y ↔ y = 1 / 2) :
    Prod.fst '' connectedComponentIn (stockOwnSηPositive β γh ζ γr) (e, 1 / 2) =
      Set.Ioi 0 := by
  let T : (Set.Ioc 0 e ⊕ Set.Ici e) → Set (ℝ × ℝ) := fun i => match i with
    | Sum.inl a => stockOwnSηIcc β γh ζ γr a e
    | Sum.inr b => stockOwnSηIcc β γh ζ γr e b
  have hp : ∀ i, (e, 1 / 2) ∈ T i := by
    intro i
    cases i with
    | inl a =>
        change (e, 1 / 2) ∈ stockOwnSηIcc β γh ζ γr a e
        exact ⟨⟨a.2.2, le_rfl⟩, by norm_num, (hunique e he (1 / 2)).2 rfl⟩
    | inr b =>
        change (e, 1 / 2) ∈ stockOwnSηIcc β γh ζ γr e b
        exact ⟨⟨le_rfl, b.2⟩, by norm_num, (hunique e he (1 / 2)).2 rfl⟩
  have hTS : ∀ i, T i ⊆ stockOwnSηPositive β γh ζ γr := by
    intro i q hq
    cases i with
    | inl a =>
        change q ∈ stockOwnSηIcc β γh ζ γr a e at hq
        exact ⟨a.2.1.trans_le hq.1.1, hq.2.1, hq.2.2⟩
    | inr b =>
        change q ∈ stockOwnSηIcc β γh ζ γr e b at hq
        exact ⟨he.1.trans_le hq.1.1, hq.2.1, hq.2.2⟩
  have hexhaust : ∀ r ∈ Set.Ioi (0 : ℝ), ∃ i,
      r ∈ Prod.fst '' connectedComponentIn (T i) (e, 1 / 2) := by
    intro r hr
    rcases le_total r e with hre | her
    · let a : Set.Ioc 0 e := ⟨r, hr, hre⟩
      refine ⟨Sum.inl a, ?_⟩
      have hu : ∀ η ∈ Set.Icc r e, ∀ y : ℝ,
          stockOwnFixedPoint γh ζ γr η β y ↔ y = 1 / 2 := by
        intro η hη y
        apply hunique η
        exact ⟨hr.trans_le hη.1, hη.2.trans_lt he.2⟩
      change r ∈ Prod.fst '' connectedComponentIn
        (stockOwnSηIcc β γh ζ γr r e) (e, 1 / 2)
      rw [fst_connectedComponentIn_stockOwnSηIcc_right_half_of_uniqueOn
        γh ζ γr β hre hu]
      exact ⟨le_rfl, hre⟩
    · let b : Set.Ici e := ⟨r, her⟩
      refine ⟨Sum.inr b, ?_⟩
      change r ∈ Prod.fst '' connectedComponentIn
        (stockOwnSηIcc β γh ζ γr e r) (e, 1 / 2)
      rw [fst_connectedComponentIn_stockOwnSηIcc_half_left_of_unique
        γh ζ γr β hγh hζ hγr hβ he.1 her (hunique e he)]
      exact ⟨her, le_rfl⟩
  apply image_connectedComponentIn_eq_of_compact_exhaustion
    (S := stockOwnSηPositive β γh ζ γr) (T := T)
    (p := (e, 1 / 2)) (f := Prod.fst) (A := Set.Ioi 0)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · exact hp
  · exact hTS
  · exact hexhaust

/-- For positive robot discount, some positive-`η` component projects onto the
whole positive half-line, at arbitrary strength. -/
theorem exists_stockOwnSηPositive_component_projection_of_gammaR_pos
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 < γr) (hβ : 0 ≤ β) :
    ∃ e x : ℝ, 0 < e ∧ (e, x) ∈ stockOwnSηPositive β γh ζ γr ∧
      Prod.fst '' connectedComponentIn (stockOwnSηPositive β γh ζ γr) (e, x) =
        Set.Ioi 0 := by
  obtain ⟨E, hE, hunique⟩ := exists_small_eta_unique_half hγh hζ hγr
  have he : E / 2 ∈ Set.Ioo 0 E := ⟨by linarith, by linarith⟩
  refine ⟨E / 2, 1 / 2, he.1, ?_, ?_⟩
  · exact ⟨he.1, by norm_num, (hunique (E / 2) he β (1 / 2)).2 rfl⟩
  · apply fst_connectedComponentIn_stockOwnSηPositive_half_of_unique_near_zero
      γh ζ γr β hγh hζ hγr.le hβ he
    intro η hη y
    exact hunique η hη β y

/-- The explicit no-discount fixed point belongs to the positive `η` slice. -/
theorem mem_stockOwnSηPositive_zero_discount
    (γh ζ β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) (hβ : 0 ≤ β)
    {η : ℝ} (hη : 0 < η) :
    (η, stockLogistic (β * stockHoldAfter γh ζ 0 η)) ∈
      stockOwnSηPositive β γh ζ 0 := by
  refine ⟨hη, ?_, stockOwnFixedPoint_zero_discount hγh (div_pos hη hζ) β⟩
  have hhold : 0 ≤ stockHoldAfter γh ζ 0 η :=
    (stockHoldAfter_zero_discount_pos hγh (div_pos hη hζ)).le
  constructor
  · have harg : 0 ≤ β * stockHoldAfter γh ζ 0 η := mul_nonneg hβ hhold
    have hzero : stockLogistic 0 = 1 / 2 := by norm_num [stockLogistic]
    rw [← hzero]
    exact stockLogistic_mono harg
  · exact (stockLogistic_lt_one _).le

/-- The explicit no-discount fixed-point branch is continuous in positive `η`. -/
theorem continuous_stockOwnPositiveEta_noDiscount_branch
    (γh ζ β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) :
    Continuous (fun η : Set.Ioi (0 : ℝ) =>
      stockLogistic (β * stockHoldAfter γh ζ 0 (η : ℝ))) := by
  let y : StockOwnFibre := ⟨1 / 2, by norm_num⟩
  have hmap : Continuous (fun η : Set.Ioi (0 : ℝ) => (η, y)) :=
    continuous_id.prodMk continuous_const
  have hnext : Continuous (fun η : Set.Ioi (0 : ℝ) =>
      stockOwnNext γh ζ 0 (η : ℝ) β (1 / 2)) := by
    have h := (EtaSlice.continuous_stockOwnNext_eta_ioi
      (γh := γh) (ζ := ζ) (γr := 0) (β := β) hγh hζ (le_refl 0)).comp hmap
    simpa only [y, Function.comp_def] using h
  apply hnext.congr
  intro η
  exact stockOwnNext_zero_discount hγh (div_pos η.2 hζ) β (1 / 2)

/-- In the no-discount regime the full positive `η` slice is the range of its
explicit continuous logistic branch. -/
theorem stockOwnSηPositive_zero_discount_eq_range
    (γh ζ β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) (hβ : 0 ≤ β) :
    stockOwnSηPositive β γh ζ 0 =
      (fun η : Set.Ioi (0 : ℝ) =>
        ((η : ℝ), stockLogistic (β * stockHoldAfter γh ζ 0 (η : ℝ)))) '' Set.univ := by
  let f : Set.Ioi (0 : ℝ) → ℝ × ℝ := fun η =>
    ((η : ℝ), stockLogistic (β * stockHoldAfter γh ζ 0 (η : ℝ)))
  change stockOwnSηPositive β γh ζ 0 = f '' Set.univ
  ext p
  constructor
  · rintro ⟨hpη, _hpfibre, hpfix⟩
    refine ⟨⟨p.1, hpη⟩, Set.mem_univ _, ?_⟩
    dsimp only [f]
    exact Prod.ext rfl
      ((stockOwnFixedPoint_zero_discount_iff hγh (div_pos hpη hζ)).1 hpfix).symm
  · rintro ⟨η, _huniv, rfl⟩
    exact mem_stockOwnSηPositive_zero_discount γh ζ β hγh hζ hβ η.2

/-- Every basepoint on the explicit no-discount branch has full positive-`η`
projection, at arbitrary nonnegative strength. -/
theorem fst_connectedComponentIn_stockOwnSηPositive_zero_discount
    (γh ζ β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ) (hβ : 0 ≤ β)
    {e : ℝ} (he : 0 < e) :
    Prod.fst '' connectedComponentIn (stockOwnSηPositive β γh ζ 0)
      (e, stockLogistic (β * stockHoldAfter γh ζ 0 e)) = Set.Ioi 0 := by
  let f : Set.Ioi (0 : ℝ) → ℝ × ℝ := fun η =>
    ((η : ℝ), stockLogistic (β * stockHoldAfter γh ζ 0 (η : ℝ)))
  have hf : Continuous f :=
    continuous_subtype_val.prodMk
      (continuous_stockOwnPositiveEta_noDiscount_branch γh ζ β hγh hζ)
  have hS : stockOwnSηPositive β γh ζ 0 = f '' Set.univ := by
    simpa only [f] using stockOwnSηPositive_zero_discount_eq_range γh ζ β hγh hζ hβ
  have hconn : IsConnected (stockOwnSηPositive β γh ζ 0) := by
    have _ : ConnectedSpace (Set.Ioi (0 : ℝ)) :=
      isConnected_iff_connectedSpace.mp isConnected_Ioi
    rw [hS]
    exact isConnected_univ.image f hf.continuousOn
  have hmem : (e, stockLogistic (β * stockHoldAfter γh ζ 0 e)) ∈
      stockOwnSηPositive β γh ζ 0 :=
    mem_stockOwnSηPositive_zero_discount γh ζ β hγh hζ hβ he
  rw [hconn.2.connectedComponentIn hmem]
  apply Set.Subset.antisymm
  · rintro r ⟨p, hp, rfl⟩
    exact hp.1
  · intro r hr
    refine ⟨(r, stockLogistic (β * stockHoldAfter γh ζ 0 r)), ?_, rfl⟩
    rw [hS]
    exact ⟨⟨r, hr⟩, Set.mem_univ _, rfl⟩

/-- For every nonnegative robot discount, some positive-`η` component projects
onto the whole positive half-line, at arbitrary strength. -/
theorem exists_stockOwnSηPositive_component_projection
    (γh ζ γr β : ℝ) (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    ∃ e x : ℝ, 0 < e ∧ (e, x) ∈ stockOwnSηPositive β γh ζ γr ∧
      Prod.fst '' connectedComponentIn (stockOwnSηPositive β γh ζ γr) (e, x) =
        Set.Ioi 0 := by
  rcases hγr.eq_or_lt with hzero | hpos
  · subst γr
    refine ⟨1, stockLogistic (β * stockHoldAfter γh ζ 0 1), by norm_num,
      mem_stockOwnSηPositive_zero_discount γh ζ β hγh hζ hβ (by norm_num), ?_⟩
    exact fst_connectedComponentIn_stockOwnSηPositive_zero_discount
      γh ζ β hγh hζ hβ (by norm_num)
  · exact exists_stockOwnSηPositive_component_projection_of_gammaR_pos
      γh ζ γr β hγh hζ hpos hβ

end SafeAgents.StockChain.OwnFixedPoint.GeneralEtaPositiveProjection
