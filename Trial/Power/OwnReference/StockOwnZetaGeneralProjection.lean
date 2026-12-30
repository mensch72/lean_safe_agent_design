import Trial.Power.OwnReference.AntitoneParameterProjection

/-!
# General-strength projection of a compact `ζ` slice

The own-reference residual is antitone in `ζ`.  If `c` is the least fixed point
at the left endpoint, let `d` be the greatest fixed point at the right endpoint
below `c`.  On `[d,c]`, the left residual is nonnegative and the right residual
is nonpositive.  Thus every horizontal fibre meets the zero set, and antitonicity
makes that fibre preconnected.  The resulting compact connected band joins the
two endpoint fibres, so its component projects onto the whole parameter interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralZetaStrengthProjection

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

set_option maxHeartbeats 800000 in
/-- The component through the least fixed point at the left endpoint of a
compact positive `ζ` interval projects onto the whole interval, at arbitrary
nonnegative strength. -/
theorem fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b)
      (a, stockOwnLeast γh a γr η β) = Set.Icc a b := by
  let c : ℝ := stockOwnLeast γh a γr η β
  let S : Set (ℝ × ℝ) := stockOwnSζIcc β γh γr η a b
  let g : ℝ → ℝ → ℝ := fun t x => stockOwnNext γh t γr η β x - x
  have hbpos : 0 < b := ha.trans_le hab
  have hθa : 0 < η / a := div_pos hη ha
  have hθb : 0 < η / b := div_pos hη hbpos
  have hcfix : stockOwnFixedPoint γh a γr η β c := by
    simpa only [c] using stockOwnLeast_fixedPoint hγh hθa hγr hβ
  have hcmem : c ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [c, Set.mem_Icc] using stockOwnLeast_mem hγh hθa hγr hβ
  have hb_least_fix : stockOwnFixedPoint γh b γr η β (stockOwnLeast γh b γr η β) :=
    stockOwnLeast_fixedPoint hγh hθb hγr hβ
  have hb_least_mem : stockOwnLeast γh b γr η β ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    stockOwnLeast_mem hγh hθb hγr hβ
  have hb_least_le_c : stockOwnLeast γh b γr η β ≤ c := by
    simpa only [c] using stockOwnLeast_le_of_zeta_le hγh ha hab hη hγr hβ
  let D : Set ℝ := {x | (b, x) ∈ S} ∩ Set.Icc (1 / 2 : ℝ) c
  have hDcompact : IsCompact D := by
    apply IsCompact.inter_right _ isClosed_Icc
    exact isCompact_stockOwnζFibre γh γr η β hγh hη hγr hβ
      (a := a) (b := b) (ζ := b) ha
  have hDnonempty : D.Nonempty := by
    refine ⟨stockOwnLeast γh b γr η β, ?_, ?_⟩
    · exact ⟨⟨hab, le_rfl⟩, hb_least_mem, hb_least_fix⟩
    · exact ⟨hb_least_mem.1, hb_least_le_c⟩
  let d : ℝ := sSup D
  have hDgreatest : IsGreatest D d := by
    simpa only [d] using hDcompact.isGreatest_sSup hDnonempty
  have hdD : d ∈ D := hDgreatest.1
  have hdS : (b, d) ∈ S := hdD.1
  have hdIcc : d ∈ Set.Icc (1 / 2 : ℝ) c := hdD.2
  have hdfix : stockOwnFixedPoint γh b γr η β d := hdS.2.2
  have hdmem : d ∈ Set.Icc (1 / 2 : ℝ) 1 := hdS.2.1
  have hdc : d ≤ c := hdIcc.2
  have haS : (a, c) ∈ S := ⟨⟨le_rfl, hab⟩, hcmem, hcfix⟩
  have hbS : (b, d) ∈ S := hdS
  have fixed_of_g_zero {t x : ℝ} (h : g t x = 0) :
      stockOwnFixedPoint γh t γr η β x := by
    rw [stockOwnFixedPoint]
    dsimp only [g] at h
    linarith
  have g_zero_of_fixed {t x : ℝ} (h : stockOwnFixedPoint γh t γr η β x) :
      g t x = 0 := by
    rw [stockOwnFixedPoint] at h
    dsimp only [g]
    linarith
  have ha_pos : ∀ x ∈ Set.Icc d c, 0 ≤ g a x := by
    intro x hx
    apply zero_le_stockOwnNext_sub_self_of_le_least hγh hθa hγr hβ
    exact ⟨hdIcc.1.trans hx.1, hx.2⟩
  have hgb_c : g b c ≤ 0 := by
    have hcunit : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hcmem.1], hcmem.2⟩
    have hnext := stockOwnNext_le_of_zeta_le hγh ha hab hη hγr hβ hcunit
    have hca : g a c = 0 := g_zero_of_fixed hcfix
    dsimp only [g] at hnext hca ⊢
    linarith
  have hgcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc d c) := by
    intro p hp
    have hpζ : 0 < p.1 := ha.trans_le hp.1.1
    have hpx : p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hdIcc.1.trans hp.2.1], hp.2.2.trans hcmem.2⟩
    have hjoint := continuousAt_stockOwnNext_joint
      (γh := γh) (ζ := p.1) (γr := γr) (η := η) (β := β) (x := p.2)
      hγh hpζ hγr hη hpx
    have htuple : ContinuousAt
        (fun q : ℝ × ℝ => (γh, q.1, γr, η, β, q.2)) p := by
      fun_prop
    have hnext : ContinuousAt
        (fun q : ℝ × ℝ => stockOwnNext γh q.1 γr η β q.2) p := by
      simpa only [Function.comp_def] using
        hjoint.comp (f := fun q : ℝ × ℝ => (γh, q.1, γr, η, β, q.2)) (x := p) htuple
    exact (hnext.sub continuousAt_snd).continuousWithinAt
  have hb_neg : ∀ x ∈ Set.Icc d c, g b x ≤ 0 := by
    intro x hx
    by_contra! hxpos
    have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hdIcc.1.trans hx.1], hx.2.trans hcmem.2⟩
    have hcont₀ : ContinuousOn (fun z => g b z) (Set.Icc 0 1) :=
      (continuousOn_stockOwnNext_unit (γh := γh) (ζ := b) (γr := γr) (η := η)
        hγh.le hγr β).sub continuousOn_id
    have hcont : ContinuousOn (fun z => g b z) (Set.Icc x c) :=
      hcont₀.mono (fun z hz =>
        ⟨hxunit.1.trans hz.1, hz.2.trans hcmem.2⟩)
    have hmem : (0 : ℝ) ∈ Set.Icc (g b c) (g b x) := ⟨hgb_c, hxpos.le⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hx.2 hcont hmem
    have hzfix : stockOwnFixedPoint γh b γr η β z := fixed_of_g_zero hgz
    have hzhalf : (1 / 2 : ℝ) ≤ z := hdIcc.1.trans (hx.1.trans hz.1)
    have hz1 : z ≤ 1 := hz.2.trans hcmem.2
    have hzS : (b, z) ∈ S := ⟨⟨hab, le_rfl⟩, ⟨hzhalf, hz1⟩, hzfix⟩
    have hzD : z ∈ D := ⟨hzS, ⟨hzhalf, hz.2⟩⟩
    have hzd : z ≤ d := hDgreatest.2 hzD
    have hxd : x = d := by linarith [hx.1, hz.1]
    have hgd : g b d = 0 := g_zero_of_fixed hdfix
    rw [hxd] at hxpos
    linarith
  let S' : Set (ℝ × ℝ) := S ∩ (Prod.snd ⁻¹' Set.Icc d c)
  have hScompact : IsCompact S :=
    isCompact_stockOwnSζIcc γh γr η β hγh hη hγr hβ ha
  have hS'compact : IsCompact S' :=
    IsCompact.inter_right hScompact (isClosed_Icc.preimage continuous_snd)
  have hgcont_t {x : ℝ} (hx : x ∈ Set.Icc d c) :
      ContinuousOn (fun t => g t x) (Set.Icc a b) := by
    have hmaps : Set.MapsTo (fun t : ℝ => (t, x)) (Set.Icc a b)
        (Set.Icc a b ×ˢ Set.Icc d c) := by
      intro t ht
      exact ⟨ht, hx⟩
    have hcomp := hgcont.comp (continuousOn_id.prodMk continuousOn_const) hmaps
    simpa only [Function.comp_def, id_eq] using hcomp
  have hx_physical {x : ℝ} (hx : x ∈ Set.Icc d c) :
      x ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨hdIcc.1.trans hx.1, hx.2.trans hcmem.2⟩
  have hsurj : ∀ x ∈ Set.Icc d c, ∃ t : ℝ, (t, x) ∈ S' := by
    intro x hx
    have hmem : (0 : ℝ) ∈ Set.Icc (g b x) (g a x) :=
      ⟨hb_neg x hx, ha_pos x hx⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hab (hgcont_t hx) hmem
    exact ⟨t, ⟨⟨ht, hx_physical hx, fixed_of_g_zero hgt⟩, hx⟩⟩
  have hfibre : ∀ x ∈ Set.Icc d c,
      IsPreconnected {t : ℝ | (t, x) ∈ S'} := by
    intro x hx
    rw [isPreconnected_iff_ordConnected]
    refine ⟨?_⟩
    intro t₁ ht₁ t₂ ht₂ t ht
    have ht₁t : t₁ ≤ t := ht.1
    have htt₂ : t ≤ t₂ := ht.2
    have ht₁ab : t₁ ∈ Set.Icc a b := ht₁.1.1
    have ht₂ab : t₂ ∈ Set.Icc a b := ht₂.1.1
    have htab : t ∈ Set.Icc a b :=
      ⟨ht₁ab.1.trans ht₁t, htt₂.trans ht₂ab.2⟩
    have hz₁ : g t₁ x = 0 := g_zero_of_fixed ht₁.1.2.2
    have hz₂ : g t₂ x = 0 := g_zero_of_fixed ht₂.1.2.2
    have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hx_physical hx).1], (hx_physical hx).2⟩
    have hm₁ : g t x ≤ g t₁ x := by
      dsimp only [g]
      apply sub_le_sub_right
      exact stockOwnNext_le_of_zeta_le hγh (ha.trans_le ht₁ab.1) ht₁t
        hη hγr hβ hxunit
    have hm₂ : g t₂ x ≤ g t x := by
      dsimp only [g]
      apply sub_le_sub_right
      exact stockOwnNext_le_of_zeta_le hγh (ha.trans_le htab.1) htt₂
        hη hγr hβ hxunit
    have hzt : g t x = 0 := by
      apply le_antisymm <;> linarith
    exact ⟨⟨htab, hx_physical hx, fixed_of_g_zero hzt⟩, ht₁.2⟩
  have hS'conn : IsConnected S' :=
    isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre
      hdc hS'compact (fun p hp => ⟨mem_univ _, hp.2⟩) hsurj hfibre
  have haS' : (a, c) ∈ S' := ⟨haS, ⟨hdc, le_rfl⟩⟩
  have hbS' : (b, d) ∈ S' := ⟨hbS, ⟨le_rfl, hdc⟩⟩
  have hsub_comp : S' ⊆ connectedComponentIn S (a, c) :=
    hS'conn.isPreconnected.subset_connectedComponentIn haS' inter_subset_left
  exact fst_connectedComponentIn_stockOwnSζIcc_of_endpoints
    (x₀ := c) (x₁ := d) haS (hsub_comp hbS')

/-- Every compact positive `ζ` interval has a connected component of the
own-reference fixed-point slice whose first projection is the whole interval. -/
theorem exists_stockOwnSζIcc_component_projection_of_general
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ p : ℝ × ℝ, p ∈ stockOwnSζIcc β γh γr η a b ∧
      Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b) p =
        Set.Icc a b := by
  let c : ℝ := stockOwnLeast γh a γr η β
  have hθa : 0 < η / a := div_pos hη ha
  have hcfix : stockOwnFixedPoint γh a γr η β c := by
    simpa only [c] using stockOwnLeast_fixedPoint hγh hθa hγr hβ
  have hcmem : c ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [c, Set.mem_Icc] using stockOwnLeast_mem hγh hθa hγr hβ
  refine ⟨(a, c), ⟨⟨le_rfl, hab⟩, hcmem, hcfix⟩, ?_⟩
  exact fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
    γh γr η β hγh hη hγr hβ ha hab

end SafeAgents.StockChain.OwnFixedPoint.GeneralZetaStrengthProjection
