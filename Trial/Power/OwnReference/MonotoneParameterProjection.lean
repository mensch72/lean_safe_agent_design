import Trial.Power.OwnReference.ZeroSetProjection
import Trial.Power.OwnReference.StockOwnParameterEndpoints
import Trial.Power.OwnReference.StockOwnEtaZetaGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnJointContinuity

/-!
# Projection of a monotone-parameter zero set

Monotonicity in the parameter makes every horizontal fibre of a zero set an
interval.  If the residual has opposite signs at the two parameter endpoints
throughout an intervening `x`-interval, the intermediate value theorem makes
the second projection surjective onto that interval.  The compact zero-set
projection theorem then connects the two endpoint fixed points, and hence the
component through the left endpoint projects onto the whole parameter interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints

/-- A compact zero set with monotone parameter residual and opposite endpoint
signs on `[c,d]` has a component projecting onto `[a,b]`.  The ambient set may
use the larger fibre interval `[c,e]`; only its restriction to `[c,d]` is needed
for the connection argument. -/
theorem fst_connectedComponentIn_of_isCompact_of_monotone_of_endpoint_signs
    {S : Set (ℝ × ℝ)} {g : ℝ → ℝ → ℝ} {a b c d e : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hde : d ≤ e)
    (hS : IsCompact S)
    (hbase : S ⊆ Set.Icc a b ×ˢ Set.Icc c e)
    (hzero : ∀ p ∈ S, g p.1 p.2 = 0)
    (hofzero : ∀ t x : ℝ, t ∈ Set.Icc a b → x ∈ Set.Icc c e →
      g t x = 0 → (t, x) ∈ S)
    (hgcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc c e))
    (hg_mono : ∀ x ∈ Set.Icc c d, ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
      t₁ ≤ t₂ → g t₁ x ≤ g t₂ x)
    (hac : g a c = 0) (hbd : g b d = 0)
    (ha_neg : ∀ x ∈ Set.Icc c d, g a x ≤ 0)
    (hb_pos : ∀ x ∈ Set.Icc c d, 0 ≤ g b x) :
    Prod.fst '' connectedComponentIn S (a, c) = Set.Icc a b := by
  let S' : Set (ℝ × ℝ) := S ∩ (Prod.snd ⁻¹' Set.Icc c d)
  have hce : c ≤ e := hcd.trans hde
  have hx_e {x : ℝ} (hx : x ∈ Set.Icc c d) : x ∈ Set.Icc c e :=
    ⟨hx.1, hx.2.trans hde⟩
  have hgcont_t {x : ℝ} (hx : x ∈ Set.Icc c d) :
      ContinuousOn (fun t => g t x) (Set.Icc a b) := by
    have hmaps : Set.MapsTo (fun t : ℝ => (t, x)) (Set.Icc a b)
        (Set.Icc a b ×ˢ Set.Icc c e) := by
      intro t ht
      exact ⟨ht, hx_e hx⟩
    have hcomp := hgcont.comp (continuousOn_id.prodMk continuousOn_const) hmaps
    simpa only [Function.comp_def, id_eq] using hcomp
  have hS'compact : IsCompact S' := by
    exact IsCompact.inter_right hS (isClosed_Icc.preimage continuous_snd)
  have hsurj : ∀ x ∈ Set.Icc c d, ∃ t : ℝ, (t, x) ∈ S' := by
    intro x hx
    have hmem : (0 : ℝ) ∈ Set.Icc (g a x) (g b x) :=
      ⟨ha_neg x hx, hb_pos x hx⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hab (hgcont_t hx) hmem
    exact ⟨t, ⟨hofzero t x ht (hx_e hx) hgt, hx⟩⟩
  have hfibre : ∀ x ∈ Set.Icc c d, IsPreconnected {t : ℝ | (t, x) ∈ S'} := by
    intro x hx
    rw [isPreconnected_iff_ordConnected]
    refine ⟨?_⟩
    intro t₁ ht₁ t₂ ht₂ t ht
    have ht₁t : t₁ ≤ t := ht.1
    have htt₂ : t ≤ t₂ := ht.2
    have ht₁ab : t₁ ∈ Set.Icc a b := (hbase ht₁.1).1
    have ht₂ab : t₂ ∈ Set.Icc a b := (hbase ht₂.1).1
    have htab : t ∈ Set.Icc a b :=
      ⟨ht₁ab.1.trans ht₁t, htt₂.trans ht₂ab.2⟩
    have hz₁ : g t₁ x = 0 := hzero _ ht₁.1
    have hz₂ : g t₂ x = 0 := hzero _ ht₂.1
    have hm₁ : g t₁ x ≤ g t x := hg_mono x hx t₁ ht₁ab t htab ht₁t
    have hm₂ : g t x ≤ g t₂ x := hg_mono x hx t htab t₂ ht₂ab htt₂
    have hzt : g t x = 0 := by
      apply le_antisymm <;> linarith
    exact ⟨hofzero t x htab (hx_e hx) hzt, ht₁.2⟩
  have hS'conn : IsConnected S' :=
    isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre
      hcd hS'compact (fun p hp => ⟨mem_univ _, hp.2⟩) hsurj hfibre
  have haS : (a, c) ∈ S :=
    hofzero a c ⟨le_rfl, hab⟩ ⟨le_rfl, hce⟩ hac
  have haS' : (a, c) ∈ S' := ⟨haS, ⟨le_rfl, hcd⟩⟩
  have hbS' : (b, d) ∈ S' :=
    ⟨hofzero b d ⟨hab, le_rfl⟩ ⟨hcd, hde⟩ hbd, ⟨hcd, le_rfl⟩⟩
  have hsub_comp : S' ⊆ connectedComponentIn S (a, c) :=
    hS'conn.isPreconnected.subset_connectedComponentIn haS' inter_subset_left
  apply Set.Subset.antisymm
  · rintro t ⟨p, hp, rfl⟩
    exact (hbase (connectedComponentIn_subset S (a, c) hp)).1
  · apply (isPreconnected_connectedComponentIn.image _
      continuous_fst.continuousOn).Icc_subset
    · exact ⟨(a, c), mem_connectedComponentIn haS, rfl⟩
    · exact ⟨(b, d), hsub_comp hbS', rfl⟩

/-- If `1/2` is the unique fixed point, the residual `stockOwnNext - id` is
nonpositive everywhere above `1/2` in the physical fibre. -/
theorem stockOwnNext_sub_self_le_zero_of_unique_half
    {γh ζ γr η β x : ℝ} (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y ↔ y = 1 / 2)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    stockOwnNext γh ζ γr η β x - x ≤ 0 := by
  have hhalf : stockOwnFixedPoint γh ζ γr η β (1 / 2) := (hunique _).2 rfl
  by_cases hxhalf : x = 1 / 2
  · subst x
    rw [stockOwnFixedPoint] at hhalf
    linarith
  · have hlt : (1 / 2 : ℝ) < x := lt_of_le_of_ne hx.1 (Ne.symm hxhalf)
    by_contra! hn
    have hxunit : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hcont₀ : ContinuousOn (fun z => stockOwnNext γh ζ γr η β z - z)
        (Set.Icc 0 1) :=
      (continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        hγh.le hγr β).sub continuousOn_id
    have hcont : ContinuousOn (fun z => stockOwnNext γh ζ γr η β z - z)
        (Set.Icc x 1) :=
      hcont₀.mono (fun z hz => ⟨hxunit.1.trans hz.1, hz.2⟩)
    have hg1 : stockOwnNext γh ζ γr η β 1 - 1 < 0 := by
      have h := stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        (β := β) 1
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (stockOwnNext γh ζ γr η β 1 - 1)
        (stockOwnNext γh ζ γr η β x - x) := ⟨hg1.le, hn.le⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hx.2 hcont hmem
    have hfix : stockOwnFixedPoint γh ζ γr η β z := by
      rw [stockOwnFixedPoint]
      dsimp only at hgz
      linarith
    have hzhalf : z = 1 / 2 := (hunique z).1 hfix
    linarith [hz.1]

/-- The residual `stockOwnNext - id` is nonnegative below the least fixed
point, including at the least fixed point itself. -/
theorem zero_le_stockOwnNext_sub_self_of_le_least
    {γh ζ γr η β x : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (stockOwnLeast γh ζ γr η β)) :
    0 ≤ stockOwnNext γh ζ γr η β x - x := by
  have hleastmem := stockOwnLeast_mem hγh hθ hγr hβ
  have hxunit : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.1], hx.2.trans hleastmem.2⟩
  by_cases hxe : x = stockOwnLeast γh ζ γr η β
  · subst x
    have hfix := stockOwnLeast_fixedPoint hγh hθ hγr hβ
    rw [stockOwnFixedPoint] at hfix
    linarith
  · have hlt : x < stockOwnLeast γh ζ γr η β := lt_of_le_of_ne hx.2 hxe
    have hg_half : 0 ≤ stockOwnNext γh ζ γr η β (1 / 2) - 1 / 2 := by
      have h := stockOwnNext_ge_half (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        hβ (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le (1 / 2 : ℝ)
      linarith
    by_contra! hn
    have hcont₀ : ContinuousOn (fun z => stockOwnNext γh ζ γr η β z - z)
        (Set.Icc 0 1) :=
      (continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        hγh.le hγr β).sub continuousOn_id
    have hcont : ContinuousOn (fun z => stockOwnNext γh ζ γr η β z - z)
        (Set.Icc (1 / 2 : ℝ) x) :=
      hcont₀.mono (fun z hz => ⟨by linarith [hz.1], hz.2.trans hxunit.2⟩)
    have hmem : (0 : ℝ) ∈ Set.Icc (stockOwnNext γh ζ γr η β x - x)
        (stockOwnNext γh ζ γr η β (1 / 2) - 1 / 2) := ⟨hn.le, hg_half⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hx.1 hcont hmem
    have hfix : stockOwnFixedPoint γh ζ γr η β z := by
      rw [stockOwnFixedPoint]
      dsimp only at hgz
      linarith
    have hle := stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hfix
    change stockOwnLeast γh ζ γr η β ≤ z at hle
    linarith [hz.2]

end SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
