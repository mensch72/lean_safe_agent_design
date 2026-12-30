import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnComparativeStatics
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of a compact zero set with preconnected horizontal fibres

A compact planar set whose second projection is surjective onto an interval and
whose horizontal fibres are preconnected is connected.  This is the topology
lemma behind the general-strength `γr` projection of the initial own-reference
component, where the set is a fixed-point set and the horizontal fibres are
intervals because the map is antitone in `γr`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

theorem isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre
    {S : Set (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b) (hS : IsCompact S)
    (hbase : S ⊆ Set.univ ×ˢ Set.Icc a b)
    (hsurj : ∀ x ∈ Set.Icc a b, ∃ r : ℝ, (r, x) ∈ S)
    (hfibre : ∀ x ∈ Set.Icc a b, IsPreconnected {r : ℝ | (r, x) ∈ S}) :
    IsConnected S := by
  let f : S → Set.Icc a b := fun p => ⟨p.1.2, hbase p.2 |>.2⟩
  have hfcont : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val
  have hfsurj : Surjective f := by
    intro x
    obtain ⟨r, hr⟩ := hsurj x x.2
    refine ⟨⟨(r, x), hr⟩, ?_⟩
    apply Subtype.ext
    rfl
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : ConnectedSpace (Set.Icc a b) := Subtype.connectedSpace (isConnected_Icc hab)
  have hfquot : Topology.IsQuotientMap f := hfcont.isClosedMap.isQuotientMap hfcont hfsurj
  have hfib (x : Set.Icc a b) : IsConnected (f ⁻¹' {x}) := by
    constructor
    · obtain ⟨p, hp⟩ := hfsurj x
      exact ⟨p, by simp [hp]⟩
    · refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
      have himage : ((↑) : S → ℝ × ℝ) '' (f ⁻¹' {x}) =
          (fun r : ℝ => (r, (x : ℝ))) '' {r : ℝ | (r, (x : ℝ)) ∈ S} := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hpx : p.1.2 = (x : ℝ) := by
            have : f p = x := by simpa using hp
            exact congrArg Subtype.val this
          refine ⟨p.1.1, ?_, ?_⟩
          · rw [← hpx]
            exact p.2
          · apply Prod.ext
            · rfl
            · exact hpx.symm
        · rintro ⟨r, hr, rfl⟩
          let p : S := ⟨(r, (x : ℝ)), hr⟩
          have hfp : f p = x := by
            apply Subtype.ext
            rfl
          exact ⟨p, by simp [hfp], rfl⟩
      rw [himage]
      exact (hfibre x x.2).image _ (by fun_prop)
  have hconn : IsConnected (Set.univ : Set S) := by
    have h := hfquot.isCoinducing.isConnected_preimage_of_isClosed hfib
      (t := (Set.univ : Set (Set.Icc a b))) isClosed_univ isConnected_univ
    simpa only [Set.preimage_univ] using h
  have himage := hconn.image ((↑) : S → ℝ × ℝ) continuous_subtype_val.continuousOn
  simpa only [Set.image_univ, Subtype.range_coe] using himage

end SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection
