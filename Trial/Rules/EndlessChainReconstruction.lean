import Trial.Rules.EndlessChainLevelReadingKernel

/-!
# Reconstruction of a coupled two-room solution from its home values

Every coupled solution has unit goal counts and uniform move policies on the
three chain situations.  Its low values there are exactly the canonical chain
values determined by the lower and upper home values.  In particular, two
coupled solutions have the same levels on `places` iff those two home low
values agree; no scalar uniqueness hypothesis is needed for this equivalence.
-/

namespace SafeAgents.OpenHier.ChainReconstruction

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.WholeLow

/-- The canonical low values reconstructed from the two home low values of `L`. -/
noncomputable def reconstructedChainVals (v : ℝ) (L : Sit Unit Room → ℝ) :
    Sit Unit Room → ℝ :=
  chainVals v (lowValues 1 L downHome) (lowValues 1 L upHome)

/-- The canonical long-term levels reconstructed from the two home low values of `L`. -/
noncomputable def reconstructedChainLevel (v : ℝ) (L : Sit Unit Room → ℝ) :
    Sit Unit Room → ℝ :=
  canonicalChainLevel v (lowValues 1 L downHome) (lowValues 1 L upHome)

theorem canonicalChainLevel_away (v wL wU : ℝ) :
    canonicalChainLevel v wL wU away = levelL 1 v := by
  simp [canonicalChainLevel, levelValues, chainVals_away]

/-- On the three chain situations, an arbitrary coupled solution has precisely
the low values obtained by placing its two home low values in `chainVals`. -/
theorem moveCoupledChain_lowValues_eq_reconstructed_on_places
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    ∀ s ∈ places, lowValues 1 L s = reconstructedChainVals v L s := by
  intro s hs
  rcases eq_or hs with rfl | rfl | rfl
  · rw [reconstructedChainVals, chainVals_up]
  · rw [reconstructedChainVals, chainVals_down]
  · rw [reconstructedChainVals, chainVals_away]
    exact moveCoupledChain_lowValues_away hc

/-- An arbitrary coupled solution is canonically reconstructed on `places`
from its own lower and upper home low values. -/
theorem moveCoupledChain_level_eq_reconstructed_on_places
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    ∀ s ∈ places, L s = reconstructedChainLevel v L s := by
  intro s hs
  rcases eq_or hs with rfl | rfl | rfl
  · rw [reconstructedChainLevel, canonicalChainLevel_up]
    simpa only [lowValues] using
      (levelL_lowOf (η := (1 : ℝ)) one_ne_zero (L upHome)).symm
  · rw [reconstructedChainLevel, canonicalChainLevel_down]
    simpa only [lowValues] using
      (levelL_lowOf (η := (1 : ℝ)) one_ne_zero (L downHome)).symm
  · rw [reconstructedChainLevel, canonicalChainLevel_away]
    calc
      L away = levelL 1 (lowValues 1 L away) := by
        simpa only [lowValues] using
          (levelL_lowOf (η := (1 : ℝ)) one_ne_zero (L away)).symm
      _ = levelL 1 v := by rw [moveCoupledChain_lowValues_away hc]

/-- Every solution of the mixed-chain count recursion is one on all three
chain situations. -/
theorem mixedChain_counts_eq_one_on_places
    {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    (h : (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).CountsOn places p V)
    {s : Sit Unit Room} (hs : s ∈ places) : V () s = 1 := by
  rcases eq_or hs with rfl | rfl | rfl
  · have e := h.move () (⟨(), Place.upper⟩ : Σ i, Room i) [] upHome_mem
      mixedChain_moves_up
    simpa [mixedChainData, mixedChainHierarchy, mixedChainModel, upHome] using e
  · have e := h.move () (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem
      mixedChain_moves_down
    simpa [mixedChainData, mixedChainHierarchy, mixedChainModel, downHome] using e
  · have e := h.edge () away away_mem (mixedChain_no_hand away_mem)
      mixedChain_edge_away
    simpa [mixedChainData] using e

/-- The goal counts of every coupled chain solution are forced to be one on
`places`, independently of the scalar fixed-point equations. -/
theorem moveCoupledChain_counts_eq_one_on_places
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    ∀ s ∈ places, V () s = 1 := by
  unfold MoveCoupledChain chainLevelData at hc
  intro s hs
  exact mixedChain_counts_eq_one_on_places hc.counts hs

/-- Both move policies of a coupled chain solution are the canonical uniform
policy. -/
theorem moveCoupledChain_policy_eq_uniform
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    (∀ a, p upHome a = chainUniformPolicy upHome a) ∧
      (∀ a, p downHome a = chainUniformPolicy downHome a) := by
  constructor
  · intro a
    simpa only [chainUniformPolicy] using moveCoupledChain_policy_up_eq_half hc a
  · intro a
    simpa only [chainUniformPolicy] using moveCoupledChain_policy_down_eq_half hc a

/-- The two home low values are complete coordinates for the levels on
`places`.  This is an equivalence for arbitrary coupled solutions, not just a
uniqueness theorem under additional scalar hypotheses. -/
theorem moveCoupledChain_levels_on_places_eq_iff_home_lowValues_eq
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ↔
      lowValues 1 L downHome = lowValues 1 L' downHome ∧
        lowValues 1 L upHome = lowValues 1 L' upHome := by
  constructor
  · intro h
    constructor
    · simpa only [lowValues] using
        congrArg (lowOf (1 : ℝ)) (h downHome downHome_mem)
    · simpa only [lowValues] using
        congrArg (lowOf (1 : ℝ)) (h upHome upHome_mem)
  · rintro ⟨hdown, hup⟩ s hs
    calc
      L s = reconstructedChainLevel v L s :=
        moveCoupledChain_level_eq_reconstructed_on_places hc s hs
      _ = reconstructedChainLevel v L' s := by
        simp only [reconstructedChainLevel, hdown, hup]
      _ = L' s :=
        (moveCoupledChain_level_eq_reconstructed_on_places hc' s hs).symm

/-- Canonical data on the chain: unit counts, reconstructed levels, and uniform
policies at both rooms. -/
theorem moveCoupledChain_canonical_data_on_places
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    (∀ s ∈ places, V () s = 1) ∧
      (∀ s ∈ places, L s = reconstructedChainLevel v L s) ∧
      (∀ a, p upHome a = chainUniformPolicy upHome a) ∧
      (∀ a, p downHome a = chainUniformPolicy downHome a) := by
  exact ⟨moveCoupledChain_counts_eq_one_on_places hc,
    moveCoupledChain_level_eq_reconstructed_on_places hc,
    (moveCoupledChain_policy_eq_uniform hc).1,
    (moveCoupledChain_policy_eq_uniform hc).2⟩

/-- Every coupled solution has a canonical representative with exactly the same
lower and upper home low values.  This normalization does not assert uniqueness
of the original solution. -/
theorem moveCoupledChain_canonical_representative
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
      (reconstructedChainLevel v L) ∧
    lowValues 1 (reconstructedChainLevel v L) downHome = lowValues 1 L downHome ∧
      lowValues 1 (reconstructedChainLevel v L) upHome = lowValues 1 L upHome := by
  obtain ⟨hwU, hwL, hfixedL, hfixedU⟩ :=
    moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  have hv : 0 < v := by
    rw [← moveCoupledChain_lowValues_away hc]
    exact lowOf_pos _ _
  have hcanonical : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v
      chainUniformPolicy chainUnitCounts (reconstructedChainLevel v L) := by
    simpa only [reconstructedChainLevel] using
      (moveCoupledChain_of_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hv hwL hwU hfixedL hfixedU)
  have hlow : lowValues 1 (reconstructedChainLevel v L) = reconstructedChainVals v L := by
    simpa only [reconstructedChainLevel, reconstructedChainVals] using
      (lowValues_canonicalChainLevel (v := v)
        (wL := lowValues 1 L downHome) (wU := lowValues 1 L upHome) hv hwL hwU)
  refine ⟨hcanonical, ?_, ?_⟩
  · have h := congrFun hlow downHome
    simpa only [reconstructedChainVals, chainVals_down] using h
  · have h := congrFun hlow upHome
    simpa only [reconstructedChainVals, chainVals_up] using h

/-- Normalize an arbitrary coupled solution on all chain data restricted to
`places`: the canonical representative is again coupled, and the original
counts, levels, and two move policies agree with it there. -/
theorem moveCoupledChain_normalize_on_places
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
      (reconstructedChainLevel v L) ∧
    (∀ s ∈ places, V () s = chainUnitCounts () s) ∧
    (∀ s ∈ places, L s = reconstructedChainLevel v L s) ∧
    (∀ a, p upHome a = chainUniformPolicy upHome a) ∧
    (∀ a, p downHome a = chainUniformPolicy downHome a) := by
  have hrep := moveCoupledChain_canonical_representative hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  have hpolicy := moveCoupledChain_policy_eq_uniform hc
  refine ⟨hrep.1, ?_, moveCoupledChain_level_eq_reconstructed_on_places hc, hpolicy.1, hpolicy.2⟩
  intro s hs
  simpa only [chainUnitCounts] using moveCoupledChain_counts_eq_one_on_places hc s hs

end SafeAgents.OpenHier.ChainReconstruction
