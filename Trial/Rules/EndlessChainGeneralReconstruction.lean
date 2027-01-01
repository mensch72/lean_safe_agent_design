import Trial.Rules.EndlessChainGeneralRecursion
import Trial.Rules.EndlessChainGeneralLadder

/-!
# Reconstruction interfaces for finite level-reading chains

This file connects the explicit uniform ladder to the general `NestedFixedPoints`
predicate and proves that coupled levels are reconstructed from their low values.
The one- and two-room results are specializations of the same scalar interface.
-/

namespace SafeAgents.OpenHier.GeneralChainReconstruction

open Set Function Topology
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.OpenHier.ChainComparativeStatics
open SafeAgents.OpenHier.GeneralChainRecursion
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.WholeLow

/-- All three duration laws at every room have the same value `d`. -/
def UniformChainDurations {n : ℕ} (D : GeneralChainData n) (d : ℝ) : Prop :=
  ∀ i, D.d₀ i = d ∧ D.d₁ i = d ∧ D.d₂ i = d

/-- For constant reading and uniform durations, the general nested predicate is
exactly the explicit uniform-ladder predicate. -/
theorem nestedFixedPoints_iff_uniformNestedFixedPoints
    {n : ℕ} {q d v : ℝ} {D : GeneralChainData n} {w : ChainValues n}
    (hD : UniformChainDurations D d) :
    NestedFixedPoints (constantProbability q) D v w ↔
      UniformNestedFixedPoints n q (expFactor 1 d) v w := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [edgeIndex] using h.1
    · intro i
      have hi := hD i
      simpa only [roomMap, roomIndex, nextIndex, hi.1, hi.2.1, hi.2.2] using h.2 i
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [edgeIndex] using h.1
    · intro i
      have hi := hD i
      simpa only [roomMap, roomIndex, nextIndex, hi.1, hi.2.1, hi.2.2] using h.2 i

/-- The explicit ladder solves the general nested equations for any chain with
uniform durations. -/
theorem ladderValue_nestedFixedPoints_of_uniformDurations
    {n : ℕ} {q d v : ℝ} {D : GeneralChainData n}
    (hD : UniformChainDurations D d) (hδ : expFactor 1 d ≤ 1) :
    NestedFixedPoints (constantProbability q) D v (ladderValue n (expFactor 1 d) v) :=
  (nestedFixedPoints_iff_uniformNestedFixedPoints hD).2 (ladderValue_nested hδ)

/-- Every general nested solution with constant reading and uniform durations is
the explicit ladder. -/
theorem eq_ladderValue_of_nestedFixedPoints_of_uniformDurations
    {n : ℕ} {q d v : ℝ} {D : GeneralChainData n} {w : ChainValues n}
    (hD : UniformChainDurations D d) (hδ : expFactor 1 d ≤ 1)
    (hw : NestedFixedPoints (constantProbability q) D v w) :
    w = ladderValue n (expFactor 1 d) v :=
  eq_ladderValue_of_uniformNested hδ ((nestedFixedPoints_iff_uniformNestedFixedPoints hD).1 hw)

/-- Constant reading with uniform durations gives uniqueness without any
positivity or contraction hypothesis. -/
theorem nestedFixedPoints_unique_of_uniformDurations
    {n : ℕ} {q d v : ℝ} {D : GeneralChainData n} {w w' : ChainValues n}
    (hD : UniformChainDurations D d)
    (hw : NestedFixedPoints (constantProbability q) D v w)
    (hw' : NestedFixedPoints (constantProbability q) D v w') : w = w' :=
  uniformNestedFixedPoints_unique
    ((nestedFixedPoints_iff_uniformNestedFixedPoints hD).1 hw)
    ((nestedFixedPoints_iff_uniformNestedFixedPoints hD).1 hw')

/-- Nonnegative uniform durations and a positive edge value give an explicit
positive general nested solution; no continuity or fixed-point theorem is needed. -/
theorem exists_nestedFixedPoints_of_uniformDurations
    {n : ℕ} (q d v : ℝ) {D : GeneralChainData n}
    (hD : UniformChainDurations D d) (hd : 0 ≤ d) (hv : 0 < v) :
    ∃ w : ChainValues n, PositiveValues w ∧
      NestedFixedPoints (constantProbability q) D v w := by
  refine ⟨ladderValue n (expFactor 1 d) v, ?_,
    ladderValue_nestedFixedPoints_of_uniformDurations hD (expFactor_one_le_one hd)⟩
  intro i
  exact ladderValue_pos (q := q) (expFactor_pos 1 d) (expFactor_one_le_one hd) hv i

/-- Canonical levels and low values are inverse operations on arbitrary level
families, without a positivity assumption on the levels. -/
theorem canonicalLevelsN_lowValuesN {n : ℕ} (L : ChainValues n) :
    canonicalLevelsN (lowValuesN L) = L := by
  funext i
  exact levelL_lowOf one_ne_zero (L i)

/-- One coordinate of a level family is recovered from its low value. -/
theorem level_eq_levelL_of_lowValuesN_eq {n : ℕ} {L : ChainValues n} {i : Fin (n + 1)}
    {w : ℝ} (h : lowValuesN L i = w) : L i = levelL 1 w := by
  rw [← h]
  exact (levelL_lowOf one_ne_zero (L i)).symm

/-- Edge-level reconstruction from the edge low value. -/
theorem level_edgeIndex_of_lowValuesN_eq {n : ℕ} {L : ChainValues n} {v : ℝ}
    (h : lowValuesN L (edgeIndex n) = v) : L (edgeIndex n) = levelL 1 v :=
  level_eq_levelL_of_lowValuesN_eq h

/-- The low values of the canonical levels of an explicit positive ladder are
the ladder values themselves. -/
theorem lowValuesN_canonicalLevelsN_ladderValue
    {n : ℕ} {q δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hv : 0 < v) :
    lowValuesN (canonicalLevelsN (ladderValue n δ v)) = ladderValue n δ v := by
  apply lowValuesN_canonicalLevelsN
  intro i
  exact ladderValue_pos (q := q) hδ0 hδ1 hv i

/-! ### Reconstruction in the existing two-room kernel -/

/-- Any two-room coupled solution is reconstructed on all three places from its
two home low values and its edge equation. -/
theorem moveCoupledChain_reconstruction_on_places
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hL : lowValues 1 L downHome = wL) (hU : lowValues 1 L upHome = wU) :
    ∀ s ∈ places, L s = canonicalChainLevel v wL wU s := by
  intro s hs
  apply lowOf_inj one_ne_zero
  change lowValues 1 L s = lowValues 1 (canonicalChainLevel v wL wU) s
  rw [lowValues_canonicalChainLevel hv hwL hwU]
  rcases eq_or hs with rfl | rfl | rfl
  · simpa only [chainVals_up] using hU
  · simpa only [chainVals_down] using hL
  · simpa only [chainVals_away] using moveCoupledChain_lowValues_away hc

/-- The policy at both two-room move situations is the uniform policy. -/
theorem moveCoupledChain_policy_reconstruction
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

/-! ### Reconstruction in the existing one-room kernel -/

/-- Any one-room coupled solution is reconstructed on its room and edge from
its home low value and its edge equation. -/
theorem moveCoupled_reconstruction_on_places_one
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v w : ℝ}
    {p : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → Bool → ℝ}
    {V : Unit → Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    {L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    (hv : 0 < v) (hw : 0 < w)
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (h : lowValues 1 L SafeAgents.OpenHier.EndlessRoomDifferent.home = w) :
    ∀ s ∈ SafeAgents.OpenHier.EndlessRoomDifferent.places, L s = canonicalLevel v w s := by
  intro s hs
  apply lowOf_inj one_ne_zero
  change lowValues 1 L s = lowValues 1 (canonicalLevel v w) s
  rw [lowValues_canonicalLevel hv hw]
  rcases SafeAgents.OpenHier.EndlessRoomDifferent.eq_or hs with rfl | rfl
  · exact h
  · exact moveCoupled_lowValues_away hc

/-- The policy at the one-room move situation is the uniform policy. -/
theorem moveCoupled_policy_reconstruction_one
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → Bool → ℝ}
    {V : Unit → Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    {L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    ∀ a, p SafeAgents.OpenHier.EndlessRoomDifferent.home a =
      uniformPolicy SafeAgents.OpenHier.EndlessRoomDifferent.home a := by
  intro a
  simpa only [uniformPolicy] using moveCoupled_policy_home_eq_half hc a

/-! ### Adapters from the existing coupled kernels to `NestedFixedPoints` -/

/-- Duration data for the general two-coordinate chain, ordered upper room,
lower room, edge, as in `MoveCoupledChain`. -/
noncomputable def twoRoomData (dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ : ℝ) : GeneralChainData 2 where
  d₀ := ![dU₀, dL₀]
  d₁ := ![dU₁, dL₁]
  d₂ := ![dU₂, dL₂]

/-- Low values of a two-room coupled level family, with the supplied edge value
in the final coordinate. -/
noncomputable def twoRoomValues (v : ℝ) (L : Sit Unit Room → ℝ) : ChainValues 2 :=
  ![lowValues 1 L upHome, lowValues 1 L downHome, v]

/-- The existing two-room coupled kernel gives a solution of the general
two-room nested scalar system. -/
theorem moveCoupledChain_nestedFixedPoints_two
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    NestedFixedPoints φ (twoRoomData dU₁ dU₂ dU₀ dL₁ dL₂ dL₀) v (twoRoomValues v L) := by
  obtain ⟨hwU, hwL, hfixedL, hfixedU⟩ :=
    moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  refine ⟨?_, ?_⟩
  · simp [twoRoomValues, edgeIndex]
  · intro i
    fin_cases i
    · simpa [twoRoomData, twoRoomValues, roomMap, roomIndex, nextIndex] using hfixedU
    · simpa [twoRoomData, twoRoomValues, roomMap, roomIndex, nextIndex, edgeIndex] using hfixedL

/-- Duration data for the general one-coordinate chain. -/
noncomputable def oneRoomData (d₁ d₂ d₀ : ℝ) : GeneralChainData 1 where
  d₀ _ := d₀
  d₁ _ := d₁
  d₂ _ := d₂

/-- Low values of a one-room coupled level family, with the supplied edge value
in the final coordinate. -/
noncomputable def oneRoomValues (v : ℝ)
    (L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ) : ChainValues 1 :=
  ![lowValues 1 L SafeAgents.OpenHier.EndlessRoomDifferent.home, v]

/-- The existing one-room coupled kernel gives a solution of the general
one-room nested scalar system. -/
theorem moveCoupled_nestedFixedPoints_one
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → Bool → ℝ}
    {V : Unit → Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    {L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    NestedFixedPoints φ (oneRoomData d₁ d₂ d₀) v (oneRoomValues v L) := by
  obtain ⟨hw, hfixed⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc
  refine ⟨?_, ?_⟩
  · simp [oneRoomValues, edgeIndex]
  · intro i
    fin_cases i
    simpa [oneRoomData, oneRoomValues, roomMap, roomIndex, nextIndex, edgeIndex] using hfixed

theorem uniformChainDurations_twoRoomData_unit :
    UniformChainDurations (twoRoomData 1 1 1 1 1 1) 1 := by
  intro i
  fin_cases i <;> norm_num [twoRoomData]

theorem uniformChainDurations_oneRoomData_unit (d : ℝ) :
    UniformChainDurations (oneRoomData d d d) d := by
  intro i
  exact ⟨rfl, rfl, rfl⟩

/-! ### Constant-half two-room reconstruction -/

/-- Every constant-half, unit-duration two-room coupled solution has the
explicit general ladder as its low-value family. -/
theorem twoRoomValues_constantHalf_unit_eq_ladder
    {v : ℝ} {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain constantHalf 1 1 1 1 1 1 v p V L) :
    twoRoomValues v L = ladderValue 2 halfChainDiscount v := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  have hn := moveCoupledChain_nestedFixedPoints_two hφ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc
  have hn' : NestedFixedPoints (constantProbability (1 / 2 : ℝ))
      (twoRoomData 1 1 1 1 1 1) v (twoRoomValues v L) := by
    have hread : constantHalf = constantProbability (1 / 2 : ℝ) := by
      funext x
      rfl
    rw [hread] at hn
    exact hn
  have h := eq_ladderValue_of_nestedFixedPoints_of_uniformDurations
    (q := (1 / 2 : ℝ)) uniformChainDurations_twoRoomData_unit
    (show expFactor 1 (1 : ℝ) ≤ 1 from halfChainDiscount_le_one) hn'
  simpa only [halfChainDiscount] using h

/-- The upper room, lower room and edge of an arbitrary constant-half coupled
solution are the corresponding coordinates of the general ladder. -/
theorem moveCoupledChain_constantHalf_unit_ladderValues
    {v : ℝ} {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain constantHalf 1 1 1 1 1 1 v p V L) :
    lowValues 1 L upHome = ladderValue 2 halfChainDiscount v 0 ∧
      lowValues 1 L downHome = ladderValue 2 halfChainDiscount v 1 ∧
      lowValues 1 L away = v := by
  have h := twoRoomValues_constantHalf_unit_eq_ladder hc
  have hU := congrFun h (0 : Fin 3)
  have hL := congrFun h (1 : Fin 3)
  refine ⟨?_, ?_, moveCoupledChain_lowValues_away hc⟩
  · simpa [twoRoomValues] using hU
  · simpa [twoRoomValues] using hL

/-- The general ladder coordinates agree with the existing comparative-statics
formulas for the two-room kernel. -/
theorem moveCoupledChain_constantHalf_unit_values_agree
    {v : ℝ} {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain constantHalf 1 1 1 1 1 1 v p V L) :
    lowValues 1 L downHome = halfChainLowerValueAt v ∧
      lowValues 1 L upHome = halfChainUpperValueAt v := by
  have h := moveCoupledChain_constantHalf_unit_ladderValues hc
  constructor
  · rw [h.2.1, ladder_two_lower]
  · rw [h.1, ladder_two_upper]

/-- The explicit general ladder gives the canonical constant-half two-room
coupled solution. -/
theorem moveCoupledChain_constantHalf_unit_canonical_ladder {v : ℝ} (hv : 0 < v) :
    MoveCoupledChain constantHalf 1 1 1 1 1 1 v chainUniformPolicy chainUnitCounts
      (canonicalChainLevel v (ladderValue 2 halfChainDiscount v 1)
        (ladderValue 2 halfChainDiscount v 0)) := by
  rw [ladder_two_lower, ladder_two_upper]
  exact moveCoupledChain_constantHalf_unit_canonical hv

/-- Full reconstruction of an arbitrary constant-half two-room solution on
`places`, including both move policies. -/
theorem moveCoupledChain_constantHalf_unit_reconstruction
    {v : ℝ} {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ} (hv : 0 < v)
    (hc : MoveCoupledChain constantHalf 1 1 1 1 1 1 v p V L) :
    (∀ s ∈ places, L s = canonicalChainLevel v (ladderValue 2 halfChainDiscount v 1)
      (ladderValue 2 halfChainDiscount v 0) s) ∧
    (∀ a, p upHome a = chainUniformPolicy upHome a) ∧
      (∀ a, p downHome a = chainUniformPolicy downHome a) := by
  have hvalues := moveCoupledChain_constantHalf_unit_ladderValues hc
  have hLpos : 0 < ladderValue 2 halfChainDiscount v 1 :=
    ladderValue_pos (q := (1 / 2 : ℝ)) halfChainDiscount_pos halfChainDiscount_le_one hv 1
  have hUpos : 0 < ladderValue 2 halfChainDiscount v 0 :=
    ladderValue_pos (q := (1 / 2 : ℝ)) halfChainDiscount_pos halfChainDiscount_le_one hv 0
  obtain ⟨hpU, hpL⟩ := moveCoupledChain_policy_reconstruction hc
  exact ⟨moveCoupledChain_reconstruction_on_places hv hLpos hUpos hc hvalues.2.1 hvalues.1,
    hpU, hpL⟩

/-! ### Constant-half one-room reconstruction -/

/-- Every constant-half, unit-duration one-room coupled solution has the
explicit general ladder as its low-value family. -/
theorem oneRoomValues_constantHalf_unit_eq_ladder
    {v : ℝ}
    {p : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → Bool → ℝ}
    {V : Unit → Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    {L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    (hc : MoveCoupled constantHalf 1 1 1 v p V L) :
    oneRoomValues v L = ladderValue 1 halfChainDiscount v := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  have hn := moveCoupled_nestedFixedPoints_one hφ (by norm_num) (by norm_num) hc
  have hn' : NestedFixedPoints (constantProbability (1 / 2 : ℝ))
      (oneRoomData 1 1 1) v (oneRoomValues v L) := by
    have hread : constantHalf = constantProbability (1 / 2 : ℝ) := by
      funext x
      rfl
    rw [hread] at hn
    exact hn
  have h := eq_ladderValue_of_nestedFixedPoints_of_uniformDurations
    (q := (1 / 2 : ℝ)) (uniformChainDurations_oneRoomData_unit 1)
    (show expFactor 1 (1 : ℝ) ≤ 1 from halfChainDiscount_le_one) hn'
  simpa only [halfChainDiscount] using h

/-- The room and edge of an arbitrary constant-half one-room solution are the
corresponding coordinates of the general ladder. -/
theorem moveCoupled_constantHalf_unit_ladderValues_one
    {v : ℝ}
    {p : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → Bool → ℝ}
    {V : Unit → Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    {L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    (hc : MoveCoupled constantHalf 1 1 1 v p V L) :
    lowValues 1 L SafeAgents.OpenHier.EndlessRoomDifferent.home =
        ladderValue 1 halfChainDiscount v 0 ∧
      lowValues 1 L SafeAgents.OpenHier.EndlessRoomDifferent.away = v := by
  have h := oneRoomValues_constantHalf_unit_eq_ladder hc
  have h0 := congrFun h (0 : Fin 2)
  refine ⟨?_, moveCoupled_lowValues_away hc⟩
  simpa [oneRoomValues] using h0

/-- At `n = 1`, the general ladder coordinate is the existing explicit
one-room/two-room lower-value formula. -/
theorem ladder_one_lower (v : ℝ) :
    ladderValue 1 halfChainDiscount v 0 = halfChainLowerValueAt v := by
  norm_num [ladderValue, ladderSlope, halfChainLowerValueAt] ; ring

/-- The one-room general ladder agrees with the existing explicit value
formula, and the edge equation is unchanged. -/
theorem moveCoupled_constantHalf_unit_values_agree_one
    {v : ℝ}
    {p : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → Bool → ℝ}
    {V : Unit → Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    {L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    (hc : MoveCoupled constantHalf 1 1 1 v p V L) :
    lowValues 1 L SafeAgents.OpenHier.EndlessRoomDifferent.home =
        halfChainLowerValueAt v ∧
      lowValues 1 L SafeAgents.OpenHier.EndlessRoomDifferent.away = v := by
  have h := moveCoupled_constantHalf_unit_ladderValues_one hc
  exact ⟨h.1.trans (ladder_one_lower v), h.2⟩

/-- The `n = 1` ladder gives a canonical coupled solution of the existing
one-room kernel. -/
theorem moveCoupled_constantHalf_unit_canonical_ladder_one {v : ℝ} (hv : 0 < v) :
    MoveCoupled constantHalf 1 1 1 v uniformPolicy unitCounts
      (canonicalLevel v (ladderValue 1 halfChainDiscount v 0)) := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  rw [ladder_one_lower]
  apply moveCoupled_of_fixedPoint hφ (by norm_num) (by norm_num) hv
    (halfChainLowerValueAt_pos hv)
  simpa only [halfChainDiscount] using halfChainLowerValueAt_fixed v

/-- Full reconstruction of an arbitrary constant-half one-room solution on
its two places, including the move policy. -/
theorem moveCoupled_constantHalf_unit_reconstruction_one
    {v : ℝ}
    {p : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → Bool → ℝ}
    {V : Unit → Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ}
    {L : Sit Unit SafeAgents.OpenHier.EndlessRoomDifferent.Room → ℝ} (hv : 0 < v)
    (hc : MoveCoupled constantHalf 1 1 1 v p V L) :
    (∀ s ∈ SafeAgents.OpenHier.EndlessRoomDifferent.places,
      L s = canonicalLevel v (ladderValue 1 halfChainDiscount v 0) s) ∧
    (∀ a, p SafeAgents.OpenHier.EndlessRoomDifferent.home a =
      uniformPolicy SafeAgents.OpenHier.EndlessRoomDifferent.home a) := by
  have hvalues := moveCoupled_constantHalf_unit_ladderValues_one hc
  have hwpos : 0 < ladderValue 1 halfChainDiscount v 0 :=
    ladderValue_pos (q := (1 / 2 : ℝ)) halfChainDiscount_pos halfChainDiscount_le_one hv 0
  exact ⟨moveCoupled_reconstruction_on_places_one hv hwpos hc hvalues.1,
    moveCoupled_policy_reconstruction_one hc⟩

end SafeAgents.OpenHier.GeneralChainReconstruction
