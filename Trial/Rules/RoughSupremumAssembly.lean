import Trial.Rules.RoughExactSupremum

/-!
# Set-level assembly of the exact two-action supremum

This module isolates the order-theoretic step in the exact supremum theorem.
It takes the global scalar cap as an explicit hypothesis and combines it with
the boundary-sequence lower bound already proved in `RoughExactSupremum`.
-/

namespace SafeAgents.Rough.SupremumAssembly

open Set
open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.ExactSupremum

/-- A global scalar cap makes `PairValueSet` bounded above by the same constant. -/
lemma bddAbove_pairValueSet_of_cap
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    BddAbove PairValueSet := by
  refine ⟨yStar / 2, ?_⟩
  rintro v ⟨t, w, ht, hw, hw1, rfl⟩
  exact hcap t w ht hw hw1

/-- The global scalar cap bounds the supremum of `PairValueSet`. -/
lemma sSup_pairValueSet_le_of_cap
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    sSup PairValueSet ≤ yStar / 2 := by
  apply csSup_le
  · exact ⟨1, one_mem_pairValueSet⟩
  · rintro v ⟨t, w, ht, hw, hw1, rfl⟩
    exact hcap t w ht hw hw1

/-- The exact scalar cap and the boundary-sequence lower bound identify the
supremum in the `pairU` coordinates. -/
theorem sSup_pairValueSet_eq_of_cap
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    sSup PairValueSet = yStar / 2 := by
  apply le_antisymm (sSup_pairValueSet_le_of_cap hcap)
  exact yStar_half_le_sSup_pairValueSet

/-- The exact scalar cap also identifies the supremum in the `twoCoeff`
coordinates. -/
theorem sSup_twoCoeffValueSet_eq_of_cap
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    sSup TwoCoeffValueSet = yStar / 2 := by
  rw [← sSup_pairValueSet_eq_sSup_twoCoeffValueSet]
  exact sSup_pairValueSet_eq_of_cap hcap

/-- Package the exact cap as a least-upper-bound statement, without referring
to `sSup`. -/
theorem isLUB_pairValueSet_of_cap
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    IsLUB PairValueSet (yStar / 2) := by
  constructor
  · rintro v ⟨t, w, ht, hw, hw1, rfl⟩
    exact hcap t w ht hw hw1
  · intro C hC
    have hle : sSup PairValueSet ≤ C :=
      csSup_le ⟨1, one_mem_pairValueSet⟩ hC
    rwa [sSup_pairValueSet_eq_of_cap hcap] at hle

/-- The same least-upper-bound statement in the `twoCoeff` coordinates. -/
theorem isLUB_twoCoeffValueSet_of_cap
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    IsLUB TwoCoeffValueSet (yStar / 2) := by
  exact (isLUB_pairValueSet_iff_isLUB_twoCoeffValueSet (yStar / 2)).mp
    (isLUB_pairValueSet_of_cap hcap)

/-- A strict global cap implies that the exact supremum is not attained. -/
lemma yStar_half_notMem_pairValueSet_of_strict_cap
    (hstrict : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w < yStar / 2) :
    yStar / 2 ∉ PairValueSet := by
  rintro ⟨t, w, ht, hw, hw1, hv⟩
  have h := hstrict t w ht hw hw1
  rw [← hv] at h
  exact lt_irrefl _ h

/-- Conversely, once the non-strict global cap is known, absence of the cap
from `PairValueSet` gives strict inequality at every admissible parameter. -/
lemma strict_cap_of_cap_of_notMem
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2)
    (hnot : yStar / 2 ∉ PairValueSet) :
    ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w < yStar / 2 := by
  intro t w ht hw hw1
  have hle := hcap t w ht hw hw1
  have hne : pairValue t w ≠ yStar / 2 := by
    intro heq
    apply hnot
    exact ⟨t, w, ht, hw, hw1, heq.symm⟩
  exact lt_of_le_of_ne hle hne

/-- Under the global cap, strict non-attainment is exactly exclusion of the
supremum from the attained-value set. -/
theorem strict_cap_iff_notMem_of_cap
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    (∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w < yStar / 2) ↔
      yStar / 2 ∉ PairValueSet := by
  constructor
  · exact yStar_half_notMem_pairValueSet_of_strict_cap
  · exact strict_cap_of_cap_of_notMem hcap

/-- Strict non-attainment transfers to the `twoCoeff` value set. -/
lemma yStar_half_notMem_twoCoeffValueSet_of_strict_cap
    (hstrict : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w < yStar / 2) :
    yStar / 2 ∉ TwoCoeffValueSet := by
  rw [← pairValueSet_eq_twoCoeffValueSet]
  exact yStar_half_notMem_pairValueSet_of_strict_cap hstrict

end SafeAgents.Rough.SupremumAssembly
