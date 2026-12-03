import Responsibility.Results.GapsBAMF

/-!
# The exact values of the (AMF) witness of eodpsuw.t (`paper_v2/CLAIMS.md`, D20)

`GapsBAMF.lean` (as `WeightedInvAMF.lean`) bounds eodpsuw.t's forward responsibility at `n1` of
the atom-splitting witness: at least `2/3` after the removal of the never-realised possibility
(`Rf_eodpsuw_t_after`), at most `2/5` before it (`Rf_eodpsuw_t_before`).  Here both values are exact:
`Rf_eodpsuw_t_after_eq` (`= 2/3`) and `Rf_eodpsuw_t_before_eq` (`= 2/5`), so adding the never-realised
possibility lowers the value from `2/3` to `2/5` (`eodpsuw_t_AMF_values`).  The atom sets after the
removal are all eight subsets of the labels (`atomSets_T'`); each value of variant 6e on a
fictitious group is a kernel computation.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.AMFatomB

theorem atomSets_T' : atomSets ag (T' (K := ℚ)) Finset.univ =
    {∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide +kernel

theorem e_a0 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag ∅) T' ε {none} n1 = 0 := by decide +kernel
theorem e_a1 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0}) T' ε {none} n1 = 2 / 5 := by
  decide +kernel
theorem e_a2 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {1}) T' ε {none} n1 = 0 := by decide +kernel
theorem e_a4 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {2}) T' ε {none} n1 = 0 := by decide +kernel
theorem e_a5 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 2}) T' ε {none} n1 = 2 / 5 := by
  decide +kernel
theorem e_a6 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {1, 2}) T' ε {none} n1 = 0 := by
  decide +kernel
theorem e_a7 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 1, 2}) T' ε {none} n1 = 4 / 15 := by
  decide +kernel

/-- **after the removal: exactly `2/3`** -/
theorem Rf_eodpsuw_t_after_eq_Q : (eodpsuw_t ℚ).Rf Sg ag T' ε Finset.univ n1 = 2 / 3 := by
  refine le_antisymm ?_ Rf_eodpsuw_t_after_Q
  refine (eodpsuw (ownerInfos ℚ)).atomClosure_Rf_le ag T' ε fun M hM => ?_
  rw [atomSets_T'] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e_a0]; norm_num
  · rw [e_a1]; norm_num
  · rw [e_a2]; norm_num
  · rw [e_after]
  · rw [e_a4]; norm_num
  · rw [e_a5]; norm_num
  · rw [e_a6]; norm_num
  · rw [e_a7]; norm_num

theorem mem_before : ({0} : Finset Sg.Y) ∈ atomSets ag (T (K := ℚ)) Finset.univ := by
  rw [atomSets_T]; decide

/-- **before the removal: exactly `2/5`** -/
theorem Rf_eodpsuw_t_before_eq_Q : (eodpsuw_t ℚ).Rf Sg ag T ε Finset.univ n1b = 2 / 5 :=
  le_antisymm Rf_eodpsuw_t_before_Q
    (e_b1.ge.trans ((eodpsuw (ownerInfos ℚ)).le_atomClosure_Rf ag T ε mem_before n1b))

end Examples.AMFatomB

open Examples.AMFatomB in
/-- **(D20)** in the witness of `eodpsuw_t_not_AMF`, adding the never-realised possibility (from `T'`
to `T`) lowers eodpsuw.t's value at `n1` from exactly `2/3` to exactly `2/5` -/
theorem eodpsuw_t_AMF_values_Q :
    (eodpsuw_t ℚ).Rf Sg ag T' ε Finset.univ n1 = 2 / 3 ∧ (eodpsuw_t ℚ).Rf Sg ag T ε Finset.univ n1b = 2 / 5 ∧
      (h (K := ℚ)).back AMF.bk n1 = n1b :=
  ⟨Rf_eodpsuw_t_after_eq_Q, Rf_eodpsuw_t_before_eq_Q, back_n1⟩

end Responsibility
