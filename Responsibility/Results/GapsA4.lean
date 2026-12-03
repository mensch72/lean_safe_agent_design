import Responsibility.Results.Cap
import Responsibility.Results.Printed

/-!
# Gaps A4: (IOA), (GSA), (GA), (GPA), (PContJ) for the variant-6 family

* **(IOA)** (H&H's version, without the complete-information condition) fails for odrsuw
  (`odrsuw`), eodpsuw (`eodpsuw`), PLW (`eodksuw`), 6^c (`odrsuw_g`), 6^n (`odrsuw_i`), odrsuw.t, eodpsuw.t, PLW.t
  and the three caps, on the tree of `Examples.Fig9` that refutes it for variants 1–4
  (`lbods_not_IOA` …, `Results/Printed.lean`): turning the first node of the outsider's
  information set into an ambiguity node raises the forward responsibility of the group `{1}`
  at the root from `2/3` to `1`.
* **(GSA), (GA)** fail for odrsuw, 6^c and 6^n on `Examples.GSAfail` (values `1`, `0`, `2`;
  chance-free, so eodpsuw = odrsuw there, `eodpsuw_eq_odrsuw_of_noChance`); **(GPA)** fails for odrsuw,
  6^c, 6^n by `Interior.not_GPA_of_UFR`.
* **(PContJ)** fails for eodpsuw and eodpsuw.t (they fail (PContReach), `RF.PContReach_of_PContJ`).

The kernel computations peak at about 9 GB: build this file alone.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.Fig9

theorem Rf_odrsuw_To' : (odrsuw (ownerInfos ℚ)).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_odrsuw_To : (odrsuw (ownerInfos ℚ)).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by
  decide +kernel
theorem Rf_eodpsuw_To' : (eodpsuw (ownerInfos ℚ)).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_eodpsuw_To : (eodpsuw (ownerInfos ℚ)).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by
  decide +kernel
theorem Rf_eodksuw_To' : (eodksuw (ownerInfos ℚ)).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_eodksuw_To : (eodksuw (ownerInfos ℚ)).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by
  decide +kernel
theorem Rf_odrsuw_g_To' : (odrsuw_g (ownerInfos ℚ)).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_odrsuw_g_To : (odrsuw_g (ownerInfos ℚ)).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by
  decide +kernel
theorem Rf_odrsuw_i_To' : (odrsuw_i ℚ).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_odrsuw_i_To : (odrsuw_i ℚ).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by decide +kernel
theorem Rf_odrsuw_t_To' : (odrsuw_t ℚ).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_odrsuw_t_To : (odrsuw_t ℚ).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by decide +kernel
theorem Rf_eodpsuw_t_To' : (eodpsuw_t ℚ).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_eodpsuw_t_To : (eodpsuw_t ℚ).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by decide +kernel
theorem Rf_eodksuw_t_To' : (eodksuw_t ℚ).Rf Sg ag To' ε {1} .here = 1 := by decide +kernel
theorem Rf_eodksuw_t_To : (eodksuw_t ℚ).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 := by decide +kernel

end Examples.Fig9

open Examples.Fig9 in
/-- forward responsibility `2/3` before and `1` after turning the outsider's first node into an
ambiguity node violates (IOA) -/
theorem not_IOA_of_values (R : RF ℚ) (h1 : R.Rf Sg ag To' ε {1} .here = 1)
    (h2 : R.Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3) : ¬ R.IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  rw [h1, h2] at this
  norm_num at this

/-- a cap at `1` keeps the two values -/
theorem not_IOA_cap_of_values (R : RF ℚ) (h1 : R.Rf Examples.Fig9.Sg Examples.Fig9.ag
      Examples.Fig9.To' Examples.Fig9.ε {1} .here = 1)
    (h2 : R.Rf Examples.Fig9.Sg Examples.Fig9.ag Examples.Fig9.To Examples.Fig9.ε {1}
      (Examples.Fig9.ho.back IOA.bk .here) = 2/3) : ¬ R.cap.IOA := by
  refine not_IOA_of_values _ ?_ ?_
  · show min (R.Rf _ _ _ _ _ _) 1 = 1
    rw [h1]; norm_num
  · show min (R.Rf _ _ _ _ _ _) 1 = 2/3
    rw [h2]; norm_num

open Examples.Fig9 in
theorem odrsuw_not_IOA : ¬ (odrsuw (ownerInfos ℚ)).IOA := not_IOA_of_values _ Rf_odrsuw_To' Rf_odrsuw_To
open Examples.Fig9 in
theorem eodpsuw_not_IOA : ¬ (eodpsuw (ownerInfos ℚ)).IOA := not_IOA_of_values _ Rf_eodpsuw_To' Rf_eodpsuw_To
open Examples.Fig9 in
theorem eodksuw_not_IOA : ¬ (eodksuw (ownerInfos ℚ)).IOA := not_IOA_of_values _ Rf_eodksuw_To' Rf_eodksuw_To
open Examples.Fig9 in
theorem odrsuw_g_not_IOA : ¬ (odrsuw_g (ownerInfos ℚ)).IOA := not_IOA_of_values _ Rf_odrsuw_g_To' Rf_odrsuw_g_To
open Examples.Fig9 in
theorem odrsuw_i_not_IOA : ¬ (odrsuw_i ℚ).IOA := not_IOA_of_values _ Rf_odrsuw_i_To' Rf_odrsuw_i_To
open Examples.Fig9 in
theorem odrsuw_t_not_IOA : ¬ (odrsuw_t ℚ).IOA := not_IOA_of_values _ Rf_odrsuw_t_To' Rf_odrsuw_t_To
open Examples.Fig9 in
theorem eodpsuw_t_not_IOA : ¬ (eodpsuw_t ℚ).IOA := not_IOA_of_values _ Rf_eodpsuw_t_To' Rf_eodpsuw_t_To
open Examples.Fig9 in
theorem eodksuw_t_not_IOA : ¬ (eodksuw_t ℚ).IOA := not_IOA_of_values _ Rf_eodksuw_t_To' Rf_eodksuw_t_To
open Examples.Fig9 in
theorem odrsuw_tv_not_IOA : ¬ (odrsuw_tv ℚ).IOA := not_IOA_cap_of_values _ Rf_odrsuw_t_To' Rf_odrsuw_t_To
open Examples.Fig9 in
theorem eodpsuw_tv_not_IOA : ¬ (eodpsuw_tv ℚ).IOA := not_IOA_cap_of_values _ Rf_eodpsuw_t_To' Rf_eodpsuw_t_To
open Examples.Fig9 in
theorem eodksuw_tv_not_IOA : ¬ (eodksuw_tv ℚ).IOA := not_IOA_cap_of_values _ Rf_eodksuw_t_To' Rf_eodksuw_t_To

/-! ### (GSA), (GA), (GPA) for odrsuw, 6^c, 6^n -/

namespace Examples.GSAfail

theorem odrsuw_g_i : (odrsuw_g (ownerInfos ℚ)).Rb Sg ag T ε Gi o5 = 1 := by decide +kernel
theorem odrsuw_g_j : (odrsuw_g (ownerInfos ℚ)).Rb Sg ag T ε Gj o5 = 0 := by decide +kernel
theorem odrsuw_g_ij : (odrsuw_g (ownerInfos ℚ)).Rb Sg ag T ε (Gi ∪ Gj) o5 = 2 := by decide +kernel
theorem odrsuw_i_i : (odrsuw_i ℚ).Rb Sg ag T ε Gi o5 = 1 := by decide +kernel
theorem odrsuw_i_j : (odrsuw_i ℚ).Rb Sg ag T ε Gj o5 = 0 := by decide +kernel
theorem odrsuw_i_ij : (odrsuw_i ℚ).Rb Sg ag T ε (Gi ∪ Gj) o5 = 2 := by decide +kernel

end Examples.GSAfail

open Examples.GSAfail in
theorem odrsuw_not_GSA : ¬ (odrsuw (ownerInfos ℚ)).GSA := not_GSA_of_values _
  ((eodpsuw_eq_odrsuw_of_noChance Sg ag T wf (by decide) ε Gi o5).1.symm.trans eodpsuw_i)
  ((eodpsuw_eq_odrsuw_of_noChance Sg ag T wf (by decide) ε Gj o5).1.symm.trans eodpsuw_j)
  ((eodpsuw_eq_odrsuw_of_noChance Sg ag T wf (by decide) ε _ o5).1.symm.trans eodpsuw_ij)
open Examples.GSAfail in
theorem odrsuw_not_GA : ¬ (odrsuw (ownerInfos ℚ)).GA := not_GA_of_values _
  ((eodpsuw_eq_odrsuw_of_noChance Sg ag T wf (by decide) ε Gi o5).1.symm.trans eodpsuw_i)
  ((eodpsuw_eq_odrsuw_of_noChance Sg ag T wf (by decide) ε Gj o5).1.symm.trans eodpsuw_j)
  ((eodpsuw_eq_odrsuw_of_noChance Sg ag T wf (by decide) ε _ o5).1.symm.trans eodpsuw_ij)
open Examples.GSAfail in
theorem odrsuw_g_not_GSA : ¬ (odrsuw_g (ownerInfos ℚ)).GSA := not_GSA_of_values _ odrsuw_g_i odrsuw_g_j odrsuw_g_ij
open Examples.GSAfail in
theorem odrsuw_g_not_GA : ¬ (odrsuw_g (ownerInfos ℚ)).GA := not_GA_of_values _ odrsuw_g_i odrsuw_g_j odrsuw_g_ij
open Examples.GSAfail in
theorem odrsuw_i_not_GSA : ¬ (odrsuw_i ℚ).GSA := not_GSA_of_values _ odrsuw_i_i odrsuw_i_j odrsuw_i_ij
open Examples.GSAfail in
theorem odrsuw_i_not_GA : ¬ (odrsuw_i ℚ).GA := not_GA_of_values _ odrsuw_i_i odrsuw_i_j odrsuw_i_ij

theorem odrsuw_not_GPA : ¬ (odrsuw (ownerInfos ℚ)).GPA := Interior.not_GPA_of_UFR odrsuw_UFR
theorem odrsuw_g_not_GPA : ¬ (odrsuw_g (ownerInfos ℚ)).GPA := Interior.not_GPA_of_UFR odrsuw_g_UFR
theorem odrsuw_i_not_GPA : ¬ (odrsuw_i ℚ).GPA := Interior.not_GPA_of_UFR odrsuw_i_UFR

/-! ### (PContJ) -/

theorem eodpsuw_not_PContJ : ¬ (eodpsuw (ownerInfos ℚ)).PContJ := fun h =>
  eodpsuw_not_PContReach (RF.PContReach_of_PContJ _ h)
theorem eodpsuw_t_not_PContJ : ¬ (eodpsuw_t ℚ).PContJ := fun h => eodpsuw_t_not_PContReach (RF.PContReach_of_PContJ _ h)

end Responsibility
