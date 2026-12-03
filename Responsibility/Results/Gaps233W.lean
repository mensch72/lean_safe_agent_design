import Responsibility.Results.Gaps233V
import Responsibility.Results.INDclosure

/-!
# Round 4 (agent C): odrspuw.tm (7hi) fails (GSA)

On `Examples.GSA_odrspuw`, odrspuw.tm lies between odrspuw.t (pair `1`) and odrsuw.t (`1/2` for `i`,
`0` for `j`): `odrspuw_t ≤ odrspuw_tm ≤ odrsuw_t`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.GSA_odrspuw

theorem a_i : (odrsuw_t ℚ).Rb Sg ag T ε {0} o = 1 / 2 := by decide +kernel
theorem a_j : (odrsuw_t ℚ).Rb Sg ag T ε {1} o = 0 := by decide +kernel

end Examples.GSA_odrspuw

open Examples.GSA_odrspuw in
/-- **odrspuw.tm (7hi) fails (GSA)** -/
theorem odrspuw_tm_not_GSA : ¬ (odrspuw_tm ℚ).GSA := by
  intro h
  have h1 := (h Sg ag T wf ε {0} {1} o).1
  have e1 := (odrspuw_t_le_odrspuw_tm Sg ag T ε ({0} ∪ {1}) o).1
  have e2 := (odrspuw_tm_le_odrsuw_t Sg ag T wf ε {0} o).1
  have e3 := (odrspuw_tm_le_odrsuw_t Sg ag T wf ε {1} o).1
  rw [w_ij] at e1
  rw [a_i] at e2
  rw [a_j] at e3
  linarith

end Responsibility
