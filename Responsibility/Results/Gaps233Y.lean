import Responsibility.Results.B6nrv
import Responsibility.Results.NSR_odrsuw

/-!
# Round 4 (agent C): odrsuw.ck (7mn) fails (MBF)

In `Examples.ClimateAgent` (`j` chooses, `i` chooses without seeing it, harm iff the two choices
differ) the correction of `odrsuw_ck` removes all backward responsibility of `{i}`, while its
forward responsibility at `i`'s first node is `1`.  The prototype's p✗ is confirmed.
-/

namespace Responsibility

open Examples.ClimateAgent

/-- `i`'s node after `j`'s first choice -/
def Examples.ClimateAgent.pi1 : Path (T (K := ℚ)) := .cons (.dec 0) .here

theorem odrsuw_ck_climate_Rf : (odrsuw_ck (K := ℚ)).Rf Sg ag T ε Gi pi1 = 1 := by decide +kernel

theorem odrsuw_ck_climate_void : ∀ q : Path pi1.subtree, (odrsuw_ck (K := ℚ)).Rb Sg ag T ε Gi (pi1.append q) = 0 :=
  Path.forall_of_all (by decide +kernel)

/-- **odrsuw.ck (7mn) fails (MBF)** -/
theorem odrsuw_ck_not_MBF : ¬ (odrsuw_ck (K := ℚ)).MBF := by
  intro h
  obtain ⟨σ, q, -, -, hle⟩ := h Sg ag T wf ε Gi pi1 (by decide)
  rw [odrsuw_ck_climate_Rf, odrsuw_ck_climate_void q] at hle
  norm_num at hle

end Responsibility
