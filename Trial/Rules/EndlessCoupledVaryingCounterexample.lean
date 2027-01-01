import Trial.Rules.EndlessSelfReferentialLevel
import Trial.Rules.EndlessVaryingPowerCounterexample

/-!
# The varying-power two-policy room written directly in long-term levels

This file only changes the representation of the two existing steady solutions: the policy and
counts are unchanged, and the long-term level family is obtained by the canonical `W = 2^(-ηL)`
construction.  Thus the counterexample is a counterexample for `Coupled`, not just for `Steady`.
-/

namespace SafeAgents.OpenHier.CoupledVaryingCounterexample

open Hierarchy Constrained
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.VaryingPowerCounterexample
open SafeAgents.OpenHier.EndlessRoomDifferent

/-- The first steady policy has a coupled long-term-level representation. -/
theorem first_coupled : ∃ L, Coupled data places (policy (64 / 65) (1 / 65)) counts L := by
  apply exists_coupled_of_steady (N := data) (F := places) staysIn
  · norm_num [data, metric, roomData]
  · exact first_steady

/-- The second steady policy has a coupled long-term-level representation. -/
theorem second_coupled : ∃ L, Coupled data places (policy (25 / 26) (1 / 26)) counts L := by
  apply exists_coupled_of_steady (N := data) (F := places) staysIn
  · norm_num [data, metric, roomData]
  · exact second_steady

/-- **Two distinct policies in the same concrete `Coupled` model.**  The counts are the same
forced counts in both solutions; only the policy and its long-term levels change. -/
theorem two_coupled_policies :
    ∃ p p' L L', Coupled data places p counts L ∧ Coupled data places p' counts L' ∧
      p home true ≠ p' home true := by
  obtain ⟨L, hL⟩ := first_coupled
  obtain ⟨L', hL'⟩ := second_coupled
  refine ⟨policy (64 / 65) (1 / 65), policy (25 / 26) (1 / 26), L, L', hL, hL', ?_⟩
  norm_num [policy]

end SafeAgents.OpenHier.CoupledVaryingCounterexample
