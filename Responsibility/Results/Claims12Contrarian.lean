import Responsibility.Results.ClaimsHookQ

/-!
# The contrarian responder (X2)

`paper_v2/sec5_observed_choice.tex`: with the board, "against 'exploit if `j` stays, report if
`j` exploits' staying has shortfall `1`, and against 'stay if `j` exploits' so has exploiting".
In odrsuw's terms (`riskZ_odrsuw`, the per-scenario shortfall of an action at `j`'s node `jn`):
under `τA` (`k` exploits at `k1`, reports at `k2`) staying has shortfall `1`; under `τB` (`k`
stays at `k2`, reports at `k1`) exploiting has shortfall `1`.  The value `1` is the largest
possible.  Kernel computations at `q = 1/4` and `q = 1`.
-/

namespace Responsibility.Examples.Hook

/-- `j`'s node, after *weak* and the flaw -/
def jn (q : ℚ) : Path (TB q) := .cons (.dec 1) (.cons (.chn 1) .here)

/-- the engineer goes ahead with the weak check (it is an outsider here); `k` exploits if `j` stayed (`k1`), reports if `j` exploited (`k2`) -/
def τA : Profile SgB := fun y => match y with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨0, by decide⟩
/-- the engineer goes ahead; `k` reports if `j` stayed, stays if `j` exploited -/
def τB : Profile SgB := fun y => match y with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩

/-- shortfall of staying (`0`) under `τA`, of exploiting (`1`) under `τB` -/
theorem contrarian_q4 :
    rmax (TB (1/4)) (fun r => riskZ_odrsuw ownerInfo agB Gj ε (TB (1/4)) τA r (jn _) (.dec 0)) = 1 ∧
    rmax (TB (1/4)) (fun r => riskZ_odrsuw ownerInfo agB Gj ε (TB (1/4)) τB r (jn _) (.dec 1)) = 1 := by
  constructor <;> decide +kernel

theorem contrarian_q1 :
    rmax (TB 1) (fun r => riskZ_odrsuw ownerInfo agB Gj ε (TB 1) τA r (jn _) (.dec 0)) = 1 ∧
    rmax (TB 1) (fun r => riskZ_odrsuw ownerInfo agB Gj ε (TB 1) τB r (jn _) (.dec 1)) = 1 := by
  constructor <;> decide +kernel

/-- and the other way round each action is safe: under `τA` exploiting has shortfall `0`, under
`τB` staying has shortfall `0` (each scenario charges exactly one action) -/
theorem contrarian_other_q4 :
    rmax (TB (1/4)) (fun r => riskZ_odrsuw ownerInfo agB Gj ε (TB (1/4)) τA r (jn _) (.dec 1)) = 0 ∧
    rmax (TB (1/4)) (fun r => riskZ_odrsuw ownerInfo agB Gj ε (TB (1/4)) τB r (jn _) (.dec 0)) = 0 := by
  constructor <;> decide +kernel

end Responsibility.Examples.Hook
