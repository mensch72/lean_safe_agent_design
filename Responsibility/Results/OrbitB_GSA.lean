import Responsibility.Results.OrbitB_K
import Responsibility.Results.WeightedFail

/-!
# Variant 10 fails (GSA) (agent B, round 4)

The chance-free witness `Examples.GSAfail` of `Results/WeightedFail.lean`, doubled below a fair
coin (`GSA2.TT`), so that every label of `i` and of `j` occurs twice: no complete-information node
of either agent, so the orbit stays below variant 8 (`odrsuw_h_Rb_le_odrsuw_i`).  Variant 8 gives `{i}` the
value `1`, `{j}` (one information set) gets variant 6's `0`, and the pair gets at least variant 6's
`2`: `odrsuw_h_not_GSA`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB
namespace GSA2
open Examples.GSAfail

def TT : GTree Sg (Fin 12) ℚ := .chance (.fin 1) ![1/2, 1/2] ![T, T]
def p5 : Path TT := .cons (.chn 0) o5

theorem wfTT : TT.WF := by decide +kernel
theorem ambTT : TT.ambLe1 = true := by decide
theorem kci : KC ag Gi TT := by unfold KC; decide +kernel
theorem kcj : KC ag Gj TT := by unfold KC; decide +kernel
theorem cardj : (labelsOf ag Gj).card ≤ 1 := by decide

theorem odrsuw_i_i : (odrsuw_i ℚ).Rb Sg ag TT ε Gi p5 = 1 := by decide +kernel
theorem Rb_odrsuw_j : (odrsuw (ownerInfos ℚ)).Rb Sg ag TT ε Gj p5 = 0 := by decide +kernel
theorem Rb_odrsuw_ij : (odrsuw (ownerInfos ℚ)).Rb Sg ag TT ε (Gi ∪ Gj) p5 = 2 := by decide +kernel

end GSA2

open GSA2 Examples.GSAfail in
theorem odrsuw_h_not_GSA : ¬ (odrsuw_h ℚ).GSA := fun h => by
  have hs := (h Sg ag TT wfTT ε Gi Gj p5).1
  have hi := (odrsuw_h_Rb_le_odrsuw_i Sg ag TT ε Gi wfTT ambTT kci p5).trans (le_of_eq odrsuw_i_i)
  have hj := (odrsuw_h_Rb_eq_odrsuw_of_card Sg ag TT ε Gj wfTT ambTT kcj cardj p5).trans Rb_odrsuw_j
  have hij := le_of_eq_of_le Rb_odrsuw_ij.symm (odrsuw_below_odrsuw_h (Config.mk Sg ag TT ε (Gi ∪ Gj) p5 false))
  change (2 : ℚ) ≤ (odrsuw_h ℚ).Rb Sg ag TT ε (Gi ∪ Gj) p5 at hij
  linarith

end OrbitB
end Responsibility
