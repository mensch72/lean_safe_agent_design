import Responsibility.Results.RecallPAMt
import Responsibility.Results.Cap

/-!
# (PAMci) for the capped atom closures odrsuw.tv, eodpsuw.tv, PLW.tv

The cap `min(·, 1)` is monotone, so (PAMci) transfers from the atom closures
(`Results/RecallPAMt.lean`) by `RF.map_PAMci`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- **odrsuw.tv has (PAMci)** -/
theorem odrsuw_tv_PAMci : (odrsuw_tv ℚ).PAMci := (odrsuw_t ℚ).map_PAMci _ RF.cap_mono odrsuw_t_PAMci

/-- **eodpsuw.tv has (PAMci)** -/
theorem eodpsuw_tv_PAMci : (eodpsuw_tv K).PAMci := (eodpsuw_t K).map_PAMci _ RF.cap_mono eodpsuw_t_PAMci

/-- **PLW.tv has (PAMci)** -/
theorem eodksuw_tv_PAMci : (eodksuw_tv K).PAMci := (eodksuw_t K).map_PAMci _ RF.cap_mono eodksuw_t_PAMci

end Responsibility
