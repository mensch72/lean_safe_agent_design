import Responsibility.Results.PAMweighted
import Responsibility.Results.GapsBPAM

/-!
# `RF.PAMn` and its restatement `RF.PAMn'` agree

`Results/GapsBPAM.lean` restates (PAMn) as `RF.PAMn'` (same body, with the renaming
`RF.pamRen` written out) so that it does not import `Results/PAMweighted.lean`.  With both in
scope the two are the same proposition (`RF.PAMn_iff_PAMn'`), and the cap failures are stated
for `RF.PAMn`: `odrsuw_tv_not_PAMn`, `eodpsuw_tv_not_PAMn`, `eodksuw_tv_not_PAMn`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem RF.PAMn_iff_PAMn' (R : RF K) : R.PAMn ↔ R.PAMn' := Iff.rfl

/-- **odrsuw.tv violates (PAMn)** -/
theorem odrsuw_tv_not_PAMn : ¬ (odrsuw_tv ℚ).PAMn := fun h => odrsuw_tv_not_PAMn' ((RF.PAMn_iff_PAMn' _).1 h)

/-- **eodpsuw.tv violates (PAMn)** -/
theorem eodpsuw_tv_not_PAMn : ¬ (eodpsuw_tv ℚ).PAMn := fun h => eodpsuw_tv_not_PAMn' ((RF.PAMn_iff_PAMn' _).1 h)

/-- **PLW.tv violates (PAMn)** -/
theorem eodksuw_tv_not_PAMn : ¬ (eodksuw_tv ℚ).PAMn := fun h => eodksuw_tv_not_PAMn' ((RF.PAMn_iff_PAMn' _).1 h)

end Responsibility
