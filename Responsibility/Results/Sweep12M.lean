import Responsibility.Results.Sweep12Cl
import Responsibility.Results.Sweep12D

/-!
# Sweep, round 3: (Loc) for 3^c, (OPR) for variant 5 and 5^c

Variant 3's forward value (the influence) is local at a complete-information decision node for
every group, members or not (`influence_loc` does not use membership), so the closure keeps it.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem odquws_g_Loc : (odquws (ownerInfos K)).closure.Loc := fun _ ag _ hT ε _ G _ _ hp _ hc =>
  RF.closure_Rf_eq_closure_Rf (odquws (ownerInfos K)) ag ag G ε ε fun H _ => influence_loc ag H ε hT hp hc

open Examples in
/-- **variant 5 satisfies (OPR)**: (CALb⁰) gives the backward half; the forward value at the root
is the larger root risk `max(p, q) − min(p, q)` -/
theorem odqsuw_OPR : (odqsuw (ownerInfos ℚ)).OPR := by
  refine RF.OPR_of_CALb0_fwd _ odqsuw_CALb0 fun p q _ _ _ _ => ?_
  show Rf_odqsuw ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.T p q) .here = _
  unfold Rf_odqsuw stepMax
  exact MinProb.terms_eq p q _ fun a =>
    rhoDec_root_lot (S := MinProb.Sg) (y := 0) (child := MinProb.C p q) _ _ _ MinProb.hG
      (MinProb.isLottery_child p q) a

theorem odqsuw_g_OPR : (odqsuw (ownerInfos ℚ)).closure.OPR := (RF.closure_OPR_iff _ (odqsuw_tame _)).2 odqsuw_OPR

end Responsibility
