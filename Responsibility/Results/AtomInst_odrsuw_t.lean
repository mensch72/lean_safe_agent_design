import Responsibility.Results.WeightedInv

/-!
# odrsuw.t: (ICPs), (INA), (INP), (BIL), (MBF)

One-line instances of the generic transfers `RF.atomClosure_ICPs`, … (`Results/WeightedInv.lean`)
for odrsuw.t (`odrsuw_t`, the atom closure of odrsuw = `odrsuw ownerInfos`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem odrsuw_t_ICPs : (odrsuw_t K).ICPs := RF.atomClosure_ICPs _ odrsuw_ICPs
theorem odrsuw_t_INA : (odrsuw_t K).INA := RF.atomClosure_INA _ odrsuw_INA
theorem odrsuw_t_INP : (odrsuw_t K).INP := RF.atomClosure_INP _ odrsuw_INP
theorem odrsuw_t_BIL : (odrsuw_t K).BIL := RF.atomClosure_BIL _ (odrsuw_BIL _)
theorem odrsuw_t_MBF : (odrsuw_t K).MBF :=
  RF.atomClosure_MBF _ (odrsuw_tame _) (odrsuw_rfNotMem _) (odrsuw_MBF _)

end Responsibility
