import Responsibility.Results.Sweep12Fwd
import Responsibility.Results.B6nrv
import Responsibility.Results.WeightedInv
import Responsibility.Results.ICT
import Responsibility.Results.PastWeightedAMF
import Responsibility.Results.NoPContAMF

/-!
# Sweep, round 3: invariance axioms for the atom maximum odrsuw.ck (7mn)

The atom maximum `RF.atomMax` keeps every invariance axiom whose rewrite keeps the atoms
(`RF.atomMax_InvariantUnder`), as the atom closure does: (ICPs), (INA), (INP), (IATchn), (ISTout),
(Reindex).  odrsuw.ck is the atom maximum of the (NUR)-corrected variant 6, which inherits (ICPs),
(INA), (INP), (IATchn), (IST) from variant 6 (`Results/NURtransfer.lean`).  (BIL) passes as
well.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

variable (R : RF K)

theorem atomMax_ICPs (hR : R.ICPs) : R.atomMax.ICPs :=
  R.atomMax_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => ICP.nestKeep l.2.2)) hR

theorem atomMax_INA (hR : R.INA) : R.atomMax.INA :=
  R.atomMax_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => INA.nestKeep l.2.2)) hR

theorem atomMax_INP (hR : R.INP) : R.atomMax.INP :=
  R.atomMax_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => INP.nestKeep l.2.2)) hR

theorem atomMax_Reindex (hR : R.Reindex) : R.atomMax.Reindex :=
  R.atomMax_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => Reindex.nestKeep l.2.2)) hR

theorem atomMax_IATchn (hR : R.IATchn) : R.atomMax.IATchn :=
  R.atomMax_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => IATchn.nestKeep l.2.2)) hR

theorem atomMax_ISTout (hR : R.ISTout) : R.atomMax.ISTout :=
  R.atomMax_InvariantUnder
    (fun _ _ _ _ ag _ _ _ _ M hM hc l hl y hy =>
      ⟨(hc l hl y hy).1, fun hm => (hc l hl y hy).2 (mem_labelsOf.1 (hM ((agFict_mem_iff ag M y).1 hm)))⟩)
    (fun _ _ _ _ _ _ _ _ h hc => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l hl => IST.nestKeep l.2.2 fun y hy => (hc l hl y hy).2)) hR

theorem atomMax_BIL (hR : R.BIL) : R.atomMax.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  exact Finset.sup'_congr ⟨∅, empty_mem_atomFam⟩ rfl fun M _ => hR S (agFict ag M) T hT ε {none} p q hp hq hpq

theorem atomMax_AMFn (hR : R.AMF) : R.atomMax.AMFn := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q hq
  have hA : atomSets ag T' G = atomSets ag T G := by
    unfold atomSets
    refine Finset.filter_congr fun M _ => ?_
    constructor
    · intro h pr hpr he
      exact h pr ((hc pr he).1 hpr) he
    · intro h pr hpr he
      exact h pr ((hc pr he).2 hpr) he
  have hF : atomFam ag T' G = atomFam ag T G := atomFam_congr rfl hA
  refine R.atomMax_Rf_le ag T' ε fun M hM => ?_
  exact (hR S (agFict ag M) hT hT' d ε {none} q hq).trans (R.le_atomMax_Rf ag T ε (hF ▸ hM) _)

theorem atomMax_AMFfn (hR : R.AMFf) : R.atomMax.AMFfn := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q y hy hl
  have hA : atomSets ag T' G = atomSets ag T G := by
    unfold atomSets
    refine Finset.filter_congr fun M _ => ?_
    constructor
    · intro h pr hpr he
      exact h pr ((hc pr he).1 hpr) he
    · intro h pr hpr he
      exact h pr ((hc pr he).2 hpr) he
  have hF : atomFam ag T' G = atomFam ag T G := atomFam_congr rfl hA
  refine R.atomMax_Rf_le ag T' ε fun M hM => ?_
  exact (hR S (agFict ag M) hT hT' d ε {none} q y hy hl).trans (R.le_atomMax_Rf ag T ε (hF ▸ hM) _)

theorem nurCorrect_BIL' (hR : R.BIL) : R.nurCorrect.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  show max _ 0 = max _ 0
  rw [hR S ag T hT ε G p q hp hq hpq]

end RF

theorem odrsuw_c_AMF : (odrsuw_c (K := K)).AMF := fun S ag _ _ hT hT' d ε _ G q hq => odrsuw_AMF S ag hT hT' d ε G q hq
theorem odrsuw_ck_AMFn : (odrsuw_ck (K := K)).AMFn := RF.atomMax_AMFn _ odrsuw_c_AMF
theorem odrsuw_ck_AMFfn : (odrsuw_ck (K := K)).AMFfn := RF.atomMax_AMFfn _ (RF.AMFf_of_AMF _ odrsuw_c_AMF)
theorem odrsuw_ck_BIL : (odrsuw_ck (K := K)).BIL := RF.atomMax_BIL _ (RF.nurCorrect_BIL' _ (odrsuw_BIL _))

theorem odrsuw_ck_ICPs : (odrsuw_ck (K := K)).ICPs := RF.atomMax_ICPs _ (RF.nurCorrect_ICPs _ odrsuw_ICPs)
theorem odrsuw_ck_INA : (odrsuw_ck (K := K)).INA := RF.atomMax_INA _ (RF.nurCorrect_INA _ odrsuw_INA)
theorem odrsuw_ck_INP : (odrsuw_ck (K := K)).INP := RF.atomMax_INP _ (RF.nurCorrect_INP _ odrsuw_INP)
theorem odrsuw_ck_IATchn : (odrsuw_ck (K := K)).IATchn := RF.atomMax_IATchn _ (RF.nurCorrect_IATchn _ odrsuw_IATchn)
theorem odrsuw_ck_IAT : (odrsuw_ck (K := K)).IAT := ⟨odrsuw_ck_IATchn, RF.atomMax_IATdec _ (RF.nurCorrect_IATdec _ odrsuw_IATdec)⟩
theorem odrsuw_ck_ISTout : (odrsuw_ck (K := K)).ISTout :=
  RF.atomMax_ISTout _ (RF.IST_ISTout _ (RF.nurCorrect_IST _ odrsuw_IST))


/-- (FIU): every fictitious agent's forward value is variant 6's, the same at positions with one
label (`Rf_odrsuw_ownerInfo_congr`) -/
theorem odrsuw_ck_FIU : (odrsuw_ck (K := K)).FIU := by
  intro I O _ S ag T _ ε _ i y p q hp hq _
  exact Finset.sup'_congr ⟨∅, empty_mem_atomFam⟩ rfl fun M _ =>
    Rf_odrsuw_ownerInfo_congr (agFict ag M) {none} ε hp hq

/-! ### odrsuw.xky has odrsuw.ck's forward responsibility -/

theorem odrsuw_xky_RfEq_odrsuw_ck : (odrsuw_xky K).RfEqWF (odrsuw_ck (K := K)) := fun _ _ _ _ _ _ _ _ => rfl
theorem odrsuw_xky_FIU : (odrsuw_xky K).FIU := RF.FIU_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_FIU
theorem odrsuw_xky_AMFn : (odrsuw_xky K).AMFn := RF.AMFn_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_AMFn
theorem odrsuw_xky_AMFfn : (odrsuw_xky K).AMFfn := RF.AMFfn_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_AMFfn

end Responsibility
