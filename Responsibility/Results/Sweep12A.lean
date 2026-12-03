import Responsibility.Results.Sweep12Fwd

/-!
# Sweep, round 3: instances of the forward and complete-information agreements

odrspuw.t (7h) and odrspuw.tm (7hi) inherit from odrsuw.t (7a) every forward-only axiom and every
axiom about groups with complete information; odrspuw (6h) inherits them from odrsuw (6).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open RF

theorem odrspuw_t_RfEq_odrsuw_t : (odrspuw_t K).RfEqWF (odrsuw_t K) := fun S ag T _ ε _ G p => odrspuw_t_Rf_eq_odrsuw_t S ag T ε G p
theorem odrspuw_tm_RfEq_odrsuw_t : (odrspuw_tm K).RfEqWF (odrsuw_t K) := fun _ _ _ hT _ _ _ _ => odrspuw_tm_Rf_eq hT
theorem odrspuw_RfEq_odrsuw : (odrspuw (ownerInfos K)).RfEqWF (odrsuw (ownerInfos K)) := fun _ _ _ _ _ _ _ _ => rfl

theorem odrspuw_t_RbEqCI_odrsuw_t : (odrspuw_t K).RbEqCI (odrsuw_t K) :=
  fun S ag T hT ε _ G hc p => odrspuw_t_Rb_eq_odrsuw_t_of_complete S ag T ε G p hT hc
theorem odrspuw_tm_RbEqCI_odrsuw_t : (odrspuw_tm K).RbEqCI (odrsuw_t K) :=
  fun _ _ _ hT _ _ _ hc _ => odrspuw_tm_Rb_eq_odrsuw_t_of_complete hT hc
theorem odrspuw_RbEqCI_odrsuw : (odrspuw (ownerInfos K)).RbEqCI (odrsuw (ownerInfos K)) :=
  fun _ ag _ hT ε _ G hc p => Rb_odrspuw_eq_Rb_odrsuw_of_complete ag G ε hT hc p

/-! ### odrspuw.t -/

theorem odrspuw_t_AMF : (odrspuw_t K).AMF := AMF_of_RfEq odrspuw_t_RfEq_odrsuw_t odrsuw_t_AMF
theorem odrspuw_t_CAM : (odrspuw_t K).CAM := CAM_of_RfEq odrspuw_t_RfEq_odrsuw_t odrsuw_t_CAM
theorem odrspuw_t_FIU : (odrspuw_t K).FIU := FIU_of_RfEq odrspuw_t_RfEq_odrsuw_t odrsuw_t_FIU
theorem odrspuw_t_not_FCS : ¬ (odrspuw_t ℚ).FCS := fun h => odrsuw_t_not_FCS ((FCS_iff_of_RfEq odrspuw_t_RfEq_odrsuw_t).1 h)
theorem odrspuw_t_not_Loc : ¬ (odrspuw_t ℚ).Loc := fun h => odrsuw_t_not_Loc ((Loc_iff_of_RfEq odrspuw_t_RfEq_odrsuw_t).1 h)
theorem odrspuw_t_LocPos : (odrspuw_t K).LocPos := LocPos_of_RfEq odrspuw_t_RfEq_odrsuw_t odrsuw_t_LocPos
theorem odrspuw_t_CALb : (odrspuw_t K).CALb := CALb_of_RbEqCI odrspuw_t_RbEqCI_odrsuw_t odrsuw_t_CALb
theorem odrspuw_rfNotMem : (odrspuw (ownerInfos K)).RfNotMem :=
  fun _ ag _ ε _ G p h => Rf_odrsuw_eq_zero_of_not_mem ownerInfo ag G ε p h
theorem odrspuw_t_MBF : (odrspuw_t K).MBF :=
  RF.atomClosure_MBF _ odrspuw_tame odrspuw_rfNotMem odrspuw_MBF
theorem odrspuw_t_BIL : (odrspuw_t K).BIL := RF.atomClosure_BIL _ (odrspuw_BIL _)
theorem odrspuw_t_ICPs : (odrspuw_t K).ICPs := RF.atomClosure_ICPs _ odrspuw_ICPs
theorem odrspuw_t_INA : (odrspuw_t K).INA := RF.atomClosure_INA _ odrspuw_INA
theorem odrspuw_t_INP : (odrspuw_t K).INP := RF.atomClosure_INP _ odrspuw_INP
theorem odrspuw_t_ISTout : (odrspuw_t K).ISTout := RF.atomClosure_ISTout _ (RF.IST_ISTout _ odrspuw_IST)
theorem odrspuw_t_IATchn : (odrspuw_t K).IATchn := RF.atomClosure_IATchn _ odrspuw_IATchn
theorem odrspuw_t_IAT : (odrspuw_t K).IAT := ⟨odrspuw_t_IATchn, odrspuw_t_IATdec⟩
theorem odrspuw_t_IZP1' : (odrspuw_t K).IZP1' := RF.atomClosure_IZP1' _ odrspuw_occOnly odrspuw_IZP'

/-! ### odrspuw.tm -/

theorem odrspuw_tm_AMF : (odrspuw_tm K).AMF := AMF_of_RfEq odrspuw_tm_RfEq_odrsuw_t odrsuw_t_AMF
theorem odrspuw_tm_CAM : (odrspuw_tm K).CAM := CAM_of_RfEq odrspuw_tm_RfEq_odrsuw_t odrsuw_t_CAM
theorem odrspuw_tm_FIU : (odrspuw_tm K).FIU := FIU_of_RfEq odrspuw_tm_RfEq_odrsuw_t odrsuw_t_FIU
theorem odrspuw_tm_not_FCS : ¬ (odrspuw_tm ℚ).FCS := fun h => odrsuw_t_not_FCS ((FCS_iff_of_RfEq odrspuw_tm_RfEq_odrsuw_t).1 h)
theorem odrspuw_tm_not_Loc : ¬ (odrspuw_tm ℚ).Loc := fun h => odrsuw_t_not_Loc ((Loc_iff_of_RfEq odrspuw_tm_RfEq_odrsuw_t).1 h)
theorem odrspuw_tm_LocPos : (odrspuw_tm K).LocPos := LocPos_of_RfEq odrspuw_tm_RfEq_odrsuw_t odrsuw_t_LocPos
theorem odrspuw_tm_CALb : (odrspuw_tm K).CALb := CALb_of_RbEqCI odrspuw_tm_RbEqCI_odrsuw_t odrsuw_t_CALb
/-- (MBF): the forward value is odrspuw.t's, which is bounded by odrspuw.t's backward value at
an outcome of a plan, and odrspuw.tm lies above odrspuw.t -/
theorem odrspuw_tm_MBF : (odrspuw_tm K).MBF := fun S ag T hT ε _ G p hp => by
  obtain ⟨σ, q, hq, hf, hle⟩ := odrspuw_t_MBF S ag T hT ε G p hp
  refine ⟨σ, q, hq, hf, ?_⟩
  rw [odrspuw_tm_Rf_eq hT, ← odrspuw_t_Rf_eq_odrsuw_t]
  exact hle.trans (odrspuw_t_le_odrspuw_tm S ag T ε G (p.append q)).1

/-! ### odrspuw -/

theorem odrspuw_not_Loc : ¬ (odrspuw (ownerInfos ℚ)).Loc := fun h =>
  odrsuw_not_Loc ((Loc_iff_of_RfEq odrspuw_RfEq_odrsuw).1 h)
theorem odrspuw_CALb : (odrspuw (ownerInfos K)).CALb := CALb_of_RbEqCI odrspuw_RbEqCI_odrsuw odrsuw_CALb

end Responsibility
