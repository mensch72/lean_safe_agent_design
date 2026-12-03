import Responsibility.Results.Sweep12I
import Responsibility.Results.B6nrv

/-!
# Sweep, round 3: invariance axioms for odrsuw.xky (7zq)

odrsuw.xky is `odrsuw.z.supB (evPos.gate (odrsuw.z.supB evInd))`, `odrsuw.z` the atom maximum of
`odrsuw.gate odrsuw`.  For (ICPs), (INA), (IATchn) and (Reindex) every building block is
invariant: variant 6 by the existing theorems, the gate by the outcome correspondence of the
rewrite (`followSpec`), the atom maximum by `Results/Sweep12C.lean`, and the event indicators
because the back map keeps outcomes and the positivity of the path probability
(`bk_outcome?`, `bk_posProb`).  With (IATdec) (`odrsuw_xky_IATdec`) this gives (IAT).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

/-! ### Outcomes and positive path probability along the back maps -/

theorem ICP.bk_outcome? {t t' : GTree S O K} (l : ICP t t') (q' : Path t') :
    (ICP.bk l q').outcome? = q'.outcome? := by
  cases l; cases q' with
  | here => rfl
  | cons s q => cases s with | amb j => cases j <;> rfl

theorem ICP.bk_posProb {t t' : GTree S O K} (l : ICP t t') (q' : Path t') :
    (ICP.bk l q').posProb = q'.posProb := by
  cases l; cases q' with
  | here => rfl
  | cons s q => cases s with | amb j => cases j <;> rfl

theorem INA.bk_outcome? {t t' : GTree S O K} (l : INA t t') (q' : Path t') :
    (INA.bk l q').outcome? = q'.outcome? := by
  cases l; cases q' with
  | here => rfl
  | cons s q => cases s with | amb j => cases j <;> rfl

theorem INA.bk_posProb {t t' : GTree S O K} (l : INA t t') (q' : Path t') :
    (INA.bk l q').posProb = q'.posProb := by
  cases l; cases q' with
  | here => rfl
  | cons s q => cases s with | amb j => cases j <;> rfl

theorem Reindex.bk_outcome? {t t' : GTree S O K} (l : Reindex t t') (q' : Path t') :
    (Reindex.bk l q').outcome? = q'.outcome? := by
  cases l with
  | amb => cases q' with
    | here => rfl
    | cons s q => cases s; rfl
  | chn => cases q' with
    | here => rfl
    | cons s q => cases s; rfl

theorem Reindex.bk_posProb {t t' : GTree S O K} (l : Reindex t t') (q' : Path t') :
    (Reindex.bk l q').posProb = q'.posProb := by
  cases l with
  | amb => cases q' with
    | here => rfl
    | cons s q => cases s; rfl
  | chn => cases q' with
    | here => rfl
    | cons s q => cases s; rfl

theorem IATchn.bk_outcome? {t t' : GTree S O K} (l : IATchn t t') (q' : Path t') :
    (IATchn.bk l q').outcome? = q'.outcome? := by
  cases l; cases q' with
  | here => rfl
  | cons s q =>
    cases s with
    | amb k =>
      cases q with
      | here => rfl
      | cons s q => cases s with | chn j => cases j <;> rfl

theorem IATchn.bk_posProb {t t' : GTree S O K} (l : IATchn t t') (q' : Path t') :
    (IATchn.bk l q').posProb = q'.posProb := by
  cases l; cases q' with
  | here => rfl
  | cons s q =>
    cases s with
    | amb k =>
      cases q with
      | here => rfl
      | cons s q => cases s with | chn j => cases j <;> rfl

namespace RF

/-! ### The building blocks -/

theorem evInd_ICPs : (evInd K).ICPs := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back ICP.bk (fun l q' => ICP.bk_outcome? l q') ε h q).symm rfl rfl

theorem evPos_ICPs : (evPos K).ICPs := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr (Ctx.inEvent_back ICP.bk (fun l q' => ICP.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb ICP.bk (fun l q' => ICP.bk_posProb l q') h q])) rfl rfl

theorem evInd_INA : (evInd K).INA := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back INA.bk (fun l q' => INA.bk_outcome? l q') ε h q).symm rfl rfl

theorem evPos_INA : (evPos K).INA := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr (Ctx.inEvent_back INA.bk (fun l q' => INA.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb INA.bk (fun l q' => INA.bk_posProb l q') h q])) rfl rfl

theorem evInd_Reindex : (evInd K).Reindex := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back Reindex.bk (fun l q' => Reindex.bk_outcome? l q') ε h q).symm
    rfl rfl

theorem evPos_Reindex : (evPos K).Reindex := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr
    (Ctx.inEvent_back Reindex.bk (fun l q' => Reindex.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb Reindex.bk (fun l q' => Reindex.bk_posProb l q') h q])) rfl rfl

theorem evInd_IATchn : (evInd K).IATchn := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back IATchn.bk (fun l q' => IATchn.bk_outcome? l q') ε h q).symm
    rfl rfl

theorem evPos_IATchn : (evPos K).IATchn := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr
    (Ctx.inEvent_back IATchn.bk (fun l q' => IATchn.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb IATchn.bk (fun l q' => IATchn.bk_posProb l q') h q])) rfl rfl

theorem gate_ICPs {R C : RF K} (hR : R.ICPs) (hC : C.ICPs) : (R.gate C).ICPs :=
  gate_InvariantUnder _ _ _ hR hC fun _ ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (ICP.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem gate_INA {R C : RF K} (hR : R.INA) (hC : C.INA) : (R.gate C).INA :=
  gate_InvariantUnder _ _ _ hR hC fun _ ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (INA.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem gate_Reindex {R C : RF K} (hR : R.Reindex) (hC : C.Reindex) : (R.gate C).Reindex :=
  gate_InvariantUnder _ _ _ hR hC fun _ ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (Reindex.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem gate_IATchn {R C : RF K} (hR : R.IATchn) (hC : C.IATchn) : (R.gate C).IATchn :=
  gate_InvariantUnder _ _ _ hR hC fun _ ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (IATchn.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem supB_ICPs {R R' : RF K} (hR : R.ICPs) (hR' : R'.ICPs) : (R.supB R').ICPs :=
  supB_InvariantUnder _ _ _ hR hR'
theorem supB_INA {R R' : RF K} (hR : R.INA) (hR' : R'.INA) : (R.supB R').INA :=
  supB_InvariantUnder _ _ _ hR hR'
theorem supB_Reindex {R R' : RF K} (hR : R.Reindex) (hR' : R'.Reindex) : (R.supB R').Reindex :=
  supB_InvariantUnder _ _ _ hR hR'
theorem supB_IATchn {R R' : RF K} (hR : R.IATchn) (hR' : R'.IATchn) : (R.supB R').IATchn :=
  supB_InvariantUnder _ _ _ hR hR'

end RF

/-! ### odrsuw.z and odrsuw.xky -/

theorem odrsuw_xk_ICPs : (odrsuw_xk K).ICPs := RF.atomMax_ICPs _ (RF.gate_ICPs odrsuw_ICPs odrsuw_ICPs)
theorem odrsuw_xk_INA : (odrsuw_xk K).INA := RF.atomMax_INA _ (RF.gate_INA odrsuw_INA odrsuw_INA)
theorem odrsuw_xk_Reindex : (odrsuw_xk K).Reindex := RF.atomMax_Reindex _ (RF.gate_Reindex odrsuw_Reindex odrsuw_Reindex)
theorem odrsuw_xk_IATchn : (odrsuw_xk K).IATchn := RF.atomMax_IATchn _ (RF.gate_IATchn odrsuw_IATchn odrsuw_IATchn)

theorem odrsuw_xky_ICPs : (odrsuw_xky K).ICPs :=
  RF.supB_ICPs odrsuw_xk_ICPs (RF.gate_ICPs RF.evPos_ICPs (RF.supB_ICPs odrsuw_xk_ICPs RF.evInd_ICPs))
theorem odrsuw_xky_INA : (odrsuw_xky K).INA :=
  RF.supB_INA odrsuw_xk_INA (RF.gate_INA RF.evPos_INA (RF.supB_INA odrsuw_xk_INA RF.evInd_INA))
theorem odrsuw_xky_Reindex : (odrsuw_xky K).Reindex :=
  RF.supB_Reindex odrsuw_xk_Reindex
    (RF.gate_Reindex RF.evPos_Reindex (RF.supB_Reindex odrsuw_xk_Reindex RF.evInd_Reindex))
theorem odrsuw_xky_IATchn : (odrsuw_xky K).IATchn :=
  RF.supB_IATchn odrsuw_xk_IATchn (RF.gate_IATchn RF.evPos_IATchn (RF.supB_IATchn odrsuw_xk_IATchn RF.evInd_IATchn))
theorem odrsuw_xky_IAT : (odrsuw_xky K).IAT := ⟨odrsuw_xky_IATchn, odrsuw_xky_IATdec⟩

end Responsibility
