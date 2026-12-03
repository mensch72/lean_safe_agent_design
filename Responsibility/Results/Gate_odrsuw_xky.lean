import Responsibility.Results.Sweep12P
import Responsibility.Results.Sweep12C
import Responsibility.Results.WeightedInv

/-!
# odrsuw.xky (7zq): (INP), (ISTout), (ISTna)

odrsuw.xky is `odrsuw.z.supB (evPos.gate (odrsuw.z.supB evInd))` (`Results/B6nrv.lean`).  For
(ICPs), (INA), (Reindex), (IATchn) every block is invariant (`Results/Sweep12P.lean`); for (INP)
and (IST) the event indicator `evPos` (harmful outcome reached with positive probability) needs
well-formedness: merging nested chance nodes multiplies probabilities, and `0 < a * b` iff
`0 < a` and `0 < b` only for `a, b ≥ 0`; eliminating a chance node with one successor drops a
factor that is `1` only in a well-formed tree.  `Ctx.back_posProb_wf` threads well-formedness
of the old tree through the derivation, `INP.bk_posProb_wf`, `IST.bk_posProb_wf` are the local
steps.  Then `odrsuw_xky_INP`, `odrsuw_xky_ISTout` and hence `odrsuw_xky_ISTna`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S S' : Sig} {O : Type}

section posprobwf
variable {φ : SigHom S S'} {L : GTree S O ℚ → GTree S' O ℚ → Type}
  (bk : ∀ {t : GTree S O ℚ} {t' : GTree S' O ℚ}, L t t' → Path t' → Path t)
  (hloc : ∀ {t : GTree S O ℚ} {t' : GTree S' O ℚ} (l : L t t'), t.WF → ∀ q' : Path t',
    (bk l q').posProb = q'.posProb)
include hloc

theorem Ctx.back_posProb_wf :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (h : Ctx φ L T T'), T.WF → ∀ (q' : Path T'),
      (h.back bk q').posProb = q'.posProb
  | _, _, .outcome _, _, .here => rfl
  | _, _, .here l, hT, q' => hloc l hT q'
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision _ hc, hT, .cons (.dec b) q' =>
      Ctx.back_posProb_wf (hc b) (hT.decision _) q'
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ hc, hT, .cons (.amb i) q' =>
      Ctx.back_posProb_wf (hc i) (hT.ambiguity i) q'
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ _ hc, hT, .cons (.chn i) q' => by
      exact congrArg (fun x => decide _ && x) (Ctx.back_posProb_wf (hc i) (hT.chance.2.2 i) q')

end posprobwf

theorem INP.bk_outcome? {t t' : GTree S O K} (l : INP t t') (q' : Path t') :
    (INP.bk l q').outcome? = q'.outcome? := by
  cases l; cases q' with
  | here => rfl
  | cons s q => cases s with | chn j => cases j <;> rfl

theorem INP.bk_posProb_wf {t t' : GTree S O ℚ} (l : INP t t') (ht : t.WF) (q' : Path t') :
    (INP.bk l q').posProb = q'.posProb := by
  cases l with
  | flat ι κ p p' inner other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | chn j =>
        cases j with
        | inl k =>
          have h1 := ht.chance.1 none
          have h2 := (ht.chance.2.2 none).chance.1 k
          show (decide (0 < p none) && (decide (0 < p' k) && q.posProb)) =
            (decide (0 < p none * p' k) && q.posProb)
          have e : (0 < p none * p' k) ↔ (0 < p none ∧ 0 < p' k) := by
            constructor
            · intro hm
              refine ⟨lt_of_le_of_ne h1 fun h0 => ?_, lt_of_le_of_ne h2 fun h0 => ?_⟩
              · rw [← h0, zero_mul] at hm; exact lt_irrefl _ hm
              · rw [← h0, mul_zero] at hm; exact lt_irrefl _ hm
            · rintro ⟨a, b⟩; exact mul_pos a b
          by_cases ha : 0 < p none <;> by_cases hb : 0 < p' k <;> simp [ha, hb, e]
        | inr i => rfl

theorem IST.bk_outcome? {t t' : GTree S O K} (l : IST t t') (q' : Path t') :
    (IST.bk l q').outcome? = q'.outcome? := by
  cases l <;> rfl

theorem IST.bk_posProb_wf {t t' : GTree S O ℚ} (l : IST t t') (ht : t.WF) (q' : Path t') :
    (IST.bk l q').posProb = q'.posProb := by
  cases l with
  | amb u => rfl
  | dec y hy child => rfl
  | chn p u =>
    have hs := ht.chance.2.1
    have e : p 0 = 1 := by simpa [Ix.elems, List.finRange] using hs
    show (decide (0 < p 0) && q'.posProb) = q'.posProb
    rw [e]; simp

namespace RF

theorem evInd_INP : (evInd K).INP := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back INP.bk (fun l q' => INP.bk_outcome? l q') ε h q).symm rfl rfl

theorem evPos_INP : (evPos ℚ).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr (Ctx.inEvent_back INP.bk (fun l q' => INP.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb_wf INP.bk (fun l hl q' => INP.bk_posProb_wf l hl q') h hT q])) rfl rfl

theorem gate_INP {R C : RF K} (hR : R.INP) (hC : C.INP) : (R.gate C).INP :=
  gate_InvariantUnder _ _ _ hR hC fun _ ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (INP.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem supB_INP {R R' : RF K} (hR : R.INP) (hR' : R'.INP) : (R.supB R').INP :=
  supB_InvariantUnder _ _ _ hR hR'

theorem evInd_ISTout : (evInd K).ISTout := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back IST.bk (fun l q' => IST.bk_outcome? l q') ε h q).symm rfl rfl

theorem evPos_ISTout : (evPos ℚ).ISTout := by
  intro I O _ S ag T T' hT _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr (Ctx.inEvent_back IST.bk (fun l q' => IST.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb_wf IST.bk (fun l hl q' => IST.bk_posProb_wf l hl q') h hT q])) rfl rfl

theorem gate_ISTout {R C : RF K} (hR : R.ISTout) (hC : C.ISTout) : (R.gate C).ISTout :=
  gate_InvariantUnder _ _ _ hR hC fun _ ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (IST.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem supB_ISTout {R R' : RF K} (hR : R.ISTout) (hR' : R'.ISTout) : (R.supB R').ISTout :=
  supB_InvariantUnder _ _ _ hR hR'

end RF

theorem odrsuw_xk_INP : (odrsuw_xk K).INP := RF.atomMax_INP _ (RF.gate_INP odrsuw_INP odrsuw_INP)

/-- **odrsuw.xky has (INP)** -/
theorem odrsuw_xky_INP : (odrsuw_xky ℚ).INP :=
  RF.supB_INP odrsuw_xk_INP (RF.gate_INP RF.evPos_INP (RF.supB_INP odrsuw_xk_INP RF.evInd_INP))

theorem odrsuw_xk_ISTout : (odrsuw_xk K).ISTout :=
  RF.atomMax_ISTout _ (RF.gate_ISTout (RF.IST_ISTout _ odrsuw_IST) (RF.IST_ISTout _ odrsuw_IST))

/-- **odrsuw.xky has (ISTout)** -/
theorem odrsuw_xky_ISTout : (odrsuw_xky ℚ).ISTout :=
  RF.supB_ISTout odrsuw_xk_ISTout (RF.gate_ISTout RF.evPos_ISTout (RF.supB_ISTout odrsuw_xk_ISTout RF.evInd_ISTout))

/-- **odrsuw.xky has (ISTna)** -/
theorem odrsuw_xky_ISTna : (odrsuw_xky ℚ).ISTna := RF.ISTna_of_ISTout _ odrsuw_xky_ISTout

end Responsibility
