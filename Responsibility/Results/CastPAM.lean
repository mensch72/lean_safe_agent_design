import Responsibility.Results.CastAxioms2

/-!
# The action-removal axioms are pulled back along an order embedding

The (CAM)/(PAM) rewrite changes the signature: the remaining successors are relabelled along
`S.addLabelHom ι`.  Relabelling commutes with taking images up to a shape correspondence
(`GTree.SameShape.relabelMap`), so the rewrite is carried (`CAM.localCast`), and with the local
positions of a carried derivation (`Ctx.localPositionsC`) the axioms (CAM), (PAM), (PAMci) are
pulled back (`RF.IsCast.cam`, `RF.IsCast.pam`, `RF.IsCast.pamci`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

variable {S S' : Sig} {O : Type}

/-- relabelling an image is the image of relabelling, up to shape -/
def relabelMap (κ : K → L) (ψ : SigHom S S') : (t : GTree S O K) →
    (t.relabel ψ).SameShape ((t.mapP κ).relabel ψ)
  | .outcome o => .outcome o
  | .decision y c => .decision (ψ.f y) fun b => relabelMap κ ψ (c (ψ.actBack b))
  | .ambiguity ι c => .ambiguity ι fun i => relabelMap κ ψ (c i)
  | .chance ι p c => .chance ι p (fun i => κ (p i)) fun i => relabelMap κ ψ (c i)

theorem relabelMap_isMap (κ : K → L) (ψ : SigHom S S') : ∀ t : GTree S O K,
    (relabelMap κ ψ t).IsMap κ
  | .outcome _ => trivial
  | .decision _ c => fun b => relabelMap_isMap κ ψ (c _)
  | .ambiguity _ c => fun i => relabelMap_isMap κ ψ (c i)
  | .chance _ _ c => ⟨fun _ => rfl, fun i => relabelMap_isMap κ ψ (c i)⟩

theorem relabelMap_back (κ : K → L) (ψ : SigHom S S') : ∀ (t : GTree S O K) (q : Path (t.relabel ψ)),
    ((relabelMap κ ψ t).transport q).relabelBack ψ = (ofMapP κ t).transport (q.relabelBack ψ)
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ c, .cons (.dec b) q => congrArg (Path.cons _) (relabelMap_back κ ψ (c _) q)
  | .ambiguity _ c, .cons (.amb i) q => congrArg (Path.cons _) (relabelMap_back κ ψ (c i) q)
  | .chance _ _ c, .cons (.chn i) q => congrArg (Path.cons _) (relabelMap_back κ ψ (c i) q)

end GTree.SameShape

section cam
variable {S : Sig} {O : Type} (κ : K →+* L) (ι : Ix)

/-- the target of a carried action removal -/
def CAM.tgtP : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → CAM ι t t' →
    GTree (S.addLabel ι) O L
  | _, _, .remove _ e child =>
      .decision none fun i => ((child (e.symm (some i))).mapP κ).relabel (S.addLabelHom ι)

def CAM.castP : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → (l : CAM ι t t') →
    CAM ι (t.mapP κ) (CAM.tgtP κ ι l)
  | _, _, .remove y e child => .remove y e fun a => (child a).mapP κ

def CAM.shapeP : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → (l : CAM ι t t') →
    t'.SameShape (CAM.tgtP κ ι l)
  | _, _, .remove _ e child =>
      .decision none fun i => relabelMap κ (S.addLabelHom ι) (child (e.symm (some i)))

theorem CAM.shapeP_isMap : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t'),
    (CAM.shapeP κ ι l).IsMap κ
  | _, _, .remove _ e child => fun i => relabelMap_isMap κ _ (child (e.symm (some i)))

def CAM.localCast : LocalCast κ (CAM (S := S) (O := O) (K := K) ι) (CAM (S := S) (O := O) (K := L) ι) :=
  ⟨CAM.tgtP κ ι, CAM.castP κ ι, CAM.shapeP κ ι, CAM.shapeP_isMap κ ι⟩

theorem CAM.castP_bk : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t')
    (q : Path t'), CAM.bk (CAM.castP κ ι l) ((CAM.shapeP κ ι l).transport q) =
      (ofMapP κ t).transport (CAM.bk l q)
  | _, _, .remove _ e child, .here => rfl
  | _, _, .remove _ e child, .cons (.dec i) q =>
      congrArg (Path.cons _) (relabelMap_back κ _ (child (e.symm (some i))) q)

theorem CAM.castP_label : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t'),
    (CAM.castP κ ι l).label = l.label
  | _, _, .remove _ _ _ => rfl

end cam

namespace Ctx

variable {S S' : Sig} {O : Type} {φ : SigHom S S'} {κ : K → L}
  {L₁ : GTree S O K → GTree S' O K → Type} {L₂ : GTree S O L → GTree S' O L → Type}
  (m : LocalCast κ L₁ L₂)

theorem localPositionsC : ∀ {T : GTree S O K} {T' : GTree S' O K} (d : Ctx φ L₁ T T'),
    (mapC m d).localPositions = d.localPositions.map (shapeC m d).transport
  | _, _, .outcome _ => rfl
  | _, _, .here l => by
      show [Path.here] = [(m.shape l).transport .here]
      rw [transport_here]
  | _, _, .decision _ h => by
      simp only [localPositions, mapC, List.map_flatMap, List.map_map]
      refine List.flatMap_congr fun b _ => ?_
      rw [localPositionsC (h b)]
      generalize (h b).localPositions = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (_ :: ·) ih
  | _, _, .ambiguity _ h => by
      simp only [localPositions, mapC, List.map_flatMap, List.map_map]
      refine List.flatMap_congr fun i _ => ?_
      rw [localPositionsC (h i)]
      generalize (h i).localPositions = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (_ :: ·) ih
  | _, _, .chance _ _ h => by
      simp only [localPositions, mapC, List.map_flatMap, List.map_map]
      refine List.flatMap_congr fun i _ => ?_
      rw [localPositionsC (h i)]
      generalize (h i).localPositions = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (_ :: ·) ih

end Ctx

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

theorem cam (h : R'.CAM) : R.CAM := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q hl hp hy hcnt
  set m := CAM.localCast (S := S) (O := O) φ ι
  have hT₂ := (Ctx.isMapC m d).wf φ hφ hT'
  have e := h S ι ag y (wf hφ hT) hT₂ (Ctx.mapC m d) ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
  rw [Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T' _ _ (Ctx.isMapC m d) ε G q).2, hc.rf hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem pam (h : R'.PAM) : R.PAM := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q hl hp hy hcnt r hr
  set m := CAM.localCast (S := S) (O := O) φ ι
  have hT₂ := (Ctx.isMapC m d).wf φ hφ hT'
  have e := h S ι ag y (wf hφ hT) hT₂ (Ctx.mapC m d) ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
    (((Ctx.shapeC m d).sub q).transport r) ((isOutcome_transport _ r).trans hr)
  rw [transport_append, Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T' _ _ (Ctx.isMapC m d) ε G _).1, hc.rb hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem pamci (h : R'.PAMci) : R.PAMci := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q hl hp hy hcnt hci r hr
  set m := CAM.localCast (S := S) (O := O) φ ι
  have hT₂ := (Ctx.isMapC m d).wf φ hφ hT'
  have e := h S ι ag y (wf hφ hT) hT₂ (Ctx.mapC m d) ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
    (fun z => ((ofMapP φ T).countLabel_eq z).trans_le (hci z))
    (((Ctx.shapeC m d).sub q).transport r) ((isOutcome_transport _ r).trans hr)
  rw [transport_append, Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T' _ _ (Ctx.isMapC m d) ε G _).1, hc.rb hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem not_cam (h : ¬ R.CAM) : ¬ R'.CAM := fun h' => h (hc.cam hφ h')
theorem not_pam (h : ¬ R.PAM) : ¬ R'.PAM := fun h' => h (hc.pam hφ h')
theorem not_pamci (h : ¬ R.PAMci) : ¬ R'.PAMci := fun h' => h (hc.pamci hφ h')

end RF.IsCast

end Responsibility
