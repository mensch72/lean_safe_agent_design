import Responsibility.Results.CastPAM

/-!
# Further invariance axioms are pulled back along an order embedding

(ICPs) clones a possibility, so its result is not literally an image tree; it is carried with an
explicit shape correspondence (`ICP.localCast`).  The appendix version (AMFa) of (AMF) is
pulled back with the local positions of a carried derivation (`Ctx.localPositionsC`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

variable {S : Sig} {O : Type}

theorem transport_untransport : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t')
    (q : Path t'), h.transport (untransport h q) = q
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) q => congrArg (Path.cons _) (transport_untransport (h a) q)
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (transport_untransport (h i) q)
  | _, _, .chance _ _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (transport_untransport (h i) q)

end GTree.SameShape

section icps
variable {S : Sig} {O : Type} (κ : K →+* L)

/-- the target of a carried cloning -/
def ICP.tgtP : {t t' : GTree S O K} → ICP t t' → GTree S O L
  | _, _, .clone ι child i =>
      .ambiguity (.opt ι) fun j => j.elim ((child i).mapP κ) fun j => (child j).mapP κ

def ICP.castP : {t t' : GTree S O K} → (l : ICP t t') → ICP (t.mapP κ) (ICP.tgtP κ l)
  | _, _, .clone ι child i => .clone ι (fun j => (child j).mapP κ) i

def ICP.shapeP : {t t' : GTree S O K} → (l : ICP t t') → t'.SameShape (ICP.tgtP κ l)
  | _, _, .clone ι child i => .ambiguity (.opt ι) fun
      | none => ofMapP κ (child i)
      | some j => ofMapP κ (child j)

theorem ICP.shapeP_isMap : ∀ {t t' : GTree S O K} (l : ICP t t'), (ICP.shapeP κ l).IsMap κ
  | _, _, .clone _ child i => fun
      | none => ofMapP_isMap κ (child i)
      | some j => ofMapP_isMap κ (child j)

def ICP.localCast : LocalCast κ (ICP (S := S) (O := O) (K := K)) (ICP (S := S) (O := O) (K := L)) :=
  ⟨ICP.tgtP κ, ICP.castP κ, ICP.shapeP κ, ICP.shapeP_isMap κ⟩

theorem ICP.castP_bk : ∀ {t t' : GTree S O K} (l : ICP t t') (q : Path t'),
    ICP.bk (ICP.castP κ l) ((ICP.shapeP κ l).transport q) = (ofMapP κ t).transport (ICP.bk l q)
  | _, _, .clone _ _ _, .here => rfl
  | _, _, .clone _ _ _, .cons (.amb none) _ => rfl
  | _, _, .clone _ _ _, .cons (.amb (some _)) _ => rfl

end icps

namespace RF.IsCast

variable {κ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

theorem icps (h : R'.ICPs) : R.ICPs := by
  unfold RF.ICPs at h ⊢
  exact hc.invariantUnder hκ (c₁ := fun _ _ _ _ _ _ _ _ _ => True)
    (c₂ := fun _ _ _ _ _ _ _ _ _ => True) (fun {S O} => ICP.localCast (S := S) (O := O) κ)
    (fun l q => ICP.castP_bk κ l q) (fun _ _ _ _ _ _ _ _ _ _ => trivial) h

theorem amfa (h : R'.AMFa) : R.AMFa := by
  intro I O _ S ag T T' hT hT' d ε _ G q hq hpos
  set m := AMF.localCast (S := S) (O := O) κ
  have hT₂ := (Ctx.isMapC m d).wf κ hκ hT'
  have e := h S ag (wf hκ hT) hT₂ (Ctx.mapC m d) ε G ((Ctx.shapeC m d).transport q)
    ((isDecision_transport _ q).trans hq) (by
      intro r' hr' s' hq'
      rw [Ctx.localPositionsC] at hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      refine hpos r hr (untransport ((Ctx.shapeC m d).sub r) s') (transport_injective (Ctx.shapeC m d) ?_)
      rw [← transport_append, transport_untransport]
      exact hq')
  rw [Ctx.backC m (fun l q => AMF.castP_bk κ l q),
    (hc S ag T' _ _ (Ctx.isMapC m d) ε G q).2, hc.rf hκ _ _ hT] at e
  exact hκ.le_iff_le.1 e

theorem not_icps (h : ¬ R.ICPs) : ¬ R'.ICPs := fun h' => h (hc.icps hκ h')
theorem not_amfa (h : ¬ R.AMFa) : ¬ R'.AMFa := fun h' => h (hc.amfa hκ h')

end RF.IsCast

end Responsibility
