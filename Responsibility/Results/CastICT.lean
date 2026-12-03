import Responsibility.Results.CastCtx3
import Responsibility.Results.ICT

/-!
# (ICT) is pulled back along an order embedding

The (ICT) rewrite pulls a chance node before a decision node; it is carried with shape
correspondences for both sides (`ICTdec.localCast`, as `IATdec.localCast`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

theorem GTree.SameShape.ambFree_eq {S : Sig} {O : Type} :
    ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'), t'.ambFree = t.ambFree
  | _, _, .outcome _ => rfl
  | _, _, .decision y h => by
      simp only [GTree.ambFree]
      exact congrArg _ (funext fun a => ambFree_eq (h a))
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance ι _ _ h => by
      simp only [GTree.ambFree]
      exact congrArg _ (funext fun i => ambFree_eq (h i))

section locals
variable {S : Sig} {O : Type} (κ : K →+* L)

section
variable {ι κ' : Ix}

/-- the shape of the `k`-th copy of the decision node -/
def ICTdec.shCopy (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) (k : κ'.T) :
    (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other).SameShape
      (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a ((inner k).mapP κ) fun i => (other i).mapP κ) :=
  GTree.SameShape.decision (S := S.addLabel (.opt ι)) none fun a => match a with
    | none => ofMapP κ (inner k)
    | some i => ofMapP κ (other i)

/-- the shape of the source of a pull -/
def ICTdec.shSrc (p : κ'.T → K) (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a (.chance κ' p inner) other).SameShape
      (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a (.chance κ' (fun k => κ (p k)) fun k => (inner k).mapP κ) fun i => (other i).mapP κ) :=
  GTree.SameShape.decision (S := S.addLabel (.opt ι)) none fun a => match a with
    | none => .chance κ' p (fun k => κ (p k)) fun k => ofMapP κ (inner k)
    | some i => ofMapP κ (other i)

theorem ICTdec.shCopy_isMap (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) (k : κ'.T) :
    (ICTdec.shCopy κ inner other k).IsMap κ := fun a => match a with
  | none => ofMapP_isMap κ (inner k)
  | some i => ofMapP_isMap κ (other i)

theorem ICTdec.shSrc_isMap (p : κ'.T → K) (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (ICTdec.shSrc κ p inner other).IsMap κ := fun a => match a with
  | none => ⟨fun _ => rfl, fun k => ofMapP_isMap κ (inner k)⟩
  | some i => ofMapP_isMap κ (other i)

def ICTdec.srcP : {t t' : GTree (S.addLabel (.opt ι)) O K} → ICTdec ι κ' t t' →
    GTree (S.addLabel (.opt ι)) O L
  | _, _, .pull p inner other => .decision none fun a =>
      Option.elim a (.chance κ' (fun k => κ (p k)) fun k => (inner k).mapP κ) fun i => (other i).mapP κ

def ICTdec.tgtP : {t t' : GTree (S.addLabel (.opt ι)) O K} → ICTdec ι κ' t t' →
    GTree (S.addLabel (.opt ι)) O L
  | _, _, .pull p inner other => .chance κ' (fun k => κ (p k)) fun k => .decision none fun a =>
      Option.elim a ((inner k).mapP κ) fun i => (other i).mapP κ

def ICTdec.castP : {t t' : GTree (S.addLabel (.opt ι)) O K} → (l : ICTdec ι κ' t t') →
    ICTdec ι κ' (ICTdec.srcP κ l) (ICTdec.tgtP κ l)
  | _, _, .pull p inner other =>
      .pull (fun k => κ (p k)) (fun k => (inner k).mapP κ) fun i => (other i).mapP κ

def ICTdec.srcShapeP : {t t' : GTree (S.addLabel (.opt ι)) O K} → (l : ICTdec ι κ' t t') →
    t.SameShape (ICTdec.srcP κ l)
  | _, _, .pull p inner other => ICTdec.shSrc κ p inner other

def ICTdec.shapeP : {t t' : GTree (S.addLabel (.opt ι)) O K} → (l : ICTdec ι κ' t t') →
    t'.SameShape (ICTdec.tgtP κ l)
  | _, _, .pull p inner other => .chance κ' p (fun k => κ (p k)) fun k => ICTdec.shCopy κ inner other k

theorem ICTdec.srcShapeP_isMap : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : ICTdec ι κ' t t'),
    (ICTdec.srcShapeP κ l).IsMap κ
  | _, _, .pull p inner other => ICTdec.shSrc_isMap κ p inner other

theorem ICTdec.shapeP_isMap : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : ICTdec ι κ' t t'),
    (ICTdec.shapeP κ l).IsMap κ
  | _, _, .pull _ inner other => ⟨fun _ => rfl, fun k => ICTdec.shCopy_isMap κ inner other k⟩

theorem ICTdec.castS_bkCopy (p : κ'.T → K) (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) (k : κ'.T) :
    ∀ q : Path (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other),
      ICTdec.bkCopy (p := fun k => κ (p k)) (inner := fun k => (inner k).mapP κ)
          (other := fun i => (other i).mapP κ) k ((ICTdec.shCopy κ inner other k).transport q) =
        (ICTdec.shSrc κ p inner other).transport (ICTdec.bkCopy (p := p) k q)
  | .here => rfl
  | .cons (.dec none) _ => rfl
  | .cons (.dec (some _)) _ => rfl

theorem ICTdec.castS_bk : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K}
    (l : ICTdec ι κ' t t') (q : Path t'),
    ICTdec.bk (ICTdec.castP κ l) ((ICTdec.shapeP κ l).transport q) =
      (ICTdec.srcShapeP κ l).transport (ICTdec.bk l q)
  | _, _, .pull _ _ _, .here => rfl
  | _, _, .pull p inner other, .cons (.chn k) q => ICTdec.castS_bkCopy κ p inner other k q

theorem ICTdec.castS_admissible : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K}
    (l : ICTdec ι κ' t t'), l.Admissible → (ICTdec.castP κ l).Admissible
  | _, _, .pull _ _ other, h => fun i => ((ofMapP κ (other i)).ambFree_eq).trans (h i)

end

/-- (ICT) steps carried -/
def ICTdec.localCast (ι κ' : Ix) :
    LocalCastS κ (ICTdec (S := S) (O := O) (K := K) ι κ') (ICTdec (S := S) (O := O) (K := L) ι κ') :=
  ⟨ICTdec.srcP κ, ICTdec.tgtP κ, ICTdec.castP κ, ICTdec.srcShapeP κ, ICTdec.shapeP κ,
    ICTdec.srcShapeP_isMap κ, ICTdec.shapeP_isMap κ⟩

end locals

namespace RF.IsCast

variable {κ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

theorem ict (h : R'.ICT) : R.ICT := by
  intro I O _ S ι κ' ag T T' hT hT' d ε _ G hcnt had q
  set m := ICTdec.localCast (S := S) (O := O) κ ι κ'
  have hT₁ := (Ctx.srcIsMapS m d).wf κ hκ hT
  have hT₂ := (Ctx.isMapS m d).wf κ hκ hT'
  have e := h S ι κ' ag hT₁ hT₂ (Ctx.mapS m d) ε G
    (((Ctx.srcShapeS m d).countLabel_eq none).trans hcnt) (fun l' hl' => by
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsS _ d hl'
      exact ICTdec.castS_admissible κ l.2.2 (had l hl))
    ((Ctx.shapeS m d).transport q)
  rw [Ctx.backS m (fun l q => ICTdec.castS_bk κ l q)] at e
  have hb' := hc _ ag T' _ (Ctx.shapeS m d) (Ctx.isMapS m d) ε G q
  have hb := hc _ ag T _ (Ctx.srcShapeS m d) (Ctx.srcIsMapS m d) ε G (d.back ICTdec.bk q)
  refine ⟨fun ho => ?_, fun hd => ?_⟩
  · have e1 := e.1 ((isOutcome_transport _ q).trans ho)
    rw [hb'.1, hb.1] at e1
    exact hκ.injective e1
  · have e1 := e.2 ((isDecision_transport _ q).trans hd)
    rw [hb'.2, hb.2] at e1
    exact hκ.injective e1

theorem not_ict (h : ¬ R.ICT) : ¬ R'.ICT := fun h' => h (hc.ict hκ h')

end RF.IsCast

end Responsibility
