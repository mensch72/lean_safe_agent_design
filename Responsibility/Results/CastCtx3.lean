import Responsibility.Results.CastCtx2

/-!
# Rewrites whose source is not literally an image tree

The rewrites (IATchn), (IATdec) and (INA) match a successor function of the form
`fun j => j.elim A B`; its image under `mapP` is not of this form up to definitional unfolding.
Such rewrites are carried with an explicit shape correspondence for the source as well
(`LocalCastS`); a derivation (with the identity signature morphism) is carried with
`Ctx.srcS`, `Ctx.mapS`, …, and `RF.IsCast.invariantUnderS` pulls the invariance axioms back.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

/-- `κ` carries the local rewrites `L₁` over `K` to the local rewrites `L₂` over `L`, with
shape correspondences for both sides -/
structure LocalCastS {S : Sig} {O : Type} (κ : K → L) (L₁ : GTree S O K → GTree S O K → Type)
    (L₂ : GTree S O L → GTree S O L → Type) where
  src : ∀ {t t'}, L₁ t t' → GTree S O L
  tgt : ∀ {t t'}, L₁ t t' → GTree S O L
  map : ∀ {t t'} (l : L₁ t t'), L₂ (src l) (tgt l)
  srcShape : ∀ {t t'} (l : L₁ t t'), t.SameShape (src l)
  shape : ∀ {t t'} (l : L₁ t t'), t'.SameShape (tgt l)
  srcIsMap : ∀ {t t'} (l : L₁ t t'), (srcShape l).IsMap κ
  isMap : ∀ {t t'} (l : L₁ t t'), (shape l).IsMap κ

namespace Ctx

variable {S : Sig} {O : Type} {κ : K → L}
  {L₁ : GTree S O K → GTree S O K → Type} {L₂ : GTree S O L → GTree S O L → Type}
  (m : LocalCastS κ L₁ L₂)

/-- the source tree of the carried derivation -/
def srcS : {T T' : GTree S O K} → Ctx (SigHom.id S) L₁ T T' → GTree S O L
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.src l
  | _, _, .decision y h => .decision y fun b => srcS (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => srcS (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => srcS (h i)

/-- the result tree of the carried derivation -/
def tgtS : {T T' : GTree S O K} → Ctx (SigHom.id S) L₁ T T' → GTree S O L
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.tgt l
  | _, _, .decision y h => .decision y fun b => tgtS (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => tgtS (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => tgtS (h i)

/-- the carried derivation -/
def mapS : {T T' : GTree S O K} → (d : Ctx (SigHom.id S) L₁ T T') →
    Ctx (SigHom.id S) L₂ (srcS m d) (tgtS m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => .here (m.map l)
  | _, _, .decision y h => .decision y fun b => mapS (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => mapS (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => mapS (h i)

def srcShapeS : {T T' : GTree S O K} → (d : Ctx (SigHom.id S) L₁ T T') →
    T.SameShape (srcS m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.srcShape l
  | _, _, .decision y h => .decision y fun b => srcShapeS (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => srcShapeS (h i)
  | _, _, .chance ι p h => .chance ι p (fun i => κ (p i)) fun i => srcShapeS (h i)

def shapeS : {T T' : GTree S O K} → (d : Ctx (SigHom.id S) L₁ T T') →
    T'.SameShape (tgtS m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.shape l
  | _, _, .decision y h => .decision y fun b => shapeS (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => shapeS (h i)
  | _, _, .chance ι p h => .chance ι p (fun i => κ (p i)) fun i => shapeS (h i)

theorem srcIsMapS : ∀ {T T' : GTree S O K} (d : Ctx (SigHom.id S) L₁ T T'),
    (srcShapeS m d).IsMap κ
  | _, _, .outcome _ => trivial
  | _, _, .here l => m.srcIsMap l
  | _, _, .decision _ h => fun b => srcIsMapS (h b)
  | _, _, .ambiguity _ h => fun i => srcIsMapS (h i)
  | _, _, .chance _ _ h => ⟨fun _ => rfl, fun i => srcIsMapS (h i)⟩

theorem isMapS : ∀ {T T' : GTree S O K} (d : Ctx (SigHom.id S) L₁ T T'), (shapeS m d).IsMap κ
  | _, _, .outcome _ => trivial
  | _, _, .here l => m.isMap l
  | _, _, .decision _ h => fun b => isMapS (h b)
  | _, _, .ambiguity _ h => fun i => isMapS (h i)
  | _, _, .chance _ _ h => ⟨fun _ => rfl, fun i => isMapS (h i)⟩

theorem backS {bk₁ : ∀ {t t' : GTree S O K}, L₁ t t' → Path t' → Path t}
    {bk₂ : ∀ {t t' : GTree S O L}, L₂ t t' → Path t' → Path t}
    (hbk : ∀ {t t'} (l : L₁ t t') (q : Path t'),
      bk₂ (m.map l) ((m.shape l).transport q) = (m.srcShape l).transport (bk₁ l q)) :
    ∀ {T T' : GTree S O K} (d : Ctx (SigHom.id S) L₁ T T') (q : Path T'),
      (mapS m d).back bk₂ ((shapeS m d).transport q) = (srcShapeS m d).transport (d.back bk₁ q)
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q => hbk l q
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => congrArg (Path.cons _) (backS hbk (h b) q)
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (backS hbk (h i) q)
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (backS hbk (h i) q)

theorem localsS : ∀ {T T' : GTree S O K} (d : Ctx (SigHom.id S) L₁ T T'),
    (mapS m d).locals = d.locals.map fun l => ⟨_, _, m.map l.2.2⟩
  | _, _, .outcome _ => rfl
  | _, _, .here _ => rfl
  | _, _, .decision _ h => by
      simp only [locals, mapS, List.map_flatMap]
      exact List.flatMap_congr fun b _ => localsS (h b)
  | _, _, .ambiguity _ h => by
      simp only [locals, mapS, List.map_flatMap]
      exact List.flatMap_congr fun i _ => localsS (h i)
  | _, _, .chance _ _ h => by
      simp only [locals, mapS, List.map_flatMap]
      exact List.flatMap_congr fun i _ => localsS (h i)

theorem mem_localsS {T T' : GTree S O K} (d : Ctx (SigHom.id S) L₁ T T')
    {l' : Σ (t : GTree S O L) (t' : GTree S O L), L₂ t t'} (h : l' ∈ (mapS m d).locals) :
    ∃ l ∈ d.locals, l' = ⟨_, _, m.map l.2.2⟩ := by
  rw [localsS] at h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
  exact ⟨l, hl, rfl⟩

end Ctx

/-! ### The local rewrites -/

section locals
variable {S : Sig} {O : Type} (κ : K →+* L)

/-- the shape of the `k`-th copy of the chance node -/
def IATchn.shCopy {ι κ' : Ix} (p : (Ix.opt ι).T → K) (inner : κ'.T → GTree S O K)
    (other : ι.T → GTree S O K) (k : κ'.T) :
    (GTree.chance (.opt ι) p fun j => j.elim (inner k) other).SameShape
      (GTree.chance (.opt ι) (fun j => κ (p j)) fun j =>
        j.elim ((inner k).mapP κ) fun i => (other i).mapP κ) :=
  .chance (.opt ι) p _ fun j => match j with
    | none => ofMapP κ (inner k)
    | some i => ofMapP κ (other i)

/-- the shape of the source of a pull -/
def IATchn.shSrc {ι κ' : Ix} (p : (Ix.opt ι).T → K) (inner : κ'.T → GTree S O K)
    (other : ι.T → GTree S O K) :
    (GTree.chance (.opt ι) p fun j => j.elim (.ambiguity κ' inner) other).SameShape
      (GTree.chance (.opt ι) (fun j => κ (p j)) fun j =>
        j.elim (.ambiguity κ' fun k => (inner k).mapP κ) fun i => (other i).mapP κ) :=
  .chance (.opt ι) p _ fun j => match j with
    | none => .ambiguity κ' fun k => ofMapP κ (inner k)
    | some i => ofMapP κ (other i)

/-- (IATchn) steps carried -/
def IATchn.localCast :
    LocalCastS κ (IATchn (S := S) (O := O) (K := K)) (IATchn (S := S) (O := O) (K := L)) where
  src := fun {_ _} l => match l with
    | .pull ι κ' p inner other => .chance (.opt ι) (fun j => κ (p j)) fun j =>
        j.elim (.ambiguity κ' fun k => (inner k).mapP κ) fun i => (other i).mapP κ
  tgt := fun {_ _} l => match l with
    | .pull ι κ' p inner other => .ambiguity κ' fun k => .chance (.opt ι) (fun j => κ (p j)) fun j =>
        j.elim ((inner k).mapP κ) fun i => (other i).mapP κ
  map := fun {_ _} l => match l with
    | .pull ι κ' p inner other =>
        .pull ι κ' (fun j => κ (p j)) (fun k => (inner k).mapP κ) fun i => (other i).mapP κ
  srcShape := fun {_ _} l => match l with
    | .pull _ _ p inner other => IATchn.shSrc κ p inner other
  shape := fun {_ _} l => match l with
    | .pull _ κ' p inner other => .ambiguity κ' fun k => IATchn.shCopy κ p inner other k
  srcIsMap := fun {_ _} l => match l with
    | .pull _ _ _ inner other => ⟨fun _ => rfl, fun j => match j with
        | none => fun k => ofMapP_isMap κ (inner k)
        | some i => ofMapP_isMap κ (other i)⟩
  isMap := fun {_ _} l => match l with
    | .pull _ _ _ inner other => fun k => ⟨fun _ => rfl, fun j => match j with
        | none => ofMapP_isMap κ (inner k)
        | some i => ofMapP_isMap κ (other i)⟩

theorem IATchn.castS_bkCopy {ι κ' : Ix} (p : (Ix.opt ι).T → K) (inner : κ'.T → GTree S O K)
    (other : ι.T → GTree S O K) (k : κ'.T) :
    ∀ q : Path (GTree.chance (.opt ι) p fun j => j.elim (inner k) other),
      IATchn.bkCopy (fun j => κ (p j)) (fun k => (inner k).mapP κ) (fun i => (other i).mapP κ) k
          ((IATchn.shCopy κ p inner other k).transport q) =
        (IATchn.shSrc κ p inner other).transport (IATchn.bkCopy p inner other k q)
  | .here => rfl
  | .cons (.chn none) _ => rfl
  | .cons (.chn (some _)) _ => rfl

theorem IATchn.castS_bk : ∀ {t t' : GTree S O K} (l : IATchn t t') (q : Path t'),
    IATchn.bk ((IATchn.localCast κ).map l) (((IATchn.localCast κ).shape l).transport q) =
      ((IATchn.localCast κ).srcShape l).transport (IATchn.bk l q)
  | _, _, .pull _ _ _ _ _, .here => rfl
  | _, _, .pull _ _ p inner other, .cons (.amb k) q => IATchn.castS_bkCopy κ p inner other k q

/-- (INA) steps carried -/
def INA.localCast :
    LocalCastS κ (INA (S := S) (O := O) (K := K)) (INA (S := S) (O := O) (K := L)) where
  src := fun {_ _} l => match l with
    | .flat ι κ' inner other => .ambiguity (.opt ι) fun j =>
        j.elim (.ambiguity κ' fun k => (inner k).mapP κ) fun i => (other i).mapP κ
  tgt := fun {_ _} l => match l with
    | .flat ι κ' inner other => .ambiguity (.sum κ' ι) fun j =>
        j.elim (fun k => (inner k).mapP κ) fun i => (other i).mapP κ
  map := fun {_ _} l => match l with
    | .flat ι κ' inner other => .flat ι κ' (fun k => (inner k).mapP κ) fun i => (other i).mapP κ
  srcShape := fun {_ _} l => match l with
    | .flat ι κ' inner other => .ambiguity (.opt ι) fun
        | none => .ambiguity κ' fun k => ofMapP κ (inner k)
        | some i => ofMapP κ (other i)
  shape := fun {_ _} l => match l with
    | .flat ι κ' inner other => .ambiguity (.sum κ' ι) fun
        | .inl k => ofMapP κ (inner k)
        | .inr i => ofMapP κ (other i)
  srcIsMap := fun {_ _} l => match l with
    | .flat _ _ inner other => fun
        | none => fun k => ofMapP_isMap κ (inner k)
        | some i => ofMapP_isMap κ (other i)
  isMap := fun {_ _} l => match l with
    | .flat _ _ inner other => fun
        | .inl k => ofMapP_isMap κ (inner k)
        | .inr i => ofMapP_isMap κ (other i)

theorem INA.castS_bk : ∀ {t t' : GTree S O K} (l : INA t t') (q : Path t'),
    INA.bk ((INA.localCast κ).map l) (((INA.localCast κ).shape l).transport q) =
      ((INA.localCast κ).srcShape l).transport (INA.bk l q)
  | _, _, .flat _ _ _ _, .here => rfl
  | _, _, .flat _ _ _ _, .cons (.amb (.inl _)) _ => rfl
  | _, _, .flat _ _ _ _, .cons (.amb (.inr _)) _ => rfl

/-- the shape of the `k`-th copy of the decision node -/
def IATdec.shCopy {ι κ' : Ix} (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) (k : κ'.T) :
    (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other).SameShape
      (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a ((inner k).mapP κ) fun i => (other i).mapP κ) :=
  GTree.SameShape.decision (S := S.addLabel (.opt ι)) none fun a => match a with
    | none => ofMapP κ (inner k)
    | some i => ofMapP κ (other i)

/-- the shape of the source of a pull -/
def IATdec.shSrc {ι κ' : Ix} (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a (.ambiguity κ' inner) other).SameShape
      (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a (.ambiguity κ' fun k => (inner k).mapP κ) fun i => (other i).mapP κ) :=
  GTree.SameShape.decision (S := S.addLabel (.opt ι)) none fun a => match a with
    | none => .ambiguity κ' fun k => ofMapP κ (inner k)
    | some i => ofMapP κ (other i)

theorem IATdec.shCopy_isMap {ι κ' : Ix} (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) (k : κ'.T) :
    (IATdec.shCopy κ inner other k).IsMap κ := fun a => match a with
  | none => ofMapP_isMap κ (inner k)
  | some i => ofMapP_isMap κ (other i)

theorem IATdec.shSrc_isMap {ι κ' : Ix} (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (IATdec.shSrc κ inner other).IsMap κ := fun a => match a with
  | none => fun k => ofMapP_isMap κ (inner k)
  | some i => ofMapP_isMap κ (other i)

section
variable {ι κ' : Ix}

def IATdec.srcP : {t t' : GTree (S.addLabel (.opt ι)) O K} → IATdec ι κ' t t' →
    GTree (S.addLabel (.opt ι)) O L
  | _, _, .pull inner other => .decision none fun a =>
      Option.elim a (.ambiguity κ' fun k => (inner k).mapP κ) fun i => (other i).mapP κ

def IATdec.tgtP : {t t' : GTree (S.addLabel (.opt ι)) O K} → IATdec ι κ' t t' →
    GTree (S.addLabel (.opt ι)) O L
  | _, _, .pull inner other => .ambiguity κ' fun k => .decision none fun a =>
      Option.elim a ((inner k).mapP κ) fun i => (other i).mapP κ

def IATdec.castP : {t t' : GTree (S.addLabel (.opt ι)) O K} → (l : IATdec ι κ' t t') →
    IATdec ι κ' (IATdec.srcP κ l) (IATdec.tgtP κ l)
  | _, _, .pull inner other => .pull (fun k => (inner k).mapP κ) fun i => (other i).mapP κ

def IATdec.srcShapeP : {t t' : GTree (S.addLabel (.opt ι)) O K} → (l : IATdec ι κ' t t') →
    t.SameShape (IATdec.srcP κ l)
  | _, _, .pull inner other => IATdec.shSrc κ inner other

def IATdec.shapeP : {t t' : GTree (S.addLabel (.opt ι)) O K} → (l : IATdec ι κ' t t') →
    t'.SameShape (IATdec.tgtP κ l)
  | _, _, .pull inner other => .ambiguity κ' fun k => IATdec.shCopy κ inner other k

theorem IATdec.srcShapeP_isMap : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ' t t'),
    (IATdec.srcShapeP κ l).IsMap κ
  | _, _, .pull inner other => IATdec.shSrc_isMap κ inner other

theorem IATdec.shapeP_isMap : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ' t t'),
    (IATdec.shapeP κ l).IsMap κ
  | _, _, .pull inner other => fun k => IATdec.shCopy_isMap κ inner other k

end

/-- (IATdec) steps carried -/
def IATdec.localCast (ι κ' : Ix) :
    LocalCastS κ (IATdec (S := S) (O := O) (K := K) ι κ') (IATdec (S := S) (O := O) (K := L) ι κ') :=
  ⟨IATdec.srcP κ, IATdec.tgtP κ, IATdec.castP κ, IATdec.srcShapeP κ, IATdec.shapeP κ,
    IATdec.srcShapeP_isMap κ, IATdec.shapeP_isMap κ⟩

theorem IATdec.castS_bkCopy {ι κ' : Ix} (inner : κ'.T → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) (k : κ'.T) :
    ∀ q : Path (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other),
      IATdec.bkCopy (inner := fun k => (inner k).mapP κ) (other := fun i => (other i).mapP κ) k
          ((IATdec.shCopy κ inner other k).transport q) =
        (IATdec.shSrc κ inner other).transport (IATdec.bkCopy k q)
  | .here => rfl
  | .cons (.dec none) _ => rfl
  | .cons (.dec (some _)) _ => rfl

theorem IATdec.castS_bk {ι κ' : Ix} : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K}
    (l : IATdec ι κ' t t') (q : Path t'),
    IATdec.bk ((IATdec.localCast κ ι κ').map l) (((IATdec.localCast κ ι κ').shape l).transport q) =
      ((IATdec.localCast κ ι κ').srcShape l).transport (IATdec.bk l q)
  | _, _, .pull _ _, .here => rfl
  | _, _, .pull inner other, .cons (.amb k) q => IATdec.castS_bkCopy κ inner other k q

end locals

/-! ### The axioms are pulled back -/

namespace RF.IsCast

variable {κ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

theorem invariantUnderS
    {L₁ : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk₁ : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L₁ t t' → Path t' → Path t}
    {L₂ : ∀ {S : Sig} {O : Type}, GTree S O L → GTree S O L → Type}
    {bk₂ : ∀ {S : Sig} {O : Type} {t t' : GTree S O L}, L₂ t t' → Path t' → Path t}
    {c₁ : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L₁ T T' → Prop}
    {c₂ : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O L), Ctx (SigHom.id S) L₂ T T' → Prop}
    (m : ∀ {S : Sig} {O : Type}, LocalCastS κ (@L₁ S O) (@L₂ S O))
    (hbk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K} (l : L₁ t t') (q : Path t'),
      bk₂ (m.map l) ((m.shape l).transport q) = (m.srcShape l).transport (bk₁ l q))
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (d : Ctx (SigHom.id S) L₁ T T'),
      c₁ I O S ag G T T' d → c₂ I O S ag G (Ctx.srcS m d) (Ctx.tgtS m d) (Ctx.mapS m d))
    (h : R'.InvariantUnder L₂ bk₂ c₂) : R.InvariantUnder L₁ bk₁ c₁ := by
  intro I O _ S ag T T' hT hT' d ε _ G hcd q
  have hT₁ := (Ctx.srcIsMapS m d).wf κ hκ hT
  have hT₂ := (Ctx.isMapS m d).wf κ hκ hT'
  have e := h S ag hT₁ hT₂ (Ctx.mapS m d) ε G (hcond I O S ag G T T' d hcd)
    ((Ctx.shapeS m d).transport q)
  rw [Ctx.backS m hbk] at e
  have hb' := hc S ag T' _ (Ctx.shapeS m d) (Ctx.isMapS m d) ε G q
  have hb := hc S ag T _ (Ctx.srcShapeS m d) (Ctx.srcIsMapS m d) ε G (d.back bk₁ q)
  refine ⟨fun ho => ?_, fun hd => ?_⟩
  · have e1 := e.1 ((isOutcome_transport _ q).trans ho)
    rw [hb'.1, hb.1] at e1
    exact hκ.injective e1
  · have e1 := e.2 ((isDecision_transport _ q).trans hd)
    rw [hb'.2, hb.2] at e1
    exact hκ.injective e1

theorem iatchn (h : R'.IATchn) : R.IATchn := by
  unfold RF.IATchn at h ⊢
  exact hc.invariantUnderS hκ (c₁ := fun _ _ _ _ _ _ _ _ _ => True)
    (c₂ := fun _ _ _ _ _ _ _ _ _ => True) (fun {S O} => IATchn.localCast (S := S) (O := O) κ)
    (fun l q => IATchn.castS_bk κ l q) (fun _ _ _ _ _ _ _ _ _ _ => trivial) h

theorem ina (h : R'.INA) : R.INA := by
  unfold RF.INA at h ⊢
  exact hc.invariantUnderS hκ (c₁ := fun _ _ _ _ _ _ _ _ _ => True)
    (c₂ := fun _ _ _ _ _ _ _ _ _ => True) (fun {S O} => INA.localCast (S := S) (O := O) κ)
    (fun l q => INA.castS_bk κ l q) (fun _ _ _ _ _ _ _ _ _ _ => trivial) h

theorem iatdec (h : R'.IATdec) : R.IATdec := by
  intro I O _ S ι κ' ag T T' hT hT' d ε _ G hcnt q
  set m := IATdec.localCast (S := S) (O := O) κ ι κ'
  have hT₁ := (Ctx.srcIsMapS m d).wf κ hκ hT
  have hT₂ := (Ctx.isMapS m d).wf κ hκ hT'
  have e := h S ι κ' ag hT₁ hT₂ (Ctx.mapS m d) ε G
    (((Ctx.srcShapeS m d).countLabel_eq none).trans hcnt) ((Ctx.shapeS m d).transport q)
  rw [Ctx.backS m (fun l q => IATdec.castS_bk κ l q)] at e
  have hb' := hc _ ag T' _ (Ctx.shapeS m d) (Ctx.isMapS m d) ε G q
  have hb := hc _ ag T _ (Ctx.srcShapeS m d) (Ctx.srcIsMapS m d) ε G (d.back IATdec.bk q)
  refine ⟨fun ho => ?_, fun hd => ?_⟩
  · have e1 := e.1 ((isOutcome_transport _ q).trans ho)
    rw [hb'.1, hb.1] at e1
    exact hκ.injective e1
  · have e1 := e.2 ((isDecision_transport _ q).trans hd)
    rw [hb'.2, hb.2] at e1
    exact hκ.injective e1

theorem iat (h : R'.IAT) : R.IAT := ⟨hc.iatchn hκ h.1, hc.iatdec hκ h.2⟩

theorem not_iatchn (h : ¬ R.IATchn) : ¬ R'.IATchn := fun h' => h (hc.iatchn hκ h')
theorem not_ina (h : ¬ R.INA) : ¬ R'.INA := fun h' => h (hc.ina hκ h')
theorem not_iatdec (h : ¬ R.IATdec) : ¬ R'.IATdec := fun h' => h (hc.iatdec hκ h')
theorem not_iat (h : ¬ R.IAT) : ¬ R'.IAT := fun h' => h (hc.iat hκ h')

end RF.IsCast

end Responsibility
