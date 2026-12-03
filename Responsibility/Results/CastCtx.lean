import Responsibility.Results.CastAxioms

/-!
# Derivations are carried along an order embedding

A local rewrite family `L₁` over `K` is *carried* by `κ : K → L` to a family `L₂` over `L`
(`LocalCast κ L₁ L₂`) if every step `l : L₁ t t'` has an image step `L₂ (t.mapP κ) t''` whose
result `t''` is an image of `t'` (`SameShape` + `IsMap`).  Then every derivation is carried
(`Ctx.mapC`, with result `Ctx.tgtC` and shape correspondence `Ctx.shapeC`), its back-map
commutes with the transports (`Ctx.backC`), and its local steps are the images of the local
steps (`Ctx.localsC`).  Hence every invariance axiom is pulled back
(`RF.IsCast.invariantUnder`), and with it (IST), (IZP), (IZP′), (ICPs), (INA), (IATchn), (IOAci),
(IOA), (Reindex) and the monotonicity axiom (AMF).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

/-- `κ` carries the local rewrites `L₁` over `K` to the local rewrites `L₂` over `L` -/
structure LocalCast {S S' : Sig} {O : Type} (κ : K → L) (L₁ : GTree S O K → GTree S' O K → Type)
    (L₂ : GTree S O L → GTree S' O L → Type) where
  tgt : ∀ {t t'}, L₁ t t' → GTree S' O L
  map : ∀ {t t'} (l : L₁ t t'), L₂ (t.mapP κ) (tgt l)
  shape : ∀ {t t'} (l : L₁ t t'), t'.SameShape (tgt l)
  isMap : ∀ {t t'} (l : L₁ t t'), (shape l).IsMap κ

namespace Ctx

variable {S S' : Sig} {O : Type} {φ : SigHom S S'} {κ : K → L}
  {L₁ : GTree S O K → GTree S' O K → Type} {L₂ : GTree S O L → GTree S' O L → Type}
  (m : LocalCast κ L₁ L₂)

/-- the result tree of the carried derivation -/
def tgtC : {T : GTree S O K} → {T' : GTree S' O K} → Ctx φ L₁ T T' → GTree S' O L
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.tgt l
  | _, _, .decision y h => .decision (φ.f y) fun b => tgtC (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => tgtC (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => tgtC (h i)

/-- the carried derivation -/
def mapC : {T : GTree S O K} → {T' : GTree S' O K} → (d : Ctx φ L₁ T T') →
    Ctx φ L₂ (T.mapP κ) (tgtC m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => .here (m.map l)
  | _, _, .decision y h => .decision y fun b => mapC (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => mapC (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => mapC (h i)

/-- the old result tree and the carried one have the same shape -/
def shapeC : {T : GTree S O K} → {T' : GTree S' O K} → (d : Ctx φ L₁ T T') →
    T'.SameShape (tgtC m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.shape l
  | _, _, .decision y h => .decision (φ.f y) fun b => shapeC (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => shapeC (h i)
  | _, _, .chance ι p h => .chance ι p (fun i => κ (p i)) fun i => shapeC (h i)

theorem isMapC : ∀ {T : GTree S O K} {T' : GTree S' O K} (d : Ctx φ L₁ T T'), (shapeC m d).IsMap κ
  | _, _, .outcome _ => trivial
  | _, _, .here l => m.isMap l
  | _, _, .decision _ h => fun b => isMapC (h b)
  | _, _, .ambiguity _ h => fun i => isMapC (h i)
  | _, _, .chance _ _ h => ⟨fun _ => rfl, fun i => isMapC (h i)⟩

theorem backC {bk₁ : ∀ {t : GTree S O K} {t' : GTree S' O K}, L₁ t t' → Path t' → Path t}
    {bk₂ : ∀ {t : GTree S O L} {t' : GTree S' O L}, L₂ t t' → Path t' → Path t}
    (hbk : ∀ {t t'} (l : L₁ t t') (q : Path t'),
      bk₂ (m.map l) ((m.shape l).transport q) = (ofMapP κ t).transport (bk₁ l q)) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (d : Ctx φ L₁ T T') (q : Path T'),
      (mapC m d).back bk₂ ((shapeC m d).transport q) = (ofMapP κ T).transport (d.back bk₁ q)
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q => hbk l q
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => congrArg (Path.cons _) (backC hbk (h b) q)
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (backC hbk (h i) q)
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (backC hbk (h i) q)

theorem localsC : ∀ {T : GTree S O K} {T' : GTree S' O K} (d : Ctx φ L₁ T T'),
    (mapC m d).locals = d.locals.map fun l => ⟨_, _, m.map l.2.2⟩
  | _, _, .outcome _ => rfl
  | _, _, .here _ => rfl
  | _, _, .decision _ h => by
      simp only [locals, mapC, List.map_flatMap]
      exact List.flatMap_congr fun b _ => localsC (h b)
  | _, _, .ambiguity _ h => by
      simp only [locals, mapC, List.map_flatMap]
      exact List.flatMap_congr fun i _ => localsC (h i)
  | _, _, .chance _ _ h => by
      simp only [locals, mapC, List.map_flatMap]
      exact List.flatMap_congr fun i _ => localsC (h i)

theorem mem_localsC {T : GTree S O K} {T' : GTree S' O K} (d : Ctx φ L₁ T T')
    {l' : Σ (t : GTree S O L) (t' : GTree S' O L), L₂ t t'} (h : l' ∈ (mapC m d).locals) :
    ∃ l ∈ d.locals, l' = ⟨_, _, m.map l.2.2⟩ := by
  rw [localsC] at h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
  exact ⟨l, hl, rfl⟩

end Ctx

/-! ### The local rewrites are carried -/

section locals
variable {S : Sig} {O : Type} (κ : K →+* L)

/-- (IST) steps carried -/
def IST.castP : {t t' : GTree S O K} → IST t t' → IST (t.mapP κ) (t'.mapP κ)
  | _, _, .amb t => .amb (t.mapP κ)
  | _, _, .chn p t => .chn (fun i => κ (p i)) (t.mapP κ)
  | _, _, .dec y hy child => .dec y hy fun a => (child a).mapP κ

def IST.localCast : LocalCast κ (IST (S := S) (O := O) (K := K)) (IST (S := S) (O := O) (K := L)) :=
  ⟨fun {_ t'} _ => t'.mapP κ, IST.castP κ, fun {_ t'} _ => ofMapP κ t', fun {_ t'} _ => ofMapP_isMap κ t'⟩

theorem IST.castP_bk : ∀ {t t' : GTree S O K} (l : IST t t') (q : Path t'),
    IST.bk (IST.castP κ l) ((ofMapP κ t').transport q) = (ofMapP κ t).transport (IST.bk l q)
  | _, _, .amb _, _ => rfl
  | _, _, .chn _ _, _ => rfl
  | _, _, .dec _ _ _, _ => rfl

theorem IST.castP_label? : ∀ {t t' : GTree S O K} (l : IST t t'), (IST.castP κ l).label? = l.label?
  | _, _, .amb _ => rfl
  | _, _, .chn _ _ => rfl
  | _, _, .dec _ _ _ => rfl

/-- (IZP) steps carried -/
def IZP.castP : {t t' : GTree S O K} → IZP t t' → IZP (t.mapP κ) (t'.mapP κ)
  | _, _, .zero ι p child h => .zero ι (fun j => κ (p j)) (fun j => (child j).mapP κ)
      (by show κ (p none) = 0; rw [h, map_zero])

def IZP.localCast : LocalCast κ (IZP (S := S) (O := O) (K := K)) (IZP (S := S) (O := O) (K := L)) :=
  ⟨fun {_ t'} _ => t'.mapP κ, IZP.castP κ, fun {_ t'} _ => ofMapP κ t', fun {_ t'} _ => ofMapP_isMap κ t'⟩

theorem IZP.castP_bk : ∀ {t t' : GTree S O K} (l : IZP t t') (q : Path t'),
    IZP.bk (IZP.castP κ l) ((ofMapP κ t').transport q) = (ofMapP κ t).transport (IZP.bk l q)
  | _, _, .zero _ _ _ _, .here => rfl
  | _, _, .zero _ _ _ _, .cons (.chn _) _ => rfl

theorem IZP.castP_removed : ∀ {t t' : GTree S O K} (l : IZP t t'),
    (IZP.castP κ l).removed = l.removed.mapP κ
  | _, _, .zero _ _ _ _ => rfl

/-- (IOA) steps carried -/
def IOA.castP : {t t' : GTree S O K} → IOA t t' → IOA (t.mapP κ) (t'.mapP κ)
  | _, _, .toAmb y child => .toAmb y fun a => (child a).mapP κ

def IOA.localCast : LocalCast κ (IOA (S := S) (O := O) (K := K)) (IOA (S := S) (O := O) (K := L)) :=
  ⟨fun {_ t'} _ => t'.mapP κ, IOA.castP κ, fun {_ t'} _ => ofMapP κ t', fun {_ t'} _ => ofMapP_isMap κ t'⟩

theorem IOA.castP_bk : ∀ {t t' : GTree S O K} (l : IOA t t') (q : Path t'),
    IOA.bk (IOA.castP κ l) ((ofMapP κ t').transport q) = (ofMapP κ t).transport (IOA.bk l q)
  | _, _, .toAmb _ _, .here => rfl
  | _, _, .toAmb _ _, .cons (.amb _) _ => rfl

theorem IOA.castP_label : ∀ {t t' : GTree S O K} (l : IOA t t'), (IOA.castP κ l).label = l.label
  | _, _, .toAmb _ _ => rfl

/-- (AMF) steps carried -/
def AMF.castP : {t t' : GTree S O K} → AMF t t' → AMF (t.mapP κ) (t'.mapP κ)
  | _, _, .remove ι child => .remove ι fun j => (child j).mapP κ

def AMF.localCast : LocalCast κ (AMF (S := S) (O := O) (K := K)) (AMF (S := S) (O := O) (K := L)) :=
  ⟨fun {_ t'} _ => t'.mapP κ, AMF.castP κ, fun {_ t'} _ => ofMapP κ t', fun {_ t'} _ => ofMapP_isMap κ t'⟩

theorem AMF.castP_bk : ∀ {t t' : GTree S O K} (l : AMF t t') (q : Path t'),
    AMF.bk (AMF.castP κ l) ((ofMapP κ t').transport q) = (ofMapP κ t).transport (AMF.bk l q)
  | _, _, .remove _ _, .here => rfl
  | _, _, .remove _ _, .cons (.amb _) _ => rfl

/-- (Reindex) steps carried -/
def Reindex.castP : {t t' : GTree S O K} → Reindex t t' → Reindex (t.mapP κ) (t'.mapP κ)
  | _, _, .amb ι ι' e child => .amb ι ι' e fun j => (child j).mapP κ
  | _, _, .chn ι ι' e p child => .chn ι ι' e (fun j => κ (p j)) fun j => (child j).mapP κ

def Reindex.localCast : LocalCast κ (Reindex (S := S) (O := O) (K := K)) (Reindex (S := S) (O := O) (K := L)) :=
  ⟨fun {_ t'} _ => t'.mapP κ, Reindex.castP κ, fun {_ t'} _ => ofMapP κ t', fun {_ t'} _ => ofMapP_isMap κ t'⟩

theorem Reindex.castP_bk : ∀ {t t' : GTree S O K} (l : Reindex t t') (q : Path t'),
    Reindex.bk (Reindex.castP κ l) ((ofMapP κ t').transport q) =
      (ofMapP κ t).transport (Reindex.bk l q)
  | _, _, .amb _ _ _ _, .here => rfl
  | _, _, .amb _ _ _ _, .cons (.amb _) _ => rfl
  | _, _, .chn _ _ _ _ _, .here => rfl
  | _, _, .chn _ _ _ _ _, .cons (.chn _) _ => rfl

end locals

/-! ### Invariance axioms are pulled back -/

namespace RF.IsCast

variable {κ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

theorem invariantUnder
    {L₁ : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk₁ : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L₁ t t' → Path t' → Path t}
    {L₂ : ∀ {S : Sig} {O : Type}, GTree S O L → GTree S O L → Type}
    {bk₂ : ∀ {S : Sig} {O : Type} {t t' : GTree S O L}, L₂ t t' → Path t' → Path t}
    {c₁ : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L₁ T T' → Prop}
    {c₂ : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O L), Ctx (SigHom.id S) L₂ T T' → Prop}
    (m : ∀ {S : Sig} {O : Type}, LocalCast κ (@L₁ S O) (@L₂ S O))
    (hbk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K} (l : L₁ t t') (q : Path t'),
      bk₂ (m.map l) ((m.shape l).transport q) = (ofMapP κ t).transport (bk₁ l q))
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (d : Ctx (SigHom.id S) L₁ T T'),
      c₁ I O S ag G T T' d → c₂ I O S ag G (T.mapP κ) (Ctx.tgtC m d) (Ctx.mapC m d))
    (h : R'.InvariantUnder L₂ bk₂ c₂) : R.InvariantUnder L₁ bk₁ c₁ := by
  intro I O _ S ag T T' hT hT' d ε _ G hcd q
  have hT₂ := (Ctx.isMapC m d).wf κ hκ hT'
  have e := h S ag (wf hκ hT) hT₂ (Ctx.mapC m d) ε G (hcond I O S ag G T T' d hcd)
    ((Ctx.shapeC m d).transport q)
  rw [Ctx.backC m hbk] at e
  have hb' := hc S ag T' _ (Ctx.shapeC m d) (Ctx.isMapC m d) ε G q
  refine ⟨fun ho => ?_, fun hd => ?_⟩
  · have e1 := e.1 ((isOutcome_transport _ q).trans ho)
    rw [hb'.1, hc.rb hκ _ _ hT] at e1
    exact hκ.injective e1
  · have e1 := e.2 ((isDecision_transport _ q).trans hd)
    rw [hb'.2, hc.rf hκ _ _ hT] at e1
    exact hκ.injective e1

theorem reindex (h : R'.Reindex) : R.Reindex := by
  unfold RF.Reindex at h ⊢
  exact hc.invariantUnder hκ (c₁ := fun _ _ _ _ _ _ _ _ _ => True) (c₂ := fun _ _ _ _ _ _ _ _ _ => True) (fun {S O} => Reindex.localCast (S := S) (O := O) κ)
    (fun l q => Reindex.castP_bk κ l q) (fun _ _ _ _ _ _ _ _ _ _ => trivial) h

theorem izp (h : R'.IZP) : R.IZP := by
  unfold RF.IZP at h ⊢
  exact hc.invariantUnder hκ (c₁ := fun _ _ _ _ _ _ _ _ _ => True) (c₂ := fun _ _ _ _ _ _ _ _ _ => True) (fun {S O} => IZP.localCast (S := S) (O := O) κ)
    (fun l q => IZP.castP_bk κ l q) (fun _ _ _ _ _ _ _ _ _ _ => trivial) h

theorem ist (h : R'.IST) : R.IST := by
  unfold RF.IST at h ⊢
  refine hc.invariantUnder hκ (c₁ := fun _ _ _ _ _ _ _ T' h => ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0)
    (c₂ := fun _ _ _ _ _ _ _ T' h => ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0)
    (fun {S O} => IST.localCast (S := S) (O := O) κ)
    (fun l q => IST.castP_bk κ l q) ?_ h
  intro I O _ S ag G T T' d hd l' hl' y hy
  obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
  rw [(Ctx.shapeC _ d).countLabel_eq]
  exact hd l hl y ((IST.castP_label? κ l.2.2) ▸ hy)

theorem izp' (h : R'.IZP') : R.IZP' := by
  unfold RF.IZP' at h ⊢
  refine hc.invariantUnder hκ (c₁ := fun _ _ _ _ _ _ _ T' h => ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 →
      T'.countLabel y = 0)
    (c₂ := fun _ _ _ _ _ _ _ T' h => ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 →
      T'.countLabel y = 0)
    (fun {S O} => IZP.localCast (S := S) (O := O) κ)
    (fun l q => IZP.castP_bk κ l q) ?_ h
  intro I O _ S ag G T T' d hd l' hl' y hy
  obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
  rw [(Ctx.shapeC _ d).countLabel_eq]
  refine hd l hl y ?_
  have : (IZP.castP κ l.2.2).removed.countLabel y ≠ 0 := hy
  rwa [IZP.castP_removed, (ofMapP κ _).countLabel_eq] at this

theorem ioaci (h : R'.IOAci) : R.IOAci := by
  unfold RF.IOAci at h ⊢
  refine hc.invariantUnder hκ (c₁ := fun _ _ _ _ ag G T T' h => ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧
      T.countLabel l.2.2.label = 1 ∧ T'.countLabel l.2.2.label = 0)
    (c₂ := fun _ _ _ _ ag G T T' h => ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧
      T.countLabel l.2.2.label = 1 ∧ T'.countLabel l.2.2.label = 0)
    (fun {S O} => IOA.localCast (S := S) (O := O) κ)
    (fun l q => IOA.castP_bk κ l q) ?_ h
  intro I O _ S ag G T T' d hd l' hl'
  obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
  have hl2 := hd l hl
  show ag (IOA.castP κ l.2.2).label ∉ G ∧ (T.mapP κ).countLabel (IOA.castP κ l.2.2).label = 1 ∧
    (Ctx.tgtC _ d).countLabel (IOA.castP κ l.2.2).label = 0
  rw [IOA.castP_label, (ofMapP κ T).countLabel_eq, (Ctx.shapeC _ d).countLabel_eq]
  exact hl2

theorem ioa (h : R'.IOA) : R.IOA := by
  unfold RF.IOA at h ⊢
  refine hc.invariantUnder hκ (c₁ := fun _ _ _ _ ag G _ _ h => ∀ l ∈ h.locals, ag l.2.2.label ∉ G)
    (c₂ := fun _ _ _ _ ag G _ _ h => ∀ l ∈ h.locals, ag l.2.2.label ∉ G)
    (fun {S O} => IOA.localCast (S := S) (O := O) κ)
    (fun l q => IOA.castP_bk κ l q) ?_ h
  intro I O _ S ag G T T' d hd l' hl'
  obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
  show ag (IOA.castP κ l.2.2).label ∉ G
  rw [IOA.castP_label]
  exact hd l hl

theorem amf (h : R'.AMF) : R.AMF := by
  intro I O _ S ag T T' hT hT' d ε _ G q hq
  have hT₂ := (Ctx.isMapC (AMF.localCast κ) d).wf κ hκ hT'
  have e := h S ag (wf hκ hT) hT₂ (Ctx.mapC (AMF.localCast κ) d) ε G
    ((Ctx.shapeC (AMF.localCast κ) d).transport q) ((isDecision_transport _ q).trans hq)
  rw [Ctx.backC (AMF.localCast κ) (fun l q => AMF.castP_bk κ l q),
    (hc S ag T' _ _ (Ctx.isMapC (AMF.localCast κ) d) ε G q).2, hc.rf hκ _ _ hT] at e
  exact hκ.le_iff_le.1 e

theorem not_reindex (h : ¬ R.Reindex) : ¬ R'.Reindex := fun h' => h (hc.reindex hκ h')
theorem not_izp (h : ¬ R.IZP) : ¬ R'.IZP := fun h' => h (hc.izp hκ h')
theorem not_ist (h : ¬ R.IST) : ¬ R'.IST := fun h' => h (hc.ist hκ h')
theorem not_izp' (h : ¬ R.IZP') : ¬ R'.IZP' := fun h' => h (hc.izp' hκ h')
theorem not_ioaci (h : ¬ R.IOAci) : ¬ R'.IOAci := fun h' => h (hc.ioaci hκ h')
theorem not_ioa (h : ¬ R.IOA) : ¬ R'.IOA := fun h' => h (hc.ioa hκ h')
theorem not_amf (h : ¬ R.AMF) : ¬ R'.AMF := fun h' => h (hc.amf hκ h')

end RF.IsCast

end Responsibility
