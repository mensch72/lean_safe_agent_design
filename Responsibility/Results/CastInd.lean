import Responsibility.Results.CastCtx3

/-!
# (IND) is pulled back along an order embedding

(IND) merges two nested decision nodes; its derivations relabel along `S.addLabelHom ι₀`, and
its source matches a successor function `fun a => Option.elim a A B`.  As in
`Results/CastCtx3.lean` the rewrite is carried with shape correspondences for both sides
(`LocalCastA`), now for derivations along `S.addLabelHom ι₀` (`Ctx.srcA`, `Ctx.mapA`, …).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

/-- `κ` carries the local rewrites `L₁` over `K` (from `S` to `S.addLabel ι₀`) to the local
rewrites `L₂` over `L`, with shape correspondences for both sides -/
structure LocalCastA {S : Sig} {ι₀ : Ix} {O : Type} (κ : K → L)
    (L₁ : GTree S O K → GTree (S.addLabel ι₀) O K → Type)
    (L₂ : GTree S O L → GTree (S.addLabel ι₀) O L → Type) where
  src : ∀ {t t'}, L₁ t t' → GTree S O L
  tgt : ∀ {t t'}, L₁ t t' → GTree (S.addLabel ι₀) O L
  map : ∀ {t t'} (l : L₁ t t'), L₂ (src l) (tgt l)
  srcShape : ∀ {t t'} (l : L₁ t t'), t.SameShape (src l)
  shape : ∀ {t t'} (l : L₁ t t'), t'.SameShape (tgt l)
  srcIsMap : ∀ {t t'} (l : L₁ t t'), (srcShape l).IsMap κ
  isMap : ∀ {t t'} (l : L₁ t t'), (shape l).IsMap κ

namespace Ctx

variable {S : Sig} {ι₀ : Ix} {O : Type} {κ : K → L}
  {L₁ : GTree S O K → GTree (S.addLabel ι₀) O K → Type}
  {L₂ : GTree S O L → GTree (S.addLabel ι₀) O L → Type}
  (m : LocalCastA κ L₁ L₂)

def srcA : {T : GTree S O K} → {T' : GTree (S.addLabel ι₀) O K} →
    Ctx (S.addLabelHom ι₀) L₁ T T' → GTree S O L
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.src l
  | _, _, .decision y h => .decision y fun b => srcA (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => srcA (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => srcA (h i)

def tgtA : {T : GTree S O K} → {T' : GTree (S.addLabel ι₀) O K} →
    Ctx (S.addLabelHom ι₀) L₁ T T' → GTree (S.addLabel ι₀) O L
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.tgt l
  | _, _, .decision y h => .decision ((S.addLabelHom ι₀).f y) fun b => tgtA (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => tgtA (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => tgtA (h i)

def mapA : {T : GTree S O K} → {T' : GTree (S.addLabel ι₀) O K} →
    (d : Ctx (S.addLabelHom ι₀) L₁ T T') → Ctx (S.addLabelHom ι₀) L₂ (srcA m d) (tgtA m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => .here (m.map l)
  | _, _, .decision y h => .decision y fun b => mapA (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => mapA (h i)
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => mapA (h i)

def srcShapeA : {T : GTree S O K} → {T' : GTree (S.addLabel ι₀) O K} →
    (d : Ctx (S.addLabelHom ι₀) L₁ T T') → T.SameShape (srcA m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.srcShape l
  | _, _, .decision y h => .decision y fun b => srcShapeA (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => srcShapeA (h i)
  | _, _, .chance ι p h => .chance ι p (fun i => κ (p i)) fun i => srcShapeA (h i)

def shapeA : {T : GTree S O K} → {T' : GTree (S.addLabel ι₀) O K} →
    (d : Ctx (S.addLabelHom ι₀) L₁ T T') → T'.SameShape (tgtA m d)
  | _, _, .outcome o => .outcome o
  | _, _, .here l => m.shape l
  | _, _, .decision y h => .decision ((S.addLabelHom ι₀).f y) fun b => shapeA (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => shapeA (h i)
  | _, _, .chance ι p h => .chance ι p (fun i => κ (p i)) fun i => shapeA (h i)

theorem srcIsMapA : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι₀) O K}
    (d : Ctx (S.addLabelHom ι₀) L₁ T T'), (srcShapeA m d).IsMap κ
  | _, _, .outcome _ => trivial
  | _, _, .here l => m.srcIsMap l
  | _, _, .decision _ h => fun b => srcIsMapA (h b)
  | _, _, .ambiguity _ h => fun i => srcIsMapA (h i)
  | _, _, .chance _ _ h => ⟨fun _ => rfl, fun i => srcIsMapA (h i)⟩

theorem isMapA : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι₀) O K}
    (d : Ctx (S.addLabelHom ι₀) L₁ T T'), (shapeA m d).IsMap κ
  | _, _, .outcome _ => trivial
  | _, _, .here l => m.isMap l
  | _, _, .decision _ h => fun b => isMapA (h b)
  | _, _, .ambiguity _ h => fun i => isMapA (h i)
  | _, _, .chance _ _ h => ⟨fun _ => rfl, fun i => isMapA (h i)⟩

theorem backA {bk₁ : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι₀) O K}, L₁ t t' → Path t' → Path t}
    {bk₂ : ∀ {t : GTree S O L} {t' : GTree (S.addLabel ι₀) O L}, L₂ t t' → Path t' → Path t}
    (hbk : ∀ {t t'} (l : L₁ t t') (q : Path t'),
      bk₂ (m.map l) ((m.shape l).transport q) = (m.srcShape l).transport (bk₁ l q)) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι₀) O K} (d : Ctx (S.addLabelHom ι₀) L₁ T T')
      (q : Path T'),
      (mapA m d).back bk₂ ((shapeA m d).transport q) = (srcShapeA m d).transport (d.back bk₁ q)
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q => hbk l q
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => congrArg (Path.cons _) (backA hbk (h b) q)
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (backA hbk (h i) q)
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (backA hbk (h i) q)

theorem localPositionsA : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι₀) O K}
    (d : Ctx (S.addLabelHom ι₀) L₁ T T'),
    (mapA m d).localPositions = d.localPositions.map (shapeA m d).transport
  | _, _, .outcome _ => rfl
  | _, _, .here l => by
      show [Path.here] = [(m.shape l).transport .here]
      rw [transport_here]
  | _, _, .decision _ h => by
      simp only [localPositions, mapA, List.map_flatMap, List.map_map]
      refine List.flatMap_congr fun b _ => ?_
      erw [localPositionsA (h b)]
      generalize (h b).localPositions = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (_ :: ·) ih
  | _, _, .ambiguity _ h => by
      simp only [localPositions, mapA, List.map_flatMap, List.map_map]
      refine List.flatMap_congr fun i _ => ?_
      erw [localPositionsA (h i)]
      generalize (h i).localPositions = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (_ :: ·) ih
  | _, _, .chance _ _ h => by
      simp only [localPositions, mapA, List.map_flatMap, List.map_map]
      refine List.flatMap_congr fun i _ => ?_
      erw [localPositionsA (h i)]
      generalize (h i).localPositions = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (_ :: ·) ih

end Ctx

/-! ### The (IND) rewrite -/

section ind
variable {S : Sig} {O : Type} (κ : K →+* L) {y' : S.Y} {ι : Ix}

/-- the shape of the source of a merger -/
def IND.shSrc (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a (.decision (some y') child') other).SameShape
      (GTree.decision (S := S.addLabel (.opt ι)) none fun a =>
        Option.elim a (.decision (some y') fun c => (child' c).mapP κ) fun i => (other i).mapP κ) :=
  GTree.SameShape.decision (S := S.addLabel (.opt ι)) none fun a => match a with
    | none => GTree.SameShape.decision (S := S.addLabel (.opt ι)) (some y') fun c => ofMapP κ (child' c)
    | some i => ofMapP κ (other i)

/-- the shape of the result of a merger -/
def IND.shTgt (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (GTree.decision (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) none fun j => Sum.elim
        (fun c => (child' c).relabel ((S.addLabel (.opt ι)).addLabelHom _))
        (fun i => (other i).relabel ((S.addLabel (.opt ι)).addLabelHom _)) j).SameShape
      (GTree.decision (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) none fun j => Sum.elim
        (fun c => ((child' c).mapP κ).relabel ((S.addLabel (.opt ι)).addLabelHom _))
        (fun i => ((other i).mapP κ).relabel ((S.addLabel (.opt ι)).addLabelHom _)) j) :=
  GTree.SameShape.decision (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) none fun j =>
    match j with
    | Sum.inl c => relabelMap κ _ (child' c)
    | Sum.inr i => relabelMap κ _ (other i)

theorem IND.shSrc_isMap (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) : (IND.shSrc κ child' other).IsMap κ :=
  fun a => match a with
    | none => fun c => ofMapP_isMap κ (child' c)
    | some i => ofMapP_isMap κ (other i)

theorem IND.shTgt_isMap (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) : (IND.shTgt κ child' other).IsMap κ :=
  fun j => match j with
    | Sum.inl c => relabelMap_isMap κ _ (child' c)
    | Sum.inr i => relabelMap_isMap κ _ (other i)

def IND.srcP : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} → IND y' ι t t' →
    GTree (S.addLabel (.opt ι)) O L
  | _, _, .merge child' other => .decision none fun a =>
      Option.elim a (.decision (some y') fun c => (child' c).mapP κ) fun i => (other i).mapP κ

def IND.tgtP : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} → IND y' ι t t' →
    GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O L
  | _, _, .merge child' other => .decision none fun j => Sum.elim
      (fun c => ((child' c).mapP κ).relabel ((S.addLabel (.opt ι)).addLabelHom _))
      (fun i => ((other i).mapP κ).relabel ((S.addLabel (.opt ι)).addLabelHom _)) j

def IND.castP : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} → (l : IND y' ι t t') →
    IND y' ι (IND.srcP κ l) (IND.tgtP κ l)
  | _, _, .merge child' other => .merge (fun c => (child' c).mapP κ) fun i => (other i).mapP κ

def IND.srcShapeP : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} → (l : IND y' ι t t') →
    t.SameShape (IND.srcP κ l)
  | _, _, .merge child' other => IND.shSrc κ child' other

def IND.shapeP : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} → (l : IND y' ι t t') →
    t'.SameShape (IND.tgtP κ l)
  | _, _, .merge child' other => IND.shTgt κ child' other

theorem IND.srcShapeP_isMap : ∀ {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t'),
    (IND.srcShapeP κ l).IsMap κ
  | _, _, .merge child' other => IND.shSrc_isMap κ child' other

theorem IND.shapeP_isMap : ∀ {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t'),
    (IND.shapeP κ l).IsMap κ
  | _, _, .merge child' other => IND.shTgt_isMap κ child' other

variable (y' ι) in
def IND.localCast :
    LocalCastA κ (IND (S := S) (O := O) (K := K) y' ι) (IND (S := S) (O := O) (K := L) y' ι) :=
  ⟨IND.srcP κ, IND.tgtP κ, IND.castP κ, IND.srcShapeP κ, IND.shapeP κ, IND.srcShapeP_isMap κ,
    IND.shapeP_isMap κ⟩

theorem IND.castA_bk : ∀ {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q : Path t'),
    IND.bk (IND.castP κ l) ((IND.shapeP κ l).transport q) = (IND.srcShapeP κ l).transport (IND.bk l q)
  | _, _, .merge _ _, .here => rfl
  | _, _, .merge child' _, .cons (.dec (Sum.inl c)) q =>
      congrArg (Path.cons _) (congrArg (Path.cons _) (relabelMap_back κ _ (child' c) q))
  | _, _, .merge _ other, .cons (.dec (Sum.inr i)) q =>
      congrArg (Path.cons _) (relabelMap_back κ _ (other i) q)

end ind

namespace RF.IsCast

variable {κ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

theorem ind (h : R'.IND) : R.IND := by
  intro I O _ S y' ι ag T T' hT hT' d ε _ G hag h1 h2 h3 h4 h5 q
  set m := IND.localCast (S := S) (O := O) κ y' ι
  have hT₁ := (Ctx.srcIsMapA m d).wf κ hκ hT
  have hT₂ := (Ctx.isMapA m d).wf κ hκ hT'
  have e := h S y' ι ag hT₁ hT₂ (Ctx.mapA m d) ε G hag
    (((Ctx.srcShapeA m d).countLabel_eq _).trans h1) (((Ctx.srcShapeA m d).countLabel_eq _).trans h2)
    (((Ctx.shapeA m d).countLabel_eq _).trans h3) (((Ctx.shapeA m d).countLabel_eq _).trans h4)
    (((Ctx.shapeA m d).countLabel_eq _).trans h5) ((Ctx.shapeA m d).transport q)
  rw [Ctx.backA m (fun l q => IND.castA_bk κ l q)] at e
  have hb' := hc _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' _ (Ctx.shapeA m d) (Ctx.isMapA m d) ε G q
  have hb := hc _ ag T _ (Ctx.srcShapeA m d) (Ctx.srcIsMapA m d) ε G (d.back IND.bk q)
  refine ⟨fun ho => ?_, fun hd hq => ?_⟩
  · have e1 := e.1 ((isOutcome_transport _ q).trans ho)
    rw [hb'.1, hb.1] at e1
    exact hκ.injective e1
  · have e1 := e.2 ((isDecision_transport _ q).trans hd) (by
      rw [Ctx.localPositionsA]
      intro hm
      obtain ⟨r, hr, e⟩ := List.mem_map.1 hm
      exact hq (transport_injective _ e ▸ hr))
    rw [hb'.2, hb.2] at e1
    exact hκ.injective e1

theorem not_ind (h : ¬ R.IND) : ¬ R'.IND := fun h' => h (hc.ind hκ h')

end RF.IsCast

end Responsibility
