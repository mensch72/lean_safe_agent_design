import Responsibility.Results.OIMVerdicts
import Responsibility.Results.CastCtx2

/-!
# (ICC), (ICCd), (ICP): cloned chance and ambiguity branches

**(ICC) independence of cloned chances (new).**  The chance analogue of (ICPs): a successor `U`
(probability `p`) of a chance node is replaced by two copies of `U` with probabilities `a`, `b`,
`a + b = p`; the copies carry the same labels, so the decision nodes of both copies lie in the
same information sets.  `Responsibility.ICC` is the local rewrite (the distinguished successor is
the `none` of an `Option`-shaped index, as for (IZP)); positions of the cloned tree map back
along `ICC.bk` (both copies to `U`).  `RF.ICC` is invariance under it, stated with
`RF.InvariantUnder` exactly like (ICPs).

**The distinct-label forms (ICCd), (ICP) (new).**  The copy carries fresh labels of the same
agents with the same actions, so its decision nodes form their own information sets.  Encoded as
for (OIM): the same-label clone `T'` (a derivation `d` of `ICC`, resp. of `ICP`, with exactly one
rewrite) is the *merge* of the distinct-label tree `T₁` along a label map `φ` (`m : TIso φ id T₁
T'`, `ag (φ.f y) = ag₁ y`), and `FreshB` says that two nodes of `T'` with the same label have the
same label in `T₁` iff both or neither lie in the copy (`Ctx.mark`): exactly the copy's labels are
fresh.  Values at a position `q` of `T'` compare `T₁` at `m.back q` with `T` at `d.back q`.

**(ICCdOut), (ICPOut)**: the merge spares the group's labels (`SigHom.GInj`, as in (OIM));
equivalently (for a signature without unused labels) the copy contains no decision node of `G`.

**Relations** (`RF.iccdLe_of_icc_oim`, `RF.icpLe_of_icps_oim`): (ICC) ∧ (OIM) ⇒ (ICCdLe), the
inequality form of (ICCdOut): at outcomes the merged value is at most the distinct-label value;
likewise (ICPs) ∧ (OIM) ⇒ (ICPLe).  Trivially (ICCdOut) ⇒ (ICCdLe), (ICPOut) ⇒ (ICPLe).

**Cast.**  `RF.IsCast.icc`, `RF.IsCast.iccd`, `RF.IsCast.icp` (and the `not_` forms): a
counterexample over `ℚ` refutes the axiom over every ordered field.  The carried merge is
`TIso.ofShape`.  Verdicts: `Results/ICCVerdicts.lean`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The local rewrite -/

section rewrite
variable {S : Sig} {O : Type}

/-- the cloned chance node: successor `none` (probability `p none`) is replaced by two copies with
probabilities `a` (index `none`) and `b` (index `some none`) -/
@[reducible] def ICC.tgt (ι : Ix) (p : (Ix.opt ι).T → K) (child : (Ix.opt ι).T → GTree S O K)
    (a b : K) : GTree S O K :=
  .chance (.opt (.opt ι)) (fun j => j.elim a fun k => k.elim b fun i => p (some i))
    fun j => j.elim (child none) child

/-- (ICC) a successor of a chance node is cloned, its probability split between the copies -/
inductive ICC : GTree S O K → GTree S O K → Type
  | clone (ι : Ix) (p : (Ix.opt ι).T → K) (child : (Ix.opt ι).T → GTree S O K) (a b : K)
      (hab : a + b = p none) :
      ICC (.chance (.opt ι) p child) (ICC.tgt ι p child a b)

/-- both copies correspond to the original successor -/
def ICC.bk : {t t' : GTree S O K} → ICC t t' → Path t' → Path t
  | _, _, .clone _ _ _ _ _ _, .here => .here
  | _, _, .clone _ _ _ _ _ _, .cons (.chn none) q => .cons (.chn none) q
  | _, _, .clone _ _ _ _ _ _, .cons (.chn (some k)) q => .cons (.chn k) q

/-- the positions inside the copy (index `some none`) -/
def ICC.inCopy : {t t' : GTree S O K} → ICC t t' → Path t' → Bool
  | _, _, .clone _ _ _ _ _ _, .here => false
  | _, _, .clone _ _ _ _ _ _, .cons (.chn none) _ => false
  | _, _, .clone _ _ _ _ _ _, .cons (.chn (some none)) _ => true
  | _, _, .clone _ _ _ _ _ _, .cons (.chn (some (some _))) _ => false

/-- the positions inside the copy made by the rewrite `ICP` (index `none`) -/
def ICP.inCopy : {t t' : GTree S O K} → ICP t t' → Path t' → Bool
  | _, _, .clone _ _ _, .here => false
  | _, _, .clone _ _ _, .cons (.amb none) _ => true
  | _, _, .clone _ _ _, .cons (.amb (some _)) _ => false

end rewrite

/-! ### Marks along a derivation, freshness of the copy's labels -/

section fresh
variable {S S' : Sig} {O : Type} {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

/-- a position lies in the copy made by one of the local rewrites (as marked by `cp`) -/
def Ctx.mark (cp : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Bool) :
    {T : GTree S O K} → {T' : GTree S' O K} → Ctx φ L T T' → Path T' → Bool
  | _, _, .outcome _, _ => false
  | _, _, .here l, q => cp l q
  | _, _, .decision _ _, .here => false
  | _, _, .decision _ h, .cons (.dec b) q => (h b).mark cp q
  | _, _, .ambiguity _ _, .here => false
  | _, _, .ambiguity _ h, .cons (.amb i) q => (h i).mark cp q
  | _, _, .chance _ _ _, .here => false
  | _, _, .chance _ _ h, .cons (.chn i) q => (h i).mark cp q

/-- **freshness**: two nodes of the merged tree `T'` with the same label have the same label in
`T₁` iff both or neither lie in the copy -/
def FreshB {S₁ : Sig} {φ : SigHom S₁ S'} {T₁ : GTree S₁ O K} {T' : GTree S' O K}
    (m : TIso φ id T₁ T') (mk : Path T' → Bool) : Bool :=
  S'.ys.all fun z => (positionsWithLabel z T').all fun q₁ => (positionsWithLabel z T').all fun q₂ =>
    decide ((m.back q₁).subtree.label? = (m.back q₂).subtree.label?) == (mk q₁ == mk q₂)

end fresh

/-! ### The axioms -/

namespace RF

variable (R : RF K)

/-- (ICC) cloning a successor of a chance node (splitting its probability between the copies,
which share their labels) changes nothing -/
def ICC : Prop := R.InvariantUnder Responsibility.ICC ICC.bk fun _ _ _ _ _ _ _ _ _ => True

/-- (ICCd) the same with fresh labels in the copy: `T₁` is the distinct-label tree, `T'` its merge
(the same-label clone of `T`); `R_b` at outcomes and `R_f` at decision nodes agree at
corresponding positions -/
def ICCd : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S₁ : Sig) (φ : SigHom S₁ S) (ag : OwnerMap S I) (ag₁ : OwnerMap S₁ I),
    (∀ y, ag (φ.f y) = ag₁ y) →
    ∀ {T T' : GTree S O K} {T₁ : GTree S₁ O K} (d : Ctx (SigHom.id S) Responsibility.ICC T T')
      (m : TIso φ id T₁ T'), T.WF → T'.WF → T₁.WF → d.locals.length = 1 →
    FreshB m (d.mark ICC.inCopy) = true →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
      (q.subtree.isOutcome = true →
        R.Rb S₁ ag₁ T₁ ε G (m.back q) = R.Rb S ag T ε G (d.back ICC.bk q)) ∧
      (q.subtree.isDecision = true →
        R.Rf S₁ ag₁ T₁ ε G (m.back q) = R.Rf S ag T ε G (d.back ICC.bk q))

/-- (ICCdOut) (ICCd) where the merge spares the group's labels (the copy has no decision node of
the group) -/
def ICCdOut : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S₁ : Sig) (φ : SigHom S₁ S) (ag : OwnerMap S I) (ag₁ : OwnerMap S₁ I),
    (∀ y, ag (φ.f y) = ag₁ y) →
    ∀ {T T' : GTree S O K} {T₁ : GTree S₁ O K} (d : Ctx (SigHom.id S) Responsibility.ICC T T')
      (m : TIso φ id T₁ T'), T.WF → T'.WF → T₁.WF → d.locals.length = 1 →
    FreshB m (d.mark ICC.inCopy) = true →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), φ.GInj ag₁ G → ∀ q : Path T',
      (q.subtree.isOutcome = true →
        R.Rb S₁ ag₁ T₁ ε G (m.back q) = R.Rb S ag T ε G (d.back ICC.bk q)) ∧
      (q.subtree.isDecision = true →
        R.Rf S₁ ag₁ T₁ ε G (m.back q) = R.Rf S ag T ε G (d.back ICC.bk q))

/-- (ICCdLe) the inequality form of (ICCdOut) at outcomes: the merged value is at most the
distinct-label value -/
def ICCdLe : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S₁ : Sig) (φ : SigHom S₁ S) (ag : OwnerMap S I) (ag₁ : OwnerMap S₁ I),
    (∀ y, ag (φ.f y) = ag₁ y) →
    ∀ {T T' : GTree S O K} {T₁ : GTree S₁ O K} (d : Ctx (SigHom.id S) Responsibility.ICC T T')
      (m : TIso φ id T₁ T'), T.WF → T'.WF → T₁.WF → d.locals.length = 1 →
    FreshB m (d.mark ICC.inCopy) = true →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), φ.GInj ag₁ G → ∀ q : Path T',
      q.subtree.isOutcome = true → R.Rb S ag T ε G (d.back ICC.bk q) ≤ R.Rb S₁ ag₁ T₁ ε G (m.back q)

/-- (ICP) H&H's literal (ICP): a successor of an ambiguity node gets a copy with fresh labels -/
def ICP : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S₁ : Sig) (φ : SigHom S₁ S) (ag : OwnerMap S I) (ag₁ : OwnerMap S₁ I),
    (∀ y, ag (φ.f y) = ag₁ y) →
    ∀ {T T' : GTree S O K} {T₁ : GTree S₁ O K} (d : Ctx (SigHom.id S) Responsibility.ICP T T')
      (m : TIso φ id T₁ T'), T.WF → T'.WF → T₁.WF → d.locals.length = 1 →
    FreshB m (d.mark ICP.inCopy) = true →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
      (q.subtree.isOutcome = true →
        R.Rb S₁ ag₁ T₁ ε G (m.back q) = R.Rb S ag T ε G (d.back ICP.bk q)) ∧
      (q.subtree.isDecision = true →
        R.Rf S₁ ag₁ T₁ ε G (m.back q) = R.Rf S ag T ε G (d.back ICP.bk q))

/-- (ICPOut) (ICP) where the merge spares the group's labels -/
def ICPOut : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S₁ : Sig) (φ : SigHom S₁ S) (ag : OwnerMap S I) (ag₁ : OwnerMap S₁ I),
    (∀ y, ag (φ.f y) = ag₁ y) →
    ∀ {T T' : GTree S O K} {T₁ : GTree S₁ O K} (d : Ctx (SigHom.id S) Responsibility.ICP T T')
      (m : TIso φ id T₁ T'), T.WF → T'.WF → T₁.WF → d.locals.length = 1 →
    FreshB m (d.mark ICP.inCopy) = true →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), φ.GInj ag₁ G → ∀ q : Path T',
      (q.subtree.isOutcome = true →
        R.Rb S₁ ag₁ T₁ ε G (m.back q) = R.Rb S ag T ε G (d.back ICP.bk q)) ∧
      (q.subtree.isDecision = true →
        R.Rf S₁ ag₁ T₁ ε G (m.back q) = R.Rf S ag T ε G (d.back ICP.bk q))

/-- (ICPLe) the inequality form of (ICPOut) at outcomes -/
def ICPLe : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S₁ : Sig) (φ : SigHom S₁ S) (ag : OwnerMap S I) (ag₁ : OwnerMap S₁ I),
    (∀ y, ag (φ.f y) = ag₁ y) →
    ∀ {T T' : GTree S O K} {T₁ : GTree S₁ O K} (d : Ctx (SigHom.id S) Responsibility.ICP T T')
      (m : TIso φ id T₁ T'), T.WF → T'.WF → T₁.WF → d.locals.length = 1 →
    FreshB m (d.mark ICP.inCopy) = true →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), φ.GInj ag₁ G → ∀ q : Path T',
      q.subtree.isOutcome = true → R.Rb S ag T ε G (d.back ICP.bk q) ≤ R.Rb S₁ ag₁ T₁ ε G (m.back q)

variable {R}

/-! ### Relations -/

/-- **(ICC) ∧ (OIM) ⇒ (ICCdLe)**: the distinct-label clone is a split of the same-label clone
that spares the group, so (OIM) bounds the merged value by the distinct-label value, and (ICC)
identifies the merged value with the value in the original tree -/
theorem iccdLe_of_icc_oim (h1 : R.ICC) (h2 : R.OIM) : R.ICCdLe := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ _ _ ε _ G hG q hq
  have a := h2 S₁ S φ ag₁ ag hag G hG m hT₁ hT' ε q hq
  have b := (h1 S ag hT hT' d ε G trivial q).1 hq
  rw [← b]
  exact a

/-- **(ICPs) ∧ (OIM) ⇒ (ICPLe)** -/
theorem icpLe_of_icps_oim (h1 : R.ICPs) (h2 : R.OIM) : R.ICPLe := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ _ _ ε _ G hG q hq
  have a := h2 S₁ S φ ag₁ ag hag G hG m hT₁ hT' ε q hq
  have b := (h1 S ag hT hT' d ε G trivial q).1 hq
  rw [← b]
  exact a

theorem iccdLe_of_iccdOut (h : R.ICCdOut) : R.ICCdLe := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ hl hf ε _ G hG q hq
  exact ((h S S₁ φ ag ag₁ hag d m hT hT' hT₁ hl hf ε G hG q).1 hq).ge

theorem icpLe_of_icpOut (h : R.ICPOut) : R.ICPLe := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ hl hf ε _ G hG q hq
  exact ((h S S₁ φ ag ag₁ hag d m hT hT' hT₁ hl hf ε G hG q).1 hq).ge

theorem iccdOut_of_iccd (h : R.ICCd) : R.ICCdOut := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ hl hf ε _ G _ q
  exact h S S₁ φ ag ag₁ hag d m hT hT' hT₁ hl hf ε G q

theorem icpOut_of_icp (h : R.ICP) : R.ICPOut := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ hl hf ε _ G _ q
  exact h S S₁ φ ag ag₁ hag d m hT hT' hT₁ hl hf ε G q

end RF

/-! ### Carrying the rewrites and merges along a ring hom -/

section cast
variable {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L] (κ : K →+* L)

open GTree.SameShape

section icc
variable {S : Sig} {O : Type}

def ICC.tgtP : {t t' : GTree S O K} → ICC t t' → GTree S O L
  | _, _, .clone ι p child a b _ =>
      ICC.tgt ι (fun j => κ (p j)) (fun j => (child j).mapP κ) (κ a) (κ b)

def ICC.castP : {t t' : GTree S O K} → (l : ICC t t') → ICC (t.mapP κ) (ICC.tgtP κ l)
  | _, _, .clone ι p child a b hab =>
      .clone ι (fun j => κ (p j)) (fun j => (child j).mapP κ) (κ a) (κ b) (by rw [← map_add, hab])

def ICC.shapeP : {t t' : GTree S O K} → (l : ICC t t') → t'.SameShape (ICC.tgtP κ l)
  | _, _, .clone ι p child a b _ => .chance (.opt (.opt ι)) _ _ fun
      | none => ofMapP κ (child none)
      | some k => ofMapP κ (child k)

theorem ICC.shapeP_isMap : ∀ {t t' : GTree S O K} (l : ICC t t'), (ICC.shapeP κ l).IsMap κ
  | _, _, .clone _ _ child _ _ _ => ⟨fun j => by rcases j with _ | _ | _ <;> rfl, fun
      | none => ofMapP_isMap κ (child none)
      | some k => ofMapP_isMap κ (child k)⟩

def ICC.localCast : LocalCast κ (ICC (S := S) (O := O) (K := K)) (ICC (S := S) (O := O) (K := L)) :=
  ⟨ICC.tgtP κ, ICC.castP κ, ICC.shapeP κ, ICC.shapeP_isMap κ⟩

theorem ICC.castP_bk : ∀ {t t' : GTree S O K} (l : ICC t t') (q : Path t'),
    ICC.bk (ICC.castP κ l) ((ICC.shapeP κ l).transport q) = (ofMapP κ t).transport (ICC.bk l q)
  | _, _, .clone _ _ _ _ _ _, .here => rfl
  | _, _, .clone _ _ _ _ _ _, .cons (.chn none) _ => rfl
  | _, _, .clone _ _ _ _ _ _, .cons (.chn (some _)) _ => rfl

theorem ICC.castP_inCopy : ∀ {t t' : GTree S O K} (l : ICC t t') (q : Path t'),
    ICC.inCopy (ICC.castP κ l) ((ICC.shapeP κ l).transport q) = ICC.inCopy l q
  | _, _, .clone _ _ _ _ _ _, .here => rfl
  | _, _, .clone _ _ _ _ _ _, .cons (.chn none) _ => rfl
  | _, _, .clone _ _ _ _ _ _, .cons (.chn (some none)) _ => rfl
  | _, _, .clone _ _ _ _ _ _, .cons (.chn (some (some _))) _ => rfl

theorem ICP.castP_inCopy : ∀ {t t' : GTree S O K} (l : ICP t t') (q : Path t'),
    ICP.inCopy (ICP.castP κ l) ((ICP.shapeP κ l).transport q) = ICP.inCopy l q
  | _, _, .clone _ _ _, .here => rfl
  | _, _, .clone _ _ _, .cons (.amb none) _ => rfl
  | _, _, .clone _ _ _, .cons (.amb (some _)) _ => rfl

end icc

section merge
variable {S₁ S : Sig} {O : Type} {φ : SigHom S₁ S}

/-- a merge onto a tree carries over to the image of the split tree and any image of the merged
tree -/
def TIso.ofShape : {t₁ : GTree S₁ O K} → {t' : GTree S O K} → {t'' : GTree S O L} →
    TIso φ id t₁ t' → (s : t'.SameShape t'') → s.IsMap κ → TIso φ id (t₁.mapP κ) t''
  | _, _, _, .outcome o, .outcome _, _ => .outcome o
  | _, _, _, .decision y h, .decision _ hs, hm =>
      .decision y fun b => TIso.ofShape (h b) (hs b) (hm b)
  | _, _, _, .ambiguity ι h, .ambiguity _ hs, hm =>
      .ambiguity ι fun i => TIso.ofShape (h i) (hs i) (hm i)
  | _, _, _, .chance ι p h, .chance _ _ p'' hs, hm =>
      (funext fun i => (hm.1 i).symm : (fun i => κ (p i)) = p'') ▸
        .chance ι (fun i => κ (p i)) fun i => TIso.ofShape (h i) (hs i) (hm.2 i)

theorem TIso.ofShape_back : ∀ {t₁ : GTree S₁ O K} {t' : GTree S O K} {t'' : GTree S O L}
    (m : TIso φ id t₁ t') (s : t'.SameShape t'') (hm : s.IsMap κ) (q : Path t'),
    (TIso.ofShape κ m s hm).back (s.transport q) = (ofMapP κ t₁).transport (m.back q)
  | _, _, _, .outcome _, .outcome _, _, .here => rfl
  | _, _, _, .decision _ _, .decision _ _, _, .here => rfl
  | _, _, _, .decision _ h, .decision _ hs, hm, .cons (.dec b) q =>
      congrArg (Path.cons _) (TIso.ofShape_back (h b) (hs b) (hm b) q)
  | _, _, _, .ambiguity _ _, .ambiguity _ _, _, .here => rfl
  | _, _, _, .ambiguity _ h, .ambiguity _ hs, hm, .cons (.amb i) q =>
      congrArg (Path.cons _) (TIso.ofShape_back (h i) (hs i) (hm i) q)
  | _, _, _, .chance ι p h, .chance _ _ p'' hs, hm, q => by
      obtain ⟨h1, h2⟩ := hm
      have e : (fun i => κ (p i)) = p'' := funext fun i => (h1 i).symm
      subst e
      cases q with
      | here => rfl
      | cons s q =>
        cases s with
        | chn i => exact congrArg (Path.cons _) (TIso.ofShape_back (h i) (hs i) (h2 i) q)

theorem freshB_ofShape {T₁ : GTree S₁ O K} {T' : GTree S O K} {T'' : GTree S O L}
    (m : TIso φ id T₁ T') (s : T'.SameShape T'') (hm : s.IsMap κ) (mk : Path T' → Bool)
    (mk' : Path T'' → Bool) (hmk : ∀ q, mk' (s.transport q) = mk q) :
    FreshB (TIso.ofShape κ m s hm) mk' = FreshB m mk := by
  unfold FreshB
  refine congrArg (fun f => S.ys.all f) (funext fun z => ?_)
  rw [positions_eq z s, List.all_map]
  refine congrArg (fun f => List.all _ f) (funext fun q₁ => ?_)
  simp only [Function.comp_apply, List.all_map]
  refine congrArg (fun f => List.all _ f) (funext fun q₂ => ?_)
  simp only [Function.comp_apply, TIso.ofShape_back, label_transport, hmk]

end merge

section mark
variable {S S' : Sig} {O : Type} {φ : SigHom S S'}
  {L₁ : GTree S O K → GTree S' O K → Type} {L₂ : GTree S O L → GTree S' O L → Type}
  (m : LocalCast κ L₁ L₂)

theorem Ctx.mark_mapC {cp₁ : ∀ {t : GTree S O K} {t' : GTree S' O K}, L₁ t t' → Path t' → Bool}
    {cp₂ : ∀ {t : GTree S O L} {t' : GTree S' O L}, L₂ t t' → Path t' → Bool}
    (hcp : ∀ {t t'} (l : L₁ t t') (q : Path t'), cp₂ (m.map l) ((m.shape l).transport q) = cp₁ l q) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (d : Ctx φ L₁ T T') (q : Path T'),
      (Ctx.mapC m d).mark cp₂ ((Ctx.shapeC m d).transport q) = d.mark cp₁ q
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q => hcp l q
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => Ctx.mark_mapC hcp (h b) q
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => Ctx.mark_mapC hcp (h i) q
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => Ctx.mark_mapC hcp (h i) q

end mark

namespace RF.IsCast

variable {κ} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

theorem icc (h : R'.ICC) : R.ICC := by
  unfold RF.ICC at h ⊢
  exact hc.invariantUnder hκ (c₁ := fun _ _ _ _ _ _ _ _ _ => True)
    (c₂ := fun _ _ _ _ _ _ _ _ _ => True) (fun {S O} => ICC.localCast (S := S) (O := O) κ)
    (fun l q => ICC.castP_bk κ l q) (fun _ _ _ _ _ _ _ _ _ _ => trivial) h

theorem not_icc (h : ¬ R.ICC) : ¬ R'.ICC := fun h' => h (hc.icc hκ h')

theorem iccd (h : R'.ICCd) : R.ICCd := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ hlen hfr ε _ G q
  set lc := ICC.localCast (S := S) (O := O) κ
  have hT'₂ := (Ctx.isMapC lc d).wf κ hκ hT'
  have e := h S S₁ φ ag ag₁ hag (Ctx.mapC lc d) (TIso.ofShape κ m (Ctx.shapeC lc d) (Ctx.isMapC lc d))
    (wf hκ hT) hT'₂ (wf hκ hT₁) (by rw [Ctx.localsC, List.length_map, hlen])
    (by rw [freshB_ofShape κ m _ _ (d.mark ICC.inCopy) _
      (Ctx.mark_mapC κ lc (fun l q => ICC.castP_inCopy κ l q) d), hfr])
    ε G ((Ctx.shapeC lc d).transport q)
  rw [Ctx.backC lc (fun l q => ICC.castP_bk κ l q), TIso.ofShape_back] at e
  refine ⟨fun ho => ?_, fun hd => ?_⟩
  · have e1 := e.1 ((isOutcome_transport _ q).trans ho)
    rw [hc.rb hκ _ _ hT₁, hc.rb hκ _ _ hT] at e1
    exact hκ.injective e1
  · have e1 := e.2 ((isDecision_transport _ q).trans hd)
    rw [hc.rf hκ _ _ hT₁, hc.rf hκ _ _ hT] at e1
    exact hκ.injective e1

theorem not_iccd (h : ¬ R.ICCd) : ¬ R'.ICCd := fun h' => h (hc.iccd hκ h')

theorem icp (h : R'.ICP) : R.ICP := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' hT₁ hlen hfr ε _ G q
  set lc := ICP.localCast (S := S) (O := O) κ
  have hT'₂ := (Ctx.isMapC lc d).wf κ hκ hT'
  have e := h S S₁ φ ag ag₁ hag (Ctx.mapC lc d) (TIso.ofShape κ m (Ctx.shapeC lc d) (Ctx.isMapC lc d))
    (wf hκ hT) hT'₂ (wf hκ hT₁) (by rw [Ctx.localsC, List.length_map, hlen])
    (by rw [freshB_ofShape κ m _ _ (d.mark ICP.inCopy) _
      (Ctx.mark_mapC κ lc (fun l q => ICP.castP_inCopy κ l q) d), hfr])
    ε G ((Ctx.shapeC lc d).transport q)
  rw [Ctx.backC lc (fun l q => ICP.castP_bk κ l q), TIso.ofShape_back] at e
  refine ⟨fun ho => ?_, fun hd => ?_⟩
  · have e1 := e.1 ((isOutcome_transport _ q).trans ho)
    rw [hc.rb hκ _ _ hT₁, hc.rb hκ _ _ hT] at e1
    exact hκ.injective e1
  · have e1 := e.2 ((isDecision_transport _ q).trans hd)
    rw [hc.rf hκ _ _ hT₁, hc.rf hκ _ _ hT] at e1
    exact hκ.injective e1

theorem not_icp (h : ¬ R.ICP) : ¬ R'.ICP := fun h' => h (hc.icp hκ h')

end RF.IsCast

end cast

end Responsibility
