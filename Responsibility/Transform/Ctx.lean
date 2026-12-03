import Responsibility.RF

set_option linter.unusedSectionVars false

/-!
# Tree transformations: relabelling and local surgery

Most axioms of the paper state that a responsibility function is invariant under some
transformation of the tree (eliminating sure-thing nodes, pulling nested ambiguity nodes
together, cloning a possibility, …).  We describe such transformations *relationally*:
a `Ctx φ L T T'` derivation witnesses that `T'` is obtained from `T` by

* relabelling information sets along a signature morphism `φ : SigHom S S'` (a map of
  labels together with bijections of the action sets; the identity for most
  transformations), and
* applying the local rewrite `L` at any number of positions.

Every derivation yields a map `Ctx.back` sending positions of the new tree `T'` to positions
of the old tree `T`; the axioms then say that the responsibility at a new position equals
the responsibility at its image.  Describing surgery relationally, with the changed subtrees
given as *constructor arguments*, keeps all these maps free of type casts.
-/

namespace Responsibility

/-! ### Signature morphisms and relabelling -/

/-- a map of information-set labels together with bijections of their action sets -/
structure SigHom (S S' : Sig) where
  f : S.Y → S'.Y
  e : ∀ y, S.Act y ≃ S'.Act (f y)

namespace SigHom

variable {S S' : Sig}

/-- the identity morphism -/
def id (S : Sig) : SigHom S S := ⟨fun y => y, fun _ => Equiv.refl _⟩

/-- transport of actions along a morphism -/
def act (φ : SigHom S S') {y : S.Y} (a : S.Act y) : S'.Act (φ.f y) := φ.e y a

/-- transport of actions back along a morphism -/
def actBack (φ : SigHom S S') {y : S.Y} (b : S'.Act (φ.f y)) : S.Act y := (φ.e y).symm b

@[simp] theorem act_actBack (φ : SigHom S S') {y : S.Y} (b : S'.Act (φ.f y)) :
    φ.act (φ.actBack b) = b := (φ.e y).apply_symm_apply b

@[simp] theorem actBack_act (φ : SigHom S S') {y : S.Y} (a : S.Act y) :
    φ.actBack (φ.act a) = a := (φ.e y).symm_apply_apply a

@[simp] theorem id_f (y : S.Y) : (SigHom.id S).f y = y := rfl
@[simp] theorem id_act {y : S.Y} (a : S.Act y) : (SigHom.id S).act a = a := rfl
@[simp] theorem id_actBack {y : S.Y} (a : S.Act y) : (SigHom.id S).actBack a = a := rfl

end SigHom

variable {S S' : Sig} {O : Type} {K : Type}

/-- relabel every information set of a tree along a signature morphism -/
def GTree.relabel (φ : SigHom S S') : GTree S O K → GTree S' O K
  | .outcome o => .outcome o
  | .decision y child => .decision (φ.f y) fun b => (child (φ.actBack b)).relabel φ
  | .ambiguity ι child => .ambiguity ι fun i => (child i).relabel φ
  | .chance ι p child => .chance ι p fun i => (child i).relabel φ

/-- positions of a relabelled tree correspond to positions of the original -/
def Path.relabelBack (φ : SigHom S S') : {t : GTree S O K} → Path (t.relabel φ) → Path t
  | .outcome _, .here => .here
  | .decision _ _, .here => .here
  | .ambiguity _ _, .here => .here
  | .chance _ _ _, .here => .here
  | .decision _ _, .cons (.dec b) q => .cons (.dec (φ.actBack b)) (q.relabelBack φ)
  | .ambiguity _ _, .cons (.amb i) q => .cons (.amb i) (q.relabelBack φ)
  | .chance _ _ _, .cons (.chn i) q => .cons (.chn i) (q.relabelBack φ)

/-- adding a fresh label with action shape `ι` to a signature; reducible, and with the action
shapes given by `Option.casesOn`, so that the new label type and the action types of the old
labels are transparent at reducible transparency -/
@[reducible] def Sig.addLabel (S : Sig) (ι : Ix) : Sig where
  Y := Option S.Y
  ys := none :: S.ys.map some
  mem_ys := by
    rintro (_ | y)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (S.mem_ys y))
  act := fun y => Option.casesOn (motive := fun _ => Ix) y ι S.act

/-- the inclusion of the old labels -/
def Sig.addLabelHom (S : Sig) (ι : Ix) : SigHom S (S.addLabel ι) :=
  ⟨some, fun _ => Equiv.refl _⟩

/-! ### Context closure of a local rewrite -/

/-- `Ctx φ L T T'`: `T'` arises from `T` by relabelling along `φ` and applying the local
rewrite `L` at some positions (`L` relates a subtree of `T` to the subtree replacing it,
already expressed over the new signature). -/
inductive Ctx (φ : SigHom S S') (L : GTree S O K → GTree S' O K → Type) :
    GTree S O K → GTree S' O K → Type
  | outcome (o : O) : Ctx φ L (.outcome o) (.outcome o)
  | here {T : GTree S O K} {T' : GTree S' O K} (l : L T T') : Ctx φ L T T'
  | decision (y : S.Y) {child : S.Act y → GTree S O K} {child' : S'.Act (φ.f y) → GTree S' O K}
      (h : ∀ b, Ctx φ L (child (φ.actBack b)) (child' b)) :
      Ctx φ L (.decision y child) (.decision (φ.f y) child')
  | ambiguity (ι : Ix) {child : ι.T → GTree S O K} {child' : ι.T → GTree S' O K}
      (h : ∀ i, Ctx φ L (child i) (child' i)) :
      Ctx φ L (.ambiguity ι child) (.ambiguity ι child')
  | chance (ι : Ix) (p : ι.T → K) {child : ι.T → GTree S O K} {child' : ι.T → GTree S' O K}
      (h : ∀ i, Ctx φ L (child i) (child' i)) :
      Ctx φ L (.chance ι p child) (.chance ι p child')

namespace Ctx

variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

/-- the derivation that only relabels -/
def ofRelabel (φ : SigHom S S') (L : GTree S O K → GTree S' O K → Type) :
    (T : GTree S O K) → Ctx φ L T (T.relabel φ)
  | .outcome o => .outcome o
  | .decision y child => .decision y fun b => ofRelabel φ L (child (φ.actBack b))
  | .ambiguity ι child => .ambiguity ι fun i => ofRelabel φ L (child i)
  | .chance ι p child => .chance ι p fun i => ofRelabel φ L (child i)

/-- positions of the new tree mapped back to the old tree, given the corresponding map
for the local rewrite -/
def back (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t) :
    {T : GTree S O K} → {T' : GTree S' O K} → Ctx φ L T T' → Path T' → Path T
  | _, _, .outcome _, _ => .here
  | _, _, .here l, q => bk l q
  | _, _, .decision _ _, .here => .here
  | _, _, .decision _ h, .cons (.dec b) q => .cons (.dec (φ.actBack b)) ((h b).back bk q)
  | _, _, .ambiguity _ _, .here => .here
  | _, _, .ambiguity _ h, .cons (.amb i) q => .cons (.amb i) ((h i).back bk q)
  | _, _, .chance _ _ _, .here => .here
  | _, _, .chance _ _ h, .cons (.chn i) q => .cons (.chn i) ((h i).back bk q)

/-- the local rewrite steps used in a derivation -/
def locals : {T : GTree S O K} → {T' : GTree S' O K} → Ctx φ L T T' →
    List (Σ (t : GTree S O K) (t' : GTree S' O K), L t t')
  | _, _, .outcome _ => []
  | _, _, .here l => [⟨_, _, l⟩]
  | .decision y _, _, .decision _ h =>
      (S'.act (φ.f y)).elems.flatMap fun b => (h b).locals
  | .ambiguity ι _, _, .ambiguity _ h => ι.elems.flatMap fun i => (h i).locals
  | .chance ι _ _, _, .chance _ _ h => ι.elems.flatMap fun i => (h i).locals

end Ctx

/-! ### Casting positions along equalities of trees -/

/-- transport a position along an equality of trees -/
def Path.cast {t t' : GTree S O K} (h : t = t') (p : Path t) : Path t' := h ▸ p

@[simp] theorem Path.cast_rfl {t : GTree S O K} (p : Path t) : p.cast rfl = p := rfl

theorem Path.subtree_cast {t t' : GTree S O K} (h : t = t') (p : Path t) :
    (p.cast h).subtree = p.subtree := by
  subst h
  rfl

end Responsibility
