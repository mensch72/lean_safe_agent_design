import Responsibility.Transform.Ctx

set_option linter.unusedSectionVars false

/-!
# The local rewrites used by the axioms

Each transformation of the paper's independence and monotonicity axioms is a *local
rewrite* `L t t'` of a subtree `t` into `t'`, applied in context via `Ctx`.  For each we
also give the map `bk` sending positions of `t'` to positions of `t`.

Where the paper speaks of "a successor" or "an action" of a node, we fix the indexing so
that the distinguished element is the `none` of an `Option`-shaped index (or the removed
action is `e.symm none` for a bijection `e` onto an `Option` shape).  Together with the
re-indexing rewrite `Reindex` (and, for actions, relabelling along a `SigHom`), this loses
no generality: every node can first be re-indexed so that any chosen successor is `none`.

The two rewrites that need to look *two* levels down a decision node (`IATdec`, `IND`) are
stated for a node carrying a fresh label `none` of `S.addLabel (.opt ι)`, whose action set is
therefore *definitionally* `Option ι.T`; this keeps their back-maps free of casts.  Together
with relabelling this loses no generality.
-/

namespace Responsibility

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- re-index the successors of an ambiguity or chance node along a bijection -/
inductive Reindex : GTree S O K → GTree S O K → Type
  | amb (ι ι' : Ix) (e : ι'.T ≃ ι.T) (child : ι.T → GTree S O K) :
      Reindex (.ambiguity ι child) (.ambiguity ι' fun j => child (e j))
  | chn (ι ι' : Ix) (e : ι'.T ≃ ι.T) (p : ι.T → K) (child : ι.T → GTree S O K) :
      Reindex (.chance ι p child) (.chance ι' (fun j => p (e j)) fun j => child (e j))

def Reindex.bk : {t t' : GTree S O K} → Reindex t t' → Path t' → Path t
  | _, _, .amb _ _ _ _, .here => .here
  | _, _, .amb _ _ e _, .cons (.amb j) q => .cons (.amb (e j)) q
  | _, _, .chn _ _ _ _ _, .here => .here
  | _, _, .chn _ _ e _ _, .cons (.chn j) q => .cons (.chn (e j)) q

/-- (IST) a node with a single successor is replaced by that successor; for decision nodes
the action set must be a singleton -/
inductive IST : GTree S O K → GTree S O K → Type
  | amb (t : GTree S O K) : IST (.ambiguity (.fin 0) fun _ => t) t
  | chn (p : Fin 1 → K) (t : GTree S O K) : IST (.chance (.fin 0) p fun _ => t) t
  | dec (y : S.Y) (hy : ∀ a b : S.Act y, a = b) (child : S.Act y → GTree S O K) :
      IST (.decision y child) (child (S.act y).default)

def IST.bk : {t t' : GTree S O K} → IST t t' → Path t' → Path t
  | _, _, .amb _, q => .cons (.amb 0) q
  | _, _, .chn _ _, q => .cons (.chn 0) q
  | _, _, .dec y _ _, q => .cons (.dec (S.act y).default) q

/-- the label of an eliminated decision node, if any -/
def IST.label? : {t t' : GTree S O K} → IST t t' → Option S.Y
  | _, _, .amb _ => none
  | _, _, .chn _ _ => none
  | _, _, .dec y _ _ => some y

/-- (IZP) a successor of a chance node with probability zero is removed -/
inductive IZP : GTree S O K → GTree S O K → Type
  | zero (ι : Ix) (p : (Ix.opt ι).T → K) (child : (Ix.opt ι).T → GTree S O K) (h : p none = 0) :
      IZP (.chance (.opt ι) p child) (.chance ι (fun i => p (some i)) fun i => child (some i))

def IZP.bk : {t t' : GTree S O K} → IZP t t' → Path t' → Path t
  | _, _, .zero _ _ _ _, .here => .here
  | _, _, .zero _ _ _ _, .cons (.chn i) q => .cons (.chn (some i)) q

/-- the removed branch -/
def IZP.removed : {t t' : GTree S O K} → IZP t t' → GTree S O K
  | _, _, .zero _ _ child _ => child none

/-- the rewrite of (ICPs) and (ICP): a successor of an ambiguity node is cloned -/
inductive ICP : GTree S O K → GTree S O K → Type
  | clone (ι : Ix) (child : ι.T → GTree S O K) (i : ι.T) :
      ICP (.ambiguity ι child) (.ambiguity (.opt ι) fun j => j.elim (child i) child)

def ICP.bk : {t t' : GTree S O K} → ICP t t' → Path t' → Path t
  | _, _, .clone _ _ _, .here => .here
  | _, _, .clone _ _ i, .cons (.amb none) q => .cons (.amb i) q
  | _, _, .clone _ _ _, .cons (.amb (some j)) q => .cons (.amb j) q

/-- (INA) an ambiguity node directly below an ambiguity node is pulled into it -/
inductive INA : GTree S O K → GTree S O K → Type
  | flat (ι κ : Ix) (inner : κ.T → GTree S O K) (other : ι.T → GTree S O K) :
      INA (.ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other)
        (.ambiguity (.sum κ ι) fun j => j.elim inner other)

def INA.bk : {t t' : GTree S O K} → INA t t' → Path t' → Path t
  | _, _, .flat _ _ _ _, .here => .here
  | _, _, .flat _ _ _ _, .cons (.amb (.inl k)) q => .cons (.amb none) (.cons (.amb k) q)
  | _, _, .flat _ _ _ _, .cons (.amb (.inr i)) q => .cons (.amb (some i)) q

/-- (INP) a chance node directly below a chance node is pulled into it -/
inductive INP : GTree S O K → GTree S O K → Type
  | flat (ι κ : Ix) (p : (Ix.opt ι).T → K) (p' : κ.T → K) (inner : κ.T → GTree S O K)
      (other : ι.T → GTree S O K) :
      INP (.chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other)
        (.chance (.sum κ ι) (fun j => j.elim (fun k => p none * p' k) fun i => p (some i))
          fun j => j.elim inner other)

def INP.bk : {t t' : GTree S O K} → INP t t' → Path t' → Path t
  | _, _, .flat _ _ _ _ _ _, .here => .here
  | _, _, .flat _ _ _ _ _ _, .cons (.chn (.inl k)) q => .cons (.chn none) (.cons (.chn k) q)
  | _, _, .flat _ _ _ _ _ _, .cons (.chn (.inr i)) q => .cons (.chn (some i)) q

/-- (IAT), chance case: an ambiguity node directly below a chance node is pulled before it;
the chance node is copied once per possibility -/
inductive IATchn : GTree S O K → GTree S O K → Type
  | pull (ι κ : Ix) (p : (Ix.opt ι).T → K) (inner : κ.T → GTree S O K) (other : ι.T → GTree S O K) :
      IATchn (.chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other)
        (.ambiguity κ fun k => .chance (.opt ι) p fun j => j.elim (inner k) other)

/-- positions inside the `k`-th copy of the chance node, mapped back -/
def IATchn.bkCopy {ι κ : Ix} (p : (Ix.opt ι).T → K) (inner : κ.T → GTree S O K)
    (other : ι.T → GTree S O K) (k : κ.T) :
    Path (.chance (.opt ι) p fun j => j.elim (inner k) other) →
      Path (.chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other)
  | .here => .here
  | .cons (.chn none) q => .cons (.chn none) (.cons (.amb k) q)
  | .cons (.chn (some i)) q => .cons (.chn (some i)) q

def IATchn.bk : {t t' : GTree S O K} → IATchn t t' → Path t' → Path t
  | _, _, .pull _ _ _ _ _, .here => .here
  | _, _, .pull _ _ p inner other, .cons (.amb k) q => IATchn.bkCopy p inner other k q

/-- (IAT), decision case, stated for a complete-information decision node carrying the fresh
label `none` of `S.addLabel (.opt ι)` (any node can be brought into this form by relabelling),
whose action `none` leads to an ambiguity node: the ambiguity node is pulled before the
decision node, which is copied once per possibility; the copies share the label and hence
form one information set -/
inductive IATdec (ι κ : Ix) :
    GTree (S.addLabel (.opt ι)) O K → GTree (S.addLabel (.opt ι)) O K → Type
  | pull (inner : κ.T → GTree (S.addLabel (.opt ι)) O K) (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
      IATdec ι κ (.decision none fun a => Option.elim a (.ambiguity κ inner) other)
        (.ambiguity κ fun k => .decision none fun a => Option.elim a (inner k) other)

/-- a position below action `a` in the `k`-th copy of the decision node, mapped back into the
branch below `a` of the original node (through the ambiguity node if `a = none`) -/
def IATdec.liftOpt {ι κ : Ix} {inner : κ.T → GTree (S.addLabel (.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (.opt ι)) O K} (k : κ.T) :
    (a : Option ι.T) → Path (Option.elim a (inner k) other) →
      Path (Option.elim a (.ambiguity κ inner) other)
  | none, q => .cons (.amb k) q
  | some _, q => q

/-- positions inside the `k`-th copy of the decision node, mapped back -/
def IATdec.bkCopy {ι κ : Ix} {inner : κ.T → GTree (S.addLabel (.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (.opt ι)) O K} (k : κ.T) :
    Path (.decision none fun a => Option.elim a (inner k) other) →
      Path (.decision none fun a => Option.elim a (.ambiguity κ inner) other)
  | .here => .here
  | .cons (.dec a) q => .cons (.dec a) (IATdec.liftOpt k a q)

def IATdec.bk {ι κ : Ix} : {t t' : GTree (S.addLabel (.opt ι)) O K} → IATdec ι κ t t' →
    Path t' → Path t
  | _, _, .pull _ _, .here => .here
  | _, _, .pull _ _, .cons (.amb k) q => IATdec.bkCopy k q

/-- (IOA) a decision node becomes an ambiguity node with the same successors -/
inductive IOA : GTree S O K → GTree S O K → Type
  | toAmb (y : S.Y) (child : S.Act y → GTree S O K) : IOA (.decision y child) (.ambiguity (S.act y) child)

def IOA.bk : {t t' : GTree S O K} → IOA t t' → Path t' → Path t
  | _, _, .toAmb _ _, .here => .here
  | _, _, .toAmb _ _, .cons (.amb a) q => .cons (.dec a) q

/-- the label of the converted node -/
def IOA.label : {t t' : GTree S O K} → IOA t t' → S.Y
  | _, _, .toAmb y _ => y

/-- (AMF) a possibility of an ambiguity node is removed -/
inductive AMF : GTree S O K → GTree S O K → Type
  | remove (ι : Ix) (child : (Ix.opt ι).T → GTree S O K) :
      AMF (.ambiguity (.opt ι) child) (.ambiguity ι fun i => child (some i))

def AMF.bk : {t t' : GTree S O K} → AMF t t' → Path t' → Path t
  | _, _, .remove _ _, .here => .here
  | _, _, .remove _ _, .cons (.amb i) q => .cons (.amb (some i)) q

/-! ### Rewrites that change the signature -/

/-- (CAM), (PAM): the action `e.symm none` of a decision node with label `y` is removed;
the node gets the fresh label `none` of `S.addLabel ι`, everything else is relabelled -/
inductive CAM (ι : Ix) : GTree S O K → GTree (S.addLabel ι) O K → Type
  | remove (y : S.Y) (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K) :
      CAM ι (.decision y child)
        (.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))

def CAM.bk {ι : Ix} : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → CAM ι t t' →
    Path t' → Path t
  | _, _, .remove _ _ _, .here => .here
  | _, _, .remove _ e _, .cons (.dec i) q =>
      .cons (.dec (e.symm (some i))) (q.relabelBack (S.addLabelHom ι))

/-- the label of the node whose action was removed -/
def CAM.label {ι : Ix} : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → CAM ι t t' → S.Y
  | _, _, .remove y _ _ => y

/-- (IND): a complete-information decision node with the fresh label `none` of
`S.addLabel (.opt ι)` (any node can be brought into this form by relabelling) whose action
`none` leads to a complete-information decision node with label `some y'` of the same agent.
The inner node is pulled into the outer one; the merged node gets the fresh label `none` of
`(S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)`, whose actions are either an action of
the inner node (`inl`) or one of the remaining actions of the outer node (`inr`); everything
else is relabelled along the inclusion of labels -/
inductive IND (y' : S.Y) (ι : Ix) : GTree (S.addLabel (.opt ι)) O K →
    GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K → Type
  | merge (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
      (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
      IND y' ι (.decision none fun a => Option.elim a (.decision (some y') child') other)
        (.decision none fun j => Sum.elim
          (fun c => (child' c).relabel ((S.addLabel (.opt ι)).addLabelHom _))
          (fun i => (other i).relabel ((S.addLabel (.opt ι)).addLabelHom _)) j)

def IND.bk {y' : S.Y} {ι : Ix} : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} →
    IND y' ι t t' → Path t' → Path t
  | _, _, .merge _ _, .here => .here
  | _, _, .merge _ _, .cons (.dec (.inl c)) q =>
      .cons (.dec none) (.cons (.dec c) (q.relabelBack _))
  | _, _, .merge _ _, .cons (.dec (.inr i)) q => .cons (.dec (some i)) (q.relabelBack _)

/-! ### Positions of the local steps of a derivation -/

namespace Ctx

variable {S' : Sig} {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

/-- the positions (in the new tree) at which local rewrites were applied -/
def localPositions : {T : GTree S O K} → {T' : GTree S' O K} → Ctx φ L T T' → List (Path T')
  | _, _, .outcome _ => []
  | _, _, .here _ => [.here]
  | _, .decision _ _, .decision _ h =>
      (S'.act _).elems.flatMap fun b => (h b).localPositions.map (Path.cons (.dec b))
  | _, .ambiguity ι _, .ambiguity _ h =>
      ι.elems.flatMap fun i => (h i).localPositions.map (Path.cons (.amb i))
  | _, .chance ι _ _, .chance _ _ h =>
      ι.elems.flatMap fun i => (h i).localPositions.map (Path.cons (.chn i))

end Ctx

/-! ### Renaming outcomes -/

/-- rename the outcomes of a tree -/
def GTree.mapO {O' : Type} (g : O → O') : GTree S O K → GTree S O' K
  | .outcome o => .outcome (g o)
  | .decision y child => .decision y fun a => (child a).mapO g
  | .ambiguity ι child => .ambiguity ι fun i => (child i).mapO g
  | .chance ι p child => .chance ι p fun i => (child i).mapO g

/-- positions of the renamed tree correspond to positions of the original -/
def Path.mapOBack {O' : Type} (g : O → O') : {t : GTree S O K} → Path (t.mapO g) → Path t
  | .outcome _, .here => .here
  | .decision _ _, .here => .here
  | .ambiguity _ _, .here => .here
  | .chance _ _ _, .here => .here
  | .decision _ _, .cons (.dec a) q => .cons (.dec a) (q.mapOBack g)
  | .ambiguity _ _, .cons (.amb i) q => .cons (.amb i) (q.mapOBack g)
  | .chance _ _ _, .cons (.chn i) q => .cons (.chn i) (q.mapOBack g)

end Responsibility
