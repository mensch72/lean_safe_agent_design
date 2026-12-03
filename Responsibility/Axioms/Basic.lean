import Responsibility.Transform.Local

set_option linter.unusedSectionVars false

/-!
# Auxiliary notions for the axioms

Predicates on positions and trees used in the statements of the axioms: outcome and
decision positions, concatenation of paths, whether a path follows a strategy, the decision
history of a path, trees without uncertainty nodes, and the generic form of an invariance
axiom under a local rewrite.
-/

namespace Responsibility

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `true` iff the root of `t` is an outcome node -/
def GTree.isOutcome : GTree S O K → Bool
  | .outcome _ => true
  | _ => false

/-- `true` iff the root of `t` is a decision node -/
def GTree.isDecision : GTree S O K → Bool
  | .decision _ _ => true
  | _ => false

/-- `true` iff `t` contains no ambiguity and no chance node -/
def GTree.noUncertainty : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child => (S.act y).elems.all fun a => (child a).noUncertainty
  | .ambiguity _ _ => false
  | .chance _ _ _ => false

/-- `true` iff `t` contains at least one chance node -/
def GTree.hasChance : GTree S O K → Bool
  | .outcome _ => false
  | .decision y child => (S.act y).elems.any fun a => (child a).hasChance
  | .ambiguity ι child => ι.elems.any fun i => (child i).hasChance
  | .chance _ _ _ => true

/-- concatenation of a path with a path in the subtree it reaches -/
def Path.append : {t : GTree S O K} → (p : Path t) → Path p.subtree → Path t
  | _, .here, q => q
  | _, .cons s p, q => .cons s (p.append q)

@[simp] theorem Path.subtree_append {t : GTree S O K} (p : Path t) (q : Path p.subtree) :
    (p.append q).subtree = q.subtree := by
  induction p with
  | here => rfl
  | cons s p ih => exact ih q

/-- `true` iff at every decision node of the group on the path, the action taken is the one
prescribed by `σ` -/
def Path.follows {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (σ : Profile S) :
    {t : GTree S O K} → Path t → Bool
  | _, .here => true
  | .decision y _, .cons (.dec a) q => (!decide (ag y ∈ G) || decide (a = σ y)) && q.follows ag G σ
  | .ambiguity _ _, .cons (.amb _) q => q.follows ag G σ
  | .chance _ _ _, .cons (.chn _) q => q.follows ag G σ

/-- the (label, action) pairs of all decisions along a path -/
def Path.decHist : {t : GTree S O K} → Path t → List (Σ y : S.Y, S.Act y)
  | _, .here => []
  | .decision y _, .cons (.dec a) q => ⟨y, a⟩ :: q.decHist
  | .ambiguity _ _, .cons (.amb _) q => q.decHist
  | .chance _ _ _, .cons (.chn _) q => q.decHist

/-- the decision nodes on the path, with the choices taken there -/
def Path.decPrefixes {t : GTree S O K} (p : Path t) : List (Σ q : Path t, Step q.subtree) :=
  p.prefixes.filter fun x => x.1.subtree.isDecision

/-- the outcome at an outcome position -/
def Path.outcome? {t : GTree S O K} (p : Path t) : Option O :=
  match p.subtree with
  | .outcome o => some o
  | _ => none

/-- `p` is an outcome position whose outcome lies in `ε` -/
def Path.inEvent {t : GTree S O K} (ε : Event O) [DecidablePred ε] (p : Path t) : Prop :=
  ∃ o, p.outcome? = some o ∧ ε o

/-! ### Generic invariance under a local rewrite -/

/-- `R` is invariant under the signature-preserving local rewrite `L` (with back-map `bk`),
for all derivations satisfying `cond`: backward responsibility at an outcome position of the
new tree and forward responsibility at a decision position of the new tree equal those at
the corresponding position of the old tree. -/
def RF.InvariantUnder (R : RF K) (L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type)
    (bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), OwnerMap S I → Group I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) L T T') (ε : Event O) [DecidablePred ε] (G : Group I),
    cond I O S ag G T T' h → ∀ q : Path T',
      (q.subtree.isOutcome = true → R.Rb S ag T' ε G q = R.Rb S ag T ε G (h.back bk q)) ∧
        (q.subtree.isDecision = true → R.Rf S ag T' ε G q = R.Rf S ag T ε G (h.back bk q))

/-! ### Trees of the same shape, differing in chance probabilities only -/

variable {L : Type}

/-- `t.SameShape t'`: the two trees have the same nodes, labels, actions and outcomes and
differ at most in the probability vectors of their chance nodes.  The two trees may have
probabilities in different scalar types (`K`, `L`), which is used to transport trees along a
map of scalars (`GTree.mapP`); the distance `dist` is defined for `K = L`. -/
inductive GTree.SameShape : GTree S O K → GTree S O L → Type
  | outcome (o : O) : GTree.SameShape (.outcome o) (.outcome o)
  | decision (y : S.Y) {child : S.Act y → GTree S O K} {child' : S.Act y → GTree S O L}
      (h : ∀ a, GTree.SameShape (child a) (child' a)) :
      GTree.SameShape (.decision y child) (.decision y child')
  | ambiguity (ι : Ix) {child : ι.T → GTree S O K} {child' : ι.T → GTree S O L}
      (h : ∀ i, GTree.SameShape (child i) (child' i)) :
      GTree.SameShape (.ambiguity ι child) (.ambiguity ι child')
  | chance (ι : Ix) (p : ι.T → K) (p' : ι.T → L) {child : ι.T → GTree S O K}
      {child' : ι.T → GTree S O L}
      (h : ∀ i, GTree.SameShape (child i) (child' i)) :
      GTree.SameShape (.chance ι p child) (.chance ι p' child')

namespace GTree.SameShape

/-- positions of `t` correspond to positions of `t'` -/
def transport : {t : GTree S O K} → {t' : GTree S O L} → t.SameShape t' → Path t → Path t'
  | _, _, .outcome _, .here => .here
  | _, _, .decision _ _, .here => .here
  | _, _, .ambiguity _ _, .here => .here
  | _, _, .chance _ _ _ _, .here => .here
  | _, _, .decision _ h, .cons (.dec a) q => .cons (.dec a) ((h a).transport q)
  | _, _, .ambiguity _ h, .cons (.amb i) q => .cons (.amb i) ((h i).transport q)
  | _, _, .chance _ _ _ h, .cons (.chn i) q => .cons (.chn i) ((h i).transport q)

/-- the largest difference between corresponding probabilities -/
def dist : {t t' : GTree S O K} → t.SameShape t' → K
  | _, _, .outcome _ => 0
  | _, _, .decision y h => lmax (fun a => (h a).dist) (S.act y).elems
  | _, _, .ambiguity ι h => lmax (fun i => (h i).dist) ι.elems
  | _, _, .chance ι p p' h =>
      max (lmax (fun i => |p i - p' i|) ι.elems) (lmax (fun i => (h i).dist) ι.elems)

/-- the number of chance nodes whose probability vector differs between the two trees; H&H's
(PCont) (`RF.PCont`) varies one chance node at a time (`nodesChanged ≤ 1`) -/
def nodesChanged : {t t' : GTree S O K} → t.SameShape t' → ℕ
  | _, _, .outcome _ => 0
  | _, _, .decision y h => ((S.act y).elems.map fun a => (h a).nodesChanged).sum
  | _, _, .ambiguity ι h => (ι.elems.map fun i => (h i).nodesChanged).sum
  | _, _, .chance ι p p' h =>
      (if ι.elems.all (fun i => decide (p i = p' i)) then 0 else 1) +
        (ι.elems.map fun i => (h i).nodesChanged).sum

end GTree.SameShape

end Responsibility
