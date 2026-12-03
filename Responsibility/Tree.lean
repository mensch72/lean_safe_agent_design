import Responsibility.ListMinMax

set_option linter.unusedSectionVars false

/-!
# Multi-agent decision trees with ambiguity

This file formalises the "trees" of Heitzig & Hiller, *Degrees of individual and groupwise
backward and forward responsibility in extensive-form games with ambiguity* (Section 2).

## Design

* Children of ambiguity and chance nodes, as well as the actions of an information set, are
  indexed by **index shapes** `Ix`: `Fin (n+1)`, binary sums and `Option`s.  All shapes are
  nonempty, finite, have decidable equality and a computable enumeration.  Sums and options
  let the tree transformations of the axioms (flattening nested nodes, cloning or deleting
  a possibility, merging decisions) be written as definitional re-indexings, without casts.
* A **signature** `Sig` fixes the information-set labels `Y` and the action shape of each
  label.  Two decision nodes are information-equivalent iff they carry the same label, so a
  *strategy* is a function `(y : Y) → Act y` (a `Profile`) and consistency across
  information sets is automatic.  Which agent acts in which information set is a separate
  datum `ag : Y → I`.
* A **tree** `GTree S O` is an inductive type with outcome leaves (labelled by `O`),
  decision nodes (a label and one child per action), ambiguity nodes and chance nodes
  (children indexed by a shape, chance nodes additionally carrying probabilities).
* Nodes of a tree are addressed by **paths** `Path t` from the root, made of `Step`s.
* A **resolution** `Res t` chooses one successor at every ambiguity node of `t`; together
  with a profile for the other agents it plays the role of the paper's *scenario*.
* Everything is finite and computable: `Sig.allProfiles` and `GTree.allRes` enumerate all
  profiles and resolutions as lists (using `List.pi`), which is what makes the kernel able
  to evaluate the responsibility functions on concrete examples (`decide +kernel`).
-/


namespace Responsibility

/-! ### Index shapes -/

/-- Shapes of finite nonempty index types: `fin n` denotes `Fin (n+1)`. -/
inductive Ix : Type
  | fin (n : ℕ)
  | sum (a b : Ix)
  | opt (a : Ix)
  deriving DecidableEq

namespace Ix

/-- the index type denoted by a shape -/
abbrev T : Ix → Type
  | fin n => Fin (n+1)
  | sum a b => a.T ⊕ b.T
  | opt a => Option a.T

/-- decidable equality of the index type -/
def decEq : (a : Ix) → DecidableEq a.T
  | fin _ => inferInstance
  | sum a b =>
      haveI := a.decEq
      haveI := b.decEq
      inferInstance
  | opt a =>
      haveI := a.decEq
      inferInstance

instance (a : Ix) : DecidableEq a.T := a.decEq

/-- an enumeration of the index type -/
def elems : (a : Ix) → List a.T
  | fin n => List.finRange (n+1)
  | sum a b => a.elems.map Sum.inl ++ b.elems.map Sum.inr
  | opt a => none :: a.elems.map some

theorem mem_elems : (a : Ix) → (x : a.T) → x ∈ a.elems
  | fin _, x => by simp [elems]
  | sum a b, .inl x => by simp [elems, mem_elems a x]
  | sum a b, .inr x => by simp [elems, mem_elems b x]
  | opt a, none => by simp [elems]
  | opt a, some x => by simp [elems, mem_elems a x]

/-- a canonical element -/
def default : (a : Ix) → a.T
  | fin _ => 0
  | sum a _ => .inl a.default
  | opt _ => none

instance (a : Ix) : Nonempty a.T := ⟨a.default⟩

theorem elems_ne_nil (a : Ix) : a.elems ≠ [] := List.ne_nil_of_mem (a.mem_elems a.default)

end Ix

/-! ### Signatures and trees -/

/-- A signature: information-set labels and the shape of their action sets.
`ys` enumerates all labels (needed to enumerate strategies computably). -/
structure Sig where
  /-- information-set labels -/
  Y : Type
  [instDecEqY : DecidableEq Y]
  /-- an enumeration of all labels -/
  ys : List Y
  mem_ys : ∀ y, y ∈ ys
  /-- the shape of the action set of information set `y` -/
  act : Y → Ix

attribute [instance] Sig.instDecEqY

/-- the actions available in information set `y` -/
abbrev Sig.Act (S : Sig) (y : S.Y) : Type := (S.act y).T

/-! ### Groups, events, owner maps

Transparent names for three types that occur in nearly every statement; each is
definitionally the type it abbreviates. -/

/-- a group of agents: a finite set of agents of type `I` (decidable equality of `I` is a
separate instance argument wherever it is needed) -/
abbrev Group (I : Type) : Type := Finset I

/-- an event: a set of outcomes of type `O` (its decidability, `DecidablePred ε`, is a
separate instance argument) -/
abbrev Event (O : Type) : Type := O → Prop

/-- the owner map: the agent of type `I` who decides at each information-set label of `S`
(the paper's assignment of decision nodes to agents) -/
abbrev OwnerMap (S : Sig) (I : Type) : Type := S.Y → I

/-- A multi-agent decision tree with ambiguity. Probabilities at chance nodes lie in the scalar
type `K` (the theory assumes a linearly ordered field; concrete examples use `ℚ`);
well-formedness (nonnegative, summing to one) is the separate predicate `WF`. -/
inductive GTree (S : Sig) (O : Type) (K : Type) : Type
  | outcome (o : O) : GTree S O K
  | decision (y : S.Y) (child : S.Act y → GTree S O K) : GTree S O K
  | ambiguity (ι : Ix) (child : ι.T → GTree S O K) : GTree S O K
  | chance (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) : GTree S O K

variable {S : Sig} {O : Type} {K : Type}

/-! ### Steps and paths -/

/-- One step from the root of a tree to one of its children. -/
inductive Step : GTree S O K → Type
  | dec {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y) : Step (.decision y child)
  | amb {ι : Ix} {child : ι.T → GTree S O K} (i : ι.T) : Step (.ambiguity ι child)
  | chn {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (i : ι.T) : Step (.chance ι p child)
  deriving DecidableEq

/-- the child reached by a step -/
def Step.target : {t : GTree S O K} → Step t → GTree S O K
  | _, .dec (child := child) a => child a
  | _, .amb (child := child) i => child i
  | _, .chn (child := child) i => child i

/-- all steps from the root of `t` (empty for outcome nodes) -/
def Step.all : (t : GTree S O K) → List (Step t)
  | .outcome _ => []
  | .decision y _ => (S.act y).elems.map .dec
  | .ambiguity ι _ => ι.elems.map .amb
  | .chance ι _ _ => ι.elems.map .chn

theorem Step.mem_all {t : GTree S O K} (s : Step t) : s ∈ Step.all t := by
  cases s <;> simp [Step.all, Ix.mem_elems]

/-- A path from the root of `t` to one of its nodes. -/
inductive Path : GTree S O K → Type
  | here {t : GTree S O K} : Path t
  | cons {t : GTree S O K} (s : Step t) (p : Path s.target) : Path t
  deriving DecidableEq

/-- the subtree rooted at the end of a path -/
def Path.subtree : {t : GTree S O K} → Path t → GTree S O K
  | t, .here => t
  | _, .cons _ p => p.subtree

@[simp] theorem Path.subtree_here {t : GTree S O K} : (Path.here : Path t).subtree = t := rfl

@[simp] theorem Path.subtree_cons {t : GTree S O K} (s : Step t) (p : Path s.target) :
    (Path.cons s p).subtree = p.subtree := rfl

/-- extend a path by one step at its end -/
def Path.snoc : {t : GTree S O K} → (p : Path t) → Step p.subtree → Path t
  | _, .here, s => .cons s .here
  | _, .cons s' p, s => .cons s' (p.snoc s)

@[simp] theorem Path.subtree_snoc {t : GTree S O K} (p : Path t) (s : Step p.subtree) :
    (p.snoc s).subtree = s.target := by
  induction p with
  | here => rfl
  | cons s' p ih => exact ih s

/-- the proper prefixes of a path, each together with the step taken next -/
def Path.prefixes : {t : GTree S O K} → Path t → List (Σ q : Path t, Step q.subtree)
  | _, .here => []
  | _, .cons s p => ⟨.here, s⟩ :: p.prefixes.map fun x => ⟨.cons s x.1, x.2⟩

/-- the label of the root of `t`, if it is a decision node -/
def GTree.label? : GTree S O K → Option S.Y
  | .decision y _ => some y
  | _ => none

/-- `true` iff the root of `t` is a decision node owned by a member of `G` -/
def GTree.isGdec {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) : GTree S O K → Bool
  | .decision y _ => decide (ag y ∈ G)
  | _ => false

/-- all positions (paths) in `t` ending in a decision node with label `y` -/
def positionsWithLabel (y : S.Y) : (t : GTree S O K) → List (Path t)
  | .outcome _ => []
  | .decision y' child =>
      (if y' = y then [Path.here] else []) ++
        (S.act y').elems.flatMap fun a =>
          (positionsWithLabel y (child a)).map fun q =>
            Path.cons (t := .decision y' child) (.dec a) q
  | .ambiguity ι child =>
      ι.elems.flatMap fun i =>
        (positionsWithLabel y (child i)).map fun q => Path.cons (t := .ambiguity ι child) (.amb i) q
  | .chance ι p child =>
      ι.elems.flatMap fun i =>
        (positionsWithLabel y (child i)).map fun q => Path.cons (t := .chance ι p child) (.chn i) q

/-- the number of decision nodes of `t` carrying label `y` -/
def GTree.countLabel (y : S.Y) (t : GTree S O K) : ℕ := (positionsWithLabel y t).length

/-! ### Well-formedness -/

/-- probabilities at chance nodes are nonnegative and sum to one, and no information set
contains a node together with one of its descendants (no absent-mindedness) -/
def GTree.wfB [Field K] [LinearOrder K] : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child =>
      ((S.act y).elems.all fun a => decide ((child a).countLabel y = 0)) &&
        (S.act y).elems.all fun a => (child a).wfB
  | .ambiguity ι child => ι.elems.all fun i => (child i).wfB
  | .chance ι p child =>
      (ι.elems.all fun i => decide (0 ≤ p i)) && decide ((ι.elems.map p).sum = 1) &&
        ι.elems.all fun i => (child i).wfB

/-- well-formed trees: probabilities at chance nodes are nonnegative and sum to one, and
no information set contains a node together with one of its descendants -/
def GTree.WF [Field K] [LinearOrder K] (t : GTree S O K) : Prop := t.wfB = true

instance [Field K] [LinearOrder K] (t : GTree S O K) : Decidable t.WF := inferInstanceAs (Decidable (_ = true))

/-- `true` iff every outcome below the root lies in `ε` (the event is *certain*) -/
def GTree.certain (ε : Event O) [DecidablePred ε] : GTree S O K → Bool
  | .outcome o => decide (ε o)
  | .decision y child => (S.act y).elems.all fun a => (child a).certain ε
  | .ambiguity ι child => ι.elems.all fun i => (child i).certain ε
  | .chance ι _ child => ι.elems.all fun i => (child i).certain ε

/-! ### Strategies (profiles) and resolutions of ambiguity -/

/-- a profile: one action for every information set (of every agent) -/
abbrev Profile (S : Sig) := (y : S.Y) → S.Act y

/-- all profiles, as a list -/
def Sig.allProfiles (S : Sig) : List (Profile S) :=
  (List.pi S.ys fun y => (S.act y).elems).map fun f y => f y (S.mem_ys y)

theorem Sig.mem_allProfiles (S : Sig) (σ : Profile S) : σ ∈ S.allProfiles := by
  unfold Sig.allProfiles
  refine List.mem_map.2 ⟨fun y _ => σ y, ?_, rfl⟩
  rw [List.mem_pi]
  intro y _
  exact Ix.mem_elems _ _

/-- a default profile (the canonical action everywhere) -/
def Sig.defaultProfile (S : Sig) : Profile S := fun y => (S.act y).default

theorem Sig.allProfiles_ne_nil (S : Sig) : S.allProfiles ≠ [] :=
  List.ne_nil_of_mem (S.mem_allProfiles S.defaultProfile)

/-- A resolution of all ambiguity in `t`: one chosen successor at every ambiguity node. -/
def Res : GTree S O K → Type
  | .outcome _ => Unit
  | .decision y child => (a : S.Act y) → Res (child a)
  | .ambiguity ι child => ι.T × ((i : ι.T) → Res (child i))
  | .chance ι _ child => (i : ι.T) → Res (child i)

/-- all resolutions of `t`, as a list -/
def GTree.allRes : (t : GTree S O K) → List (Res t)
  | .outcome _ => [()]
  | .decision y child =>
      (List.pi (S.act y).elems fun a => (child a).allRes).map
        fun f a => f a (Ix.mem_elems _ a)
  | .ambiguity ι child =>
      ι.elems.flatMap fun i =>
        ((List.pi ι.elems fun j => (child j).allRes).map
          fun f => (i, fun j => f j (Ix.mem_elems _ j)))
  | .chance ι _ child =>
      (List.pi ι.elems fun j => (child j).allRes).map
        fun f j => f j (Ix.mem_elems _ j)

theorem GTree.mem_allRes : (t : GTree S O K) → (r : Res t) → r ∈ t.allRes
  | .outcome _, r => by
      show r ∈ [()]
      exact List.mem_singleton.2 (Subsingleton.elim (α := Unit) r ())
  | .decision y child, r => by
      unfold GTree.allRes
      refine List.mem_map.2 ⟨fun a _ => r a, ?_, rfl⟩
      rw [List.mem_pi]
      intro a _
      exact GTree.mem_allRes (child a) (r a)
  | .ambiguity ι child, (i, r) => by
      unfold GTree.allRes
      refine List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, ?_⟩
      refine List.mem_map.2 ⟨fun j _ => r j, ?_, rfl⟩
      rw [List.mem_pi]
      intro j _
      exact GTree.mem_allRes (child j) (r j)
  | .chance ι p child, r => by
      unfold GTree.allRes
      refine List.mem_map.2 ⟨fun j _ => r j, ?_, rfl⟩
      rw [List.mem_pi]
      intro j _
      exact GTree.mem_allRes (child j) (r j)

/-- every tree has at least one resolution -/
def Res.default : (t : GTree S O K) → Res t
  | .outcome _ => ()
  | .decision _ child => fun a => Res.default (child a)
  | .ambiguity ι child => (ι.default, fun i => Res.default (child i))
  | .chance _ _ child => fun i => Res.default (child i)

theorem GTree.allRes_ne_nil (t : GTree S O K) : t.allRes ≠ [] :=
  List.ne_nil_of_mem (t.mem_allRes (Res.default t))

/-- restrict a resolution of `t` to the subtree at a path -/
def Res.restrict : {t : GTree S O K} → Res t → (p : Path t) → Res p.subtree
  | _, r, .here => r
  | .decision _ _, r, .cons (.dec a) p => Res.restrict (r a) p
  | .ambiguity _ _, (_, r), .cons (.amb i) p => Res.restrict (r i) p
  | .chance _ _ _, r, .cons (.chn i) p => Res.restrict (r i) p

/-- the resolution of the subtree reached by one step -/
def Res.step : {t : GTree S O K} → Res t → (s : Step t) → Res s.target
  | .decision _ _, r, .dec a => r a
  | .ambiguity _ _, (_, r), .amb i => r i
  | .chance _ _ _, r, .chn i => r i

end Responsibility
