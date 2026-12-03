import Mathlib

/-!
# One complete proof, self-contained: strict causation satisfies group additivity

This file contains, copied verbatim from the repository, exactly the definitions and lemmas
needed to state and prove `clbodm_GA` (`Responsibility/Results/Open2Group.lean:86`), in
dependency order.  Each block names its source file and line range.  The only edits are
marked `(edited: …)`: unused `variable` declarations are dropped (they mention objects not
needed here), and each source file's excerpt is wrapped in its own `section` so that its
`variable`s stay local, as they are in the separate files.  Nothing else is added, except
the `#print axioms` at the end.

Check with:  `lake env lean Responsibility/Examples/clbodm_GA_Standalone.lean`
(it imports only Mathlib, not the rest of the project).
-/

namespace Responsibility

section FromTree

-- ── Responsibility/Tree.lean, lines 34–75 (verbatim)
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

-- ── (lines 76–86 of Tree.lean: `Ix.default` etc., not needed)
end Ix

-- ── Responsibility/Tree.lean, lines 89–131 (verbatim)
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

-- ── Responsibility/Tree.lean, the abbreviations after `Sig.Act` (verbatim)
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

/-- A multi-agent decision tree with ambiguity. Probabilities at chance nodes are rational
numbers; well-formedness (nonnegative, summing to one) is the separate predicate `WF`. -/
inductive GTree (S : Sig) (O : Type) : Type
  | outcome (o : O) : GTree S O ℚ
  | decision (y : S.Y) (child : S.Act y → GTree S O ℚ) : GTree S O ℚ
  | ambiguity (ι : Ix) (child : ι.T → GTree S O ℚ) : GTree S O ℚ
  | chance (ι : Ix) (p : ι.T → ℚ) (child : ι.T → GTree S O ℚ) : GTree S O ℚ

variable {S : Sig} {O : Type}

/-! ### Steps and paths -/

/-- One step from the root of a tree to one of its children. -/
inductive Step : GTree S O ℚ → Type
  | dec {y : S.Y} {child : S.Act y → GTree S O ℚ} (a : S.Act y) : Step (.decision y child)
  | amb {ι : Ix} {child : ι.T → GTree S O ℚ} (i : ι.T) : Step (.ambiguity ι child)
  | chn {ι : Ix} {p : ι.T → ℚ} {child : ι.T → GTree S O ℚ} (i : ι.T) : Step (.chance ι p child)
  deriving DecidableEq

/-- the child reached by a step -/
def Step.target : {t : GTree S O ℚ} → Step t → GTree S O ℚ
  | _, .dec (child := child) a => child a
  | _, .amb (child := child) i => child i
  | _, .chn (child := child) i => child i

-- ── Responsibility/Tree.lean, lines 143–153 (verbatim)
/-- A path from the root of `t` to one of its nodes. -/
inductive Path : GTree S O ℚ → Type
  | here {t : GTree S O ℚ} : Path t
  | cons {t : GTree S O ℚ} (s : Step t) (p : Path s.target) : Path t
  deriving DecidableEq

/-- the subtree rooted at the end of a path -/
def Path.subtree : {t : GTree S O ℚ} → Path t → GTree S O ℚ
  | t, .here => t
  | _, .cons _ p => p.subtree


-- ── Responsibility/Tree.lean, lines 170–173 (verbatim)
/-- the proper prefixes of a path, each together with the step taken next -/
def Path.prefixes : {t : GTree S O ℚ} → Path t → List (Σ q : Path t, Step q.subtree)
  | _, .here => []
  | _, .cons s p => ⟨.here, s⟩ :: p.prefixes.map fun x => ⟨.cons s x.1, x.2⟩

-- ── Responsibility/Tree.lean, lines 180–183 (verbatim)
/-- `true` iff the root of `t` is a decision node owned by a member of `G` -/
def GTree.isGdec {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) : GTree S O ℚ → Bool
  | .decision y _ => decide (ag y ∈ G)
  | _ => false

-- ── Responsibility/Tree.lean, lines 185–201 (verbatim)
/-- all positions (paths) in `t` ending in a decision node with label `y` -/
def positionsWithLabel (y : S.Y) : (t : GTree S O ℚ) → List (Path t)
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
def GTree.countLabel (y : S.Y) (t : GTree S O ℚ) : ℕ := (positionsWithLabel y t).length

-- ── Responsibility/Tree.lean, lines 203–221 (verbatim)
/-! ### Well-formedness -/

/-- probabilities at chance nodes are nonnegative and sum to one, and no information set
contains a node together with one of its descendants (no absent-mindedness) -/
def GTree.wfB : GTree S O ℚ → Bool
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
def GTree.WF (t : GTree S O ℚ) : Prop := t.wfB = true

instance (t : GTree S O ℚ) : Decidable t.WF := inferInstanceAs (Decidable (_ = true))

-- ── Responsibility/Tree.lean, lines 223–228 (verbatim)
/-- `true` iff every outcome below the root lies in `ε` (the event is *certain*) -/
def GTree.certain (ε : Event O) [DecidablePred ε] : GTree S O ℚ → Bool
  | .outcome o => decide (ε o)
  | .decision y child => (S.act y).elems.all fun a => (child a).certain ε
  | .ambiguity ι child => ι.elems.all fun i => (child i).certain ε
  | .chance ι _ child => ι.elems.all fun i => (child i).certain ε

end FromTree

section FromRF

-- ── Responsibility/RF.lean, lines 17–19 (edited: the unused `(IM : InfoModel I S O)` dropped)
variable {I : Type} {S : Sig} {O : Type}
variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O ℚ)

-- ── Responsibility/RF.lean, lines 32–36 (verbatim)
/-- variant 0: strict causation -/
def Rb_clbodm (p : Path T) : ℚ :=
  if p.prefixes.any (fun x =>
      x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε)
  then 1 else 0

end FromRF

section FromRFStructure

-- ── Responsibility/RF.lean, lines 68–76 (verbatim)
/-- A pair of a backward and a forward responsibility function, defined for all agent types,
outcome types, signatures and trees. -/
structure RF where
  /-- backward responsibility, evaluated at any position (meaningful at outcome nodes) -/
  Rb : ∀ {I O : Type} [DecidableEq I] (S : Sig), OwnerMap S I → (T : GTree S O ℚ) →
    (ε : Event O) → [DecidablePred ε] → Group I → Path T → ℚ
  /-- forward responsibility, evaluated at any position (meaningful at decision nodes) -/
  Rf : ∀ {I O : Type} [DecidableEq I] (S : Sig), OwnerMap S I → (T : GTree S O ℚ) →
    (ε : Event O) → [DecidablePred ε] → Group I → Path T → ℚ

-- ── Responsibility/RF.lean, lines 86–89 (verbatim)
/-- the benchmark variant (`Rb_clbodm`; forward responsibility is not defined, we use `0`) -/
def clbodm : RF ℚ where
  Rb _ ag T ε _ G p := Rb_clbodm ag G ε T p
  Rf _ _ _ _ _ _ _ := 0

end FromRFStructure

-- ── Responsibility/Axioms/Axioms.lean, lines 28–30, 257–262, 344
namespace RF

variable (R : RF ℚ)

/-- (GA) group additivity for disjoint groups -/
def GA : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G G' : Group I), Disjoint G G' → ∀ p : Path T,
      R.Rb S ag T ε (G ∪ G') p = R.Rb S ag T ε G p + R.Rb S ag T ε G' p ∧
        R.Rf S ag T ε (G ∪ G') p = R.Rf S ag T ε G p + R.Rf S ag T ε G' p

end RF

section FromPAM0

-- ── Responsibility/Results/PAM_clbodm.lean, line 16 (edited: the unused `{ι : Ix}` dropped)
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

-- ── Responsibility/Results/PAM_clbodm.lean, lines 18–41 (verbatim)

section flips
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- some decision of the group along the path flips the event from uncertain to certain:
the condition of `Rb_clbodm`, in recursive form -/
def flips : {t : GTree S O ℚ} → Path t → Bool
  | _, .here => false
  | t, .cons s p => (t.isGdec ag G && s.target.certain ε && !t.certain ε) || flips p

theorem prefixes_any_eq_flips : ∀ {t : GTree S O ℚ} (p : Path t),
    (p.prefixes.any fun x =>
      x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε) = flips ag G ε p
  | _, .here => rfl
  | _, .cons s p => by
      rw [Path.prefixes, List.any_cons, List.any_map, flips]
      exact congrArg _ (prefixes_any_eq_flips p)

theorem Rb_clbodm_eq_flips {T : GTree S O ℚ} (p : Path T) :
    Rb_clbodm ag G ε T p = if flips ag G ε p then 1 else 0 := by
  unfold Rb_clbodm
  rw [prefixes_any_eq_flips]

end flips

end FromPAM0

section FromOpen2Group

-- ── Responsibility/Results/Open2Group.lean, lines 25–92 (verbatim)

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

section flips
variable (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε]

theorem GTree.certain_step {t : GTree S O ℚ} (h : t.certain ε = true) (s : Step t) :
    s.target.certain ε = true := by
  cases s with
  | dec a =>
    simp only [GTree.certain, List.all_eq_true] at h
    exact h a (Ix.mem_elems _ a)
  | amb i =>
    simp only [GTree.certain, List.all_eq_true] at h
    exact h i (Ix.mem_elems _ i)
  | chn i =>
    simp only [GTree.certain, List.all_eq_true] at h
    exact h i (Ix.mem_elems _ i)

theorem flips_eq_false_of_certain (G : Group I) :
    ∀ {t : GTree S O ℚ} (q : Path t), t.certain ε = true → flips ag G ε q = false
  | _, .here, _ => rfl
  | _, .cons s q, h => by
      simp only [flips, h, Bool.not_true, Bool.and_false, Bool.false_or]
      exact flips_eq_false_of_certain G q (GTree.certain_step ε h s)

theorem GTree.isGdec_union (G G' : Group I) (t : GTree S O ℚ) :
    t.isGdec ag (G ∪ G') = (t.isGdec ag G || t.isGdec ag G') := by
  cases t <;> simp [GTree.isGdec, Finset.mem_union]

theorem flips_union (G G' : Group I) :
    ∀ {t : GTree S O ℚ} (q : Path t), flips ag (G ∪ G') ε q = (flips ag G ε q || flips ag G' ε q)
  | _, .here => rfl
  | t, .cons s q => by
      simp only [flips, GTree.isGdec_union, flips_union G G' q]
      cases t.isGdec ag G <;> cases t.isGdec ag G' <;> cases s.target.certain ε <;>
        cases t.certain ε <;> cases flips ag G ε q <;> cases flips ag G' ε q <;> rfl

theorem flips_disjoint {G G' : Group I} (hd : Disjoint G G') :
    ∀ {t : GTree S O ℚ} (q : Path t), ¬ (flips ag G ε q = true ∧ flips ag G' ε q = true)
  | _, .here => by simp [flips]
  | t, .cons s q => by
      intro ⟨h1, h2⟩
      by_cases hc : s.target.certain ε = true
      · rw [flips, flips_eq_false_of_certain ag ε G q hc, Bool.or_false] at h1
        rw [flips, flips_eq_false_of_certain ag ε G' q hc, Bool.or_false] at h2
        simp only [Bool.and_eq_true] at h1 h2
        cases t with
        | decision y child =>
          simp only [GTree.isGdec, decide_eq_true_eq] at h1 h2
          exact Finset.disjoint_left.1 hd h1.1.1 h2.1.1
        | outcome _ => simp [GTree.isGdec] at h1
        | ambiguity _ _ => simp [GTree.isGdec] at h1
        | chance _ _ _ => simp [GTree.isGdec] at h1
      · have hf : s.target.certain ε = false := by simpa using hc
        rw [flips, hf, Bool.and_false, Bool.false_and, Bool.false_or] at h1
        rw [flips, hf, Bool.and_false, Bool.false_and, Bool.false_or] at h2
        exact flips_disjoint hd q ⟨h1, h2⟩

end flips

theorem clbodm_GA : (clbodm ℚ).GA := by
  intro I O _ S ag T _ ε _ G G' hd p
  refine ⟨?_, by show (0 : ℚ) = 0 + 0; norm_num⟩
  show Rb_clbodm ag (G ∪ G') ε T p = Rb_clbodm ag G ε T p + Rb_clbodm ag G' ε T p
  rw [Rb_clbodm_eq_flips, Rb_clbodm_eq_flips, Rb_clbodm_eq_flips, flips_union]
  have := flips_disjoint ag ε hd p
  cases h1 : flips ag G ε p <;> cases h2 : flips ag G' ε p <;> simp_all

end FromOpen2Group

end Responsibility

-- expected: [propext, Classical.choice, Quot.sound] — no `sorryAx`
#print axioms Responsibility.clbodm_GA
