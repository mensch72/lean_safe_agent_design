import Responsibility.Results.GSMlimit
import Responsibility.Results.Variant_odrsuw_g
import Responsibility.Results.LabelClosure

/-!
# (IGC⁻): independence of group composition without new nesting

(IGC) replaces a member `i'` of the group by another member `i` in all its information sets.
(IGC) presumes that the merged agent can commit to its later choices; (IGC⁻) admits only
replacements that create no new nesting of the group's decisions.

**The condition** (`GTree.newNesting`, the *ancestor reading*).  The replacement `ag ↦ ag'`
creates a new nesting in `T` iff some decision node of `T` has a decision node strictly below
it (at any depth, with any information sets) such that the two labels have one agent under
`ag'` but not under `ag`.  For the replacement of `i'` by `i` this says: some decision node of
`i` lies below a decision node of `i'` or conversely (`newNesting_merge_iff`); (IGC⁻) admits
exactly the replacements for which no path meets decisions of both members.  The condition
is a `Bool`, decided by evaluation on concrete trees.

Why this reading and not the prototype's older one (`closure_table.new_nesting`: only
*directly* nested *complete-information* nodes count, i.e. the replacement creates no new
(IND)-redex).  The older reading is not stable under (IST): a sure-thing ambiguity node between
`i`'s and `j`'s nodes of the hand-over tree removes the direct nesting, and (IST) inserts and
removes it at no cost, so with (IST) the older (IGC⁻) is as strong as (IGC) on the hand-over
tree (`Vpad`, `Vpad_newNesting`: the ancestor reading still sees the nesting there).  The
ancestor reading is the strongest of the four readings compared in
`prototype/igcminus7.py`, so (IGC⁻) in this reading is the weakest axiom of the four.

**Results.**
* `RF.IGCminus_of_IGC`: (IGC) ⇒ (IGC⁻).
* `GSMlimit.V_newNesting`, `GSMlimit.V_newNesting'`: the replacement on which
  `one_node_two_safe` rests (in the hand-over tree `V` of `no_GSM_NSR`, `j` replaced by `i`)
  creates a new nesting, and so does the converse replacement; (IGC⁻) does not apply.
  `GSMlimit.Vpad_newNesting`: neither does it after a sure-thing node is inserted.
* `odrsuw_g_not_IGCminus`: variant 7 (odrsuw.g) fails (IGC⁻).  Witness: `k` chooses `x`, a fair
  coin then gives the move to `i` or to `j` (each: safe or harmful), or `y` (safe); group
  `{i, j, k}`; at "x, coin to i, harmful" the subgroup `{i, k}` has variant-6 value `3/2`
  (`i`'s own `1` plus `1/2` for `k`, who handed the coin's other half to the outsider `j`),
  every other subgroup at most `1`.  Merging `j` into `i` (no path meets both) removes the
  subgroup `{i, k}`: the value drops from `3/2` to `1`.
* The atom closure `RF.atomClosure` (maximum over fictitious groups owning a union of
  *atoms*, the nesting classes of each member's information sets) has (GSM) and, for `R` with
  `RF.OwnOnly`, (IGC⁻) and (Anon): `atomClosure_GSM`, `atomClosure_IGCminus`,
  `atomClosure_Anon`.  For variant 6 it gives `odrsuw_t`, with `odrsuw_g_le_odrsuw_t` and `odrsuw_t_le_odrsuw_i`.
  The chain and (NSR) version (b) for `odrsuw_t` are in `Results/NSRatom.lean` (`odrsuw_t_chain`,
  `odrsuw_t_NSRdom`, `odrsuw_t_chain_GSM_IGCminus_NSRdom`): the hypothesis of (b) for the singleton
  subgroups already gives the domination condition of every union of atoms, because all of a
  member's information sets below one of its nodes lie in that node's atom.
-/

namespace Responsibility

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace GTree

/-- the labels of all decision nodes of `t`, one entry per node -/
def decLabels : GTree S O K → List S.Y
  | .outcome _ => []
  | .decision y child => y :: (S.act y).elems.flatMap fun a => (child a).decLabels
  | .ambiguity ι child => ι.elems.flatMap fun i => (child i).decLabels
  | .chance ι _ child => ι.elems.flatMap fun i => (child i).decLabels

/-- the pairs `(y, y')` of the label of a decision node and the label of a decision node
strictly below it (at any depth), one entry per such pair of nodes -/
def nestPairs : GTree S O K → List (S.Y × S.Y)
  | .outcome _ => []
  | .decision y child => (S.act y).elems.flatMap fun a =>
      ((child a).decLabels.map fun y' => (y, y')) ++ (child a).nestPairs
  | .ambiguity ι child => ι.elems.flatMap fun i => (child i).nestPairs
  | .chance ι _ child => ι.elems.flatMap fun i => (child i).nestPairs

/-- changing the agent assignment from `ag` to `ag'` creates a new nesting in `t`: some
decision node has a decision node below it such that the two have one agent under `ag'` but
not under `ag` -/
def newNesting {I : Type} [DecidableEq I] (ag ag' : OwnerMap S I) (t : GTree S O K) : Bool :=
  t.nestPairs.any fun p => decide (ag' p.1 = ag' p.2) && !decide (ag p.1 = ag p.2)

/-- for the replacement of `i'` by `i ≠ i'`, a new nesting is a decision node of one of the two
below a decision node of the other -/
theorem newNesting_merge_iff {I : Type} [DecidableEq I] (ag : OwnerMap S I) (i i' : I) (h : i ≠ i')
    (t : GTree S O K) :
    t.newNesting ag (fun y => if ag y = i' then i else ag y) = true ↔
      ∃ p ∈ t.nestPairs, (ag p.1 = i ∧ ag p.2 = i') ∨ (ag p.1 = i' ∧ ag p.2 = i) := by
  unfold newNesting
  rw [List.any_eq_true]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rcases p with ⟨y, y'⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  have h' : i' ≠ i := fun e => h e.symm
  by_cases h1 : ag y = i' <;> by_cases h2 : ag y' = i' <;>
    simp only [h1, h2, ite_true, ite_false] <;> grind

end GTree

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (IGC⁻) (IGC) restricted to replacements of the member `i'` by the member `i` that create
no new nesting of the group's decisions: no decision node of `i` lies below one of `i'` or
conversely (`GTree.newNesting`) -/
def IGCminus : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (i i' : I), i ∈ G → i' ∈ G →
    T.newNesting ag (fun y => if ag y = i' then i else ag y) = false → ∀ p : Path T,
      R.Rb S (fun y => if ag y = i' then i else ag y) T ε G p = R.Rb S ag T ε G p ∧
        R.Rf S (fun y => if ag y = i' then i else ag y) T ε G p = R.Rf S ag T ε G p

/-- (IGC) implies (IGC⁻) -/
theorem IGCminus_of_IGC (h : R.IGC) : R.IGCminus :=
  fun S ag T hT ε _ G i i' hi hi' _ p => h S ag T hT ε G i i' hi hi' p

end RF

namespace GSMlimit

open Examples RF.ShootIAT

/-- the agent assignment of the hand-over tree after `j` (`true`) is replaced by `i` (`false`),
as in `one_node_two_safe` -/
abbrev agM : S''.Y → Bool := fun y => if ag'' y = true then false else ag'' y

/-- the replacement used in `one_node_two_safe` creates a new nesting: `j`'s node lies below
`i`'s root, and both now belong to `i` -/
theorem V_newNesting : (V (K := ℚ)).newNesting ag'' agM = true := by decide +kernel

/-- so does the converse replacement (`i` replaced by `j`) -/
theorem V_newNesting' :
    (V (K := ℚ)).newNesting ag'' (fun y => if ag'' y = false then true else ag'' y) = true := by
  decide +kernel

/-- the hand-over tree with a sure-thing ambiguity node between `i`'s and `j`'s nodes (which
(IST) inserts and removes) -/
def Vpad : GTree S'' Bool ℚ :=
  .decision (some none) fun a => Option.elim a (.ambiguity (.fin 0) fun _ => J)
    fun k => (other k).relabel φ₂

/-- the replacement still creates a new nesting after the sure-thing node is inserted, so
(IST) gives no detour around the restriction -/
theorem Vpad_newNesting : Vpad.newNesting ag'' agM = true := by decide +kernel

end GSMlimit

/-! ### Variant 7 fails (IGC⁻) -/

namespace Examples.IGCm_odrsuw_g

/-- three labels with two actions each: `0` belongs to `i`, `1` to `j`, `2` to `k` -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

/-- the label `y` belongs to agent `y` (`0` = `i`, `1` = `j`, `2` = `k`) -/
def ag : Sg.Y → Fin 3 := id

/-- `j` replaced by `i` -/
def agM : Sg.Y → Fin 3 := fun y => if ag y = 1 then 0 else ag y

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- `i`'s node and `j`'s node: action `0` safe, `1` harmful -/
def ui : GTree Sg Bool K := .decision 0 ![.outcome false, .outcome true]
def uj : GTree Sg Bool K := .decision 1 ![.outcome false, .outcome true]

/-- `k` chooses `x` (a fair coin gives the move to `i` or `j`) or `y` (safe) -/
def T : GTree Sg Bool K := .decision 2 ![.chance (.fin 1) ![1 / 2, 1 / 2] ![ui, uj], .outcome false]

/-- "x, coin to `i`, harmful" -/
def o2 : Path (T (K := K)) := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 1) .here))

theorem wfT : (T (K := ℚ)).WF := by decide +kernel

/-- no path meets decisions of both `i` and `j` -/
theorem T_noNesting : (T (K := ℚ)).newNesting ag agM = false := by decide +kernel

/-- before the merge: `3/2` (the subgroup `{i, k}`) -/
theorem Rb_odrsuw_g_before : (odrsuw_g (ownerInfos ℚ)).Rb Sg ag T ε Finset.univ o2 = 3 / 2 := by decide +kernel

/-- after the merge: `1` -/
theorem Rb_odrsuw_g_after : (odrsuw_g (ownerInfos ℚ)).Rb Sg agM T ε Finset.univ o2 = 1 := by decide +kernel

end Examples.IGCm_odrsuw_g

open Examples.IGCm_odrsuw_g in
/-- variant 7 (odrsuw.g) violates (IGC⁻): merging `j` into `i` creates no nesting in `T`, but
removes the subgroup `{i, k}` that carries the value `3/2` -/
theorem odrsuw_g_not_IGCminus : ¬ (odrsuw_g (ownerInfos ℚ)).IGCminus := by
  intro h
  have := (h Sg ag T wfT ε Finset.univ 0 1 (Finset.mem_univ _) (Finset.mem_univ _) T_noNesting
    o2).1
  have e : (odrsuw_g (ownerInfos ℚ)).Rb Sg agM T ε Finset.univ o2 =
      (odrsuw_g (ownerInfos ℚ)).Rb Sg ag T ε Finset.univ o2 := this
  rw [Rb_odrsuw_g_before, Rb_odrsuw_g_after] at e
  norm_num at e

/-! ### The atom closure: (GSM) and (IGC⁻) above a function

An *atom* of the group is a class of the information sets of one member under the
equivalence generated by nesting (`GTree.nestPairs`); a set of labels is a union of atoms iff
it contains both or neither label of every nested pair of labels of one agent
(`GTree.AtomClosed`).  The atom closure takes the maximum of `R` over the fictitious groups
(`agFict`) owning a union of atoms of the group:

  `R^a(G) = max { R(fictitious group owning M) : M ⊆ labelsOf ag G, M a union of atoms }`.

It lies between the subgroup closure (`M` = the labels of a subgroup) and the
information-set closure (all `M`), has (GSM) by construction, and has (IGC⁻) whenever `R`
depends on the assignment only through membership: a merge without new nesting creates no
new nested pair of one agent, so the unions of atoms do not change (`atomClosure_IGCminus`).
For `R` = variant 6 this is `odrsuw_t`; in the prototype (`prototype/igcminus7.py`, `7^anc`) it
is the least function above variant 6 with (GSM) and (IGC⁻) (an admitted split cuts no atom).
-/

namespace GTree

/-- `M` is a union of atoms: it contains both or neither label of every nested pair of labels
of one agent -/
def AtomClosed {I : Type} [DecidableEq I] (ag : OwnerMap S I) (t : GTree S O K) (M : Finset S.Y) :
    Prop :=
  ∀ pr ∈ t.nestPairs, ag pr.1 = ag pr.2 → (pr.1 ∈ M ↔ pr.2 ∈ M)

instance {I : Type} [DecidableEq I] (ag : OwnerMap S I) (t : GTree S O K) (M : Finset S.Y) :
    Decidable (t.AtomClosed ag M) := by
  unfold AtomClosed; infer_instance

theorem atomClosed_empty {I : Type} [DecidableEq I] (ag : OwnerMap S I) (t : GTree S O K) :
    t.AtomClosed ag ∅ := fun _ _ _ => by simp

end GTree

/-- the unions of atoms of the group -/
def atomSets {I : Type} [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K) (G : Group I) :
    Finset (Finset S.Y) :=
  (labelsOf ag G).powerset.filter (T.AtomClosed ag)

theorem mem_atomSets {I : Type} [DecidableEq I] {ag : OwnerMap S I} {T : GTree S O K} {G : Group I}
    {M : Finset S.Y} : M ∈ atomSets ag T G ↔ M ⊆ labelsOf ag G ∧ T.AtomClosed ag M := by
  rw [atomSets, Finset.mem_filter, Finset.mem_powerset]

theorem empty_mem_atomSets {I : Type} [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K)
    (G : Group I) : ∅ ∈ atomSets ag T G :=
  mem_atomSets.2 ⟨Finset.empty_subset _, T.atomClosed_empty ag⟩

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- the atom closure -/
def atomClosure : RF K where
  Rb S ag T ε _ G p := (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
    fun M => R.Rb S (agFict ag M) T ε {none} p
  Rf S ag T ε _ G p := (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
    fun M => R.Rf S (agFict ag M) T ε {none} p

section atom
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] {G : Group I}

theorem le_atomClosure_Rb {M : Finset S.Y} (hM : M ∈ atomSets ag T G) (p : Path T) :
    R.Rb S (agFict ag M) T ε {none} p ≤ R.atomClosure.Rb S ag T ε G p :=
  Finset.le_sup' (fun M => R.Rb S (agFict ag M) T ε {none} p) hM

theorem le_atomClosure_Rf {M : Finset S.Y} (hM : M ∈ atomSets ag T G) (p : Path T) :
    R.Rf S (agFict ag M) T ε {none} p ≤ R.atomClosure.Rf S ag T ε G p :=
  Finset.le_sup' (fun M => R.Rf S (agFict ag M) T ε {none} p) hM

theorem atomClosure_Rb_le {p : Path T} {x : K}
    (h : ∀ M ∈ atomSets ag T G, R.Rb S (agFict ag M) T ε {none} p ≤ x) :
    R.atomClosure.Rb S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, empty_mem_atomSets ag T G⟩ _ h

theorem atomClosure_Rf_le {p : Path T} {x : K}
    (h : ∀ M ∈ atomSets ag T G, R.Rf S (agFict ag M) T ε {none} p ≤ x) :
    R.atomClosure.Rf S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, empty_mem_atomSets ag T G⟩ _ h

theorem atomSets_mono {G' : Group I} (hG : G ⊆ G') : atomSets ag T G ⊆ atomSets ag T G' :=
  fun _ hM => mem_atomSets.2 ⟨(mem_atomSets.1 hM).1.trans (labelsOf_mono hG), (mem_atomSets.1 hM).2⟩

theorem atomClosure_Rb_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.atomClosure.Rb S ag T ε G p ≤ R.atomClosure.Rb S ag T ε G' p :=
  R.atomClosure_Rb_le ag T ε fun _ hM => R.le_atomClosure_Rb ag T ε (atomSets_mono ag T hG hM) p

theorem atomClosure_Rf_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.atomClosure.Rf S ag T ε G p ≤ R.atomClosure.Rf S ag T ε G' p :=
  R.atomClosure_Rf_le ag T ε fun _ hM => R.le_atomClosure_Rf ag T ε (atomSets_mono ag T hG hM) p

/-- the labels of the group form a union of atoms -/
theorem labelsOf_mem_atomSets : labelsOf ag G ∈ atomSets ag T G :=
  mem_atomSets.2 ⟨subset_rfl, fun pr _ h => by rw [mem_labelsOf, mem_labelsOf, h]⟩

/-- the group itself is one of the fictitious groups -/
theorem le_atomClosure_Rb_self (hO : R.OwnOnly) (p : Path T) :
    R.Rb S ag T ε G p ≤ R.atomClosure.Rb S ag T ε G p := by
  rw [(hO S ag (agFict ag (labelsOf ag G)) T ε G {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).1]
  exact R.le_atomClosure_Rb ag T ε (labelsOf_mem_atomSets ag T) p

theorem le_atomClosure_Rf_self (hO : R.OwnOnly) (p : Path T) :
    R.Rf S ag T ε G p ≤ R.atomClosure.Rf S ag T ε G p := by
  rw [(hO S ag (agFict ag (labelsOf ag G)) T ε G {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).2]
  exact R.le_atomClosure_Rf ag T ε (labelsOf_mem_atomSets ag T) p

/-- the atom closure lies below the information-set closure -/
theorem atomClosure_Rb_le_labelClosure (p : Path T) :
    R.atomClosure.Rb S ag T ε G p ≤ R.labelClosure.Rb S ag T ε G p :=
  R.atomClosure_Rb_le ag T ε fun _ hM => R.le_labelClosure_Rb ag T ε (mem_atomSets.1 hM).1 p

theorem atomClosure_Rf_le_labelClosure (p : Path T) :
    R.atomClosure.Rf S ag T ε G p ≤ R.labelClosure.Rf S ag T ε G p :=
  R.atomClosure_Rf_le ag T ε fun _ hM => R.le_labelClosure_Rf ag T ε (mem_atomSets.1 hM).1 p

end atom

/-- the atom closure depends on the assignment only through the group's labels and the
unions of atoms -/
theorem atomClosure_eq_of (hO : R.OwnOnly) {I I' O : Type} [DecidableEq I] [DecidableEq I']
    {S : Sig} (ag : OwnerMap S I) (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O) [DecidablePred ε]
    {G : Group I} {G' : Group I'} (h : atomSets ag T G = atomSets ag' T G') (p : Path T) :
    R.atomClosure.Rb S ag T ε G p = R.atomClosure.Rb S ag' T ε G' p ∧
      R.atomClosure.Rf S ag T ε G p = R.atomClosure.Rf S ag' T ε G' p := by
  have e : ∀ M, R.Rb S (agFict ag M) T ε {none} p = R.Rb S (agFict ag' M) T ε {none} p ∧
      R.Rf S (agFict ag M) T ε {none} p = R.Rf S (agFict ag' M) T ε {none} p := fun M =>
    hO S (agFict ag M) (agFict ag' M) T ε {none} {none}
      (fun y => by rw [agFict_mem_iff, agFict_mem_iff]) p
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact R.atomClosure_Rb_le ag T ε fun M hM =>
      (e M).1.le.trans (R.le_atomClosure_Rb ag' T ε (h ▸ hM) p)
  · exact R.atomClosure_Rb_le ag' T ε fun M hM =>
      (e M).1.ge.trans (R.le_atomClosure_Rb ag T ε (h ▸ hM) p)
  · exact R.atomClosure_Rf_le ag T ε fun M hM =>
      (e M).2.le.trans (R.le_atomClosure_Rf ag' T ε (h ▸ hM) p)
  · exact R.atomClosure_Rf_le ag' T ε fun M hM =>
      (e M).2.ge.trans (R.le_atomClosure_Rf ag T ε (h ▸ hM) p)

theorem atomSets_congr {I I' O : Type} [DecidableEq I] [DecidableEq I'] {S : Sig}
    {ag : OwnerMap S I} {ag' : OwnerMap S I'} {T : GTree S O K} {G : Group I} {G' : Group I'}
    (hl : ∀ y, ag y ∈ G ↔ ag' y ∈ G')
    (hc : ∀ pr ∈ T.nestPairs, ag pr.1 = ag pr.2 ↔ ag' pr.1 = ag' pr.2) :
    atomSets ag T G = atomSets ag' T G' := by
  unfold atomSets
  rw [labelsOf_congr hl]
  refine Finset.filter_congr fun M _ => ?_
  exact forall₂_congr fun pr hpr => by rw [hc pr hpr]

theorem atomClosure_GSM : R.atomClosure.GSM :=
  fun _ ag T _ ε _ _ _ hG p =>
    ⟨R.atomClosure_Rb_mono ag T ε hG p, R.atomClosure_Rf_mono ag T ε hG p⟩

/-- a merge without new nesting makes no new nested pair of one agent -/
theorem merge_eq_iff_of_newNesting {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I)
    (T : GTree S O K) (i i' : I)
    (hn : T.newNesting ag (fun y => if ag y = i' then i else ag y) = false) :
    ∀ pr ∈ T.nestPairs, ag pr.1 = ag pr.2 ↔
      (fun y => if ag y = i' then i else ag y) pr.1 = (fun y => if ag y = i' then i else ag y) pr.2 := by
  intro pr hpr
  refine ⟨fun h => by simp only [h], fun h => ?_⟩
  have := List.any_eq_false.1 hn pr hpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_and, not_not] at this
  exact this h

theorem atomClosure_IGCminus (hO : R.OwnOnly) : R.atomClosure.IGCminus := by
  intro I O _ S ag T _ ε _ G i i' hi hi' hn p
  have h := R.atomClosure_eq_of hO ag (fun y => if ag y = i' then i else ag y) T ε (G := G)
    (G' := G) (atomSets_congr (own_iff_merge ag G hi hi') (merge_eq_iff_of_newNesting ag T i i' hn)) p
  exact ⟨h.1.symm, h.2.symm⟩

theorem atomClosure_Anon (hO : R.OwnOnly) : R.atomClosure.Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  have h := R.atomClosure_eq_of hO ag (f ∘ ag) T ε (G := G) (G' := G.image f)
    (atomSets_congr (own_iff_image ag G f hf) fun pr _ => hf.eq_iff.symm) p
  exact ⟨h.1.symm, h.2.symm⟩

end RF

/-- the atom closure of variant 6 -/
def odrsuw_t (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (odrsuw (ownerInfos K)).atomClosure

theorem odrsuw_t_GSM : (odrsuw_t K).GSM := RF.atomClosure_GSM _
theorem odrsuw_t_IGCminus : (odrsuw_t K).IGCminus := RF.atomClosure_IGCminus _ odrsuw_ownOnly
theorem odrsuw_t_Anon : (odrsuw_t K).Anon := RF.atomClosure_Anon _ odrsuw_ownOnly

/-- variant 7 lies below `odrsuw_t` -/
theorem odrsuw_g_le_odrsuw_t {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_g (ownerInfos K)).Rb S ag T ε G p ≤ (odrsuw_t K).Rb S ag T ε G p ∧
      (odrsuw_g (ownerInfos K)).Rf S ag T ε G p ≤ (odrsuw_t K).Rf S ag T ε G p :=
  ⟨Rb_odrsuw_g_le_of_mono _ ag ε T p (fun H => (odrsuw_t K).Rb S ag T ε H p)
      (fun _ _ hH => RF.atomClosure_Rb_mono _ ag T ε hH p)
      (fun _ => RF.le_atomClosure_Rb_self _ ag T ε odrsuw_ownOnly p),
    Rf_odrsuw_g_le_of_mono _ ag ε T p (fun H => (odrsuw_t K).Rf S ag T ε H p)
      (fun _ _ hH => RF.atomClosure_Rf_mono _ ag T ε hH p)
      (fun _ => RF.le_atomClosure_Rf_self _ ag T ε odrsuw_ownOnly p)⟩

/-- and `odrsuw_t` below variant 8 -/
theorem odrsuw_t_le_odrsuw_i {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_t K).Rb S ag T ε G p ≤ (odrsuw_i K).Rb S ag T ε G p ∧ (odrsuw_t K).Rf S ag T ε G p ≤ (odrsuw_i K).Rf S ag T ε G p :=
  ⟨RF.atomClosure_Rb_le_labelClosure _ ag T ε p, RF.atomClosure_Rf_le_labelClosure _ ag T ε p⟩

end Responsibility
