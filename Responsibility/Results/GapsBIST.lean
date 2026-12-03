import Responsibility.Results.Cap

/-!
# The atom closures fail the decision-node form of (IST)

(IST) lets a decision node with a single action and a label that occurs nowhere else
(a complete-information sure-thing node) be eliminated.  The atom closures read nesting
through every decision node, the sure-thing ones included: such a node of `i` above a chance
node with one node of `i` in each branch nests both labels of `i` below it, so the two form one
atom; after the elimination they are two atoms and the closure gains a union.

Witness (every label occurs once; `G = {i, j}`): `j` chooses `x` (safe) or `y` → the
sure-thing node of `i` (label `3`, one action) → chance `3/4` → `i0` (`x` safe, `y` → a fair
coin: bad or safe), `1/4` → `i1` (`x` safe, `y` bad).  At "`y`, `i0`: `y`, bad" the union
`{j's label, i0}` gets `3/4` after the elimination, while before it `i0`, `i1` and the
sure-thing label form one atom and the unions get `0`, `5/8` (`{j}`), `1/2`, `1/2`.  The trees
have complete information, so eodpsuw = odrsuw = PLW for every fictitious group
(`eodpsuw_eq_odrsuw_of_ci`, `eodksuw_eq_eodpsuw_of_ci`): odrsuw.t, eodpsuw.t and PLW.t fail (IST) on the
same instance, and since both values are below `1`, so do the caps odrsuw.tv, eodpsuw.tv,
PLW.tv.  This is a small version of the prototype's 16-node witness
(`paper_v2/WEIGHTED_CLASS.md` §4.2; with a sure bad outcome after `i0` the values are `1` and
`5/4`); the prototype's p✓ for PLW.t was a search gap.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.ISTsure

/-- labels: `0` of `j`, `1` (`i0`), `2` (`i1`) of `i` with two actions, `3` of `i` with one
action (the sure-thing node) -/
abbrev Sg : Sig :=
  { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := ![.fin 1, .fin 1, .fin 1, .fin 0] }

/-- agent `1` is `j`, agent `0` is `i` -/
def ag : Sg.Y → Fin 2 := ![1, 0, 0, 0]

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- the chance node with `i0` and `i1` -/
def C : GTree Sg Bool ℚ :=
  .chance (.fin 1) ![3 / 4, 1 / 4]
    ![.decision 1 ![.outcome false, .chance (.fin 1) ![1 / 2, 1 / 2] ![.outcome true, .outcome false]],
      .decision 2 ![.outcome false, .outcome true]]

/-- the single-action node of `i` -/
def child3 : Sg.Act 3 → GTree Sg Bool ℚ := fun _ => C

/-- with the sure-thing node -/
def T : GTree Sg Bool ℚ := .decision 0 ![.outcome false, .decision 3 child3]

/-- after its elimination -/
def T' : GTree Sg Bool ℚ := .decision 0 ![.outcome false, C]

theorem hy3 : ∀ a b : Sg.Act 3, a = b := fun a b =>
  (Fin.fin_one_eq_zero (a : Fin 1)).trans (Fin.fin_one_eq_zero (b : Fin 1)).symm

/-- the elimination -/
def h : Ctx (SigHom.id Sg) Responsibility.IST T T' :=
  Ctx.decision (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg) (L := Responsibility.IST)
    (0 : Fin 4) fun (a : Fin 2) => match a with
    | 0 => Ctx.outcome false
    | 1 => Ctx.here (IST.dec (S := Sg) (O := Bool) (3 : Fin 4) hy3 child3)

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- the eliminated node is a complete-information node -/
theorem cond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0 := by decide

/-- "`y`, `i0`: `y`, bad" after the elimination -/
def o : Path T' :=
  .cons (.dec (1 : Fin 2)) (.cons (.chn 0) (.cons (.dec (1 : Fin 2)) (.cons (.chn 0) .here)))

/-- the same outcome before it -/
def ob : Path T :=
  .cons (.dec (1 : Fin 2)) (.cons (.dec (0 : Fin 1)) (.cons (.chn 0) (.cons (.dec (1 : Fin 2)) (.cons (.chn 0) .here))))

theorem back_o : h.back IST.bk o = ob := rfl

theorem atomSets_T : atomSets ag T Finset.univ = {∅, {0}, {1, 2, 3}, {0, 1, 2, 3}} := by
  decide +kernel

theorem mem_after : ({0, 1} : Finset Sg.Y) ∈ atomSets ag T' Finset.univ := by decide +kernel

theorem count_T : ∀ y, T.countLabel y ≤ 1 := by decide
theorem count_T' : ∀ y, T'.countLabel y ≤ 1 := by decide
theorem ci_T (M : Finset Sg.Y) : ∀ y, agFict ag M y ∈ ({none} : Finset (Option (Fin 2))) →
    T.countLabel y ≤ 1 := fun y _ => count_T y
theorem ci_T' (M : Finset Sg.Y) : ∀ y, agFict ag M y ∈ ({none} : Finset (Option (Fin 2))) →
    T'.countLabel y ≤ 1 := fun y _ => count_T' y

/-! Variant 6 on the fictitious groups, one union at a time. -/

theorem a_after : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o = 3 / 4 := by
  decide +kernel
theorem a_b0 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag ∅) T ε {none} ob = 0 := by decide +kernel
theorem a_b1 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0}) T ε {none} ob = 5 / 8 := by decide +kernel
theorem a_b2 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {1, 2, 3}) T ε {none} ob = 1 / 2 := by
  decide +kernel
theorem a_b3 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1, 2, 3}) T ε {none} ob = 1 / 2 := by
  decide +kernel

/-- eodpsuw and PLW equal variant 6 on these trees (complete information) -/
theorem e_T (M : Finset Sg.Y) (p : Path T) :
    (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p :=
  (eodpsuw_eq_odrsuw_of_ci Sg (agFict ag M) T wfT ε {none} (ci_T M) p).1
theorem e_T' (M : Finset Sg.Y) (p : Path T') :
    (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p :=
  (eodpsuw_eq_odrsuw_of_ci Sg (agFict ag M) T' wfT' ε {none} (ci_T' M) p).1
theorem w_T (M : Finset Sg.Y) (p : Path T) :
    (eodksuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p :=
  (eodksuw_eq_eodpsuw_of_ci Sg (agFict ag M) T ε {none} (ci_T M) p).trans (e_T M p)
theorem w_T' (M : Finset Sg.Y) (p : Path T') :
    (eodksuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p :=
  (eodksuw_eq_eodpsuw_of_ci Sg (agFict ag M) T' ε {none} (ci_T' M) p).trans (e_T' M p)

/-- a base function equal to variant 6 on the fictitious groups of `T` has an atom closure at
most `5/8` at `ob` -/
theorem closure_before (R : RF ℚ)
    (hR : ∀ M : Finset Sg.Y, R.Rb Sg (agFict ag M) T ε {none} ob =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob) :
    R.atomClosure.Rb Sg ag T ε Finset.univ ob ≤ 5 / 8 := by
  refine R.atomClosure_Rb_le ag T ε fun M hM => ?_
  rw [atomSets_T] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rw [hR M]
  rcases hM with rfl | rfl | rfl | rfl
  · rw [a_b0]; norm_num
  · rw [a_b1]
  · rw [a_b2]; norm_num
  · rw [a_b3]; norm_num

theorem closure_after (R : RF ℚ)
    (hR : R.Rb Sg (agFict ag {0, 1}) T' ε {none} o =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o) :
    3 / 4 ≤ R.atomClosure.Rb Sg ag T' ε Finset.univ o := by
  rw [← a_after, ← hR]
  exact R.le_atomClosure_Rb ag T' ε mem_after o

/-- an atom closure of such a base function violates (IST) -/
theorem not_IST (R : RF ℚ)
    (h1 : ∀ M : Finset Sg.Y, R.Rb Sg (agFict ag M) T ε {none} ob =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob)
    (h2 : R.Rb Sg (agFict ag {0, 1}) T' ε {none} o =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o) :
    ¬ R.atomClosure.IST := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε Finset.univ cond o).1 rfl
  rw [back_o] at e
  have := (closure_after R h2).trans (e.le.trans (closure_before R h1))
  norm_num at this

/-- and so does its cap: both values are below `1` -/
theorem not_IST_cap (R : RF ℚ)
    (h1 : ∀ M : Finset Sg.Y, R.Rb Sg (agFict ag M) T ε {none} ob =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob)
    (h2 : R.Rb Sg (agFict ag {0, 1}) T' ε {none} o =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o) :
    ¬ R.atomClosure.cap.IST := by
  intro hR
  have e : min (R.atomClosure.Rb Sg ag T' ε Finset.univ o) 1 =
      min (R.atomClosure.Rb Sg ag T ε Finset.univ (h.back IST.bk o)) 1 :=
    (hR Sg ag wfT wfT' h ε Finset.univ cond o).1 rfl
  rw [back_o] at e
  have h3 : (3 / 4 : ℚ) ≤ min (R.atomClosure.Rb Sg ag T' ε Finset.univ o) 1 :=
    le_min (closure_after R h2) (by norm_num)
  have h4 : min (R.atomClosure.Rb Sg ag T ε Finset.univ ob) 1 ≤ 5 / 8 :=
    (min_le_left _ _).trans (closure_before R h1)
  rw [e] at h3
  have := h3.trans h4
  norm_num at this

end Examples.ISTsure

open Examples.ISTsure in
/-- **odrsuw.t violates (IST)** (decision-node form: a complete-information sure-thing node of
a member above a chance node joins two atoms) -/
theorem odrsuw_t_not_IST : ¬ (odrsuw_t ℚ).IST := not_IST _ (fun _ => rfl) rfl

open Examples.ISTsure in
/-- **eodpsuw.t violates (IST)**, on the same instance -/
theorem eodpsuw_t_not_IST : ¬ (eodpsuw_t ℚ).IST := not_IST _ (fun M => e_T M ob) (e_T' _ o)

open Examples.ISTsure in
/-- **PLW.t violates (IST)**, on the same instance (against the prototype's p✓) -/
theorem eodksuw_t_not_IST : ¬ (eodksuw_t ℚ).IST := not_IST _ (fun M => w_T M ob) (w_T' _ o)

open Examples.ISTsure in
/-- **odrsuw.tv violates (IST)** -/
theorem odrsuw_tv_not_IST : ¬ (odrsuw_tv ℚ).IST := not_IST_cap _ (fun _ => rfl) rfl

open Examples.ISTsure in
/-- **eodpsuw.tv violates (IST)** -/
theorem eodpsuw_tv_not_IST : ¬ (eodpsuw_tv ℚ).IST := not_IST_cap _ (fun M => e_T M ob) (e_T' _ o)

open Examples.ISTsure in
/-- **PLW.tv violates (IST)** -/
theorem eodksuw_tv_not_IST : ¬ (eodksuw_tv ℚ).IST := not_IST_cap _ (fun M => w_T M ob) (w_T' _ o)

end Responsibility
