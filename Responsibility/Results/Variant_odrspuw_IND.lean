import Responsibility.Results.Variant_odrspuw_CI

/-!
# Variant 6h fails (IND)

Variant 6h charges a decision only under group histories `π` that prescribe its action, and
counts a class member only if `π` leads to it.  Merging two nested nodes of the same agent
changes the granularity of these histories: before the merger a history can prescribe the
outer action ("go on") and a different inner action than the one taken; after it, the same
history prescribes a different action of the merged node, so the merged node is not charged
at all, the hesitation included.

The witness.  Agent `i` stops (safe) or goes on; going on, `i` chooses `c` or `c'`; each leads
to a fair coin between a bad outcome and a node of agent `j` (`w` after `c`, `w'` after `c'`),
and `w`, `w'` form one information set of `j` with the bad and the safe action swapped.  The
group is `{i, j}`; the outcome is "go on, `c`, coin to `w`, `j`'s first action" (safe).
Before the merger the history "go on, `c'`, first action" charges `i`'s hesitation (`1/2`:
going on risks the coin) and `j`'s choice at `w'` (`1`), total `3/2`; after the merger the
history must prescribe `c'` at the merged node to reach `w'`, and then the merged node does
not count: `1` (`Rb_odrspuw_T`, `Rb_odrspuw_T'`).  Variant 6 gives `3/2` on both sides.  The prototype
(`prototype/group_recall.py`, COH) gives the same values; its random batteries had not met
this configuration.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.IND_odrspuw_Fail

/-- labels: `0` = `i`'s inner node, `1` = `j`'s information set; two actions each -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }
abbrev Sg₁ : Sig := Sg.addLabel (.opt (.fin 0))
abbrev Sg₂ : Sig := Sg₁.addLabel (.sum (.fin 1) (.fin 0))

/-- `none` (outer) and `some 0` (inner) belong to `i` = `0`, `some 1` to `j` = `1` -/
def ag : Sg₁.Y → Fin 2 := fun z => match z with
  | none => 0
  | some 0 => 0
  | some 1 => 1
/-- the agents of the merged tree -/
def ag' : Sg₂.Y → Fin 2 := fun z => z.elim (ag none) ag
def G : Finset (Fin 2) := {0, 1}

/-- outcome `1` is bad -/
def ε (o : Fin 2) : Prop := o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- `j`'s node after `c`: the first action is safe -/
def w : GTree Sg₁ (Fin 2) ℚ := .decision (some 1) ![.outcome 0, .outcome 1]
/-- `j`'s node after `c'`, in the same information set: the first action is bad -/
def w' : GTree Sg₁ (Fin 2) ℚ := .decision (some 1) ![.outcome 1, .outcome 0]
/-- below the inner node: a fair coin between a bad outcome and `j`'s node -/
def child' : Fin 2 → GTree Sg₁ (Fin 2) ℚ :=
  ![.chance (.fin 1) ![1/2, 1/2] ![.outcome 1, w], .chance (.fin 1) ![1/2, 1/2] ![.outcome 1, w']]
/-- stopping is safe -/
def other : Fin 1 → GTree Sg₁ (Fin 2) ℚ := fun _ => .outcome 0

abbrev T : GTree Sg₁ (Fin 2) ℚ :=
  .decision none fun a => Option.elim a (.decision (some 0) child') other
abbrev T' : GTree Sg₂ (Fin 2) ℚ :=
  .decision none fun j => Sum.elim (fun c => (child' c).relabel (Sg₁.addLabelHom _))
    (fun i => (other i).relabel (Sg₁.addLabelHom _)) j

def l : IND (S := Sg) 0 (.fin 0) T T' := @IND.merge Sg (Fin 2) _ 0 (Ix.fin 0) child' other
def h : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) T T' := .here l

/-- go on with `c`, the coin leads to `w`, `j` takes the first (safe) action -/
def q' : Path T' := .cons (.dec (.inl 0)) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here))

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem count1 : T.countLabel none = 1 := by decide
theorem count2 : T.countLabel (some 0) = 1 := by decide
theorem count3 : T'.countLabel none = 1 := by decide
theorem count4 : T'.countLabel (some none) = 0 := by decide
theorem count5 : T'.countLabel (some (some 0)) = 0 := by decide

theorem Rb_odrspuw_T' : Rb_odrspuw ownerInfo ag' G ε T' q' = 1 := by decide +kernel
theorem Rb_odrspuw_T : Rb_odrspuw ownerInfo ag G ε T (h.back IND.bk q') = 3 / 2 := by decide +kernel
theorem Rb_odrsuw_T' : Rb_odrsuw ownerInfo ag' G ε T' q' = 3 / 2 := by decide +kernel
theorem Rb_odrsuw_T : Rb_odrsuw ownerInfo ag G ε T (h.back IND.bk q') = 3 / 2 := by decide +kernel

end Examples.IND_odrspuw_Fail

open Examples.IND_odrspuw_Fail in
/-- variant 6h violates (IND) -/
theorem odrspuw_not_IND : ¬ (odrspuw (ownerInfos ℚ)).IND := by
  intro hax
  have := (hax Sg 0 (.fin 0) ag wf wf' h ε G rfl count1 count2 count3 count4 count5 q').1 rfl
  have h1 : Rb_odrspuw ownerInfo ag' G ε T' q' = Rb_odrspuw ownerInfo ag G ε T (h.back IND.bk q') := this
  rw [Rb_odrspuw_T', Rb_odrspuw_T] at h1
  norm_num at h1

end Responsibility
