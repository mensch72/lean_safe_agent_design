import Responsibility.Results.CAM

set_option linter.unusedSectionVars false

/-!
# (PAM): past agency monotonicity — the paper's conjecture fails

The paper conjectures that all variants satisfy (PAM): removing a non-taken action (and its
branch) from a past complete-information decision node of the group cannot increase the
backward responsibility at outcomes below it.  Checked counterexamples:

* Variants 3 and 4 fail even when *every* information set is a singleton: after the removal
  the earlier decisions of the group become risky (the safe option is gone) and the risk is
  counted once per earlier decision, so the sum grows (`1 → 2`).
* Variants 1 and 2 fail when an information set of the group straddles the removed branch
  (variant 2) or straddles a chance node above the removed node (variant 1): the removal
  changes the value of an *ancestor* by more than the value of the node itself, which the
  path sum does not telescope away (`R_b^1: 1 → 3/2`, `R_b^2: 0 → 1`).

Random testing (2500 trees) found no failure for variants 0 and 1 under complete
information; for variant 0 the certainty argument sketched in the plan applies in general,
for variants 1 and 2 under complete information the values decompose along the path and the
changes telescope.  These positive statements are not formalised yet.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Variants 3 and 4: a complete-information counterexample -/

namespace Examples.PAMfail_odquws_odquwns

/-- labels `0` (agent `0`) and `1`, `2`, `3` (agent `1`), two actions each -/
abbrev Sg : Sig where
  Y := Fin 4
  ys := [0, 1, 2, 3]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Fin 4 → Fin 2 := ![0, 1, 1, 1]
def ε : Fin 5 → Prop := fun o => o = 1 ∨ o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 3))

/-- the node whose action `0` (a good outcome) is removed; action `1` leads to a bad outcome -/
def child : Fin 2 → GTree Sg (Fin 5) ℚ := ![.outcome 2, .outcome 1]

abbrev T : GTree Sg (Fin 5) ℚ :=
  .decision 3 ![.outcome 0, .decision 2 ![.decision 1 child, .decision 0 ![.outcome 3, .outcome 4]]]

def e : Sg.Act 1 ≃ (Ix.opt (.fin 0)).T := finSuccEquiv 1

abbrev φ : SigHom Sg (Sg.addLabel (.fin 0)) := Sg.addLabelHom (.fin 0)

abbrev T' : GTree (Sg.addLabel (.fin 0)) (Fin 5) ℚ :=
  .decision (some 3) ![.outcome 0, .decision (some 2)
    ![.decision none fun i => (child (e.symm (some i))).relabel φ,
      ((.decision 0 ![.outcome 3, .outcome 4] : GTree Sg (Fin 5) ℚ).relabel φ)]]

def h : Ctx φ (CAM (.fin 0)) T T' :=
  @Ctx.decision Sg (Sg.addLabel (.fin 0)) (Fin 5) _ φ (CAM (.fin 0)) 3 _ _ fun (b : Fin 2) =>
    match b with
    | 0 => Ctx.outcome 0
    | 1 => @Ctx.decision Sg (Sg.addLabel (.fin 0)) (Fin 5) _ φ (CAM (.fin 0)) 2 _ _ fun (c : Fin 2) =>
      match c with
      | 0 => .here (CAM.remove 1 e child)
      | 1 => Ctx.ofRelabel φ (CAM (.fin 0)) (.decision 0 ![.outcome 3, .outcome 4])

def ag' : Option (Fin 4) → Fin 2 := fun z => z.elim (ag 1) ag

/-- the position of the rewritten node -/
def q : Path T' := .cons (.dec 1) (.cons (.dec 0) .here)
/-- the bad outcome below it -/
def r : Path q.subtree := .cons (.dec 0) .here

theorem wf : T.WF := by decide
theorem wf' : T'.WF := by decide
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl

theorem Rb_odquws_T' : Rb_odquws ownerInfo ag' {1} ε T' (q.append r) = 2 := by decide +kernel
theorem Rb_odquws_T : Rb_odquws ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) = 1 := by decide +kernel
theorem Rb_odquwns_T' : Rb_odquwns ownerInfo ag' {1} ε T' (q.append r) = 2 := by decide +kernel
theorem Rb_odquwns_T : Rb_odquwns ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) = 1 := by decide +kernel

end Examples.PAMfail_odquws_odquwns

open Examples.PAMfail_odquws_odquwns in
/-- variant 3 violates (PAM), even with complete information everywhere -/
theorem odquws_not_PAM : ¬ (odquws (ownerInfos ℚ)).PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl r hr
  have h1 : Rb_odquws ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquws ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquws_T', Rb_odquws_T] at h1
  norm_num at h1

open Examples.PAMfail_odquws_odquwns in
/-- variant 4 violates (PAM), even with complete information everywhere -/
theorem odquwns_not_PAM : ¬ (odquwns (ownerInfos ℚ)).PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl r hr
  have h1 : Rb_odquwns ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquwns ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquwns_T', Rb_odquwns_T] at h1
  norm_num at h1

/-! ### Variant 2: an information set straddling the removed branch -/

namespace Examples.PAMfail_quwods

/-- label `0` (agent `0`, two nodes) and label `1` (agent `1`, the root) -/
abbrev Sg : Sig where
  Y := Fin 2
  ys := [0, 1]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Fin 2 → Fin 2 := ![0, 1]
def ε : Fin 4 → Prop := fun o => o = 0 ∨ o = 1 ∨ o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 1 ∨ o = 2))

/-- action `0` (removed): both outcomes bad; action `1`: bad or good -/
def child : Fin 2 → GTree Sg (Fin 4) ℚ :=
  ![.decision 0 ![.outcome 0, .outcome 1], .decision 0 ![.outcome 2, .outcome 3]]

abbrev T : GTree Sg (Fin 4) ℚ := .decision 1 child
def e : Sg.Act 1 ≃ (Ix.opt (.fin 0)).T := finSuccEquiv 1
abbrev φ : SigHom Sg (Sg.addLabel (.fin 0)) := Sg.addLabelHom (.fin 0)
abbrev T' : GTree (Sg.addLabel (.fin 0)) (Fin 4) ℚ :=
  .decision none fun i => (child (e.symm (some i))).relabel φ

def h : Ctx φ (CAM (.fin 0)) T T' := .here (CAM.remove 1 e child)
def ag' : Option (Fin 2) → Fin 2 := fun z => z.elim (ag 1) ag
def q : Path T' := .here
def r : Path q.subtree := .cons (.dec 0) (.cons (.dec (0 : Fin 2)) .here)

theorem wf : T.WF := by decide
theorem wf' : T'.WF := by decide
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl

theorem Rb_quwods_T' : Rb_quwods ownerInfo ag' {0, 1} ε T' (q.append r) = 1 := by decide +kernel
theorem Rb_quwods_T : Rb_quwods ownerInfo ag {0, 1} ε T (h.back CAM.bk (q.append r)) = 0 := by decide +kernel

end Examples.PAMfail_quwods

open Examples.PAMfail_quwods in
/-- variant 2 violates (PAM) when an information set straddles the removed branch -/
theorem quwods_not_PAM : ¬ (quwods (ownerInfos ℚ)).PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {0, 1} q hlab hloc (by decide) rfl r hr
  have h1 : Rb_quwods ownerInfo ag' {0, 1} ε T' (q.append r) ≤
      Rb_quwods ownerInfo ag {0, 1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_quwods_T', Rb_quwods_T] at h1
  norm_num at h1

/-! ### Variant 1: an information set straddling a chance node above the removed node -/

namespace Examples.PAMfail_lbods

/-- labels `0` (root), `1` (the node losing an action), `2` (two nodes, one below each
branch of the chance node); one agent -/
abbrev Sg : Sig where
  Y := Fin 3
  ys := [0, 1, 2]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Fin 3 → Unit := fun _ => ()
def ε : Fin 6 → Prop := fun o => o = 2 ∨ o = 5
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2 ∨ o = 5))

/-- action `0` (removed): a good outcome; action `1`: the node with label `2` -/
def child : Fin 2 → GTree Sg (Fin 6) ℚ := ![.outcome 1, .decision 2 ![.outcome 2, .outcome 3]]

abbrev T : GTree Sg (Fin 6) ℚ :=
  .decision 0 ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![.decision 1 child, .decision 2 ![.outcome 4, .outcome 5]], .outcome 0]
def e : Sg.Act 1 ≃ (Ix.opt (.fin 0)).T := finSuccEquiv 1
abbrev φ : SigHom Sg (Sg.addLabel (.fin 0)) := Sg.addLabelHom (.fin 0)
abbrev T' : GTree (Sg.addLabel (.fin 0)) (Fin 6) ℚ :=
  .decision (some 0) ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![.decision none fun i => (child (e.symm (some i))).relabel φ,
      ((.decision 2 ![.outcome 4, .outcome 5] : GTree Sg (Fin 6) ℚ).relabel φ)], .outcome 0]

def h : Ctx φ (CAM (.fin 0)) T T' :=
  @Ctx.decision Sg (Sg.addLabel (.fin 0)) (Fin 6) _ φ (CAM (.fin 0)) 0 _ _ fun (b : Fin 2) =>
    match b with
    | 0 => @Ctx.chance Sg (Sg.addLabel (.fin 0)) (Fin 6) _ φ (CAM (.fin 0)) (.fin 1)
        ![(1/2 : ℚ), (1/2 : ℚ)] _ _ fun (i : Fin 2) =>
        match i with
        | 0 => .here (CAM.remove 1 e child)
        | 1 => Ctx.ofRelabel φ (CAM (.fin 0)) (.decision 2 ![.outcome 4, .outcome 5])
    | 1 => Ctx.outcome 0

def ag' : Option (Fin 3) → Unit := fun _ => ()
def q : Path T' := .cons (.dec 0) (.cons (.chn 0) .here)
def r : Path q.subtree := .cons (.dec 0) (.cons (.dec (0 : Fin 2)) .here)

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl

theorem Rb_lbods_T' : Rb_lbods ag' {()} ε T' (q.append r) = 3/2 := by decide +kernel
theorem Rb_lbods_T : Rb_lbods ag {()} ε T (h.back CAM.bk (q.append r)) = 1 := by decide +kernel

end Examples.PAMfail_lbods

open Examples.PAMfail_lbods in
/-- variant 1 violates (PAM) when an information set straddles a chance node above the
rewritten node -/
theorem lbods_not_PAM : ¬ (lbods ℚ).PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl r hr
  have h1 : Rb_lbods ag' {()} ε T' (q.append r) ≤ Rb_lbods ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_lbods_T', Rb_lbods_T] at h1
  norm_num at h1

end Responsibility
