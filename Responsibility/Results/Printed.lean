import Responsibility.Results.Prop2

set_option linter.unusedSectionVars false

/-!
# Counterexamples to the axioms as printed

* (IZP) fails for variant 0: a zero-probability good branch keeps a chance node from being
  *certain*; removing it creates a certainty flip right after the group's decision
  (`R_b^0`: `0 → 1`).  The paper's Proposition 2 lists `R⁰` as violating (IZP).
* (IZP) as printed (no restriction on information sets) fails for variants 2, 3 and 4
  (finding F12): when an information set of the group straddles the removed zero-probability
  branch, the class of the surviving node shrinks and `μ`, `ρ` change.  The restricted
  version `IZP'` holds for all variants 1–4 (`Results/Prop2.lean`).
* (IOA) as printed (no complete-information condition) fails for variants 1–4 (finding F11):
  converting one node of a two-node information set of another agent into an ambiguity node
  decouples its resolution from the other node's action.  The conditional version holds for
  all variants (`Results/Prop2.lean`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.IZPfail_clbodm

/-- one label with two actions -/
abbrev Sg : Sig where
  Y := Fin 1
  ys := [0]
  mem_ys := fun y => by fin_cases y; simp
  act := fun _ => .fin 1

def ag : Fin 1 → Unit := fun _ => ()
def ε : Fin 2 → Prop := fun o => o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- the chance node: probability `0` for the good outcome (index `none`), `1` for the bad one -/
def p : (Ix.opt (.fin 0)).T → K := fun i => Option.elim i 0 fun _ => 1
def child : (Ix.opt (.fin 0)).T → GTree Sg (Fin 2) K := fun i => Option.elim i (.outcome 0) fun _ => .outcome 1

abbrev T : GTree Sg (Fin 2) K :=
  .decision 0 fun a => Fin.cases (.chance (.opt (.fin 0)) p child) (fun _ => .outcome 0) a
abbrev T' : GTree Sg (Fin 2) K :=
  .decision 0 fun a => Fin.cases (.chance (.fin 0) (fun i => p (some i)) fun i => child (some i))
    (fun _ => .outcome 0) a

def h : Ctx (SigHom.id Sg) IZP (T (K := K)) T' :=
  @Ctx.decision Sg Sg (Fin 2) _ (SigHom.id Sg) IZP 0 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => .here (IZP.zero (.fin 0) p child rfl)
    | 1 => Ctx.outcome 0

/-- the bad outcome in the new tree -/
def q : Path (T' (K := K)) := .cons (.dec 0) (.cons (.chn 0) .here)

theorem wf : (T (K := ℚ)).WF := by decide +kernel
theorem wf' : (T' (K := ℚ)).WF := by decide +kernel
theorem Rb_clbodm_T' : (Rb_clbodm (K := ℚ)) ag {()} ε T' q = 1 := by decide +kernel
theorem Rb_clbodm_T : (Rb_clbodm (K := ℚ)) ag {()} ε T (h.back IZP.bk q) = 0 := by decide +kernel

end Examples.IZPfail_clbodm

open Examples.IZPfail_clbodm in
/-- variant 0 violates (IZP), as stated in the paper's Proposition 2 -/
theorem clbodm_not_IZP : ¬ (clbodm ℚ).IZP := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} trivial q).1 rfl
  have h1 : (Rb_clbodm (K := ℚ)) ag {()} ε T' q = (Rb_clbodm (K := ℚ)) ag {()} ε T (h.back IZP.bk q) := this
  rw [Rb_clbodm_T', Rb_clbodm_T] at h1
  norm_num at h1

/-! ### (IZP) as printed: variant 2 -/

namespace Examples.IZPfail_quwods

/-- one label (two nodes, one agent), two actions -/
abbrev Sg : Sig where
  Y := Fin 1
  ys := [0]
  mem_ys := fun y => by fin_cases y; simp
  act := fun _ => .fin 1

def ag : Fin 1 → Unit := fun _ => ()
def ε : Fin 4 → Prop := fun o => o = 0 ∨ o = 2 ∨ o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2 ∨ o = 3))

def p : (Ix.opt (.fin 0)).T → K := fun i => Option.elim i 0 fun _ => 1
/-- the zero-probability branch (index `none`) carries the second node of the information
set, whose both outcomes are bad -/
def child : (Ix.opt (.fin 0)).T → GTree Sg (Fin 4) K := fun i =>
  Option.elim i (.decision 0 ![.outcome 2, .outcome 3]) fun _ => .decision 0 ![.outcome 0, .outcome 1]

abbrev T : GTree Sg (Fin 4) K := .chance (.opt (.fin 0)) p child
abbrev T' : GTree Sg (Fin 4) K := .chance (.fin 0) (fun i => p (some i)) fun i => child (some i)

def h : Ctx (SigHom.id Sg) IZP (T (K := K)) T' := .here (IZP.zero (.fin 0) p child rfl)
/-- the surviving decision node -/
def q : Path (T' (K := K)) := .cons (.chn 0) .here

theorem wf : (T (K := ℚ)).WF := by decide +kernel
theorem wf' : (T' (K := ℚ)).WF := by decide +kernel
theorem Rf_quwods_T' : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T' q = 1 := by decide +kernel
theorem Rf_quwods_T : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T (h.back IZP.bk q) = 0 := by decide +kernel

end Examples.IZPfail_quwods

open Examples.IZPfail_quwods in
/-- variant 2 violates (IZP) as printed (an information set straddles the removed branch) -/
theorem quwods_not_IZP : ¬ (quwods (ownerInfos ℚ)).IZP := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} trivial q).2 rfl
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T' q = (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T (h.back IZP.bk q) := this
  rw [Rf_quwods_T', Rf_quwods_T] at h1
  norm_num at h1

/-! ### (IZP) as printed: variants 3 and 4; (IOA) as printed: variants 1–4 -/

namespace Examples.Fig9

/-- labels `0` (agent `0`, two nodes) and `1` (agent `1`), two actions each -/
abbrev Sg : Sig where
  Y := Fin 2
  ys := [0, 1]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Fin 2 → Fin 2 := ![0, 1]
def ε : Fin 5 → Prop := fun o => o = 0 ∨ o = 3 ∨ o = 4
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 3 ∨ o = 4))

/-- the first node of the information set: bad or good -/
def d3 : GTree Sg (Fin 5) K := .decision 0 ![.outcome 0, .outcome 1]
/-- the second node: good or bad -/
def d6 : GTree Sg (Fin 5) K := .decision 0 ![.outcome 2, .outcome 3]

/-! (IZP): the second node sits in a zero-probability branch. -/

def p : (Ix.opt (.fin 0)).T → K := fun i => Option.elim i 0 fun _ => 1
def child : (Ix.opt (.fin 0)).T → GTree Sg (Fin 5) K := fun i => Option.elim i d6 fun _ => d3

abbrev Tz : GTree Sg (Fin 5) K :=
  .decision 1 fun a => Fin.cases (.chance (.opt (.fin 0)) p child) (fun _ => .outcome 4) a
abbrev Tz' : GTree Sg (Fin 5) K :=
  .decision 1 fun a => Fin.cases (.chance (.fin 0) (fun i => p (some i)) fun i => child (some i))
    (fun _ => .outcome 4) a

def hz : Ctx (SigHom.id Sg) IZP (Tz (K := K)) Tz' :=
  @Ctx.decision Sg Sg (Fin 5) _ (SigHom.id Sg) IZP 1 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => .here (IZP.zero (.fin 0) p child rfl)
    | 1 => Ctx.outcome 4

/-- the surviving node of the information set -/
def qd : Path (Tz' (K := K)) := .cons (.dec 0) (.cons (.chn 0) .here)
/-- its good outcome -/
def qo : Path (Tz' (K := K)) := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 1) .here))

theorem wfz : (Tz (K := ℚ)).WF := by decide +kernel
theorem wfz' : (Tz' (K := ℚ)).WF := by decide +kernel
theorem Rb_odquws_Tz' : (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz' qo = 0 := by decide +kernel
theorem Rb_odquws_Tz : (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk qo) = 1 := by decide +kernel
theorem Rf_odquwns_Tz' : (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz' qd = 1 := by decide +kernel
theorem Rf_odquwns_Tz : (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk qd) = 0 := by decide +kernel

/-! (IOAci): the first node of the information set is turned into an ambiguity node; the
group is agent `1`, deciding at the root. -/

abbrev To : GTree Sg (Fin 5) K :=
  .decision 1 fun a => Fin.cases (.chance (.fin 1) ![(1/3 : K), (2/3 : K)] fun i =>
    Fin.cases d3 (fun _ => d6) i) (fun _ => .outcome 4) a
abbrev To' : GTree Sg (Fin 5) K :=
  .decision 1 fun a => Fin.cases (.chance (.fin 1) ![(1/3 : K), (2/3 : K)] fun i =>
    Fin.cases (.ambiguity (Sg.act 0) ![.outcome 0, .outcome 1]) (fun _ => d6) i)
    (fun _ => .outcome 4) a

def ho : Ctx (SigHom.id Sg) IOA (To (K := K)) To' :=
  @Ctx.decision Sg Sg (Fin 5) _ (SigHom.id Sg) IOA 1 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => @Ctx.chance Sg Sg (Fin 5) _ (SigHom.id Sg) IOA (.fin 1) ![(1/3 : K), (2/3 : K)] _ _
        fun (i : Fin 2) =>
          match i with
          | 0 => .here (IOA.toAmb (S := Sg) 0 (![.outcome 0, .outcome 1] : Fin 2 → GTree Sg (Fin 5) K))
          | 1 => @Ctx.decision Sg Sg (Fin 5) _ (SigHom.id Sg) IOA 0 _ _ fun (b : Fin 2) =>
              match b with
              | 0 => Ctx.outcome 2
              | 1 => Ctx.outcome 3
    | 1 => Ctx.outcome 4

theorem wfo : (To (K := ℚ)).WF := by decide +kernel
theorem wfo' : (To' (K := ℚ)).WF := by decide +kernel
theorem hcond : ∀ l ∈ (ho (K := ℚ)).locals, ag l.2.2.label ∉ ({1} : Finset (Fin 2)) := by decide +kernel
theorem Rf_lbods_To' : (Rf_lbods (K := ℚ)) ag {1} ε To' .here = 1 := by decide +kernel
theorem Rf_lbods_To : (Rf_lbods (K := ℚ)) ag {1} ε To (ho.back IOA.bk .here) = 2/3 := by decide +kernel
theorem Rf_quwods_To' : (Rf_quwods (K := ℚ)) ownerInfo ag {1} ε To' .here = 0 := by decide +kernel
theorem Rf_quwods_To : (Rf_quwods (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) = 1/3 := by decide +kernel
theorem Rf_odquws_To' : (Rf_odquws (K := ℚ)) ownerInfo ag {1} ε To' .here = 1 := by decide +kernel
theorem Rf_odquws_To : (Rf_odquws (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) = 2/3 := by decide +kernel
theorem Rf_odquwns_To' : (Rf_odquwns (K := ℚ)) ownerInfo ag {1} ε To' .here = 1 := by decide +kernel
theorem Rf_odquwns_To : (Rf_odquwns (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) = 2/3 := by decide +kernel

end Examples.Fig9

open Examples.Fig9 in
/-- variant 3 violates (IZP) as printed -/
theorem odquws_not_IZP : ¬ (odquws (ownerInfos ℚ)).IZP := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} trivial qo).1 rfl
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz' qo = (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk qo) := this
  rw [Rb_odquws_Tz', Rb_odquws_Tz] at h1
  norm_num at h1

open Examples.Fig9 in
/-- variant 4 violates (IZP) as printed -/
theorem odquwns_not_IZP : ¬ (odquwns (ownerInfos ℚ)).IZP := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} trivial qd).2 rfl
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz' qd = (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk qd) := this
  rw [Rf_odquwns_Tz', Rf_odquwns_Tz] at h1
  norm_num at h1

open Examples.Fig9 in
/-- variant 1 violates (IOA) as printed -/
theorem lbods_not_IOA : ¬ (lbods ℚ).IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  have h1 : (Rf_lbods (K := ℚ)) ag {1} ε To' .here = (Rf_lbods (K := ℚ)) ag {1} ε To (ho.back IOA.bk .here) := this
  rw [Rf_lbods_To', Rf_lbods_To] at h1
  norm_num at h1

open Examples.Fig9 in
/-- variant 2 violates (IOA) as printed -/
theorem quwods_not_IOA : ¬ (quwods (ownerInfos ℚ)).IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {1} ε To' .here = (Rf_quwods (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) :=
    this
  rw [Rf_quwods_To', Rf_quwods_To] at h1
  norm_num at h1

open Examples.Fig9 in
/-- variant 3 violates (IOA) as printed -/
theorem odquws_not_IOA : ¬ (odquws (ownerInfos ℚ)).IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  have h1 : (Rf_odquws (K := ℚ)) ownerInfo ag {1} ε To' .here = (Rf_odquws (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) :=
    this
  rw [Rf_odquws_To', Rf_odquws_To] at h1
  norm_num at h1

open Examples.Fig9 in
/-- variant 4 violates (IOA) as printed -/
theorem odquwns_not_IOA : ¬ (odquwns (ownerInfos ℚ)).IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo ag {1} ε To' .here = (Rf_odquwns (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) :=
    this
  rw [Rf_odquwns_To', Rf_odquwns_To] at h1
  norm_num at h1

end Responsibility
