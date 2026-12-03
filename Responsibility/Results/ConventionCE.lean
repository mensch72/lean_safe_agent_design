import Responsibility.Results.Convention
import Responsibility.Results.ClosureInstances
import Responsibility.Results.AMF
import Responsibility.Results.CAM
import Responsibility.Results.IST_odqsuw
import Responsibility.Results.AMF_odrsuw
import Responsibility.Results.CAM_odrsuw
import Responsibility.Results.PAM_clbodm
import Responsibility.Results.LabelClosure

/-!
# The counterexamples under the convention

Every counterexample of the axiom tables to a deletion axiom ((PAM), (CAM), (AMF), (IZP))
starts from a tree without nodes with a single successor, but the deletion in most of them
leaves such a node (a decision with one action, a one-branch ambiguity node, a sure-thing
chance node).  Under the convention (`Results/Convention.lean`) that node is contracted, and
the axiom compares the tree before the deletion with the contracted tree.  This file gives,
for each of these counterexamples, the contracted tree `T''`, the contraction as an (IST)
derivation, checks that both compared trees satisfy the convention (`GTree.NoUnary`, by
computation), recomputes the values on `T''` (kernel computation), and proves that the
variant violates the convention's version of the axiom.  The values are those of the
uncontracted tree, as (IST) predicts for these variants.

The positive entries carry over by `RF.PAMc_of`, `RF.CAMc_of`, `RF.AMFc_of`, `RF.IZPc_of`,
`RF.IZP'c_of` from the original axiom and (IST); they are listed at the end.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples

/-! ### (PAM): variants 3 and 4 and their closures -/

namespace PAMfail_odquws_odquwns

abbrev S2 : Sig := Sg.addLabel (.fin 0)

/-- after the deletion the node keeps one action; the contraction replaces it by its child -/
abbrev T'' : GTree S2 (Fin 5) ℚ :=
  .decision (some 3) ![.outcome 0, .decision (some 2)
    ![(child (e.symm (some 0))).relabel φ,
      ((.decision 0 ![.outcome 3, .outcome 4] : GTree Sg (Fin 5) ℚ).relabel φ)]]

/-- the contraction of the node left with one action -/
def lIST : IST (S := S2) (O := Fin 5) (.decision none fun i => (child (e.symm (some i))).relabel φ)
    ((child (e.symm (some 0))).relabel φ) :=
  IST.dec (S := S2) none (fun a b => (Fin.fin_one_eq_zero a).trans (Fin.fin_one_eq_zero b).symm)
    (fun i => (child (e.symm (some i))).relabel φ)

def h' : Ctx (SigHom.id S2) IST T' T'' :=
  @Ctx.decision S2 S2 (Fin 5) _ (SigHom.id S2) IST (some 3) _ _ fun (b : Fin 2) =>
    match b with
    | 0 => Ctx.outcome 0
    | 1 => @Ctx.decision S2 S2 (Fin 5) _ (SigHom.id S2) IST (some 2) _ _ fun (c : Fin 2) =>
      match c with
      | 0 => .here lIST
      | 1 => Ctx.refl IST _

/-- the bad outcome, now directly below the node with label `2` -/
def q'' : Path T'' := .cons (.dec 1) (.cons (.dec 0) .here)

theorem wf'' : T''.WF := by decide
theorem nu : T.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu'' : T''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hc'' : ∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0 := by decide
theorem hb : h'.back IST.bk q'' = q.append r := rfl

theorem Rb_odquws_T'' : Rb_odquws ownerInfo ag' {1} ε T'' q'' = 2 := by decide +kernel
theorem Rb_odquwns_T'' : Rb_odquwns ownerInfo ag' {1} ε T'' q'' = 2 := by decide +kernel

end PAMfail_odquws_odquwns

/-! ### (PAM): variant 2 -/

namespace PAMfail_quwods

abbrev S2 : Sig := Sg.addLabel (.fin 0)

/-- the root keeps one action and is contracted -/
abbrev T'' : GTree S2 (Fin 4) ℚ := (child (e.symm (some 0))).relabel φ

/-- the contraction of the root, left with one action -/
def lIST : IST T' T'' :=
  IST.dec (S := S2) none (fun a b => (Fin.fin_one_eq_zero a).trans (Fin.fin_one_eq_zero b).symm)
    (fun i => (child (e.symm (some i))).relabel φ)

def h' : Ctx (SigHom.id S2) IST T' T'' := .here lIST

def q'' : Path T'' := .cons (.dec (0 : Fin 2)) .here

theorem wf'' : T''.WF := by decide
theorem nu : T.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu'' : T''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hc'' : ∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0 := by decide
theorem hb : h'.back IST.bk q'' = q.append r := rfl

theorem Rb_quwods_T'' : Rb_quwods ownerInfo ag' {0, 1} ε T'' q'' = 1 := by decide +kernel

end PAMfail_quwods

/-! ### (PAM): variant 1 -/

namespace PAMfail_lbods

abbrev S2 : Sig := Sg.addLabel (.fin 0)

abbrev T'' : GTree S2 (Fin 6) ℚ :=
  .decision (some 0) ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![(child (e.symm (some 0))).relabel φ,
      ((.decision 2 ![.outcome 4, .outcome 5] : GTree Sg (Fin 6) ℚ).relabel φ)], .outcome 0]

/-- the contraction of the node left with one action -/
def lIST : IST (S := S2) (O := Fin 6) (.decision none fun i => (child (e.symm (some i))).relabel φ)
    ((child (e.symm (some 0))).relabel φ) :=
  IST.dec (S := S2) none (fun a b => (Fin.fin_one_eq_zero a).trans (Fin.fin_one_eq_zero b).symm)
    (fun i => (child (e.symm (some i))).relabel φ)

def h' : Ctx (SigHom.id S2) IST T' T'' :=
  @Ctx.decision S2 S2 (Fin 6) _ (SigHom.id S2) IST (some 0) _ _ fun (b : Fin 2) =>
    match b with
    | 0 => @Ctx.chance S2 S2 (Fin 6) _ (SigHom.id S2) IST (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] _ _
        fun (i : Fin 2) =>
        match i with
        | 0 => .here lIST
        | 1 => Ctx.refl IST _
    | 1 => Ctx.outcome 0

def q'' : Path T'' := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec (0 : Fin 2)) .here))

theorem wf'' : T''.WF := by decide +kernel
theorem nu : T.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu'' : T''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hc'' : ∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0 := by decide
theorem hb : h'.back IST.bk q'' = q.append r := rfl

theorem Rb_lbods_T'' : Rb_lbods ag' {()} ε T'' q'' = 3/2 := by decide +kernel

end PAMfail_lbods

/-! ### (CAM): variant 4 (the deletion keeps two actions; nothing to contract) -/

namespace CAMfail

theorem nu : (T (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu' : (T' (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hc' : ∀ l ∈ (Ctx.refl IST (T' (K := ℚ))).locals, ∀ z ∈ l.2.2.label?, (T' (K := ℚ)).countLabel z = 0 := by decide

end CAMfail

/-! ### (AMF): variants 1, 2, 4 and closures -/

namespace AMFfail

/-- the one-branch ambiguity node of `T1'` contracted -/
abbrev T1'' : GTree Sg (Fin 2) ℚ := .decision 0 fun a => Option.elim a (.outcome 1) fun _ => .outcome 0
/-- the one-branch ambiguity node of `T2'` contracted -/
abbrev T2'' : GTree Sg (Fin 2) ℚ := .decision 0 fun a => Option.elim a (amb 1 0) fun _ => .outcome 0

def h1' : Ctx (SigHom.id Sg) IST T1' T1'' :=
  @Ctx.decision Sg Sg (Fin 2) _ (SigHom.id Sg) IST 0 _ _ fun (a : Option (Fin 1)) => match a with
    | none => .here (IST.amb (.outcome 1))
    | some _ => Ctx.refl IST _

def h2' : Ctx (SigHom.id Sg) IST T2' T2'' :=
  @Ctx.decision Sg Sg (Fin 2) _ (SigHom.id Sg) IST 0 _ _ fun (a : Option (Fin 1)) => match a with
    | none => Ctx.refl IST _
    | some _ => .here (IST.amb (.outcome 0))

theorem wf1'' : T1''.WF := by decide
theorem wf2'' : T2''.WF := by decide
theorem nu1 : (T1 (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu1'' : T1''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu2 : (T2 (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu2'' : T2''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hc1 : ∀ l ∈ h1'.locals, ∀ z ∈ l.2.2.label?, T1''.countLabel z = 0 := by decide
theorem hc2 : ∀ l ∈ h2'.locals, ∀ z ∈ l.2.2.label?, T2''.countLabel z = 0 := by decide

theorem Rf_lbods_T1'' : Rf_lbods ag {()} ε T1'' .here = 1 := by decide +kernel
theorem Rf_quwods_T2'' : Rf_quwods ownerInfo ag {()} ε T2'' .here = 1 := by decide +kernel
theorem Rf_odquwns_T2'' : Rf_odquwns ownerInfo ag {()} ε T2'' .here = 1 := by decide +kernel

end AMFfail

/-! ### (IZP): variants 0, 2, 3, 4 and closures -/

namespace IZPfail_clbodm

/-- the sure-thing chance node left by the deletion, contracted -/
abbrev T'' : GTree Sg (Fin 2) ℚ := .decision 0 fun a => Fin.cases (.outcome 1) (fun _ => .outcome 0) a

def h' : Ctx (SigHom.id Sg) IST T' T'' :=
  @Ctx.decision Sg Sg (Fin 2) _ (SigHom.id Sg) IST 0 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => .here (IST.chn (fun i => p (some i)) (.outcome 1))
    | 1 => Ctx.outcome 0

def q'' : Path T'' := .cons (.dec 0) .here

theorem wf'' : T''.WF := by decide
theorem nu : (T (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu'' : T''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hc'' : ∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0 := by decide
theorem hb : h'.back IST.bk q'' = q := rfl

theorem Rb_clbodm_T'' : Rb_clbodm ag {()} ε T'' q'' = 1 := by decide +kernel

end IZPfail_clbodm

namespace IZPfail_quwods

abbrev T'' : GTree Sg (Fin 4) ℚ := .decision 0 ![.outcome 0, .outcome 1]

def h' : Ctx (SigHom.id Sg) IST T' T'' := .here (IST.chn (fun i => p (some i)) T'')

theorem wf'' : T''.WF := by decide
theorem nu : (T (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu'' : T''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hc'' : ∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0 := by decide
theorem hb : h'.back IST.bk .here = q := rfl

theorem Rf_quwods_T'' : Rf_quwods ownerInfo ag {()} ε T'' .here = 1 := by decide +kernel

end IZPfail_quwods

namespace Fig9

abbrev Tz'' : GTree Sg (Fin 5) ℚ := .decision 1 fun a => Fin.cases d3 (fun _ => .outcome 4) a

def hz' : Ctx (SigHom.id Sg) IST Tz' Tz'' :=
  @Ctx.decision Sg Sg (Fin 5) _ (SigHom.id Sg) IST 1 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => .here (IST.chn (fun i => p (some i)) d3)
    | 1 => Ctx.outcome 4

def qd'' : Path Tz'' := .cons (.dec 0) .here
def qo'' : Path Tz'' := .cons (.dec 0) (.cons (.dec 1) .here)

theorem wfz'' : Tz''.WF := by decide
theorem nuz : (Tz (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nuz'' : Tz''.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem hcz : ∀ l ∈ hz'.locals, ∀ z ∈ l.2.2.label?, Tz''.countLabel z = 0 := by decide
theorem hbd : hz'.back IST.bk qd'' = qd := rfl
theorem hbo : hz'.back IST.bk qo'' = qo := rfl

theorem Rb_odquws_Tz'' : Rb_odquws ownerInfo ag {0} ε Tz'' qo'' = 0 := by decide +kernel
theorem Rf_odquwns_Tz'' : Rf_odquwns ownerInfo ag {0} ε Tz'' qd'' = 1 := by decide +kernel

end Fig9

/-! ### The Δμ example (PLAN F2) under the convention

The base paper's `Δμ(v_d, a) = max_{v' ∼ v_d} μ(c_{v'}(a)) − μ(v_d)` can be negative.  The
original example (`Examples/Counterexamples.lean`, `DmuNeg`) uses a single-action node and
sure-thing chance nodes; here `i` has two actions and the chance nodes two branches, and the
effect is the same: `μ(v_d) = μ(v_d') = 1` (the group cannot tell the states apart at `i`'s
information set), `μ = 0` after either action in either state (at the chance node the state is
known), so the printed formula gives `0 − 1 = −1`, while the corrected `Δμ` is `0`. -/

namespace DmuNegC

/-- labels `0` (agent `i`) and `1` (agent `j`), two actions each -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Fin 2 := ![0, 1]
/-- `j`'s node, with outcomes for its actions `x` and `y` -/
def u (o o' : Fin 4) : GTree Sg (Fin 4) ℚ := .decision 1 ![.outcome o, .outcome o']
/-- a chance node with two equally likely branches to copies of `j`'s node -/
def w (o o' : Fin 4) : GTree Sg (Fin 4) ℚ := .chance (.fin 1) ![1/2, 1/2] ![u o o', u o o']
/-- two states; in each, `i` moves (two actions), then chance, then `j` -/
def T : GTree Sg (Fin 4) ℚ :=
  .ambiguity (.fin 1) ![.decision 0 ![w 0 1, w 0 1], .decision 0 ![w 2 3, w 2 3]]
/-- `x` is bad in the first state, `y` in the second -/
def ε (o : Fin 4) : Prop := o = 0 ∨ o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 3))

def a0 : Sg.Act 0 := (0 : Fin 2)
def vd : Path T := .cons (.amb 0) .here
def vd' : Path T := .cons (.amb 1) .here
def Gij : Finset (Fin 2) := {0, 1}

theorem wf : T.WF := by decide +kernel
theorem nu : T.NoUnary := GTree.noUnary_of_B _ (by decide)
theorem mu_vd : mu ownerInfo ag Gij ε T vd = 1 := by decide +kernel
theorem mu_vd' : mu ownerInfo ag Gij ε T vd' = 1 := by decide +kernel
theorem mu_after : mu ownerInfo ag Gij ε T (vd.snoc (.dec a0)) = 0 := by decide +kernel
theorem mu_after' : mu ownerInfo ag Gij ε T (vd'.snoc (.dec a0)) = 0 := by decide +kernel
/-- the corrected `Δμ` is `0` -/
theorem dmu_vd : dmu ownerInfo ag Gij ε T vd (.dec a0) = 0 := by decide +kernel

/-- the printed formula: the maximum over the information set of `μ` after `a`, minus `μ(v_d)` -/
theorem printed_dmu_neg :
    max (mu ownerInfo ag Gij ε T (vd.snoc (.dec a0))) (mu ownerInfo ag Gij ε T (vd'.snoc (.dec a0))) -
      mu ownerInfo ag Gij ε T vd = -1 := by
  rw [mu_after, mu_after', mu_vd]; norm_num

end DmuNegC

end Examples

/-! ### The violations -/

section violations
open Examples

open PAMfail_odquws_odquwns in
theorem odquws_not_PAMc : ¬ (odquws (ownerInfos ℚ)).PAMc := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' wf'' nu nu'' h h' hc'' ε {1} q hlab hloc (by decide) rfl r q''
    hr rfl hb
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag' {1} ε T'' q'' ≤ (Rb_odquws (K := ℚ)) ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) :=
    this
  rw [Rb_odquws_T'', Rb_odquws_T] at h1
  norm_num at h1

open PAMfail_odquws_odquwns in
theorem odquwns_not_PAMc : ¬ (odquwns (ownerInfos ℚ)).PAMc := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' wf'' nu nu'' h h' hc'' ε {1} q hlab hloc (by decide) rfl r q''
    hr rfl hb
  have h1 : (Rb_odquwns (K := ℚ)) ownerInfo ag' {1} ε T'' q'' ≤ (Rb_odquwns (K := ℚ)) ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) :=
    this
  rw [Rb_odquwns_T'', Rb_odquwns_T] at h1
  norm_num at h1

open PAMfail_odquws_odquwns in
theorem odquws_g_not_PAMc : ¬ (odquws (ownerInfos ℚ)).closure.PAMc := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' wf'' nu nu'' h h' hc'' ε {1} q hlab hloc (by decide) rfl r q''
    hr rfl hb
  rw [RF.closure_Rb_singleton _ _ _ _ (odquws_tame _), RF.closure_Rb_singleton _ _ _ _ (odquws_tame _)]
    at this
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag' {1} ε T'' q'' ≤ (Rb_odquws (K := ℚ)) ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) :=
    this
  rw [Rb_odquws_T'', Rb_odquws_T] at h1
  norm_num at h1

open PAMfail_odquws_odquwns in
theorem odquwns_g_not_PAMc : ¬ (odquwns (ownerInfos ℚ)).closure.PAMc := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' wf'' nu nu'' h h' hc'' ε {1} q hlab hloc (by decide) rfl r q''
    hr rfl hb
  rw [RF.closure_Rb_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rb_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : (Rb_odquwns (K := ℚ)) ownerInfo ag' {1} ε T'' q'' ≤ (Rb_odquwns (K := ℚ)) ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) :=
    this
  rw [Rb_odquwns_T'', Rb_odquwns_T] at h1
  norm_num at h1

open PAMfail_quwods in
theorem quwods_not_PAMc : ¬ (quwods (ownerInfos ℚ)).PAMc := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' wf'' nu nu'' h h' hc'' ε {0, 1} q hlab hloc (by decide) rfl r
    q'' hr rfl hb
  have h1 : (Rb_quwods (K := ℚ)) ownerInfo ag' {0, 1} ε T'' q'' ≤
      (Rb_quwods (K := ℚ)) ownerInfo ag {0, 1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_quwods_T'', Rb_quwods_T] at h1
  norm_num at h1

open PAMfail_lbods in
theorem lbods_not_PAMc : ¬ (lbods ℚ).PAMc := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' wf'' nu nu'' h h' hc'' ε {()} q hlab hloc
    (Finset.mem_singleton_self _) rfl r q'' hr rfl hb
  have h1 : (Rb_lbods (K := ℚ)) ag' {()} ε T'' q'' ≤ (Rb_lbods (K := ℚ)) ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_lbods_T'', Rb_lbods_T] at h1
  norm_num at h1

open CAMfail in
theorem odquwns_not_CAMc : ¬ (odquwns (ownerInfos ℚ)).CAMc := by
  intro hax
  have := hax Sg (.fin 1) ag 0 wf wf' wf' nu nu' h (Ctx.refl IST T') hc' ε {()} .here rfl rfl
    (Finset.mem_singleton_self _) rfl .here rfl rfl
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo (fun z : Option (Fin 1) => z.elim (ag 0) ag) {()} ε T' .here ≤
      (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T (h.back CAM.bk .here) := this
  rw [show (fun z : Option (Fin 1) => z.elim (ag 0) ag) = ag' from rfl, Rf_odquwns_T', Rf_odquwns_T] at h1
  norm_num at h1

open CAMfail in
theorem odquwns_g_not_CAMc : ¬ (odquwns (ownerInfos ℚ)).closure.CAMc := by
  intro hax
  have := hax Sg (.fin 1) ag 0 wf wf' wf' nu nu' h (Ctx.refl IST T') hc' ε {()} .here rfl rfl
    (Finset.mem_singleton_self _) rfl .here rfl rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo (fun z : Option (Fin 1) => z.elim (ag 0) ag) {()} ε T' .here ≤
      (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T (h.back CAM.bk .here) := this
  rw [show (fun z : Option (Fin 1) => z.elim (ag 0) ag) = ag' from rfl, Rf_odquwns_T', Rf_odquwns_T] at h1
  norm_num at h1

open AMFfail in
theorem lbods_not_AMFc : ¬ (lbods ℚ).AMFc := by
  intro hax
  have := hax Sg ag wf1 wf1' wf1'' nu1 nu1'' h1 h1' hc1 ε {()} .here rfl rfl
  have h : (Rf_lbods (K := ℚ)) ag {()} ε T1'' .here ≤ (Rf_lbods (K := ℚ)) ag {()} ε T1 (h1.back AMF.bk (h1'.back IST.bk .here)) :=
    this
  rw [Rf_lbods_T1'', show h1'.back IST.bk .here = .here from rfl, Rf_lbods_T1] at h
  norm_num at h

open AMFfail in
theorem quwods_not_AMFc : ¬ (quwods (ownerInfos ℚ)).AMFc := by
  intro hax
  have := hax Sg ag wf2 wf2' wf2'' nu2 nu2'' h2 h2' hc2 ε {()} .here rfl rfl
  have h : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T2'' .here ≤
      (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T2 (h2.back AMF.bk (h2'.back IST.bk .here)) := this
  rw [Rf_quwods_T2'', show h2'.back IST.bk .here = .here from rfl, Rf_quwods_T2] at h
  norm_num at h

open AMFfail in
theorem odquwns_not_AMFc : ¬ (odquwns (ownerInfos ℚ)).AMFc := by
  intro hax
  have := hax Sg ag wf2 wf2' wf2'' nu2 nu2'' h2 h2' hc2 ε {()} .here rfl rfl
  have h : (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T2'' .here ≤
      (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T2 (h2.back AMF.bk (h2'.back IST.bk .here)) := this
  rw [Rf_odquwns_T2'', show h2'.back IST.bk .here = .here from rfl, Rf_odquwns_T2] at h
  norm_num at h

open AMFfail in
theorem quwods_g_not_AMFc : ¬ (quwods (ownerInfos ℚ)).closure.AMFc := by
  intro hax
  have := hax Sg ag wf2 wf2' wf2'' nu2 nu2'' h2 h2' hc2 ε {()} .here rfl rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at this
  have h : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T2'' .here ≤
      (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T2 (h2.back AMF.bk (h2'.back IST.bk .here)) := this
  rw [Rf_quwods_T2'', show h2'.back IST.bk .here = .here from rfl, Rf_quwods_T2] at h
  norm_num at h

open AMFfail in
theorem odquwns_g_not_AMFc : ¬ (odquwns (ownerInfos ℚ)).closure.AMFc := by
  intro hax
  have := hax Sg ag wf2 wf2' wf2'' nu2 nu2'' h2 h2' hc2 ε {()} .here rfl rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h : (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T2'' .here ≤
      (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T2 (h2.back AMF.bk (h2'.back IST.bk .here)) := this
  rw [Rf_odquwns_T2'', show h2'.back IST.bk .here = .here from rfl, Rf_odquwns_T2] at h
  norm_num at h

open IZPfail_clbodm in
theorem clbodm_not_IZPc : ¬ (clbodm ℚ).IZPc := by
  intro hax
  have := (hax Sg ag wf wf' wf'' nu nu'' h h' hc'' ε {()} q'').1 rfl rfl
  have h1 : (Rb_clbodm (K := ℚ)) ag {()} ε T'' q'' = (Rb_clbodm (K := ℚ)) ag {()} ε T (h.back IZP.bk (h'.back IST.bk q'')) := this
  rw [Rb_clbodm_T'', hb, Rb_clbodm_T] at h1
  norm_num at h1

open IZPfail_quwods in
theorem quwods_not_IZPc : ¬ (quwods (ownerInfos ℚ)).IZPc := by
  intro hax
  have := (hax Sg ag wf wf' wf'' nu nu'' h h' hc'' ε {()} .here).2 rfl rfl
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T'' .here =
      (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T (h.back IZP.bk (h'.back IST.bk .here)) := this
  rw [Rf_quwods_T'', hb, Rf_quwods_T] at h1
  norm_num at h1

open IZPfail_quwods in
theorem quwods_g_not_IZPc : ¬ (quwods (ownerInfos ℚ)).closure.IZPc := by
  intro hax
  have := (hax Sg ag wf wf' wf'' nu nu'' h h' hc'' ε {()} .here).2 rfl rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at this
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T'' .here =
      (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T (h.back IZP.bk (h'.back IST.bk .here)) := this
  rw [Rf_quwods_T'', hb, Rf_quwods_T] at h1
  norm_num at h1

open Fig9 in
theorem odquws_not_IZPc : ¬ (odquws (ownerInfos ℚ)).IZPc := by
  intro hax
  have := (hax Sg ag wfz wfz' wfz'' nuz nuz'' hz hz' hcz ε {0} qo'').1 rfl rfl
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz'' qo'' =
      (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk (hz'.back IST.bk qo'')) := this
  rw [Rb_odquws_Tz'', hbo, Rb_odquws_Tz] at h1
  norm_num at h1

open Fig9 in
theorem odquwns_not_IZPc : ¬ (odquwns (ownerInfos ℚ)).IZPc := by
  intro hax
  have := (hax Sg ag wfz wfz' wfz'' nuz nuz'' hz hz' hcz ε {0} qd'').2 rfl rfl
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz'' qd'' =
      (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk (hz'.back IST.bk qd'')) := this
  rw [Rf_odquwns_Tz'', hbd, Rf_odquwns_Tz] at h1
  norm_num at h1

open Fig9 in
theorem odquws_g_not_IZPc : ¬ (odquws (ownerInfos ℚ)).closure.IZPc := by
  intro hax
  have := (hax Sg ag wfz wfz' wfz'' nuz nuz'' hz hz' hcz ε {0} qo'').1 rfl rfl
  rw [RF.closure_Rb_singleton _ _ _ _ (odquws_tame _), RF.closure_Rb_singleton _ _ _ _ (odquws_tame _)]
    at this
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz'' qo'' =
      (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk (hz'.back IST.bk qo'')) := this
  rw [Rb_odquws_Tz'', hbo, Rb_odquws_Tz] at h1
  norm_num at h1

open Fig9 in
theorem odquwns_g_not_IZPc : ¬ (odquwns (ownerInfos ℚ)).closure.IZPc := by
  intro hax
  have := (hax Sg ag wfz wfz' wfz'' nuz nuz'' hz hz' hcz ε {0} qd'').2 rfl rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz'' qd'' =
      (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk (hz'.back IST.bk qd'')) := this
  rw [Rf_odquwns_Tz'', hbd, Rf_odquwns_Tz] at h1
  norm_num at h1

end violations

/-! ### The positive entries carry over -/

section positive

theorem clbodm_PAMc : (clbodm K).PAMc := RF.PAMc_of clbodm_PAM clbodm_IST
theorem clbodm_CAMc : (clbodm K).CAMc := RF.CAMc_of clbodm_CAM clbodm_IST
theorem clbodm_AMFc : (clbodm K).AMFc := RF.AMFc_of clbodm_AMF clbodm_IST
theorem lbods_CAMc : (lbods K).CAMc := RF.CAMc_of lbods_CAM lbods_IST
theorem lbods_IZPc : (lbods K).IZPc := RF.IZPc_of lbods_IZP lbods_IST
theorem lbods_IZP'c : (lbods K).IZP'c := RF.IZP'c_of lbods_IZP' lbods_IST
theorem quwods_CAMc : (quwods (ownerInfos K)).CAMc := RF.CAMc_of quwods_CAM quwods_IST
theorem quwods_IZP'c : (quwods (ownerInfos K)).IZP'c := RF.IZP'c_of quwods_IZP' quwods_IST
theorem odquws_CAMc : (odquws (ownerInfos K)).CAMc := RF.CAMc_of odquws_CAM odquws_IST
theorem odquws_AMFc : (odquws (ownerInfos K)).AMFc := RF.AMFc_of odquws_AMF odquws_IST
theorem odquws_IZP'c : (odquws (ownerInfos K)).IZP'c := RF.IZP'c_of odquws_IZP' odquws_IST
theorem odquwns_IZP'c : (odquwns (ownerInfos K)).IZP'c := RF.IZP'c_of odquwns_IZP' odquwns_IST
theorem odqsuw_CAMc : (odqsuw (ownerInfos K)).CAMc := RF.CAMc_of odqsuw_CAM odqsuw_IST
theorem odqsuw_AMFc : (odqsuw (ownerInfos K)).AMFc := RF.AMFc_of odqsuw_AMF odqsuw_IST
theorem odrsuw_CAMc : (odrsuw (ownerInfos K)).CAMc := RF.CAMc_of odrsuw_CAM odrsuw_IST
theorem odrsuw_AMFc : (odrsuw (ownerInfos K)).AMFc := RF.AMFc_of odrsuw_AMF odrsuw_IST
theorem odrsuw_IZP'c : (odrsuw (ownerInfos K)).IZP'c := RF.IZP'c_of odrsuw_IZP' odrsuw_IST
theorem odrsuw_g_CAMc : (odrsuw_g (ownerInfos K)).CAMc := RF.CAMc_of odrsuw_g_CAM odrsuw_g_IST
theorem odrsuw_g_AMFc : (odrsuw_g (ownerInfos K)).AMFc := RF.AMFc_of odrsuw_g_AMF odrsuw_g_IST
theorem odrsuw_g_IZP'c : (odrsuw_g (ownerInfos K)).IZP'c := RF.IZP'c_of odrsuw_g_IZP' odrsuw_g_IST
theorem odrsuw_i_AMFc : (odrsuw_i K).AMFc := RF.AMFc_of odrsuw_i_AMF odrsuw_i_IST
theorem odrsuw_i_IZP'c : (odrsuw_i K).IZP'c := RF.IZP'c_of odrsuw_i_IZP' odrsuw_i_IST
theorem quwods_g_CAMc : (quwods (ownerInfos K)).closure.CAMc := RF.CAMc_of quwods_g_CAM quwods_g_IST
theorem quwods_g_IZP'c : (quwods (ownerInfos K)).closure.IZP'c := RF.IZP'c_of quwods_g_IZP' quwods_g_IST
theorem odquws_g_AMFc : (odquws (ownerInfos K)).closure.AMFc := RF.AMFc_of odquws_g_AMF odquws_g_IST
theorem odquws_g_IZP'c : (odquws (ownerInfos K)).closure.IZP'c := RF.IZP'c_of odquws_g_IZP' odquws_g_IST
theorem odquwns_g_IZP'c : (odquwns (ownerInfos K)).closure.IZP'c := RF.IZP'c_of odquwns_g_IZP' odquwns_g_IST
theorem odqsuw_g_CAMc : (odqsuw (ownerInfos K)).closure.CAMc := RF.CAMc_of odqsuw_g_CAM odqsuw_g_IST
theorem odqsuw_g_AMFc : (odqsuw (ownerInfos K)).closure.AMFc := RF.AMFc_of odqsuw_g_AMF odqsuw_g_IST

end positive

end Responsibility
