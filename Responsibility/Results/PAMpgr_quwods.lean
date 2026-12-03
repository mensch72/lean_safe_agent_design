import Responsibility.Results.ClaimsDPAM
import Responsibility.Results.CastRecall
import Responsibility.Results.CastMap
import Responsibility.Results.CastExamples

/-!
# quwods and quwods.g fail (PAMpgr)

quwods has (PAMci) (`quwods_PAMci`, every label of the tree at most once), and the prototype
found no violation of (PAMpgr).  A violation needs an information set of an *outsider* across
the removed branch and the rest of the tree, while the group has complete information (so its
recall is perfect).

Agents `0` (the group `{0}`) and `1`; labels `0`, `1`, `2` of `0`, label `3` of `1`; binary
actions; harm = `true`.  `0` decides at label `0` between `a` (a fair coin between `g3` and `j10`)
and `b` (safe).  At `g3` (label `1`), `a` leads to an ambiguity node with the possibilities
`j5` and a safe outcome, `b` to harm.  `j5` and `j10` are `1`'s nodes with label `3`: at `j5`
action `0` harms, at `j10` action `0` leads to a fair coin between `0`'s decision `g12` (label `2`,
`a` harmful, `b` safe) and a safe outcome, action `1` harms.  `1`'s one information set cannot
make both `j5` and `j10` harmful, so committing to `a` at the root has minimax likelihood `1/2`
(with `a` at `g3`); after `g3`'s action `a` is removed (path `a`, `b` to the harm below `g3`),
that hedge is gone and the minimax likelihood after `a` is `1`.  quwods's backward
responsibility at the harm below `g3` rises from `1/2` to `1`; the same for its subgroup
closure quwods.g.
-/

namespace Responsibility

namespace Examples.PAMpgr_quwods

/-- labels `0`, `1`, `2` (agent `0`) and `3` (agent `1`) -/
abbrev Sg : Sig where
  Y := Fin 4
  ys := [0, 1, 2, 3]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Fin 4 → Fin 2 := ![0, 0, 0, 1]
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

def J5 : GTree Sg Bool ℚ := .decision 3 ![.outcome true, .outcome false]
def A4 : GTree Sg Bool ℚ := .ambiguity (.fin 1) ![J5, .outcome false]
/-- `g3`: action `0` (removed) the ambiguity node, action `1` harmful -/
def child : Fin 2 → GTree Sg Bool ℚ := ![A4, .outcome true]
def G12 : GTree Sg Bool ℚ := .decision 2 ![.outcome true, .outcome false]
def C11 : GTree Sg Bool ℚ := .chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] ![G12, .outcome false]
def J10 : GTree Sg Bool ℚ := .decision 3 ![C11, .outcome true]

abbrev T : GTree Sg Bool ℚ :=
  .decision 0 ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] ![.decision 1 child, J10], .outcome false]
def e : Sg.Act 1 ≃ (Ix.opt (.fin 0)).T := finSuccEquiv 1
abbrev φ : SigHom Sg (Sg.addLabel (.fin 0)) := Sg.addLabelHom (.fin 0)
abbrev T' : GTree (Sg.addLabel (.fin 0)) Bool ℚ :=
  .decision (some 0) ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![.decision none fun i => (child (e.symm (some i))).relabel φ, J10.relabel φ], .outcome false]

def h : Ctx φ (CAM (.fin 0)) T T' :=
  @Ctx.decision Sg (Sg.addLabel (.fin 0)) Bool _ φ (CAM (.fin 0)) 0 _ _ fun (b : Fin 2) =>
    match b with
    | 0 => @Ctx.chance Sg (Sg.addLabel (.fin 0)) Bool _ φ (CAM (.fin 0)) (.fin 1)
        ![(1/2 : ℚ), (1/2 : ℚ)] _ _ fun (i : Fin 2) =>
        match i with
        | 0 => .here (CAM.remove 1 e child)
        | 1 => Ctx.ofRelabel φ (CAM (.fin 0)) J10
    | 1 => Ctx.outcome false

def ag' : Option (Fin 4) → Fin 2 := fun z => z.elim (ag 1) ag
/-- the rewritten node `g3` -/
def q : Path T' := .cons (.dec 0) (.cons (.chn 0) .here)
/-- its remaining (harmful) action -/
def r : Path q.subtree := .cons (.dec (0 : Fin 1)) .here

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl
theorem pgr : T.PerfectGroupRecall ag {0} := GTree.perfectGroupRecall_of_pgrB (by decide +kernel)
/-- `1`'s label `3` occurs twice: the tree is not of complete information -/
theorem not_ci : T.countLabel (3 : Fin 4) = 2 := by decide

theorem Rb_quwods_T' : (quwods (ownerInfos ℚ)).Rb _ ag' T' ε {0} (q.append r) = 1 := by decide +kernel
theorem Rb_quwods_T : (quwods (ownerInfos ℚ)).Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) = 1 / 2 := by
  decide +kernel
theorem Rb_quwods_g_T' : (quwods (ownerInfos ℚ)).closure.Rb _ ag' T' ε {0} (q.append r) = 1 := by
  decide +kernel
theorem Rb_quwods_g_T : (quwods (ownerInfos ℚ)).closure.Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) =
    1 / 2 := by decide +kernel

end Examples.PAMpgr_quwods

open Examples.PAMpgr_quwods

theorem not_PAMpgr_quwods_ex {R : RF ℚ} (h1 : R.Rb _ ag' T' ε {0} (q.append r) = 1)
    (h2 : R.Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) = 1 / 2) : ¬ R.PAMpgr := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {0} q hlab hloc (Finset.mem_singleton_self _) rfl pgr r hr
  have h3 : R.Rb _ ag' T' ε {0} (q.append r) ≤ R.Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) := this
  rw [h1, h2] at h3
  norm_num at h3

/-- **quwods violates (PAMpgr)**: `1/2 → 1` with an outsider's information set across the
removed branch -/
theorem quwods_not_PAMpgr : ¬ (quwods (ownerInfos ℚ)).PAMpgr :=
  not_PAMpgr_quwods_ex Rb_quwods_T' Rb_quwods_T

/-- **quwods.g violates (PAMpgr)** on the same instance -/
theorem quwods_g_not_PAMpgr : ¬ (quwods (ownerInfos ℚ)).closure.PAMpgr :=
  not_PAMpgr_quwods_ex Rb_quwods_g_T' Rb_quwods_g_T

section K
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "κ" => Rat.castHom K
local notation "hκ" => (castQ_strictMono (K := K))

theorem quwods_not_PAMpgr_K : ¬ (quwods (ownerInfos K)).PAMpgr :=
  RF.IsCast.not_pampgr (quwods_isCast κ hκ) hκ quwods_not_PAMpgr

theorem quwods_g_not_PAMpgr_K : ¬ (quwods (ownerInfos K)).closure.PAMpgr :=
  RF.IsCast.not_pampgr (RF.IsCast.closure castQ_monotone (quwods_isCast κ hκ)) hκ quwods_g_not_PAMpgr

end K

end Responsibility
