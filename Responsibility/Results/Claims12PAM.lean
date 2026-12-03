import Responsibility.Results.ClaimsDPAM

/-!
# (PAMpgr) for lbods and odrsuw.tv (`paper_v2/CLAIMS.md` §11)

(PAMpgr) asks for perfect recall of the *group* only.  Two new witnesses:

* **lbods fails (PAMpgr)** (`lbods_not_PAMpgr`, `Examples.PAMpgr_lbods`): `Examples.PAMfail_lbods` with the
  two nodes of label `2` given to an outsider `k`.  The group `{i}` has complete information,
  `k`'s information set straddles the chance node above the rewritten node.  Removing the safe
  action of `i`'s node `d1` raises lbods at "go on, heads, go on, `k` harms" from `0` to `1/2`:
  the guaranteed likelihood minimises over `k`'s strategy jointly for both chance branches, so
  the root's step from `0` to `1/2`-guaranteed is charged after the removal.  (Prototype
  `pam_check`-style evaluation agrees: `0 → 1/2`; the random batteries had missed it.)
  quwods gives `3/2 → 1/2` here (no failure).
* **odrsuw.tv fails (PAMpgr)** (`odrsuw_tv_not_PAMpgr`, `Examples.PAMpgr_odrsuw_s`): `Examples.PAMpgr_odrsuw`
  with lotteries in place of the sure outcomes, so that the values stay below the cap: odrsuw.t
  rises from `7/20` to `19/40`; the cap does not touch either value.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.PAMpgr_lbods

/-- labels `0` (`i`'s root), `1` (`i`'s node losing an action), `2` (`k`'s two nodes) -/
abbrev Sg : Sig where
  Y := Fin 3
  ys := [0, 1, 2]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

/-- `i = false`, `k = true` -/
def ag : Fin 3 → Bool := ![false, false, true]
def ε : Fin 6 → Prop := fun o => o = 2 ∨ o = 5
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2 ∨ o = 5))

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

def ag' : Option (Fin 3) → Bool := fun z => z.elim (ag 1) ag
def q : Path T' := .cons (.dec 0) (.cons (.chn 0) .here)
def r : Path q.subtree := .cons (.dec 0) (.cons (.dec (0 : Fin 2)) .here)

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl
theorem pgr : T.PerfectGroupRecall ag {false} :=
  GTree.perfectGroupRecall_of_pgrB (by decide +kernel)
/-- the group has complete information; the outsider's set has two nodes -/
theorem ci_G : ∀ y, ag y ∈ ({false} : Finset Bool) → T.countLabel y ≤ 1 := by decide +kernel
theorem not_ci : T.countLabel (2 : Fin 3) = 2 := by decide

theorem Rb_lbods_T' : Rb_lbods ag' {false} ε T' (q.append r) = 1/2 := by decide +kernel
theorem Rb_lbods_T : Rb_lbods ag {false} ε T (h.back CAM.bk (q.append r)) = 0 := by decide +kernel
theorem Rb_quwods_T' : Rb_quwods ownerInfo ag' {false} ε T' (q.append r) = 1/2 := by decide +kernel
theorem Rb_quwods_T : Rb_quwods ownerInfo ag {false} ε T (h.back CAM.bk (q.append r)) = 3/2 := by decide +kernel

end Examples.PAMpgr_lbods

open Examples.PAMpgr_lbods in
/-- **lbods violates (PAMpgr)**: `0 → 1/2`, the group having complete information -/
theorem lbods_not_PAMpgr : ¬ (lbods ℚ).PAMpgr := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {false} q hlab hloc (by decide) rfl pgr r hr
  have h1 : Rb_lbods ag' {false} ε T' (q.append r) ≤ Rb_lbods ag {false} ε T (h.back CAM.bk (q.append r)) :=
    this
  rw [Rb_lbods_T', Rb_lbods_T] at h1
  norm_num at h1

namespace Examples.PAMpgr_odrsuw_s

open Examples.PAMpgr_odrsuw (Sg ag ε e φ ag')

/-- a lottery with harm probability `h` -/
def lot (h : ℚ) : GTree Sg Bool ℚ := .chance (.fin 1) ![h, 1 - h] ![.outcome true, .outcome false]
/-- `d9`: action `0` (removed) safe, action `1` a lottery with harm `1/4` -/
def child : Fin 2 → GTree Sg Bool ℚ := ![.outcome false, lot (1/4)]
/-- `d3`: `x` a lottery with harm `1/5`, `y` one with harm `1/2` -/
def D3 : GTree Sg Bool ℚ := .decision 2 ![lot (1/5), lot (1/2)]

abbrev T : GTree Sg Bool ℚ :=
  .decision 0 ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![D3, .decision 2 ![.decision 1 child, .outcome false]], .outcome false]
abbrev T' : GTree (Sg.addLabel (.fin 0)) Bool ℚ :=
  .decision (some 0) ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![D3.relabel φ, .decision (some 2) ![.decision none fun i => (child (e.symm (some i))).relabel φ,
      .outcome false]], .outcome false]

def h : Ctx φ (CAM (.fin 0)) T T' :=
  @Ctx.decision Sg (Sg.addLabel (.fin 0)) Bool _ φ (CAM (.fin 0)) 0 _ _ fun (b : Fin 2) =>
    match b with
    | 0 => @Ctx.chance Sg (Sg.addLabel (.fin 0)) Bool _ φ (CAM (.fin 0)) (.fin 1)
        ![(1/2 : ℚ), (1/2 : ℚ)] _ _ fun (i : Fin 2) =>
        match i with
        | 0 => Ctx.ofRelabel φ (CAM (.fin 0)) D3
        | 1 => @Ctx.decision Sg (Sg.addLabel (.fin 0)) Bool _ φ (CAM (.fin 0)) 2 _ _
            fun (b' : Fin 2) =>
            match b' with
            | 0 => .here (CAM.remove 1 e child)
            | 1 => Ctx.outcome false
    | 1 => Ctx.outcome false

def q : Path T' := .cons (.dec 0) (.cons (.chn 1) (.cons (.dec 0) .here))
/-- the remaining (risky) action, then harm -/
def r : Path q.subtree := .cons (.dec (0 : Fin 1)) (.cons (.chn 0) .here)

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl
theorem pgr : T.PerfectGroupRecall ag {()} := GTree.perfectGroupRecall_of_pgrB (by decide +kernel)

theorem Rb_odrsuw_t_T' : (odrsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) = 19 / 40 := by decide +kernel
theorem Rb_odrsuw_t_T : (odrsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 7 / 20 := by decide +kernel

end Examples.PAMpgr_odrsuw_s

open Examples.PAMpgr_odrsuw_s Examples.PAMpgr_odrsuw in
/-- **odrsuw.tv violates (PAMpgr)**: `7/20 → 19/40`, below the cap -/
theorem odrsuw_tv_not_PAMpgr : ¬ (odrsuw_tv ℚ).PAMpgr := by
  intro hax
  have := hax Examples.PAMpgr_odrsuw.Sg (.fin 0) Examples.PAMpgr_odrsuw.ag 1 Examples.PAMpgr_odrsuw_s.wf
    Examples.PAMpgr_odrsuw_s.wf' Examples.PAMpgr_odrsuw_s.h Examples.PAMpgr_odrsuw.ε {()} Examples.PAMpgr_odrsuw_s.q
    Examples.PAMpgr_odrsuw_s.hlab Examples.PAMpgr_odrsuw_s.hloc (Finset.mem_singleton_self _) rfl
    Examples.PAMpgr_odrsuw_s.pgr Examples.PAMpgr_odrsuw_s.r Examples.PAMpgr_odrsuw_s.hr
  have h1 : min ((odrsuw_t ℚ).Rb _ Examples.PAMpgr_odrsuw.ag' Examples.PAMpgr_odrsuw_s.T' Examples.PAMpgr_odrsuw.ε {()}
      (Examples.PAMpgr_odrsuw_s.q.append Examples.PAMpgr_odrsuw_s.r)) 1 ≤
      min ((odrsuw_t ℚ).Rb Examples.PAMpgr_odrsuw.Sg Examples.PAMpgr_odrsuw.ag Examples.PAMpgr_odrsuw_s.T Examples.PAMpgr_odrsuw.ε {()}
        (Examples.PAMpgr_odrsuw_s.h.back CAM.bk (Examples.PAMpgr_odrsuw_s.q.append Examples.PAMpgr_odrsuw_s.r))) 1 := this
  rw [Examples.PAMpgr_odrsuw_s.Rb_odrsuw_t_T', Examples.PAMpgr_odrsuw_s.Rb_odrsuw_t_T] at h1
  norm_num at h1

/-- … and odrsuw.t on the same instance (a second witness besides `Examples.PAMpgr_odrsuw`) -/
theorem odrsuw_t_not_PAMpgr_small : ¬ (odrsuw_t ℚ).PAMpgr := by
  intro hax
  have := hax Examples.PAMpgr_odrsuw.Sg (.fin 0) Examples.PAMpgr_odrsuw.ag 1 Examples.PAMpgr_odrsuw_s.wf
    Examples.PAMpgr_odrsuw_s.wf' Examples.PAMpgr_odrsuw_s.h Examples.PAMpgr_odrsuw.ε {()} Examples.PAMpgr_odrsuw_s.q
    Examples.PAMpgr_odrsuw_s.hlab Examples.PAMpgr_odrsuw_s.hloc (Finset.mem_singleton_self _) rfl
    Examples.PAMpgr_odrsuw_s.pgr Examples.PAMpgr_odrsuw_s.r Examples.PAMpgr_odrsuw_s.hr
  rw [Examples.PAMpgr_odrsuw_s.Rb_odrsuw_t_T', Examples.PAMpgr_odrsuw_s.Rb_odrsuw_t_T] at this
  norm_num at this

end Responsibility
