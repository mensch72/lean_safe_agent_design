import Responsibility.Results.PAM
import Responsibility.Results.RecallJFR
import Responsibility.Results.AtomInst_odrsuw_t

/-!
# (PAMpgr): (PAM) under perfect group recall

`RF.PAMpgr` is (PAM) restricted to trees in which the group has perfect group recall
(`GTree.PerfectGroupRecall`, `Results/RecallJFR.lean`).

**odrsuw and odrsuw.t fail (PAMpgr)** (`odrsuw_not_PAMpgr`, `odrsuw_t_not_PAMpgr`), against the
prototype's `0` failures in `paper_v2/WEAK_FORMS.md` (a search gap; found by a targeted search
over trees whose labels are refined by the group's own history).  The witness
`Examples.PAMpgr_odrsuw` (13 nodes, one agent `i` with perfect recall): `i` goes on (`x`) or stops
safely; a fair coin leads to `d3` or `d8`, one information set `Y` of `i`; at `Y`, `x` leads
at `d3` to a lottery (harm `2/5`) and at `d8` to the complete-information node `d9` (safe or
harm), `y` is harmful at `d3` and safe at `d8`.  Removing the safe action of `d9` raises
odrsuw at "`x`, `d8`, `x`, harm" from `6/5` to `3/2`: odrsuw maximises the per-node shortfall
over the members of `Y` separately, so the removal makes `x` at `Y` look worse at `d8` without
any compensation at the root.  eodpsuw, eodksuw and their atom closures drop to `7/10` there
(prototype; Lean `Rb_eodpsuw_T'`, `Rb_eodpsuw_T` below for eodpsuw).

**(PAMpgr) for eodpsuw, eodpsuw.t, eodksuw, eodksuw.t is now proved** (it was open when this file
was written): `eodpsuw_PAMpgr`, `eodksuw_PAMpgr` (`Results/RecallPAMpgrT.lean`), `eodpsuw_PAMoutpgr`,
`eodksuw_PAMoutpgr` (`Results/RecallPAMpgrO.lean`), `eodpsuw_t_PAMpgr`, `eodksuw_t_PAMpgr` via
`RF.atomClosure_PAMpgr` (`Results/RecallPAMpgrC.lean`), and for the four caps
`candidates_PAMpgr` (`Results/RecallPAMpgrCap.lean`).  Targeted prototype search before the proof
(trees refined by the group's history, chance at the top; 23,400 trees for eodpsuw, eodksuw and
10,400 for their atom closures): no failure, while odrsuw failed 11 times.  The pen-and-paper
argument for eodpsuw that the Lean proof follows (removal of `a₀` at the complete-information
node `v`, outcome below `v·b`):
1. Under perfect group recall every information set of `G` lies wholly inside one branch of
   `v` or wholly outside the subtree of `v` (its members share the entry `(y_v, ·)` or lack it),
   and all nonempty cells of an information set `X` in a scenario coincide (the own past is
   fixed by the common history), so the term of `a` at `X` is `ω_a(X) − ω(X)` for one cell.
2. Labels below different actions of `X`, and below different information sets that follow
   `X·a`, are disjoint (their histories differ), so the minimum over `σ` splits:
   `ω(X) = min_c ω_c(X)` and `ω_c(X) = (k + Σ_Y m(Y) ω(Y)) / m(X)` over the next information sets
   `Y` after `X·c`, with cell masses `Σ_Y m(Y) ≤ m(X)`.
3. The removal raises `ω` only along the chain of information sets above `v`, by `Δ ≥ 0`, and
   `Δ_a(X) = (m(X_next)/m(X)) Δ(X_next) ≤ Δ(X_next)`; the term at `v` falls by `Δ(v)`.  The sum of
   the changes along the path telescopes to `−Δ(X_first) ≤ 0` in the transported scenario.
For the atom closure: under perfect group recall the removed branch carries every node of each
label it contains, so the removal splits no atom, and removals at outsiders' nodes only shrink
the set of scenarios.  odrsuw fails because its per-member maximum over `X` does not decompose
as in 2.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K)

/-- **(PAMpgr)**: (PAM) when the group has perfect group recall -/
def PAMpgr {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 → T.PerfectGroupRecall ag G →
    ∀ r : Path q.subtree, r.subtree.isOutcome = true →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

theorem PAMpgr_of_PAM (h : R.PAM) : R.PAMpgr :=
  fun S ι ag y _ _ hT hT' d ε _ G q h1 h2 h3 h4 _ r hr => h S ι ag y hT hT' d ε G q h1 h2 h3 h4 r hr

/-- (PAMpgr) contains (PAMci) on the trees where every label occurs at most once -/
theorem PAMci_of_PAMpgr (h : R.PAMpgr) : R.PAMci :=
  fun S ι ag y _ _ hT hT' d ε _ G q h1 h2 h3 h4 h5 r hr =>
    h S ι ag y hT hT' d ε G q h1 h2 h3 h4
      (GTree.perfectGroupRecall_of_ci ag G fun z _ => h5 z) r hr

end RF

namespace Examples.PAMpgr_odrsuw

/-- labels `0` (`A`, the root `d1`), `1` (`Z`, the node `d9` losing an action), `2` (`Y`, the
two nodes `d3`, `d8`); one agent -/
abbrev Sg : Sig where
  Y := Fin 3
  ys := [0, 1, 2]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Fin 3 → Unit := fun _ => ()
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- `d9`: action `0` (removed) safe, action `1` harmful -/
def child : Fin 2 → GTree Sg Bool ℚ := ![.outcome false, .outcome true]
/-- `d3`: `x` a lottery with harm `2/5`, `y` harmful -/
def D3 : GTree Sg Bool ℚ :=
  .decision 2 ![.chance (.fin 1) ![(2/5 : ℚ), (3/5 : ℚ)] ![.outcome true, .outcome false], .outcome true]

abbrev T : GTree Sg Bool ℚ :=
  .decision 0 ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![D3, .decision 2 ![.decision 1 child, .outcome false]], .outcome false]
def e : Sg.Act 1 ≃ (Ix.opt (.fin 0)).T := finSuccEquiv 1
abbrev φ : SigHom Sg (Sg.addLabel (.fin 0)) := Sg.addLabelHom (.fin 0)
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

def ag' : Option (Fin 3) → Unit := fun _ => ()
/-- the rewritten node `d9` -/
def q : Path T' := .cons (.dec 0) (.cons (.chn 1) (.cons (.dec 0) .here))
/-- its remaining (harmful) action -/
def r : Path q.subtree := .cons (.dec (0 : Fin 1)) .here

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl
theorem pgr : T.PerfectGroupRecall ag {()} := GTree.perfectGroupRecall_of_pgrB (by decide +kernel)
/-- `Y` is a genuine information set: the tree is not of complete information -/
theorem not_ci : T.countLabel (2 : Fin 3) = 2 := by decide

theorem Rb_odrsuw_T' : Rb_odrsuw ownerInfo ag' {()} ε T' (q.append r) = 3 / 2 := by decide +kernel
theorem Rb_odrsuw_T : Rb_odrsuw ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) = 6 / 5 := by decide +kernel
theorem Rb_odrsuw_t_T' : (odrsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) = 3 / 2 := by decide +kernel
theorem Rb_odrsuw_t_T : (odrsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 6 / 5 := by decide +kernel
theorem Rb_eodpsuw_T' : Rb_eodpsuw ownerInfo ag' {()} ε T' (q.append r) = 7 / 10 := by decide +kernel
theorem Rb_eodpsuw_T : Rb_eodpsuw ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) = 6 / 5 := by decide +kernel

end Examples.PAMpgr_odrsuw

open Examples.PAMpgr_odrsuw in
/-- **odrsuw violates (PAMpgr)**: `6/5 → 3/2` under perfect recall of the one agent -/
theorem odrsuw_not_PAMpgr : ¬ (odrsuw (ownerInfos ℚ)).PAMpgr := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl pgr
    r hr
  have h1 : Rb_odrsuw ownerInfo ag' {()} ε T' (q.append r) ≤
      Rb_odrsuw ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odrsuw_T', Rb_odrsuw_T] at h1
  norm_num at h1

open Examples.PAMpgr_odrsuw in
/-- **odrsuw.t violates (PAMpgr)** on the same instance -/
theorem odrsuw_t_not_PAMpgr : ¬ (odrsuw_t ℚ).PAMpgr := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl pgr
    r hr
  have h1 : (odrsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) ≤
      (odrsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) := this
  rw [Rb_odrsuw_t_T', Rb_odrsuw_t_T] at h1
  norm_num at h1

end Responsibility
