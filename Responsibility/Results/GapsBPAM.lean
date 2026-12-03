import Responsibility.Results.Cap
import Responsibility.Results.PAM

/-!
# (PAMn) and (PAM) fail for the capped closures

`RF.PAMn` (`Results/PAMweighted.lean`, not imported here) is restated as `RF.PAMn'` with the
same body, so that this file stays light; `RF.PAMn'_iff` would be `Iff.rfl` once both are
imported.

* **odrsuw.tv, eodpsuw.tv.**  The witness of `odrsuw_t_not_PAMn`, `eodpsuw_t_not_PAMn`
  (`Examples.PAMfail_lbods`, values `1 → 3/2` for odrsuw.t, which the cap does not see) with both
  harmful outcomes replaced by a fair coin (harm or no harm): odrsuw.t goes from `1/2` to
  `3/4`, eodpsuw.t from `0` to `1/4` (prototype: PLW.t too, `0 → 1/4`).  The removal un-nests
  nothing (`PAMcoin.condPAMn`), so the caps violate (PAMn), hence (PAM).
* **PLW.tv.**  PLW.t's 8-node witness (`Examples.PastW`, `1/4 → 1`), which un-nests nothing
  (two agents with one label each); the old value is below `1`.
-/

namespace Responsibility

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (PAMn) as in `Results/PAMweighted.lean` (`RF.PAMn`): (PAM) for removals that remove no
nesting between two labels of one agent -/
def PAMn' (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 →
    (∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 →
      (pr ∈ T.nestPairs ↔
        ((if pr.1 = y then none else some pr.1 : Option S.Y),
          (if pr.2 = y then none else some pr.2 : Option S.Y)) ∈ T'.nestPairs)) →
    ∀ r : Path q.subtree, r.subtree.isOutcome = true →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

theorem PAMn'_of_PAM (h : R.PAM) : R.PAMn' :=
  fun S ι ag y _ _ hT hT' d ε _ G q hl hp hy hc _ r hr => h S ι ag y hT hT' d ε G q hl hp hy hc r hr

/-- a failure of (PAMn) whose old value is below `1` is a failure of the cap's (PAMn) -/
theorem cap_PAMn'_inst (hR : R.cap.PAMn') {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix)
    (ag : OwnerMap S I) (y : S.Y) {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (hT : T.WF)
    (hT' : T'.WF) (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T') (ε : Event O)
    [DecidablePred ε] (G : Group I) (q : Path T')
    (h1 : h.locals.map (fun l => l.2.2.label) = [y]) (h2 : h.localPositions = [q])
    (h3 : ag y ∈ G) (h4 : T.countLabel y = 1)
    (hn : ∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 →
      (pr ∈ T.nestPairs ↔
        ((if pr.1 = y then none else some pr.1 : Option S.Y),
          (if pr.2 = y then none else some pr.2 : Option S.Y)) ∈ T'.nestPairs))
    (r : Path q.subtree) (hr : r.subtree.isOutcome = true)
    (hlt : R.Rb S ag T ε G (h.back CAM.bk (q.append r)) < 1) :
    R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
      R.Rb S ag T ε G (h.back CAM.bk (q.append r)) :=
  le_of_cap_le hlt (hR S ι ag y hT hT' h ε G q h1 h2 h3 h4 hn r hr)

end RF

namespace Examples.PAMcoin

open Examples.PAMfail_lbods (Sg ag ag' e φ)

def ε : Fin 6 → Prop := fun o => o = 2 ∨ o = 5
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2 ∨ o = 5))

/-- a fair coin between the harmful outcome `a` and the harmless `b` -/
def K (a b : Fin 6) : GTree Sg (Fin 6) ℚ := .chance (.fin 1) ![1 / 2, 1 / 2] ![.outcome a, .outcome b]

/-- action `0` (removed): a good outcome; action `1`: the node with label `2` -/
def child : Fin 2 → GTree Sg (Fin 6) ℚ := ![.outcome 1, .decision 2 ![K 2 1, .outcome 3]]

/-- the second node of label `2` -/
def N2 : GTree Sg (Fin 6) ℚ := .decision 2 ![.outcome 4, K 5 4]

abbrev T : GTree Sg (Fin 6) ℚ :=
  .decision 0 ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] ![.decision 1 child, N2], .outcome 0]
abbrev T' : GTree (Sg.addLabel (.fin 0)) (Fin 6) ℚ :=
  .decision (some 0) ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)]
    ![.decision none fun i => (child (e.symm (some i))).relabel φ, N2.relabel φ], .outcome 0]

def h : Ctx φ (CAM (.fin 0)) T T' :=
  @Ctx.decision Sg (Sg.addLabel (.fin 0)) (Fin 6) _ φ (CAM (.fin 0)) 0 _ _ fun (b : Fin 2) =>
    match b with
    | 0 => @Ctx.chance Sg (Sg.addLabel (.fin 0)) (Fin 6) _ φ (CAM (.fin 0)) (.fin 1)
        ![(1/2 : ℚ), (1/2 : ℚ)] _ _ fun (i : Fin 2) =>
        match i with
        | 0 => .here (CAM.remove 1 e child)
        | 1 => Ctx.ofRelabel φ (CAM (.fin 0)) N2
    | 1 => Ctx.outcome 0

def q : Path T' := .cons (.dec 0) (.cons (.chn 0) .here)
/-- `n1` goes on, `m` plays the harmful action, the coin falls on harm -/
def r : Path q.subtree := .cons (.dec 0) (.cons (.dec (0 : Fin 2)) (.cons (.chn 0) .here))

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [1] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl

/-- the removal un-nests nothing -/
theorem condPAMn : ∀ pr : Sg.Y × Sg.Y, ag pr.1 = ag pr.2 →
    (pr ∈ T.nestPairs ↔
      ((if pr.1 = 1 then none else some pr.1 : Option Sg.Y),
        (if pr.2 = 1 then none else some pr.2 : Option Sg.Y)) ∈ T'.nestPairs) := by
  decide +kernel

theorem Rb_odrsuw_t_T' : (odrsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) = 3 / 4 := by decide +kernel
theorem Rb_odrsuw_t_T : (odrsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 1 / 2 := by decide +kernel
theorem Rb_eodpsuw_t_T' : (eodpsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) = 1 / 4 := by decide +kernel
theorem Rb_eodpsuw_t_T : (eodpsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 0 := by decide +kernel

end Examples.PAMcoin

open Examples.PAMcoin in
/-- **odrsuw.tv violates (PAMn)**: `1/2 → 3/4` -/
theorem odrsuw_tv_not_PAMn' : ¬ (odrsuw_tv ℚ).PAMn' := by
  intro hR
  have := (odrsuw_t ℚ).cap_PAMn'_inst hR Examples.PAMfail_lbods.Sg (.fin 0) Examples.PAMfail_lbods.ag 1 wf wf' h ε
    {()} q hlab hloc
    (Finset.mem_singleton_self _) (by decide +kernel) condPAMn r hr (by rw [Rb_odrsuw_t_T]; norm_num)
  have h1 : (odrsuw_t ℚ).Rb _ Examples.PAMfail_lbods.ag' T' ε {()} (q.append r) ≤
      (odrsuw_t ℚ).Rb Examples.PAMfail_lbods.Sg Examples.PAMfail_lbods.ag T ε {()}
        (h.back CAM.bk (q.append r)) := this
  rw [Rb_odrsuw_t_T', Rb_odrsuw_t_T] at h1
  norm_num at h1

/-- **odrsuw.tv violates (PAM)** -/
theorem odrsuw_tv_not_PAM : ¬ (odrsuw_tv ℚ).PAM := fun h => odrsuw_tv_not_PAMn' (RF.PAMn'_of_PAM _ h)

open Examples.PAMcoin in
/-- **eodpsuw.tv violates (PAMn)**: `0 → 1/4` -/
theorem eodpsuw_tv_not_PAMn' : ¬ (eodpsuw_tv ℚ).PAMn' := by
  intro hR
  have := (eodpsuw_t ℚ).cap_PAMn'_inst hR Examples.PAMfail_lbods.Sg (.fin 0) Examples.PAMfail_lbods.ag 1 wf wf' h ε
    {()} q hlab hloc
    (Finset.mem_singleton_self _) (by decide +kernel) condPAMn r hr (by rw [Rb_eodpsuw_t_T]; norm_num)
  have h1 : (eodpsuw_t ℚ).Rb _ Examples.PAMfail_lbods.ag' T' ε {()} (q.append r) ≤
      (eodpsuw_t ℚ).Rb Examples.PAMfail_lbods.Sg Examples.PAMfail_lbods.ag T ε {()}
        (h.back CAM.bk (q.append r)) := this
  rw [Rb_eodpsuw_t_T', Rb_eodpsuw_t_T] at h1
  norm_num at h1

/-- **eodpsuw.tv violates (PAM)** -/
theorem eodpsuw_tv_not_PAM : ¬ (eodpsuw_tv ℚ).PAM := fun h => eodpsuw_tv_not_PAMn' (RF.PAMn'_of_PAM _ h)

namespace Examples.PastW

/-- two agents with one label each: no nested pair of one agent before or after -/
theorem condPAMnB : ∀ pr : Sg2.Y × Sg2.Y, ag2 pr.1 = ag2 pr.2 →
    (pr ∈ (pamT (1/4 : ℚ)).nestPairs ↔
      ((if pr.1 = 1 then none else some pr.1 : Option Sg2.Y),
        (if pr.2 = 1 then none else some pr.2 : Option Sg2.Y)) ∈ (pamT' (1/4 : ℚ)).nestPairs) := by
  decide +kernel

end Examples.PastW

open Examples.PastW in
/-- **PLW.tv violates (PAMn)**: PLW.t's witness goes from `1/4` to `1` -/
theorem eodksuw_tv_not_PAMn' : ¬ (eodksuw_tv ℚ).PAMn' := by
  intro hR
  have e := (eodksuw_t ℚ).cap_PAMn'_inst hR Sg2 (.fin 0) ag2 1 wf_pamT wf_pamT' (pamH _) ε Finset.univ
    .here rfl rfl (Finset.mem_univ _) (by decide +kernel) condPAMnB (po3 _)
    (Path.followTo_isOutcome _ _) (by rw [pam_Rb_eodksuw_t_before]; norm_num)
  rw [pam_Rb_eodksuw_t_after, pam_Rb_eodksuw_t_before] at e
  norm_num at e

end Responsibility
