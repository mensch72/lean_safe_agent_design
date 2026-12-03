import Responsibility.Results.PAM
import Responsibility.Results.PastWeighted

/-!
# (PAM) fails for eodpsuw and odrsuw; (PAMn), the atom-respecting form

* **eodpsuw (`eodpsuw`) violates (PAM)** (`eodpsuw_not_PAM`), and so do odrsuw (variant 6, `odrsuw`),
  eodpsuw.t (`eodpsuw_t`) and odrsuw.t (`odrsuw_t`).  The witness is the tree of variant 1's (PAM)
  failure (`Examples.PAMfail_lbods`, `Results/PAM.lean`): one agent; the root `r` (label `0`)
  either stops safely or goes to a fair coin; heads leads to `n1` (label `1`), tails to `n2`
  (label `2`: safe or bad); `n1` either stops safely (the removed action) or goes to `m`
  (label `2` as well: bad or safe).  The outcome is "`r` goes on, heads, `n1` goes on, `m`
  bad".  Before the removal the root can avoid the bad outcome entirely (one strategy, `n1`
  stops, label `2` safe on the tails side); after it, the shared label `2` couples the two
  sides of the coin, every strategy behind the root's first action has likelihood `1/2`, and
  the root's own step becomes risky.  The coupled information set `{m, n2}` is evaluated with
  the same weights before and after, so nothing compensates: eodpsuw gives `0` before and `1/2`
  after; odrsuw, which takes the class maximum separately per member, gives `1` and `3/2`.
  (Prototype, `prototype/weighted_audit.py`'s functions on this tree: the same values.)
* **(PAMn)** (`RF.PAMn`): (PAM) for removals that remove no nesting between two labels of one
  agent, analogous to `RF.AMFn`.  The removed node's label `y` becomes the fresh label `none`
  and every other label `z` becomes `some z`, so the condition compares `T.nestPairs` with
  `T'.nestPairs` along this renaming (`RF.pamRen`).  `RF.PAMn_of_PAM`.
  The witness above lies inside (PAMn): the three labels form one chain before and after
  (`PAMfail_lbods.condPAMn`), so `eodpsuw_t_not_PAMn` and `odrsuw_t_not_PAMn`.  PLW's witness
  (`eodksuw_not_PAM`, `eodksuw_t_not_PAM`, `Examples.PastW`, `1/4 → 1`) has two agents with one label
  each, so no pair of one agent is nested at all (`PastW.condPAMn`): `eodksuw_not_PAMn`,
  `eodksuw_t_not_PAMn`.  The witness of `eodpsuw_t_not_PAM` (`Results/WeightedInvPAM.lean`, atom
  splitting) lies outside (PAMn) (not imported here; its removed branch carries the only
  nesting of `w` above `v`).
* A transfer lemma `atomClosure_PAMn` from (PAM) of the base, analogous to
  `RF.atomClosure_AMFn`, is not stated: (PAM) requires the removed node's owner to be in the
  group, while the atom closure also evaluates fictitious groups without the removed node's
  atom; it would need (PAM) for removals at outsiders' nodes as well.  Since eodpsuw fails
  (PAM), it would not apply to eodpsuw.t anyway.
-/

namespace Responsibility

namespace RF

variable (R : RF ℚ)

/-- the renaming of labels by a (CAM) rewrite at the (only) node of label `y`: `y` becomes the
fresh label `none`, every other label `z` becomes `some z` -/
def pamRen {S : Sig} (y z : S.Y) : Option S.Y := if z = y then none else some z

/-- (PAMn) (PAM) for removals that remove no nesting between two labels of one agent: the
pairs of nested labels with one owner correspond before and after (along `pamRen`) -/
def PAMn {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 →
    (∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 →
      (pr ∈ T.nestPairs ↔ (pamRen y pr.1, pamRen y pr.2) ∈ T'.nestPairs)) →
    ∀ r : Path q.subtree, r.subtree.isOutcome = true →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

theorem PAMn_of_PAM (h : R.PAM) : R.PAMn :=
  fun S ι ag y _ _ hT hT' d ε _ G q hl hp hy hc _ r hr => h S ι ag y hT hT' d ε G q hl hp hy hc r hr

end RF

/-! ### The witness: `Examples.PAMfail_lbods` -/

namespace Examples.PAMfail_lbods

theorem Rb_eodpsuw_T' : (Rb_eodpsuw (K := ℚ)) ownerInfo ag' {()} ε T' (q.append r) = 1 / 2 := by decide +kernel
theorem Rb_eodpsuw_T : (Rb_eodpsuw (K := ℚ)) ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) = 0 := by decide +kernel
theorem Rb_odrsuw_T' : (Rb_odrsuw (K := ℚ)) ownerInfo ag' {()} ε T' (q.append r) = 3 / 2 := by decide +kernel
theorem Rb_odrsuw_T : (Rb_odrsuw (K := ℚ)) ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) = 1 := by decide +kernel
theorem Rb_eodpsuw_t_T' : (eodpsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) = 1 / 2 := by decide +kernel
theorem Rb_eodpsuw_t_T : (eodpsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 0 := by decide +kernel
theorem Rb_odrsuw_t_T' : (odrsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) = 3 / 2 := by decide +kernel
theorem Rb_odrsuw_t_T : (odrsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 1 := by decide +kernel

/-- the removal un-nests nothing: the labels `0`, `1`, `2` form one chain before and after -/
theorem condPAMn : ∀ pr : Sg.Y × Sg.Y, ag pr.1 = ag pr.2 →
    (pr ∈ T.nestPairs ↔ (RF.pamRen 1 pr.1, RF.pamRen 1 pr.2) ∈ T'.nestPairs) := by
  decide +kernel

end Examples.PAMfail_lbods

open Examples.PAMfail_lbods in
/-- **eodpsuw violates (PAM)**: removing the safe stop of `n1` raises backward responsibility
at the bad outcome from `0` to `1/2` -/
theorem eodpsuw_not_PAM : ¬ (eodpsuw (ownerInfos ℚ)).PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl r hr
  have h1 : Rb_eodpsuw ownerInfo ag' {()} ε T' (q.append r) ≤
      Rb_eodpsuw ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_eodpsuw_T', Rb_eodpsuw_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
/-- **odrsuw (variant 6) violates (PAM)**: `1 → 3/2` on the same instance -/
theorem odrsuw_not_PAM : ¬ (odrsuw (ownerInfos ℚ)).PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl r hr
  have h1 : Rb_odrsuw ownerInfo ag' {()} ε T' (q.append r) ≤
      Rb_odrsuw ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odrsuw_T', Rb_odrsuw_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
/-- **eodpsuw.t violates (PAMn)**: the instance un-nests nothing, `0 → 1/2` -/
theorem eodpsuw_t_not_PAMn : ¬ (eodpsuw_t ℚ).PAMn := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn r hr
  have h1 : (eodpsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) ≤
      (eodpsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) := this
  rw [Rb_eodpsuw_t_T', Rb_eodpsuw_t_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
/-- **odrsuw.t violates (PAMn)**: `1 → 3/2` -/
theorem odrsuw_t_not_PAMn : ¬ (odrsuw_t ℚ).PAMn := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn r hr
  have h1 : (odrsuw_t ℚ).Rb _ ag' T' ε {()} (q.append r) ≤
      (odrsuw_t ℚ).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) := this
  rw [Rb_odrsuw_t_T', Rb_odrsuw_t_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
/-- so does eodpsuw -/
theorem eodpsuw_not_PAMn : ¬ (eodpsuw (ownerInfos ℚ)).PAMn := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn r hr
  have h1 : Rb_eodpsuw ownerInfo ag' {()} ε T' (q.append r) ≤
      Rb_eodpsuw ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_eodpsuw_T', Rb_eodpsuw_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
/-- and odrsuw -/
theorem odrsuw_not_PAMn : ¬ (odrsuw (ownerInfos ℚ)).PAMn := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn r hr
  have h1 : Rb_odrsuw ownerInfo ag' {()} ε T' (q.append r) ≤
      Rb_odrsuw ownerInfo ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odrsuw_T', Rb_odrsuw_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
/-- odrsuw.t violates (PAM) (prototype evidence before: none) -/
theorem odrsuw_t_not_PAM : ¬ (odrsuw_t ℚ).PAM := fun h => odrsuw_t_not_PAMn (RF.PAMn_of_PAM _ h)

/-! ### PLW's witness lies inside (PAMn) -/

namespace Examples.PastW

/-- two agents with one label each: no nested pair of one agent before or after -/
theorem condPAMn : ∀ pr : Sg2.Y × Sg2.Y, ag2 pr.1 = ag2 pr.2 →
    (pr ∈ (pamT (1/4 : ℚ)).nestPairs ↔
      (RF.pamRen 1 pr.1, RF.pamRen 1 pr.2) ∈ (pamT' (1/4 : ℚ)).nestPairs) := by
  decide +kernel

end Examples.PastW

open Examples.PastW in
/-- **PLW violates (PAMn)**: `1/4 → 1` on an instance that un-nests nothing -/
theorem eodksuw_not_PAMn : ¬ (eodksuw (ownerInfos ℚ)).PAMn := by
  intro hR
  have e := hR Sg2 (.fin 0) ag2 1 wf_pamT wf_pamT' (pamH _) ε Finset.univ .here rfl rfl
    (Finset.mem_univ _) (by decide +kernel) condPAMn (po3 _) (Path.followTo_isOutcome _ _)
  change Rb_eodksuw ownerInfo (fun z : Option Sg2.Y => z.elim (ag2 1) ag2) Finset.univ ε (pamT' (1/4 : ℚ))
      (Path.here.append (po3 _)) ≤
    Rb_eodksuw ownerInfo ag2 Finset.univ ε (pamT (1/4 : ℚ)) ((pamH _).back CAM.bk (Path.here.append (po3 _)))
    at e
  rw [pam_Rb_eodksuw_after, pam_Rb_eodksuw_before] at e
  norm_num at e

open Examples.PastW in
/-- **PLW.t violates (PAMn)** -/
theorem eodksuw_t_not_PAMn : ¬ (eodksuw_t ℚ).PAMn := by
  intro hR
  have e := hR Sg2 (.fin 0) ag2 1 wf_pamT wf_pamT' (pamH _) ε Finset.univ .here rfl rfl
    (Finset.mem_univ _) (by decide +kernel) condPAMn (po3 _) (Path.followTo_isOutcome _ _)
  rw [pam_Rb_eodksuw_t_after, pam_Rb_eodksuw_t_before] at e
  norm_num at e

end Responsibility
