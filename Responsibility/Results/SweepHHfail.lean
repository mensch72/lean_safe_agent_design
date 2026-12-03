import Responsibility.Results.ICT
import Responsibility.Results.Printed
import Responsibility.Results.AMF
import Responsibility.Results.PAM
import Responsibility.Results.NoPContAMF
import Responsibility.Results.PastWeightedAMF
import Responsibility.Results.GapsBPAM

/-!
# Sweep: failures of the weak forms for the variants of Heitzig and Hiller (0–4)

Existing witnesses re-evaluated: each lies inside the weak form.

* **(IZP′), (IZPn) for strict causation** (`clbodm_not_IZP'`, `clbodm_not_IZPn`): the witness of
  `clbodm_not_IZP` removes a branch without decision nodes, so no label straddles it and no
  nesting changes.
* **(IZPn) for 2, 3, 4** (`quwods_not_IZPn`, `odquws_not_IZPn`, `odquwns_not_IZPn`): the witnesses of
  the printed (IZP) (`Examples.IZPfail_quwods`, `Examples.Fig9`) remove a member of an information
  set; no two labels of one agent are nested before or after.  (IZP′) holds for 2–4, so the
  information set straddling the removed branch is what (IZPn) admits and (IZP′) excludes.
* **(AMFfn), hence (AMFn) and (AMFf), for 1, 2, 4** (`lbods_not_AMFfn`, `quwods_not_AMFfn`,
  `odquwns_not_AMFfn`): the witnesses of `lbods_not_AMF`, `quwods_not_AMF`, `odquwns_not_AMF` have one
  label, and the removed possibility lies below the evaluated root at an ambiguity node without
  labels.
* **(PAMn) for 1–4** (`lbods_not_PAMn'` … `odquwns_not_PAMn'`; `RF.PAMn'` is `RF.PAMn` by
  `RF.PAMn_iff_PAMn'`, which is `Iff.rfl`, `Results/PAMnIff.lean`): the witnesses of
  `lbods_not_PAM` … `odquwns_not_PAM` keep the nested pairs of each agent's labels.

New witness:
* **(ICT) fails for 0–4** (`clbodm_not_ICT` … `odquwns_not_ICT`): Choosing probabilities with harm
  probabilities `1/4` (action `A`) and `1/2` (action `B`) (`Examples.SweepICT`; the tree of
  `Examples.ICTfail` has `3/4` for `B`, at which variant 4's values happen to agree).  At the
  harmful outcome of `B` in the copy where `B` is harmful the values are, before and after the
  pull: strict causation `0`, `1` (the step makes the event certain only after the pull);
  variants 1, 2, 3 `1/4`, `3/4`; variant 4 `1/4`, `1/2`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### (IZP′), (IZPn) -/

open Examples.IZPfail_clbodm in
theorem clbodm_not_IZP' : ¬ (clbodm ℚ).IZP' := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} (by decide +kernel) q).1 rfl
  have h1 : (Rb_clbodm (K := ℚ)) ag {()} ε T' q = Rb_clbodm ag {()} ε T (h.back IZP.bk q) := this
  rw [Rb_clbodm_T', Rb_clbodm_T] at h1
  norm_num at h1

open Examples.IZPfail_clbodm in
theorem clbodm_not_IZPn : ¬ (clbodm ℚ).IZPn := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} (by decide +kernel) q).1 rfl
  have h1 : (Rb_clbodm (K := ℚ)) ag {()} ε T' q = Rb_clbodm ag {()} ε T (h.back IZP.bk q) := this
  rw [Rb_clbodm_T', Rb_clbodm_T] at h1
  norm_num at h1

open Examples.IZPfail_quwods in
theorem quwods_not_IZPn : ¬ (quwods (ownerInfos ℚ)).IZPn := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} (by decide +kernel) q).2 rfl
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T' q = Rf_quwods ownerInfo ag {()} ε T (h.back IZP.bk q) := this
  rw [Rf_quwods_T', Rf_quwods_T] at h1
  norm_num at h1

open Examples.Fig9 in
theorem odquws_not_IZPn : ¬ (odquws (ownerInfos ℚ)).IZPn := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} (by decide +kernel) qo).1 rfl
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag {0} ε Tz' qo = Rb_odquws ownerInfo ag {0} ε Tz (hz.back IZP.bk qo) := this
  rw [Rb_odquws_Tz', Rb_odquws_Tz] at h1
  norm_num at h1

open Examples.Fig9 in
theorem odquwns_not_IZPn : ¬ (odquwns (ownerInfos ℚ)).IZPn := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} (by decide +kernel) qd).2 rfl
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz' qd = Rf_odquwns ownerInfo ag {0} ε Tz (hz.back IZP.bk qd) := this
  rw [Rf_odquwns_Tz', Rf_odquwns_Tz] at h1
  norm_num at h1

/-! ### (AMFfn) -/

open Examples.AMFfail in
theorem lbods_not_AMFfn : ¬ (lbods ℚ).AMFfn := by
  intro hax
  have := hax Sg ag wf1 wf1' h1 ε {()} (by decide +kernel) .here 0 rfl (by decide +kernel)
  have h : Rf_lbods ag {()} ε T1' .here ≤ Rf_lbods ag {()} ε T1 (h1.back AMF.bk .here) := this
  rw [Rf_lbods_T1', Rf_lbods_T1] at h
  norm_num at h

open Examples.AMFfail in
theorem quwods_not_AMFfn : ¬ (quwods (ownerInfos ℚ)).AMFfn := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} (by decide +kernel) .here 0 rfl (by decide +kernel)
  have h : Rf_quwods ownerInfo ag {()} ε T2' .here ≤ Rf_quwods ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_quwods_T2', Rf_quwods_T2] at h
  norm_num at h

open Examples.AMFfail in
theorem odquwns_not_AMFfn : ¬ (odquwns (ownerInfos ℚ)).AMFfn := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} (by decide +kernel) .here 0 rfl (by decide +kernel)
  have h : Rf_odquwns ownerInfo ag {()} ε T2' .here ≤ Rf_odquwns ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_odquwns_T2', Rf_odquwns_T2] at h
  norm_num at h

/-- (AMFn) implies (AMFfn) (the latter only adds a condition) -/
theorem RF.AMFfn_of_AMFn (R : RF K) (h : R.AMFn) : R.AMFfn :=
  fun S ag _ _ hT hT' d ε _ G hn q y hy _ => h S ag hT hT' d ε G hn q (by
    cases hq : q.subtree with
    | decision _ _ => rfl
    | _ => rw [hq] at hy; simp [GTree.label?] at hy)

theorem lbods_not_AMFn : ¬ (lbods ℚ).AMFn := fun h => lbods_not_AMFfn (RF.AMFfn_of_AMFn _ h)
theorem quwods_not_AMFn : ¬ (quwods (ownerInfos ℚ)).AMFn := fun h => quwods_not_AMFfn (RF.AMFfn_of_AMFn _ h)
theorem odquwns_not_AMFn : ¬ (odquwns (ownerInfos ℚ)).AMFn := fun h => odquwns_not_AMFfn (RF.AMFfn_of_AMFn _ h)
theorem lbods_not_AMFf : ¬ (lbods ℚ).AMFf := fun h => lbods_not_AMFfn (RF.AMFfn_of_AMFf _ h)
theorem quwods_not_AMFf : ¬ (quwods (ownerInfos ℚ)).AMFf := fun h => quwods_not_AMFfn (RF.AMFfn_of_AMFf _ h)
theorem odquwns_not_AMFf : ¬ (odquwns (ownerInfos ℚ)).AMFf := fun h => odquwns_not_AMFfn (RF.AMFfn_of_AMFf _ h)

/-! ### (PAMn) -/

open Examples.PAMfail_lbods in
theorem lbods_not_PAMn' : ¬ (lbods ℚ).PAMn' := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    (by decide +kernel) r hr
  have h1 : (Rb_lbods (K := ℚ)) ag' {()} ε T' (q.append r) ≤ Rb_lbods ag {()} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_lbods_T', Rb_lbods_T] at h1
  norm_num at h1

open Examples.PAMfail_quwods in
theorem quwods_not_PAMn' : ¬ (quwods (ownerInfos ℚ)).PAMn' := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {0, 1} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  have h1 : (Rb_quwods (K := ℚ)) ownerInfo ag' {0, 1} ε T' (q.append r) ≤
      Rb_quwods ownerInfo ag {0, 1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_quwods_T', Rb_quwods_T] at h1
  norm_num at h1

open Examples.PAMfail_odquws_odquwns in
theorem odquws_not_PAMn' : ¬ (odquws (ownerInfos ℚ)).PAMn' := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquws ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquws_T', Rb_odquws_T] at h1
  norm_num at h1

open Examples.PAMfail_odquws_odquwns in
theorem odquwns_not_PAMn' : ¬ (odquwns (ownerInfos ℚ)).PAMn' := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  have h1 : (Rb_odquwns (K := ℚ)) ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquwns ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquwns_T', Rb_odquwns_T] at h1
  norm_num at h1

/-! ### (ICT) -/

namespace Examples.SweepICT

open Examples.ICTfail (Sg innerB otherA ε)

/-- `B` is harmful with probability `1/2` -/
def probH : (Ix.fin 1).T → ℚ := ![1/2, 1/2]

def T : GTree Sg (Fin 6) ℚ :=
  .decision none fun a => Option.elim a (.chance (.fin 1) probH innerB) otherA
def T' : GTree Sg (Fin 6) ℚ :=
  .chance (.fin 1) probH fun k => .decision none fun a => Option.elim a (innerB k) otherA

def h : Ctx (SigHom.id Sg) (ICTdec (.fin 0) (.fin 1)) T T' := .here (.pull probH innerB otherA)

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem count : T.countLabel none = 1 := by decide
theorem admissible : ∀ l ∈ h.locals, l.2.2.Admissible := by
  intro l hl
  simp only [h, Ctx.locals, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  intro i
  rfl

/-- `B` chosen in the copy where it is harmful -/
def cB1 : Path T' := .cons (.chn 1) (.cons (.dec none) .here)

abbrev ag := Examples.IATfail.ag

theorem Rb_clbodm_T' : Rb_clbodm ag {()} ε T' cB1 = 1 := by decide +kernel
theorem Rb_clbodm_T : Rb_clbodm ag {()} ε T (h.back ICTdec.bk cB1) = 0 := by decide +kernel
theorem Rb_lbods_T' : Rb_lbods ag {()} ε T' cB1 = 3/4 := by decide +kernel
theorem Rb_lbods_T : Rb_lbods ag {()} ε T (h.back ICTdec.bk cB1) = 1/4 := by decide +kernel
theorem Rb_quwods_T' : Rb_quwods ownerInfo ag {()} ε T' cB1 = 3/4 := by decide +kernel
theorem Rb_quwods_T : Rb_quwods ownerInfo ag {()} ε T (h.back ICTdec.bk cB1) = 1/4 := by decide +kernel
theorem Rb_odquws_T' : Rb_odquws ownerInfo ag {()} ε T' cB1 = 3/4 := by decide +kernel
theorem Rb_odquws_T : Rb_odquws ownerInfo ag {()} ε T (h.back ICTdec.bk cB1) = 1/4 := by decide +kernel
theorem Rb_odquwns_T' : Rb_odquwns ownerInfo ag {()} ε T' cB1 = 1/2 := by decide +kernel
theorem Rb_odquwns_T : Rb_odquwns ownerInfo ag {()} ε T (h.back ICTdec.bk cB1) = 1/4 := by decide +kernel

end Examples.SweepICT

open Examples.SweepICT in
/-- **strict causation fails (ICT)** -/
theorem clbodm_not_ICT : ¬ (clbodm ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) ag wf wf' h Examples.ICTfail.ε {()}
    count admissible cB1).1 rfl
  have h1 : (Rb_clbodm (K := ℚ)) ag {()} Examples.ICTfail.ε T' cB1 =
      Rb_clbodm ag {()} Examples.ICTfail.ε T (h.back ICTdec.bk cB1) := h1
  rw [Rb_clbodm_T', Rb_clbodm_T] at h1
  norm_num at h1

open Examples.SweepICT in
/-- **variant 1 fails (ICT)** -/
theorem lbods_not_ICT : ¬ (lbods ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) ag wf wf' h Examples.ICTfail.ε {()}
    count admissible cB1).1 rfl
  have h1 : (Rb_lbods (K := ℚ)) ag {()} Examples.ICTfail.ε T' cB1 =
      Rb_lbods ag {()} Examples.ICTfail.ε T (h.back ICTdec.bk cB1) := h1
  rw [Rb_lbods_T', Rb_lbods_T] at h1
  norm_num at h1

open Examples.SweepICT in
/-- **variant 2 fails (ICT)** -/
theorem quwods_not_ICT : ¬ (quwods (ownerInfos ℚ)).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) ag wf wf' h Examples.ICTfail.ε {()}
    count admissible cB1).1 rfl
  have h1 : (Rb_quwods (K := ℚ)) ownerInfo ag {()} Examples.ICTfail.ε T' cB1 =
      Rb_quwods ownerInfo ag {()} Examples.ICTfail.ε T (h.back ICTdec.bk cB1) := h1
  rw [Rb_quwods_T', Rb_quwods_T] at h1
  norm_num at h1

open Examples.SweepICT in
/-- **variant 3 fails (ICT)** -/
theorem odquws_not_ICT : ¬ (odquws (ownerInfos ℚ)).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) ag wf wf' h Examples.ICTfail.ε {()}
    count admissible cB1).1 rfl
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag {()} Examples.ICTfail.ε T' cB1 =
      Rb_odquws ownerInfo ag {()} Examples.ICTfail.ε T (h.back ICTdec.bk cB1) := h1
  rw [Rb_odquws_T', Rb_odquws_T] at h1
  norm_num at h1

open Examples.SweepICT in
/-- **variant 4 fails (ICT)** -/
theorem odquwns_not_ICT : ¬ (odquwns (ownerInfos ℚ)).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) ag wf wf' h Examples.ICTfail.ε {()}
    count admissible cB1).1 rfl
  have h1 : (Rb_odquwns (K := ℚ)) ownerInfo ag {()} Examples.ICTfail.ε T' cB1 =
      Rb_odquwns ownerInfo ag {()} Examples.ICTfail.ε T (h.back ICTdec.bk cB1) := h1
  rw [Rb_odquwns_T', Rb_odquwns_T] at h1
  norm_num at h1

end Responsibility
