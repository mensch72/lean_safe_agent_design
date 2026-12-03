import Responsibility.Results.TreeIso

/-!
# (Relabel) (the paper's (ACon)) and (ULI)

(Relabel) renames information sets bijectively and actions bijectively (`φ : SigHom S S'`
with `φ.f` bijective, agents with `ag' (φ.f y) = ag y`): the values on `T.relabel φ` at `q`
are those on `T` at `q.relabelBack φ`.  The transport of `Results/TreeIso.lean` (the case
`g = id`) needs only that `φ.f` is injective: profiles of `S'` pull back onto all profiles of
`S` (`SigHom.pull_surj`), committing to an action commutes with the pull-back
(`SigHom.pull_update`), and the positions with a given label correspond.  So the same proofs
give (ULI), relabelling along the inclusion `S.addLabelHom ι`, which `Results/ULI_odrsuw.lean`
proved for variants 6 and 7.

* Variants 0–6, 6h (with `ownerInfos`), 7 and 8 satisfy (Relabel) and (ULI) (for 6h, (ULI) is
  `odrspuw_ULI` in `Results/Variant_odrspuw_ULI.lean`, and also `odrspuw_IsoInv.ULI`).
* Both are inherited by the subgroup closure, the information-set closure and the (NUR)
  correction (`RF.closure_Relabel`, `RF.labelClosure_Relabel`, `RF.nurCorrect_Relabel`,
  `RF.labelClosure_ULI`, `RF.nurCorrect_ULI`; `RF.closure_ULI` is in `Results/Closure.lean`).
  Hence the closures 2^c–5^c and the corrected variants 6, 7, 8 satisfy them.

Variant 10 (`odrsuw_h`, the maximum of variant 6 over the orbit of a configuration) and 10h are
covered since the orbit contains every renaming as a move (`EqStep.iso`): `odrsuw_h_isoInv`,
`odrsuw_h_Relabel`, `odrspuw_h_Relabel`, … (`Results/HasMax.lean`, `Results/Variant_odrspuw.lean`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K)

/-- (Relabel) is inherited by the subgroup closure -/
theorem closure_Relabel (hR : R.Relabel) : R.closure.Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  exact ⟨R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H _ => (hR S S' φ hφ ag ag' hag T hT ε H q).1,
    R.closure_Rf_eq_closure_Rf _ _ G _ _ fun H _ => (hR S S' φ hφ ag ag' hag T hT ε H q).2⟩

/-- (Relabel) is inherited by the information-set closure: the subsets of the group's
information sets correspond along `φ.f` -/
theorem labelClosure_Relabel (hR : R.Relabel) : R.labelClosure.Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  exact labelClosure_eq_of_compat hφ.1 hag ε ε G q _ fun M M' hM =>
    hR S S' φ hφ (agFict ag M) (agFict ag' M') (agFict_compat hag hM) T hT ε {none} q

/-- (ULI) is inherited by the information-set closure -/
theorem labelClosure_ULI (hR : R.ULI) : R.labelClosure.ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  exact labelClosure_eq_of_compat (φ := S.addLabelHom ι) (Option.some_injective _) hag ε ε G q _
    fun M M' hM => hR S ι (agFict ag M) (agFict ag' M') (agFict_compat hag hM) T hT ε {none} q

/-- (Relabel) is inherited by the (NUR) correction: the possible outcomes of corresponding
strategies correspond, so the unavoidable responsibility is unchanged -/
theorem nurCorrect_Relabel (hR : R.Relabel) : R.nurCorrect.Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  refine ⟨?_, (hR S S' φ hφ ag ag' hag T hT ε G q).2⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, (hR S S' φ hφ ag ag' hag T hT ε G q).1,
    R.unavoidable_eq_of_iso hφ.1 hag (TIso.ofRelabel φ T) ε ε G fun q' => by
      rw [TIso.back_ofRelabel]; exact (hR S S' φ hφ ag ag' hag T hT ε G q').1]

/-- (ULI) is inherited by the (NUR) correction -/
theorem nurCorrect_ULI (hR : R.ULI) : R.nurCorrect.ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  refine ⟨?_, (hR S ι ag ag' hag T hT ε G q).2⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, (hR S ι ag ag' hag T hT ε G q).1,
    R.unavoidable_eq_of_iso (φ := S.addLabelHom ι) (Option.some_injective _) hag
      (TIso.ofRelabel _ T) ε ε G fun q' => by
      rw [TIso.back_ofRelabel]; exact (hR S ι ag ag' hag T hT ε G q').1]

end RF

/-! ### (Relabel) for the variants -/

theorem clbodm_Relabel : (clbodm K).Relabel := clbodm_IsoInv.Relabel
theorem lbods_Relabel : (lbods K).Relabel := lbods_IsoInv.Relabel
theorem quwods_Relabel : (quwods (ownerInfos K)).Relabel := quwods_IsoInv.Relabel
theorem odquws_Relabel : (odquws (ownerInfos K)).Relabel := odquws_IsoInv.Relabel
theorem odquwns_Relabel : (odquwns (ownerInfos K)).Relabel := odquwns_IsoInv.Relabel
theorem odqsuw_Relabel : (odqsuw (ownerInfos K)).Relabel := odqsuw_IsoInv.Relabel
theorem odrsuw_Relabel : (odrsuw (ownerInfos K)).Relabel := odrsuw_IsoInv.Relabel
theorem odrspuw_Relabel : (odrspuw (ownerInfos K)).Relabel := odrspuw_IsoInv.Relabel
theorem odrsuw_g_Relabel : (odrsuw_g (ownerInfos K)).Relabel := odrsuw_g_IsoInv.Relabel
theorem odrsuw_i_Relabel : (odrsuw_i K).Relabel := odrsuw_i_IsoInv.Relabel

theorem quwods_g_Relabel : (quwods (ownerInfos K)).closure.Relabel := RF.closure_Relabel _ quwods_Relabel
theorem odquws_g_Relabel : (odquws (ownerInfos K)).closure.Relabel := RF.closure_Relabel _ odquws_Relabel
theorem odquwns_g_Relabel : (odquwns (ownerInfos K)).closure.Relabel := RF.closure_Relabel _ odquwns_Relabel
theorem odqsuw_g_Relabel : (odqsuw (ownerInfos K)).closure.Relabel := RF.closure_Relabel _ odqsuw_Relabel

theorem odrsuw_c_Relabel : (odrsuw (ownerInfos K)).nurCorrect.Relabel := RF.nurCorrect_Relabel _ odrsuw_Relabel
theorem odrsuw_gc_Relabel : (odrsuw_gc ℚ).Relabel := RF.nurCorrect_Relabel _ odrsuw_g_Relabel
theorem odrsuw_ic_Relabel : (odrsuw_i K).nurCorrect.Relabel := RF.nurCorrect_Relabel _ odrsuw_i_Relabel

/-! ### (ULI) for the variants (6 and 7 are `odrsuw_ULI`, `odrsuw_g_ULI` in `Results/ULI_odrsuw.lean`; 6h follows
from `odrspuw_IsoInv.ULI`) -/

theorem clbodm_ULI : (clbodm K).ULI := clbodm_IsoInv.ULI
theorem lbods_ULI : (lbods K).ULI := lbods_IsoInv.ULI
theorem quwods_ULI : (quwods (ownerInfos K)).ULI := quwods_IsoInv.ULI
theorem odquws_ULI : (odquws (ownerInfos K)).ULI := odquws_IsoInv.ULI
theorem odquwns_ULI : (odquwns (ownerInfos K)).ULI := odquwns_IsoInv.ULI
theorem odqsuw_ULI : (odqsuw (ownerInfos K)).ULI := odqsuw_IsoInv.ULI
theorem odrsuw_i_ULI : (odrsuw_i K).ULI := odrsuw_i_IsoInv.ULI

theorem quwods_g_ULI : (quwods (ownerInfos K)).closure.ULI := RF.closure_ULI _ quwods_ULI
theorem odquws_g_ULI : (odquws (ownerInfos K)).closure.ULI := RF.closure_ULI _ odquws_ULI
theorem odquwns_g_ULI : (odquwns (ownerInfos K)).closure.ULI := RF.closure_ULI _ odquwns_ULI
theorem odqsuw_g_ULI : (odqsuw (ownerInfos K)).closure.ULI := RF.closure_ULI _ odqsuw_ULI

theorem odrsuw_c_ULI : (odrsuw (ownerInfos K)).nurCorrect.ULI := RF.nurCorrect_ULI _ odrsuw_IsoInv.ULI
theorem odrsuw_gc_ULI : (odrsuw_gc ℚ).ULI := RF.nurCorrect_ULI _ odrsuw_g_IsoInv.ULI
theorem odrsuw_ic_ULI : (odrsuw_i K).nurCorrect.ULI := RF.nurCorrect_ULI _ odrsuw_i_ULI

end Responsibility
