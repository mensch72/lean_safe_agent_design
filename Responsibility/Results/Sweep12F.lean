import Responsibility.Results.Sweep12K3
import Responsibility.Results.RecallPAMt
import Responsibility.Results.RecallGSA
import Responsibility.Results.AMF

/-!
# Sweep, round 3: (PAMci), (GSApgr) for the closure; more witnesses

* (PAMci) passes to the (GSM) closure of a function with (PAMci) and its outsiders' form
  (`RF.closure_PAMci`): a subgroup containing the owner of the removed action uses (PAMci), the
  others use (PAMoutci).  odrsuw.g has (PAMci).
* (GSApgr) passes to the closure (`RF.closure_GSApgr`): perfect group recall of the union passes
  to every subgroup.  odrsuw.g has (GSApgr); 2^c, 4^c fail it (the witnesses of 2 and 4 have
  complete information).
* (SEQ) fails for odrsuw.xky on the repeated risk (`p = 1/3`: `1` against `1/3 + 1`).
* (NSRmin) fails for 3^c, 5^c on `NSRweak.Ex3` (the pair has `1` at an outcome of a plan whose
  parts minimise every subgroup's worst case).
* (NUR) fails for odrspuw.tm (it lies above odrspuw.t, which fails (NUR)).
* (AMFfn), hence (AMFn), fails for 2^c, 4^c on the one-agent witness of 2 and 4.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open RF

namespace RF

theorem closure_PAMci (R : RF K) (hP : R.PAMci) (hQ : R.PAMoutci) : R.closure.PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1 hci r hr
  refine R.closure_Rb_le _ T' ε fun H hH => ?_
  by_cases hyH : ag y ∈ H
  · exact (hP S ι ag y hT hT' h ε H q hlab hloc hyH hc1 hci r hr).trans (R.le_closure_Rb ag T ε hH _)
  · exact (hQ S ι ag y hT hT' h ε H q hlab hloc hyH hc1 hci r hr).trans (R.le_closure_Rb ag T ε hH _)

theorem closure_GSApgr (R : RF K) (hR : R.GSApgr) : R.closure.GSApgr := by
  intro I O _ S ag T hT ε _ G G' hpgr p
  have split : ∀ H ⊆ G ∪ G', H = H ∩ G ∪ H ∩ G' := fun H hH => by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hH]
  have pg : ∀ H ⊆ G ∪ G', T.PerfectGroupRecall ag (H ∩ G ∪ H ∩ G') := fun H hH =>
    GTree.PerfectGroupRecall.mono (fun y hy => hH ((split H hH) ▸ hy)) hpgr
  constructor
  · refine R.closure_Rb_le ag T ε fun H hH => ?_
    have e := (hR S ag T hT ε _ _ (pg H hH) p).1
    rw [← split H hH] at e
    refine e.trans (add_le_add ?_ ?_)
    · exact R.le_closure_Rb ag T ε Finset.inter_subset_right p
    · exact R.le_closure_Rb ag T ε Finset.inter_subset_right p
  · refine R.closure_Rf_le ag T ε fun H hH => ?_
    have e := (hR S ag T hT ε _ _ (pg H hH) p).2
    rw [← split H hH] at e
    refine e.trans (add_le_add ?_ ?_)
    · exact R.le_closure_Rf ag T ε Finset.inter_subset_right p
    · exact R.le_closure_Rf ag T ε Finset.inter_subset_right p

end RF

theorem odrsuw_g_PAMci : (odrsuw_g (ownerInfos K)).PAMci := RF.closure_PAMci _ odrsuw_PAMci odrsuw_PAMoutci
theorem odrsuw_g_GSApgr : (odrsuw_g (ownerInfos K)).GSApgr := RF.closure_GSApgr _ odrsuw_GSApgr

section o2
open Examples.O2

theorem quwods_g_not_GSApgr : ¬ (quwods (ownerInfos ℚ)).closure.GSApgr := by
  intro h
  have hp : Examples.O2Dis.T.PerfectGroupRecall ag ({0} ∪ {1}) :=
    GTree.perfectGroupRecall_of_ci (S := Sg) (O := Fin 2) (I := Fin 2) ag ({0} ∪ {1})
      (T := Examples.O2Dis.T) (by exact Examples.O2Dis.ci)
  have := (h Sg ag Examples.O2Dis.T Examples.O2Dis.wf ε {0} {1} hp Examples.O2Dis.o).1
  revert this
  decide +kernel

theorem odquwns_g_not_GSApgr : ¬ (odquwns (ownerInfos ℚ)).closure.GSApgr := by
  intro h
  have := (h Sg2 ag2 Examples.O2Neg.T Examples.O2Neg.wf ε {0} {1}
    (GTree.perfectGroupRecall_of_ci (S := Sg2) (O := Fin 2) (I := Fin 2) ag2 ({0} ∪ {1})
      (T := Examples.O2Neg.T) (by exact Examples.O2Neg.ci)) Examples.O2Neg.o).1
  revert this
  decide +kernel

end o2

open Examples.TwoStage in
theorem odrsuw_xky_not_SEQ : ¬ (odrsuw_xky ℚ).SEQ := by
  intro h
  have e := (seq_values (odrsuw_xky ℚ) h (1 / 3) (by norm_num) (by norm_num)).2.2
  revert e
  decide +kernel

open NSRweak in
theorem odquws_g_not_NSRmin : ¬ (odquws (ownerInfos ℚ)).closure.NSRmin := by
  intro h
  have hz := h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  revert hz
  decide +kernel

open NSRweak in
theorem odqsuw_g_not_NSRmin : ¬ (odqsuw (ownerInfos ℚ)).closure.NSRmin := by
  intro h
  have hz := h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  revert hz
  decide +kernel

theorem odrspuw_tm_not_NUR : ¬ (odrspuw_tm ℚ).NUR := fun h =>
  odrspuw_t_not_NUR (NUR_of_RbLe odrspuw_t_RbLe_odrspuw_tm odrspuw_t_RbNonneg h)

open Examples.AMFfail in
theorem not_AMFfn_of_AMFfail2 (R : RF ℚ)
    (hv : ¬ R.Rf Sg ag T2' ε {()} .here ≤ R.Rf Sg ag T2 ε {()} (h2.back AMF.bk .here)) :
    ¬ R.AMFfn := fun hax =>
  hv (hax Sg ag wf2 wf2' h2 ε {()} (by decide +kernel) .here 0 rfl (by decide +kernel))

open Examples.AMFfail in
theorem quwods_g_not_AMFfn : ¬ (quwods (ownerInfos ℚ)).closure.AMFfn := not_AMFfn_of_AMFfail2 _ (by decide +kernel)
open Examples.AMFfail in
theorem odquwns_g_not_AMFfn : ¬ (odquwns (ownerInfos ℚ)).closure.AMFfn := not_AMFfn_of_AMFfail2 _ (by decide +kernel)
theorem quwods_g_not_AMFn : ¬ (quwods (ownerInfos ℚ)).closure.AMFn := fun h =>
  quwods_g_not_AMFfn (RF.AMFfn_of_AMFn _ h)
theorem odquwns_g_not_AMFn : ¬ (odquwns (ownerInfos ℚ)).closure.AMFn := fun h =>
  odquwns_g_not_AMFfn (RF.AMFfn_of_AMFn _ h)

end Responsibility
