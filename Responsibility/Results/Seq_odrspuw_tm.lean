import Responsibility.Results.Clone_odrspuw_tm
import Responsibility.Results.Gaps233S

/-!
# odrspuw.tm (7hi) fails (SEQ)

On a tree in which at most one complete-information label has more than one action (and none
more than two, `SAInv`) odrspuw.t is constant on the orbit of the (IND) closure, so
odrspuw.tm equals odrspuw.t there (`odrspuw_tm_Rb_eq_of_SAInv`).  The three trees of the (SEQ)
witness of odrspuw.t (`Examples.SEQ_odrspuw`: the tree, the tree with the hole replaced by its
lottery, the hole alone) are of this kind, so odrspuw.tm takes odrspuw.t's values `1`, `1`, `1`
there and (SEQ) asks for `2`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- odrspuw.tm equals odrspuw.t on `SAInv` trees -/
theorem odrspuw_tm_Rb_eq_of_SAInv {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O ℚ) (hT : T.WF) (hI : SAInv T) (ε : Event O) [DecidablePred ε] (G : Group I)
    (p : Path T) : (odrspuw_tm ℚ).Rb S ag T ε G p = (odrspuw_t ℚ).Rb S ag T ε G p := by
  refine le_antisymm ?_ (odrspuw_t_le_odrspuw_tm S ag T ε G p).1
  refine RF.indClosure_le_of odrspuw_t_indHasMax G (NConf.mk S ag T ε p false) fun d hd => ?_
  rw [(odrspuw_t_orbit_const G (NConf.mk S ag T ε p false) hT hI d hd).2.2,
    Examples.Clone_odrspuw_tm.val_false]

namespace Examples.SEQ_odrspuw

theorem sa_T : SAInv T := by unfold SAInv; decide +kernel
theorem sa_T' : SAInv T' := by unfold SAInv; decide +kernel
theorem sa_u : SAInv u := by unfold SAInv; decide +kernel
theorem wfT' : T'.WF := by decide +kernel
theorem wfu : u.WF := by decide +kernel

end Examples.SEQ_odrspuw

open Examples.SEQ_odrspuw in
/-- **odrspuw.tm fails (SEQ)** -/
theorem odrspuw_tm_not_SEQ : ¬ (odrspuw_tm ℚ).SEQ := by
  intro h
  have := seq_bad _ h
  have e1 : (odrspuw_tm ℚ).Rb Sg ag T ε G (pw.append qb) = 1 :=
    (odrspuw_tm_Rb_eq_of_SAInv _ _ _ wfT sa_T _ _ _).trans v7h_T
  have e2 : (odrspuw_tm ℚ).Rb Sg ag T' ε G (pw'.append .here) = 1 :=
    (odrspuw_tm_Rb_eq_of_SAInv _ _ _ wfT' sa_T' _ _ _).trans v7h_T'
  have e3 : (odrspuw_tm ℚ).Rb Sg ag u ε G qb = 1 :=
    (odrspuw_tm_Rb_eq_of_SAInv _ _ _ wfu sa_u _ _ _).trans v7h_u
  linarith

end Responsibility
