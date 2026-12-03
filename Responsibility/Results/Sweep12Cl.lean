import Responsibility.Results.Sweep12Order
import Responsibility.Results.SweepP2b
import Responsibility.Results.Open2Calb
import Responsibility.Results.Open2Group
import Responsibility.Results.Open2Easy
import Responsibility.Results.ProtoMisc
import Responsibility.Results.SweepLocHH
import Responsibility.Results.NSR_odrsuw
import Responsibility.Results.SweepHH
import Responsibility.Results.ClaimsMisc

/-!
# Sweep, round 3: the (GSM) closure

New transfers to `R.closure` (`R^c(G) = max_{H ⊆ G} R(H)`):
* (GSA) passes to the closure (`RF.closure_GSA`): `H ⊆ G ∪ G'` splits into `H ∩ G` and `H ∩ G'`.
* (CALb), (CALb⁰) pass to the closure of a nonnegative function that vanishes on trees without
  nodes of the group (`RF.closure_CALb`, `RF.closure_CALb0`).
* (Loc) passes to the closure of a function whose forward value vanishes at nodes of
  non-members (`RF.closure_Loc`).
* (OwnOnly) does **not** pass: merging two members into one agent keeps every membership but
  removes the subgroups; on the (GSM) counterexample (`Examples.GSMfail`: `{i}` has `1`, `{i, j}`
  has `0`) the closure of any function with (OwnOnly) and these values has `1` before and `0`
  after the merge (`RF.closure_not_OwnOnly`).  Instances: odrsuw.g (7), 2^c, 3^c, 4^c, 5^c.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

variable (R : RF ℚ)

theorem closure_GSA (hR : R.GSA) : R.closure.GSA := by
  intro I O _ S ag T hT ε _ G G' p
  have split : ∀ H ⊆ G ∪ G', H = H ∩ G ∪ H ∩ G' := fun H hH => by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hH]
  constructor
  · refine R.closure_Rb_le ag T ε fun H hH => ?_
    rw [split H hH]
    refine ((hR S ag T hT ε _ _ p).1).trans (add_le_add ?_ ?_)
    · exact R.le_closure_Rb ag T ε Finset.inter_subset_right p
    · exact R.le_closure_Rb ag T ε Finset.inter_subset_right p
  · refine R.closure_Rf_le ag T ε fun H hH => ?_
    rw [split H hH]
    refine ((hR S ag T hT ε _ _ p).2).trans (add_le_add ?_ ?_)
    · exact R.le_closure_Rf ag T ε Finset.inter_subset_right p
    · exact R.le_closure_Rf ag T ε Finset.inter_subset_right p

theorem closure_CALb (hc : R.CALb)
    (h0 : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ)
      (ε : Event O) [DecidablePred ε] (G : Group I), (∀ z ∈ T.decLabels, ag z ∉ G) →
      ∀ q : Path T, R.Rb S ag T ε G q = 0) :
    R.closure.CALb := by
  intro I O _ S ag y child ε _ G hwf hy hno a q hq
  apply le_antisymm
  · refine R.closure_Rb_le ag _ ε fun H hH => ?_
    by_cases hyH : ag y ∈ H
    · rw [hc S ag y child ε H hwf hyH (fun c z hz hzH => hno c z hz (hH hzH)) a q hq]
    · rw [h0 S ag _ ε H (fun z hz hzH => ?_) _]
      · exact calb_value_nonneg y child ε a
      · rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨c, hc'⟩
        · exact hyH hzH
        · exact hno c z hc' (hH hzH)
  · rw [← hc S ag y child ε G hwf hy hno a q hq]
    exact R.le_closure_Rb ag _ ε subset_rfl _

theorem closure_CALb0 (hc : R.CALb0)
    (h0 : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ)
      (ε : Event O) [DecidablePred ε] (G : Group I), (∀ z ∈ T.decLabels, ag z ∉ G) →
      ∀ q : Path T, R.Rb S ag T ε G q = 0) :
    R.closure.CALb0 := by
  intro I O _ S ag y child ε _ G hwf hl hy a q hq
  apply le_antisymm
  · refine R.closure_Rb_le ag _ ε fun H hH => ?_
    by_cases hyH : ag y ∈ H
    · rw [hc S ag y child ε H hwf hl hyH a q hq]
    · rw [h0 S ag _ ε H (fun z hz hzH => ?_) _]
      · exact sub_nonneg.2 (lmin_le _ (Ix.mem_elems _ a))
      · rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨c, hc'⟩
        · exact hyH hzH
        · rw [GTree.decLabels_of_isLottery (hl c)] at hc'; cases hc'
  · rw [← hc S ag y child ε G hwf hl hy a q hq]
    exact R.le_closure_Rb ag _ ε subset_rfl _

theorem closure_Loc (hN : R.RfNotMem) (hL : R.Loc) : R.closure.Loc := by
  intro I O _ S ag T hT ε _ G p y hy hG hc
  refine R.closure_Rf_eq_closure_Rf ag ag G ε ε fun H _ => ?_
  by_cases hyH : ag y ∈ H
  · exact hL S ag T hT ε H p y hy hyH hc
  · have hl : p.subtree.label? = (Path.here : Path p.subtree).subtree.label? := rfl
    rw [hN S ag T ε H p fun z hz => by rw [hy] at hz; cases hz; exact hyH,
      hN S ag p.subtree ε H .here fun z hz => by rw [← hl, hy] at hz; cases hz; exact hyH]

end RF

open Examples.GSMfail in
/-- the closure of a function with (OwnOnly) whose values on the (GSM) counterexample are `1`
for `{i}` and `0` for `{i, j}` violates (OwnOnly): merge `i` and `j` into one agent -/
theorem RF.closure_not_OwnOnly (R : RF ℚ) (hO : R.OwnOnly) (hT : R.Tame)
    (h1 : R.Rb Sg ag T ε Gi o1 = 1) (h0 : R.Rb Sg ag T ε Gij o1 = 0) : ¬ R.closure.OwnOnly := by
  intro hc
  have hm : ∀ y, ag y ∈ Gij ↔ (fun _ : Sg.Y => ()) y ∈ ({()} : Finset Unit) := by decide
  have e := (hc Sg ag (fun _ => ()) T ε Gij {()} hm o1).1
  rw [R.closure_Rb_card _ _ _ hT (Finset.card_singleton ()).le,
    ← (hO Sg ag (fun _ => ()) T ε Gij {()} hm o1).1, h0] at e
  have := R.le_closure_Rb ag T ε Gi_subset o1
  rw [h1, e] at this
  norm_num at this

open Examples.GSMfail in
theorem odrsuw_g_not_OwnOnly : ¬ (odrsuw_g (ownerInfos ℚ)).OwnOnly :=
  RF.closure_not_OwnOnly _ odrsuw_ownOnly (odrsuw_tame _) Rb_odrsuw_i Rb_odrsuw_ij
open Examples.GSMfail in
theorem quwods_g_not_OwnOnly : ¬ (quwods (ownerInfos ℚ)).closure.OwnOnly :=
  RF.closure_not_OwnOnly _ quwods_OwnOnly (quwods_tame _) Rb_quwods_i Rb_quwods_ij
open Examples.GSMfail in
theorem odquws_g_not_OwnOnly : ¬ (odquws (ownerInfos ℚ)).closure.OwnOnly :=
  RF.closure_not_OwnOnly _ odquws_OwnOnly (odquws_tame _) Rb_odquws_i Rb_odquws_ij
open Examples.GSMfail in
theorem odquwns_g_not_OwnOnly : ¬ (odquwns (ownerInfos ℚ)).closure.OwnOnly :=
  RF.closure_not_OwnOnly _ odquwns_OwnOnly (odquwns_tame _) Rb_odquwns_i Rb_odquwns_ij
open Examples.GSMfail in
theorem odqsuw_g_not_OwnOnly : ¬ (odqsuw (ownerInfos ℚ)).closure.OwnOnly :=
  RF.closure_not_OwnOnly _ odqsuw_ownOnly (odqsuw_tame _) Rb_odqsuw_i Rb_odqsuw_ij

/-! ### Instances -/

theorem odquws_g_GSA : (odquws (ownerInfos ℚ)).closure.GSA := RF.closure_GSA _ odquws_GSA

theorem odquws_g_CALb : (odquws (ownerInfos ℚ)).closure.CALb :=
  RF.closure_CALb _ odquws_CALb fun _ ag _ _ _ G h q => pathSum_eq_zero_of_noG ag G h _ q
theorem quwods_g_CALb0 : (quwods (ownerInfos ℚ)).closure.CALb0 :=
  RF.closure_CALb0 _ quwods_CALb0 fun _ ag _ _ _ G h q => pathSum_eq_zero_of_noG ag G h _ q
theorem odquwns_g_CALb0 : (odquwns (ownerInfos ℚ)).closure.CALb0 :=
  RF.closure_CALb0 _ odquwns_CALb0 fun _ ag _ _ _ G h q => pathSum_eq_zero_of_noG ag G h _ q

theorem odquwns_g_Loc : (odquwns (ownerInfos ℚ)).closure.Loc := RF.closure_Loc _ (odquwns_rfNotMem _) odquwns_Loc

theorem odrsuw_g_MAR : (odrsuw_g (ownerInfos K)).MAR := ((odrsuw (ownerInfos K)).closure_MAR_iff (odrsuw_tame _)).2 odrsuw_MAR
theorem odrsuw_g_OPR : (odrsuw_g (ownerInfos K)).OPR := ((odrsuw (ownerInfos K)).closure_OPR_iff (odrsuw_tame _)).2 odrsuw_OPR
theorem quwods_g_MAR : (quwods (ownerInfos K)).closure.MAR := (RF.closure_MAR_iff _ (quwods_tame _)).2 quwods_MAR
theorem odquws_g_MAR : (odquws (ownerInfos K)).closure.MAR := (RF.closure_MAR_iff _ (odquws_tame _)).2 odquws_MAR
theorem odquwns_g_MAR : (odquwns (ownerInfos K)).closure.MAR := (RF.closure_MAR_iff _ (odquwns_tame _)).2 odquwns_MAR
theorem quwods_g_OPR : (quwods (ownerInfos K)).closure.OPR := (RF.closure_OPR_iff _ (quwods_tame _)).2 quwods_OPR
theorem odquws_g_OPR : (odquws (ownerInfos K)).closure.OPR := (RF.closure_OPR_iff _ (odquws_tame _)).2 odquws_OPR
theorem odquwns_g_OPR : (odquwns (ownerInfos K)).closure.OPR := (RF.closure_OPR_iff _ (odquwns_tame _)).2 odquwns_OPR

theorem odquws_g_PContJ : (odquws (ownerInfos K)).closure.PContJ := RF.closure_PContJ _ odquws_PContJ
theorem odquwns_g_PContJ : (odquwns (ownerInfos K)).closure.PContJ := RF.closure_PContJ _ odquwns_PContJ

/-! ### (GPA) fails with (UFR) -/

theorem odqsuw_not_GPA : ¬ (odqsuw (ownerInfos ℚ)).GPA := not_GPA_of_UFR _ odqsuw_UFR
theorem odrspuw_not_GPA : ¬ (odrspuw (ownerInfos ℚ)).GPA := not_GPA_of_UFR _ odrspuw_UFR
theorem quwods_g_not_GPA : ¬ (quwods (ownerInfos ℚ)).closure.GPA := not_GPA_of_UFR _ quwods_g_UFR
theorem odquws_g_not_GPA : ¬ (odquws (ownerInfos ℚ)).closure.GPA := not_GPA_of_UFR _ odquws_g_UFR
theorem odquwns_g_not_GPA : ¬ (odquwns (ownerInfos ℚ)).closure.GPA := not_GPA_of_UFR _ odquwns_g_UFR
theorem odqsuw_g_not_GPA : ¬ (odqsuw (ownerInfos ℚ)).closure.GPA := not_GPA_of_UFR _ odqsuw_g_UFR

end Responsibility
