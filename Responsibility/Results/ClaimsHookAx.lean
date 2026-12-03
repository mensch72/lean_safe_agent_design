import Responsibility.Examples.Hook
import Responsibility.Results.Cap
import Responsibility.Results.GapsA2
import Responsibility.Results.Prop2_odrsuw
import Responsibility.Results.CastExamples

/-!
# (H8) For `q < 1` the invariance axioms fix no number (`paper_v2/CLAIMS.md` §2.1 item 7)

The sentence of `paper_v2/sec1_hook.tex` is "for `q < 1` these invariance axioms alone fix no
number; the calibration (CALb) fixes `q`".  The invariance axioms are those of
`hook_q1_engineer_TB` ((Reindex), (OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI), (IOAci),
(ICPs), (IST), (IZP′)), which force the value `1` at `q = 1`.  The precise true statement:

* `hook_axioms_fix_no_number`: for every `q ∈ (0, 1)`, every number `c` and every outcome after
  *weak*, some function with all eleven axioms charges the engineer `c` there.  The witness is
  odrsuw (`odrsuw`, which has all of them) composed with a map `f` with `f 0 = 0`, `f 1 = 1`,
  `f q = c` (pointwise maps keep the invariance axioms and (CFR)).
* with (CALb) the value is `q` (`Hook.calb_i_weak`), so (CALb) is what fixes it; the maps above
  with `c ≠ q` fail (CALb) (`hook_map_not_CALb`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Examples Examples.Hook

/-- the map that sends `q` to `c` and fixes everything else -/
def bend (q c : K) (t : K) : K := if t = q then c else t

theorem bend_one (q c : K) (hq : q < 1) : bend q c 1 = 1 := by
  unfold bend; exact ite_eq_right_iff.2 fun h => by linarith

/-- the witness: odrsuw with the value `q` replaced by `c` -/
def RFbend (q c : K) : RF K := (odrsuw (ownerInfos K)).map (bend q c)

theorem RFbend_Rb (q c : K) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (RFbend q c).Rb S ag T ε G p = bend q c ((odrsuw (ownerInfos K)).Rb S ag T ε G p) := rfl

/-- the witness has the eleven invariance axioms of the forcing at `q = 1` -/
theorem RFbend_axioms (q c : K) (hq : q < 1) :
    (RFbend q c).Reindex ∧ (RFbend q c).OCon ∧ (RFbend q c).Relabel ∧ (RFbend q c).IATdec ∧
      (RFbend q c).CFR ∧ (RFbend q c).Anon ∧ (RFbend q c).ULI ∧ (RFbend q c).IOAci ∧
      (RFbend q c).ICPs ∧ (RFbend q c).IST ∧ (RFbend q c).IZP' :=
  ⟨RF.map_Reindex _ _ odrsuw_Reindex, RF.map_OCon _ _ odrsuw_OCon, RF.map_Relabel _ _ odrsuw_Relabel,
    RF.map_IATdec _ _ odrsuw_IATdec, RF.map_CFR _ (bend_one q c hq)
      (RF.IsCast.cfr_pos (odrsuw_isCast _ castQ_strictMono) odrsuw_CFR),
    RF.map_Anon _ _ odrsuw_Anon, RF.map_ULI _ _ odrsuw_ULI, RF.map_IOAci _ _ odrsuw_IOAci,
    RF.map_ICPs _ _ odrsuw_ICPs, RF.map_IST _ _ odrsuw_IST, RF.map_IZP' _ _ odrsuw_IZP'⟩

theorem RFbend_i_weak (q c : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Path (CK q))
    (hx : x.subtree.isOutcome = true) :
    (RFbend q c).Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = c := by
  rw [RFbend_Rb]
  exact (congrArg (bend q c) (calb_i_weak _ odrsuw_CALb q h0 h1 x hx)).trans (if_pos rfl)

/-- **(H8), corrected**: for `q ∈ (0, 1)` the invariance axioms (with (CFR)) fix no number at
any outcome after *weak*: every value `c` is taken by some function with all of them -/
theorem hook_axioms_fix_no_number (q : K) (h0 : 0 < q) (h1 : q < 1) (c : K) (x : Path (CK q))
    (hx : x.subtree.isOutcome = true) :
    ∃ R : RF K, R.Reindex ∧ R.OCon ∧ R.Relabel ∧ R.IATdec ∧ R.CFR ∧ R.Anon ∧ R.ULI ∧ R.IOAci ∧
      R.ICPs ∧ R.IST ∧ R.IZP' ∧ R.Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = c :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := RFbend_axioms q c h1
  ⟨RFbend q c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
    RFbend_i_weak q c h0.le h1.le x hx⟩

/-- in particular two functions with all eleven axioms differ there (`q` and `q / 2`) -/
theorem hook_axioms_two_values (q : K) (h0 : 0 < q) (h1 : q < 1) (x : Path (CK q))
    (hx : x.subtree.isOutcome = true) :
    (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = q ∧
      (RFbend q (q / 2)).Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = q / 2 ∧ q / 2 ≠ q :=
  ⟨calb_i_weak _ odrsuw_CALb q h0.le h1.le x hx, RFbend_i_weak q _ h0.le h1.le x hx,
    by intro h; linarith⟩

/-- (CALb) is what fixes the number: a bent witness with `c ≠ q` fails it -/
theorem hook_map_not_CALb (q c : K) (h0 : 0 < q) (h1 : q < 1) (hc : c ≠ q) :
    ¬ (RFbend q c).CALb := fun h =>
  hc ((RFbend_i_weak q c h0.le h1.le (.cons (.chn 0) .here) rfl).symm.trans
    (calb_i_weak _ h q h0.le h1.le _ rfl))

end Responsibility
