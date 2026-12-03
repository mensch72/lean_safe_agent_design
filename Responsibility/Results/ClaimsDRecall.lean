import Responsibility.Results.RecallJFR
import Responsibility.Results.NoPContAMF
import Responsibility.Results.PLWfail

/-!
# Perfect group recall of the continuity witnesses

The trees behind the continuity trade-off have perfect group recall (`GTree.PerfectGroupRecall`,
`Results/RecallJFR.lean`) for the group they are used with:

* the residual-jump tree `ZeroReach.T p` (witness of `eodpsuw_not_PContReach`,
  `eodpsuw_t_not_PContReach`, `eodpsuw_not_PContJ`, `eodpsuw_t_not_PContJ`) and every tree of the derivation in
  `no_PContJ_IZPn_LocPos_Norm` (`V p`, `V' p`, `L p`, `D`, `U1`, and `MinProb.T 0 1`, `T1`, `T2`,
  `T3` of `Cumulation.NormDet`), for the group `{i}`; `L p` is also the witness of
  `eodksuw_not_PContJ`, `eodksuw_t_not_PContJ`;
* the (AMF) trees `PastW.amfT p`, `PastW.amfT' p` (witnesses of `eodksuw_not_AMFn`,
  `eodksuw_t_not_AMFn`, `eodksuw_not_AMF`, `eodksuw_t_not_AMF`), for the group `{i}`.

In each, the two nodes of `i`'s information set are reached without a decision of the group
before them, so the group histories are empty.  Hence restricting the axioms to trees with
perfect group recall leaves the trade-off and both failures of the candidates as they are
(`continuity_witnesses_pgr`).

The (PAM) witness `PastW.pamT p` has no perfect group recall for the group of all agents: `j`'s
choice before `i`'s information set `{r1, r2}` differs between its two nodes
(`PastW.pamT_not_pgr`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.ZeroReach

theorem pgr_T (p : K) : (T p).PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_V (p : K) : (V p).PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_V' (p : K) : (V' p).PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_L (p : K) : (L p).PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_D : (D (K := K)).PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_U1 : (U1 (K := K)).PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB rfl

end Examples.ZeroReach

namespace Cumulation.NormDet

theorem pgr_T0 : (Examples.MinProb.TK (0 : K) 1).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G :=
  GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_T1 : (T1 (K := K)).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G :=
  GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_T2 : (T2 (K := K)).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G :=
  GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_T3 : (T3 (K := K)).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G :=
  GTree.perfectGroupRecall_of_pgrB rfl

end Cumulation.NormDet

namespace Examples.PastW

theorem pgr_amfT (p : K) : (amfT p).PerfectGroupRecall ag1 G1 :=
  GTree.perfectGroupRecall_of_pgrB rfl
theorem pgr_amfT' (p : K) : (amfT' p).PerfectGroupRecall ag1 G1 :=
  GTree.perfectGroupRecall_of_pgrB rfl

/-- the (PAM) witness lacks perfect group recall for `{i, j}`: `j` chooses `x` before `r1` and
`y` before `r2` -/
theorem pamT_not_pgr (p : K) : ¬ (pamT p).PerfectGroupRecall ag2 Finset.univ := by
  intro h
  have := h (.cons (.dec 0) .here) (.cons (.dec 1) (.cons (.chn 0) .here)) 0 (Finset.mem_univ _)
    rfl rfl
  simp [Path.gHist, ag2, pamT, childD] at this

end Examples.PastW

open Examples Examples.ZeroReach Cumulation.NormDet in
/-- **the continuity witnesses have perfect group recall** -/
theorem continuity_witnesses_pgr :
    (∀ p : K, (T p).PerfectGroupRecall ag G) ∧ (∀ p : K, (V p).PerfectGroupRecall ag G) ∧
      (∀ p : K, (V' p).PerfectGroupRecall ag G) ∧ (∀ p : K, (L p).PerfectGroupRecall ag G) ∧
      (D (K := K)).PerfectGroupRecall ag G ∧ (U1 (K := K)).PerfectGroupRecall ag G ∧
      (Examples.MinProb.TK (0 : K) 1).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G ∧
      (T1 (K := K)).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G ∧ (T2 (K := K)).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G ∧
      (T3 (K := K)).PerfectGroupRecall Examples.MinProb.ag Examples.MinProb.G ∧
      (∀ p : K, (PastW.amfT p).PerfectGroupRecall PastW.ag1 PastW.G1) ∧
      (∀ p : K, (PastW.amfT' p).PerfectGroupRecall PastW.ag1 PastW.G1) :=
  ⟨pgr_T, pgr_V, pgr_V', pgr_L, pgr_D, pgr_U1, pgr_T0, pgr_T1, pgr_T2, pgr_T3, PastW.pgr_amfT,
    PastW.pgr_amfT'⟩

end Responsibility
