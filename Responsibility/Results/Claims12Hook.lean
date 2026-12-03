import Responsibility.Results.ClaimsHookQ
import Responsibility.Results.Family
import Responsibility.Results.Variant_odrspuw
import Responsibility.Results.AtomMax

/-!
# The hook tree: values of `{j}` for the other functions (X6, X7, M9)

`paper_v2/CLAIMS.md` §11.  `paper_v2/sec5_observed_choice.tex` and
`paper_v2/CONTINGENT_RESPONDER.md` (§1, table) state the values of `j` at the eight outcomes
`v1 … v8` of the hook tree with the board (`TB q`) and without it (`TN q`) for the functions
compared.  Kernel computations at `q = 1/4` and `q = 1` for every function that has a Lean
definition; the transfer to every `q ∈ (0, 1]` for odrsuw's closures is below
(`Results/Claims12HookQ.lean`).  The outcome `v_k` is the outcome `k`; `oval tab x` reads the
table at the outcome of `x`.

| function | board (`v1 … v8`) | no board |
|---|---|---|
| odquws (3), odqsuw (5), odrsuw (6), odrspuw (6h), odrsuw.g (7), odrsuw.i (8), odrsuw.t (7a) | `0 0 1 1 1 1 1 1` | `0 0 0 0 0 1 1 1` |
| quwods (2), lbods (1), strict causation (0) | `0 …  0` | `0 … 0` |
| odquwns (4), odrsuw.c (6n), odrsuw.gc (7n), odrsuw.tc (7a corrected) | `0 … 0` | `0 0 0 0 0 1 1 1` |

These are the prototype's values (`prototype/hook_tree.py`).  eodpsuw, eodpsuw.t equal odrsuw,
odrsuw.t on these trees (`eodpsuw_eq_B`, `eodpsuw_t_eq_B`).  Not covered: odrsuw.iz (no Lean function),
odrsuw.h, odrspuw.h and odrsuw.hc (orbit maxima; no value of them is computed in Lean).
-/

namespace Responsibility.Examples.Hook

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the value of a table at the outcome of a path (`0` at other positions) -/
def oval {S : Sig} {t : GTree S (Fin 9) K} (tab : Fin 9 → K) (x : Path t) : K := x.outcome?.elim 0 tab

/-- staying is charged with the board -/
def tab_mainB : Fin 9 → K := ![0, 0, 0, 1, 1, 1, 1, 1, 1]
/-- only exploiting is charged without the board -/
def tab_mainN : Fin 9 → K := ![0, 0, 0, 0, 0, 0, 1, 1, 1]
def tab_zero : Fin 9 → K := fun _ => 0

theorem clbodm_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem clbodm_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem clbodm_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgB agB (TB 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem clbodm_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgN agN (TN 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgB agB (TB 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgN agN (TN 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem quwods_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem quwods_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem quwods_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem quwods_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odquws_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odquws_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odquws_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odquws_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odquwns_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odquwns_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odquwns_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odquwns_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgB agB (TB 1) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB 1) ε Gj x = oval tab_mainB x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgB agB (TB 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgB agB (TB (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgB agB (TB 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_jB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgB agB (TB (1/4)) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_jN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgN agN (TN (1/4)) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_jB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgB agB (TB 1) ε Gj x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_jN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgN agN (TN 1) ε Gj x = oval tab_mainN x := Path.forall_of_all (by decide +kernel)

end Responsibility.Examples.Hook
