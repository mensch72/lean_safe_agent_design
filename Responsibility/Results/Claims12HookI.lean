import Responsibility.Results.Claims12Hook

/-!
# The hook tree: the engineer's values for the other functions (H9)

`paper_v2/sec1_hook.tex`: eodpsuw.t, "like every function we computed, charges the engineer
with `q` at each outcome after weak, `v2` included".  Kernel computations at `q = 1/4` and
`q = 1`, both trees: true for quwods (2), odquws (3), odquwns (4), odqsuw (5), odrsuw (6),
odrspuw (6h), odrsuw.g (7), odrsuw.i (8), odrsuw.t (7a) and the corrections 6n, 7n, 7a
corrected; **false for strict causation (0) and lbods (1)**, which charge the engineer `0`
everywhere (the text is corrected accordingly).  For every function with (CALb) the value `q`
holds at every `q ∈ [0, 1]` (`calb_i_weak`, `Examples/Hook.lean`).
-/

namespace Responsibility.Examples.Hook

/-- `0` after *strong* (`v1`), `c` after *weak* -/
def tab_w (c : ℚ) : Fin 9 → ℚ := fun o => if o = 0 ∨ o = 1 then 0 else c

theorem clbodm_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgB agB (TB (1/4)) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem clbodm_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgN agN (TN (1/4)) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem clbodm_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgB agB (TB 1) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem clbodm_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (clbodm ℚ).Rb SgN agN (TN 1) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgB agB (TB (1/4)) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgN agN (TN (1/4)) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgB agB (TB 1) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem lbods_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (lbods ℚ).Rb SgN agN (TN 1) ε Gi x = oval tab_zero x := Path.forall_of_all (by decide +kernel)
theorem quwods_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem quwods_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem quwods_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem quwods_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (quwods (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odquws_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odquws_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odquws_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odquws_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odquws (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odquwns_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odquwns_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odquwns_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odquwns_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odquwns (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odqsuw_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odqsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrspuw_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_g_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_g (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_i_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_i ℚ).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_t_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_c_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_c (K := ℚ)).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_gc_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_gc ℚ).Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_iB4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgB agB (TB (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_iN4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgN agN (TN (1/4)) ε Gi x = oval (tab_w (1/4)) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_iB1 : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgB agB (TB 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)
theorem odrsuw_tc_iN1 : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).nurCorrect.Rb SgN agN (TN 1) ε Gi x = oval (tab_w 1) x := Path.forall_of_all (by decide +kernel)

/-- strict causation and lbods charge the engineer nothing at `v3` (weak, nothing happened),
while odrsuw charges `1/4` (at `q = 1/4`), over every ordered field (cast from the kernel
computations over `ℚ` along `shBX`) -/
theorem engineer_v3_exceptions {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (clbodm K).Rb SgB agB (TBK (1/4)) ε Gi (v3K _) = 0 ∧
    (lbods K).Rb SgB agB (TBK (1/4)) ε Gi (v3K _) = 0 ∧
      (odrsuw (ownerInfos K)).Rb SgB agB (TBK (1/4)) ε Gi (v3K _) = 1/4 := by
  have tr : (shBX (1/4) (1/4 : K)).transport (v3K (1/4)) = v3K (1/4) := rfl
  have e0 := castB (clbodm_isCast (Rat.castHom K) castQ_strictMono) Gi (1/4) (1/4 : K) quarter_eq (v3K (1/4))
  have e1 := castB (lbods_isCast (Rat.castHom K) castQ_strictMono) Gi (1/4) (1/4 : K) quarter_eq (v3K (1/4))
  have e6 := castB (odrsuw_isCast (Rat.castHom K) castQ_strictMono) Gi (1/4) (1/4 : K) quarter_eq (v3K (1/4))
  rw [tr] at e0 e1 e6
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, show (clbodm ℚ).Rb SgB agB (TB (1/4)) ε Gi (v3 _) = 0 from clbodm_iB4 _ rfl]; simp
  · rw [e1, show (lbods ℚ).Rb SgB agB (TB (1/4)) ε Gi (v3 _) = 0 from lbods_iB4 _ rfl]; simp
  · rw [e6, show (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gi (v3 _) = 1/4 from odrsuw_iB4 _ rfl]
    push_cast; ring

end Responsibility.Examples.Hook
