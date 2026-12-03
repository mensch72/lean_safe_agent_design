import Responsibility.Results.NURizp_odrsuw
import Responsibility.Results.ICT

/-!
# Sweep: the forward axioms of strict causation

Strict causation (variant 0) has no forward responsibility of its own; Lean's `clbodm` sets it to
`0`.  With this convention (FIU), (FCS) hold trivially and (MBF) holds because backward values
are nonnegative and every node has an outcome below it allowed by any strategy
(`exists_outcome_follows`).  These entries say nothing about forward responsibility beyond the
convention (the README marks them `–`).

(CALb) fails for strict causation (`clbodm_not_CALb`): in Choosing probabilities with harm
probabilities `1/4`, `3/4` (`Examples.ICTfail.T`), the harmful outcome of the riskier action
gets `0` (nothing became certain), while (CALb) requires `3/4 − 1/4 = 1/2`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem clbodm_FIU : (clbodm K).FIU := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem clbodm_FCS : (clbodm K).FCS := fun _ _ _ _ _ _ _ _ => rfl

theorem clbodm_MBF : (clbodm K).MBF := by
  intro I O _ S ag T _ ε _ G p _
  obtain ⟨w, hw, hf⟩ := exists_outcome_follows ag G S.defaultProfile p.subtree
  refine ⟨S.defaultProfile, w, hw, hf, ?_⟩
  show (0 : K) ≤ Rb_clbodm ag G ε T (p.append w)
  unfold Rb_clbodm
  split_ifs <;> norm_num

open Examples.ICTfail in
theorem clbodm_not_CALb : ¬ (clbodm ℚ).CALb := by
  intro hC
  have e := hC Sg Examples.IATfail.ag none (fun a => Option.elim a (.chance (.fin 1) probB innerB) otherA)
    ε {()} wf (Finset.mem_singleton_self _) (fun c z hz => by
      rcases c with _ | c <;> simp [GTree.decLabels, Option.elim, otherA, innerB, Ix.elems] at hz <;>
        obtain ⟨a, ha⟩ := hz <;> fin_cases a <;> simp [GTree.decLabels] at ha)
    none (.cons (.chn 1) .here) rfl
  have h0 : (clbodm ℚ).Rb Sg Examples.IATfail.ag T ε {()} (.cons (.dec none) (.cons (.chn 1) .here)) = 0 := by
    decide +kernel
  have h1 := e.symm.trans h0
  revert h1
  decide +kernel

end Responsibility
