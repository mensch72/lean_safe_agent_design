import Responsibility.Results.CalbSeq
import Responsibility.Results.Atom_odrspuw

/-!
# The repeated risk at `p = 1/3` for the functions of `paper_v2/CALB_SEQ.md` (M2)

`CALB_SEQ.md` (table "The example"): at "risk, harm" (`h1`), "risk, lucky, safe" (`s2`) and
"risk, lucky, risk, harm" (`h2`) lbods, quwods, odquws, odquwns, odrsuw, odrsuw.g, odrsuw.t,
odrspuw, odrspuw.t give `1/3, 1/3, 2/3`, and odrsuw.i gives `5/9, 5/9, 2/3`.  Kernel
computations of all of them (`odrsuw_i` at `h1` was already `odrsuw_i_not_SEQ`).  odrsuw.h (variant 10,
an orbit maximum) is not computed in Lean.
-/

namespace Responsibility.Examples.TwoStage

theorem lbods_twoStage_third : (lbods ℚ).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (lbods ℚ).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (lbods ℚ).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem quwods_twoStage_third : (quwods (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (quwods (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (quwods (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odquws_twoStage_third : (odquws (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (odquws (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (odquws (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odquwns_twoStage_third : (odquwns (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (odquwns (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (odquwns (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odrsuw_twoStage_third : (odrsuw (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (odrsuw (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (odrsuw (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odrspuw_twoStage_third : (odrspuw (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (odrspuw (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (odrspuw (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odrsuw_g_twoStage_third : (odrsuw_g (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (odrsuw_g (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (odrsuw_g (ownerInfos ℚ)).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odrsuw_t_twoStage_third : (odrsuw_t ℚ).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (odrsuw_t ℚ).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (odrsuw_t ℚ).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odrspuw_t_twoStage_third : (odrspuw_t ℚ).Rb Sg ag (T (1/3)) ε G (h1 _) = 1/3 ∧
    (odrspuw_t ℚ).Rb Sg ag (T (1/3)) ε G (s2 _) = 1/3 ∧ (odrspuw_t ℚ).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem odrsuw_i_twoStage_third : (odrsuw_i ℚ).Rb Sg ag (T (1/3)) ε G (h1 _) = 5/9 ∧
    (odrsuw_i ℚ).Rb Sg ag (T (1/3)) ε G (s2 _) = 5/9 ∧ (odrsuw_i ℚ).Rb Sg ag (T (1/3)) ε G (h2 _) = 2/3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Responsibility.Examples.TwoStage
