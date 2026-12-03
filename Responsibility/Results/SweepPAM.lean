import Responsibility.Results.PAM
import Responsibility.Results.Interior
import Responsibility.Results.GapsBPAM

/-!
# Sweep, P2: (PAM) fails for odrsuw.g (7), odrspuw (6h) and the interior 6^o

The prototype marks (PAM) p✓ for these three; it is false.  The witness is variant 1's (PAM)
tree `Examples.PAMfail_lbods` (one agent; an information set straddling a chance node above the
node that loses its safe action), on which odrsuw already fails (`odrsuw_not_PAM`,
`Results/PAMweighted.lean`, `1 → 3/2`).  With one agent the subgroup closure and the interior
are odrsuw, and odrspuw's coherent histories do not help: all three go from `1` to `3/2`
(kernel computations).  The instance un-nests nothing (`condPAMn`), so (PAMn) fails as well
(`RF.PAMn'` is `RF.PAMn`, `Results/PAMnIff.lean`).  odrsuw.i (8) keeps `3/2` on this witness
(its (PAM) stays open).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.PAMfail_lbods

theorem condPAMn' : ∀ pr : Sg.Y × Sg.Y, ag pr.1 = ag pr.2 →
    (pr ∈ T.nestPairs ↔
      ((if pr.1 = 1 then none else some pr.1 : Option Sg.Y),
        (if pr.2 = 1 then none else some pr.2 : Option Sg.Y)) ∈ T'.nestPairs) := by
  decide +kernel

theorem Rb_odrsuw_g_T' : (odrsuw_g (ownerInfos ℚ)).Rb _ ag' T' ε {()} (q.append r) = 3/2 := by decide +kernel
theorem Rb_odrsuw_g_T : (odrsuw_g (ownerInfos ℚ)).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 1 := by
  decide +kernel
theorem Rb_odrspuw_T' : (odrspuw (ownerInfos ℚ)).Rb _ ag' T' ε {()} (q.append r) = 3/2 := by decide +kernel
theorem Rb_odrspuw_T : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 1 := by
  decide +kernel
theorem Rb_odrsuw_o_T' : (odrsuw_o (K := ℚ)).Rb _ ag' T' ε {()} (q.append r) = 3/2 := by decide +kernel
theorem Rb_odrsuw_o_T : (odrsuw_o (K := ℚ)).Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = 1 := by
  decide +kernel

end Examples.PAMfail_lbods

open Examples.PAMfail_lbods in
theorem odrsuw_g_not_PAMn' : ¬ (odrsuw_g (ownerInfos ℚ)).PAMn' := by
  intro hax
  have h1 := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn' r hr
  rw [Rb_odrsuw_g_T', Rb_odrsuw_g_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
theorem odrspuw_not_PAMn' : ¬ (odrspuw (ownerInfos ℚ)).PAMn' := by
  intro hax
  have h1 := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn' r hr
  rw [Rb_odrspuw_T', Rb_odrspuw_T] at h1
  norm_num at h1

open Examples.PAMfail_lbods in
theorem odrsuw_o_not_PAMn' : ¬ (odrsuw_o (K := ℚ)).PAMn' := by
  intro hax
  have h1 := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn' r hr
  rw [Rb_odrsuw_o_T', Rb_odrsuw_o_T] at h1
  norm_num at h1

theorem odrsuw_g_not_PAM : ¬ (odrsuw_g (ownerInfos ℚ)).PAM := fun h => odrsuw_g_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem odrspuw_not_PAM : ¬ (odrspuw (ownerInfos ℚ)).PAM := fun h => odrspuw_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem odrsuw_o_not_PAM : ¬ (odrsuw_o (K := ℚ)).PAM := fun h => odrsuw_o_not_PAMn' (RF.PAMn'_of_PAM _ h)

end Responsibility
