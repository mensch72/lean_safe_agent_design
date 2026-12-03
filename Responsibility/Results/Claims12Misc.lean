import Responsibility.Results.Printed
import Responsibility.Results.Family
import Responsibility.Results.NoPContAMF
import Responsibility.Results.Table1
import Responsibility.Results.Weighted

/-!
# Round 12 claims: (IZP) for variant 5 (L4)

`PAPER_PLAN.md` §4 item 4: "variants 2–5 … fail (IZP)"; Lean had 2–4.  Variant 5 (odqsuw)
fails the printed (IZP) and the atom-respecting (IZPn) on the witness of `odquws_not_IZP`
(`Examples.Fig9`: the second node of an information set sits in a zero-probability branch;
at the good outcome of the surviving node, odqsuw charges `1` before the removal and `0`
after it).

# Per-scenario comparison (S13)

`snippets/sec2_desiderata.md`: "Comparing within each scenario, rather than assuming the best or
the worst case throughout, yields all the judgements required above, (CFR) and (MFR) among
them, and treating other agents and unknown facts alike gives (IOAci)."  The formal content is
the contrast `scenario_contrast`: lbods (best case throughout) fails (CFR) and (MFR), quwods
(worst case throughout) fails (MFR), eodpsuw.t (per-scenario) has both and (IOAci).  That the
ingredient "gives" the axiom is a statement about the design, not a theorem: lbods, which also
treats agents and facts alike (by the best case), has (IOAci) too (`lbods_IOAci`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.Fig9

theorem Rb_odqsuw_Tz' : (Rb_odqsuw (K := ℚ)) ownerInfo ag {0} ε Tz' qo = 0 := by decide +kernel
theorem Rb_odqsuw_Tz : (Rb_odqsuw (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk qo) = 1 := by decide +kernel

end Examples.Fig9

open Examples.Fig9 in
/-- **variant 5 violates (IZP)** as printed -/
theorem odqsuw_not_IZP : ¬ (odqsuw (ownerInfos ℚ)).IZP := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} trivial qo).1 rfl
  have h1 : Rb_odqsuw ownerInfo ag {0} ε Tz' qo = Rb_odqsuw ownerInfo ag {0} ε Tz (hz.back IZP.bk qo) := this
  rw [Rb_odqsuw_Tz', Rb_odqsuw_Tz] at h1
  norm_num at h1

open Examples.Fig9 in
/-- **… and the atom-respecting (IZPn)** -/
theorem odqsuw_not_IZPn : ¬ (odqsuw (ownerInfos ℚ)).IZPn := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} (by decide +kernel) qo).1 rfl
  have h1 : Rb_odqsuw ownerInfo ag {0} ε Tz' qo = Rb_odqsuw ownerInfo ag {0} ε Tz (hz.back IZP.bk qo) := this
  rw [Rb_odqsuw_Tz', Rb_odqsuw_Tz] at h1
  norm_num at h1

-- `scenario_contrast`: stated over every ordered field in `Results/ClaimsK.lean`

end Responsibility
