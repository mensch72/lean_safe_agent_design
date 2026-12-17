import Trial.Power.Axioms.FirstPRound
import Trial.Power.Axioms.Findings

/-!
# The claim `FirstTheoremPRoundMean` refuted with the EMPO paper's objects (step X6)

Step X6 of `notes/phase-a-ptl-findings.md` (Section 6.2, the mean form):
`not_firstTheoremPRoundMean` refutes `FirstTheoremPRoundMean` (in
`Trial/Power/Axioms/FirstPRound.lean`) under Q1 and Q3, by `not_firstTheoremPRoundMean_of` with
the EMPO paper's capability `paperC (1/2)` and individual power `paperIP (1/2) 2`, which meet the
hypotheses on `C` and `I` (`PaperCSatisfies`, `PaperISatisfies`, `PaperICorrected`). The file
has no `sorry`; it imports `Trial/Power/Axioms/Findings.lean` for the paper's objects, and so is
not in the audit.
-/

namespace SafeAgents

/-- **`FirstTheoremPRoundMean` is false** under Q1 and Q3: the EMPO paper's capability
`paperC (1 / 2)` and individual power `paperIP (1 / 2) 2` meet (C1a)–(C6a), (I1a)–(I4a) and
(I7-S) (`PaperCSatisfies`, `PaperISatisfies`, `PaperICorrected`), so
`not_firstTheoremPRoundMean_of` applies: the arithmetic mean `pRoundMeanPP` is a counter-model.

* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hAO`: Q3 (`AdditiveOuter`)

The result is `¬ FirstTheoremPRoundMean`. -/
theorem not_firstTheoremPRoundMean (hQ1 : QuasiArithRepSeq) (hAO : AdditiveOuter) :
    ¬ FirstTheoremPRoundMean := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := PaperCSatisfies (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨i1, i2, i3, i4, -⟩ := PaperISatisfies (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨i7, -, -⟩ := PaperICorrected (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)
  exact not_firstTheoremPRoundMean_of hQ1 hAO
    ⟨_, _, h1, h2, h3, h4, h5, h6, i1, i2, i3, i4, i7⟩

end SafeAgents
