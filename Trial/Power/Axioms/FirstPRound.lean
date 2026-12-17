import SafeAgents.Power.Axioms.FirstPRoundSum
import SafeAgents.Power.Axioms.FirstPRoundMean

/-!
# First theorems of the level P on the Round domain, many humans: the false claim (step X6)

The candidate claim of step X6 of `notes/phase-a-ptl-findings.md` (Section 6.2, many humans) on
the mean form, `FirstTheoremPRoundMean`, is false under Q1 and Q3 [disproved in Lean]: (P7a)
holds emptily, and the arithmetic mean meets the other hypotheses (`firstPRoundMean_counter`).
Here `not_firstTheoremPRoundMean_of` refutes it for any `C`, `I` that meet its hypotheses; with
the EMPO paper's capability and individual power for `C` and `I` it is refuted outright in
`Trial/Power/Axioms/FirstPRoundPaper.lean` (`not_firstTheoremPRoundMean`), which this file does
not import, as the paper's objects come with trial files that have `sorry`. The repaired claim
`FirstTheoremPRoundMeanNonneg`, with (P7a) read at realised powers, is proved in
`SafeAgents/Power/Axioms/FirstPRoundMean.lean`. The claim on the sum form,
`FirstTheoremPRoundSum`, is proved and has moved to `SafeAgents/Power/Axioms/FirstPRoundSum.lean`
(`firstTheoremPRoundSum`); the necessity of both forms and the independence of the axioms of the
sum form are in `SafeAgents/Power/Axioms/FirstPRound.lean`.
-/

namespace SafeAgents

/-! ### The claim -/

section Claims

/-- **Candidate first theorem of the level P, mean form** (`notes/phase-a-ptl-findings.md`,
Section 6.2, many humans): the hypotheses of `FirstTheoremPOne`, with (P1b), (P3a), (P5-S), and
(P6a) or (P7a), give `PPLogMeanForm`. Status [false as stated: disproved in Lean under Q1 and
Q3, `not_firstTheoremPRoundMean_of` below and `not_firstTheoremPRoundMean` in
`Trial/Power/Axioms/FirstPRoundPaper.lean`; (P7a) holds emptily, `pRound_axiomP7a`, and the
arithmetic mean is a counter-model, `firstPRoundMean_counter`; the repaired claim
`FirstTheoremPRoundMeanNonneg` is proved in `SafeAgents/Power/Axioms/FirstPRoundMean.lean`].

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`) are arguments (rule 8a); for every capability object `C`, individual power
object `I` and aggregate `P` on the Round domain `roundDomain ℝ`, the hypotheses are those of
`FirstTheoremIPRound` ((C1a)–(C6a), (I1a)–(I4a)), (I7-S), (P1a), (P2a), (P8-S), (P1b), (P3a),
(P5-S), and (P6a) or (P7a).

The result is that proposition: under them, `P` has `PPLogMeanForm` on the Round domain. -/
def FirstTheoremPRoundMean : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP1b I P (roundDomain ℝ) →
    AxiomP3a I P (roundDomain ℝ) → AxiomP5S P (roundDomain ℝ) →
    (AxiomP6a I P (roundDomain ℝ) ∨ AxiomP7a I P (roundDomain ℝ)) →
    PPLogMeanForm I P (roundDomain ℝ)

/-- **`FirstTheoremPRoundMean` is false wherever its hypotheses on `C` and `I` can be met**, under
Q1 and Q3: for such `C` and `I`, `IPLogForm` holds (`firstTheoremIPRound`), and the arithmetic
mean `pRoundMeanPP` meets the hypotheses on the level P, with (P7a) for the disjunction, and
does not have `PPLogMeanForm` (`firstPRoundMean_counter`). The EMPO paper's objects meet them
(`not_firstTheoremPRoundMean` in `Trial/Power/Axioms/FirstPRoundPaper.lean`).

* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hAO`: Q3 (`AdditiveOuter`)
* `hCI`: a capability object `C` and an individual power object `I` on the Round domain that
  meet (C1a)–(C6a), (I1a)–(I4a) and (I7-S)

The result is `¬ FirstTheoremPRoundMean`. -/
theorem not_firstTheoremPRoundMean_of (hQ1 : QuasiArithRepSeq) (hAO : AdditiveOuter)
    (hCI : ∃ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
      AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧
      AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomI1a C I (roundDomain ℝ) ∧ AxiomI2a C I (roundDomain ℝ) ∧
      AxiomI3a C I (roundDomain ℝ) ∧ AxiomI4a C I (roundDomain ℝ) ∧
      AxiomI7S I (roundDomain ℝ)) :
    ¬ FirstTheoremPRoundMean := by
  intro hT
  obtain ⟨C, I, h1, h2, h3, h4, h5, h6, i1, i2, i3, i4, i7⟩ := hCI
  obtain ⟨hlog, -⟩ := firstTheoremIPRound hQ1 hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7
  obtain ⟨p1, p2, p8, p1b, p3, p5, p7, hnot⟩ := firstPRoundMean_counter h2 h3 h4 h5 hlog i7
  exact hnot (hT hQ1 hAO C I _ h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 (Or.inr p7))

end Claims

end SafeAgents
