import SafeAgents.Power.Axioms.FirstPRound

/-!
# First theorems of the level P on the Round domain, many humans: the open claims (step X6)

The candidate claims of step X6 of `notes/phase-a-ptl-findings.md` (Section 6.2, many humans),
stated, not proved [open]; they move to `SafeAgents/Power/Axioms/FirstPRound.lean` once proved.
Their necessity and the independence of the axioms of the sum form are proved there.
-/

namespace SafeAgents

/-! ### The claims -/

section Claims

/-- **Candidate first theorem of the level P, sum form** (`notes/phase-a-ptl-findings.md`,
Section 6.2, many humans): the hypotheses of `FirstTheoremPOne`, with (P3a), (P4a) and (P5-SC),
give `PPLogSumForm`.

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`) are arguments (rule 8a); for every capability object `C`, individual power
object `I` and aggregate `P` on the Round domain `roundDomain ℝ`, the hypotheses are those of
`FirstTheoremIPRound` ((C1a)–(C6a), (I1a)–(I4a)), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a)
and (P5-SC).

The result is that proposition: under them, `P` has `PPLogSumForm` on the Round domain. -/
def FirstTheoremPRoundSum : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP3a I P (roundDomain ℝ) →
    AxiomP4a I P (roundDomain ℝ) → AxiomP5SC P (roundDomain ℝ) →
    PPLogSumForm I P (roundDomain ℝ)

/-- **Candidate first theorem of the level P, mean form** (`notes/phase-a-ptl-findings.md`,
Section 6.2, many humans): the hypotheses of `FirstTheoremPOne`, with (P1b), (P3a), (P5-S), and
(P6a) or (P7a), give `PPLogMeanForm`.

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

end Claims

end SafeAgents
