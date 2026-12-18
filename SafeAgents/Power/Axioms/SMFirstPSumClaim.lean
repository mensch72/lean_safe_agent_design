import SafeAgents.Power.Axioms.SMFirstPSumModel
import SafeAgents.Power.Axioms.SMFirstIP

/-!
# The claims `SMFirstTheoremPSum`, `SMFirstTheoremPSumWF` and `SMFirstTheoremPSumC01`, proved

The claim `SMFirstTheoremPSum` of `Trial/Power/SMLevels.lean`, its variant with (P4a) on the
well-formed models `SMFirstTheoremPSumWF` of `Trial/Power/SMFirstPSumWF.lean` and its variant
with (C01) `SMFirstTheoremPSumC01` of `Trial/Power/SMFirstPC01.lean` (ruling 112), moved here with
their statements unchanged, and their proofs: the log-sum form of the aggregate of several counted
humans (`SMLat.logSumForm`, `SafeAgents/Power/Axioms/SMFirstPSumModel.lean`), which reads (P4a) on
the well-formed models only, at the profiles of whole goal counts, and does not use (C01).
(P4a) implies (P4a) on the well-formed models (`axiomP4aSMWF_of_axiomP4aSM`), so the first claim
follows from the second.
-/

namespace SafeAgents

/-- **The log-sum form of the aggregate on the SemiMarkov domain** (the restatement of
`FirstTheoremPRoundSum`; `notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: [proved]
(`smFirstTheoremPSum`, wave 11): (P4a) speaks of the situations of models of the type
`SemiMarkovModel`; the models with one terminal state in every goal (`SMLat.latModel`) realise
the profiles of whole goal counts `{λ ld j}` with a bystander of any power `λ ld k`
(`SMLat.latLimAt`), and that suffices: the Round steps carry with (P4a) at those profiles
(`pLat_formN`, `pLat_descentAt`), and (P5-SC) with the continuity of `P` carries the form from them
to every profile (`pLat_dense`, `pLatLine_logSum`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPOne` and (P3a), (P4a) and
(P5-SC) with unit weights.

The result is that proposition: under them, `P` has `SMPPLogSumForm`. -/
def SMFirstTheoremPSum : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    SMPPLogSumForm I P

/-- **The log-sum form of the aggregate, with (P4a) on well-formed models** (ruling 112, a
variant of `SMFirstTheoremPSum`). **Status**: [proved] (`smFirstTheoremPSumWF`, wave 11):
`SMLat.logSumForm`; the models of the proof are well-formed (`SMLat.latModel_wf`,
`SMLat.latAdd_wf`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPSum` with `AxiomP4aSMWF` in
place of `AxiomP4aSM`.

The result is that proposition: under them, `P` has `SMPPLogSumForm`. -/
def SMFirstTheoremPSumWF : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSMWF I P →
    AxiomP5SCSM P →
    SMPPLogSumForm I P

/-- **`SMFirstTheoremPSumWF` holds** [proved]: `SMLat.logSumForm`.

It has no parameters; the result is the claim `SMFirstTheoremPSumWF`. -/
theorem smFirstTheoremPSumWF : SMFirstTheoremPSumWF :=
  fun hQ1 hQL hAO _ _ _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 =>
    SMLat.logSumForm hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5

/-- **`SMFirstTheoremPSum` holds** [proved]: (P4a) gives (P4a) on the well-formed models
(`axiomP4aSMWF_of_axiomP4aSM`), so `smFirstTheoremPSumWF` applies.

It has no parameters; the result is the claim `SMFirstTheoremPSum`. -/
theorem smFirstTheoremPSum : SMFirstTheoremPSum :=
  fun hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 =>
    smFirstTheoremPSumWF hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3
      (axiomP4aSMWF_of_axiomP4aSM hP4) hP5

/-- **The log-sum form of the aggregate, with (C01)** (ruling 112, a variant of
`SMFirstTheoremPSum`). **Status**: [proved] (`smFirstTheoremPSumC01`, wave 11):
`smFirstTheoremPSum`, with (C01) unused.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPSum` and (C01).

The result is that proposition: under them, `P` has `SMPPLogSumForm`. -/
def SMFirstTheoremPSumC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    SMPPLogSumForm I P

/-- **`SMFirstTheoremPSumC01` holds** [proved]: `smFirstTheoremPSum`, with (C01) unused.

It has no parameters; the result is the claim `SMFirstTheoremPSumC01`. -/
theorem smFirstTheoremPSumC01 : SMFirstTheoremPSumC01 :=
  fun hQ1 hQL hAO C I P h1 h2 h3 h4 h5 _ hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 =>
    smFirstTheoremPSum hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4
      hP5

end SafeAgents
