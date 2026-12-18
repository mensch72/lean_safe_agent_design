import SafeAgents.Power.Axioms.SMFirstPMean

/-!
# The claims `SMFirstTheoremPMean` and `SMFirstTheoremPMeanNonneg`, with (C01), proved

The claims `SMFirstTheoremPMean` and `SMFirstTheoremPMeanNonneg` of `Trial/Power/SMLevels.lean`
and their variants with (C01) `SMFirstTheoremPMeanC01` and `SMFirstTheoremPMeanNonnegC01` of
`Trial/Power/SMFirstPC01.lean` (ruling 112), moved here with their statements unchanged, and their
proofs: the log-mean form of the aggregate of several counted humans (`SMMulti.logMeanForm`,
`SafeAgents/Power/Axioms/SMFirstPMean.lean`), which does not use (C01).  (P7a) with `x₁ ≥ 0`
implies (P7a), so the second claim follows from the first.
-/

namespace SafeAgents

/-- **The log-mean form of the aggregate on the SemiMarkov domain** (the restatement of
`FirstTheoremPRoundMean`, which is false on the Round domain, `not_firstTheoremPRoundMean`;
`notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: [proved] (`smFirstTheoremPMean`, wave
11): every real power is realised, so (P7a) is not idle; the gadget with several humans
(`SMMulti.sit`) realises two profiles of one size at its two roots and, with the static situation
`SMMulti.statN N k`, their shifts by `λ ld k` (`SMMulti.multiPair`), so (P5-S) applies; the Round
lemma `pRound_logMean`, applied to the aggregate shifted into `[0, ∞)`, gives the form
(`pLine_logMean`). A result that differs between the domains (ruling 82 (c)).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPOne`, (P1b), (P3a), (P5-S),
and (P6a) or (P7a), with unit weights.

The result is that proposition: under them, `P` has `SMPPLogMeanForm`. -/
def SMFirstTheoremPMean : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP1bSM I P → AxiomP3aSM I P →
    AxiomP5SSM P → (AxiomP6aSM I P ∨ AxiomP7aSM I P) →
    SMPPLogMeanForm I P

/-- **`SMFirstTheoremPMean` holds** [proved]: `SMMulti.logMeanForm`.

It has no parameters; the result is the claim `SMFirstTheoremPMean`. -/
theorem smFirstTheoremPMean : SMFirstTheoremPMean :=
  fun hQ1 hQL hAO _ _ _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP1b hP3 hP5 hP67 =>
    SMMulti.logMeanForm hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP1b hP3 hP5
      hP67

/-- **The log-mean form with a witness `x₁ ≥ 0` of (P7a), on the SemiMarkov domain** (the
restatement of `FirstTheoremPRoundMeanNonneg`; `notes/phase-a-g-semimarkov.md`, Section 3.4).
**Status**: [proved] (`smFirstTheoremPMeanNonneg`, wave 11): (P7a) with `x₁ ≥ 0` implies (P7a),
so `smFirstTheoremPMean` applies.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPMean` with (P7a) read with
`x₁ ≥ 0` (`AxiomP7aNonnegSM`).

The result is that proposition: under them, `P` has `SMPPLogMeanForm`. -/
def SMFirstTheoremPMeanNonneg : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP1bSM I P → AxiomP3aSM I P →
    AxiomP5SSM P → (AxiomP6aSM I P ∨ AxiomP7aNonnegSM I P) →
    SMPPLogMeanForm I P

/-- **`SMFirstTheoremPMeanNonneg` holds** [proved]: `smFirstTheoremPMean` with
`axiomP7aSM_of_nonneg`.

It has no parameters; the result is the claim `SMFirstTheoremPMeanNonneg`. -/
theorem smFirstTheoremPMeanNonneg : SMFirstTheoremPMeanNonneg :=
  fun hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP1b hP3 hP5 hP67 =>
    smFirstTheoremPMean hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP1b
      hP3 hP5 (hP67.imp_right axiomP7aSM_of_nonneg)

/-- **The log-mean form of the aggregate, with (C01)** (ruling 112, a variant of
`SMFirstTheoremPMean`). **Status**: [proved] (`smFirstTheoremPMeanC01`): it adds a hypothesis to
`SMFirstTheoremPMean`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPMean` and (C01).

The result is that proposition: under them, `P` has `SMPPLogMeanForm`. -/
def SMFirstTheoremPMeanC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP1bSM I P → AxiomP3aSM I P →
    AxiomP5SSM P → (AxiomP6aSM I P ∨ AxiomP7aSM I P) →
    SMPPLogMeanForm I P

/-- **`SMFirstTheoremPMeanC01` holds** [proved]: `smFirstTheoremPMean`, with (C01) unused.

It has no parameters; the result is the claim `SMFirstTheoremPMeanC01`. -/
theorem smFirstTheoremPMeanC01 : SMFirstTheoremPMeanC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67 =>
    smFirstTheoremPMean q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67

/-- **The log-mean form with a witness `x₁ ≥ 0` of (P7a), with (C01)** (ruling 112, a variant of
`SMFirstTheoremPMeanNonneg`). **Status**: [proved] (`smFirstTheoremPMeanNonnegC01`): it adds a
hypothesis to `SMFirstTheoremPMeanNonneg`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPMeanNonneg` and (C01).

The result is that proposition: under them, `P` has `SMPPLogMeanForm`. -/
def SMFirstTheoremPMeanNonnegC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP1bSM I P → AxiomP3aSM I P →
    AxiomP5SSM P → (AxiomP6aSM I P ∨ AxiomP7aNonnegSM I P) →
    SMPPLogMeanForm I P

/-- **`SMFirstTheoremPMeanNonnegC01` holds** [proved]: `smFirstTheoremPMeanNonneg`, with (C01)
unused.

It has no parameters; the result is the claim `SMFirstTheoremPMeanNonnegC01`. -/
theorem smFirstTheoremPMeanNonnegC01 : SMFirstTheoremPMeanNonnegC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67 =>
    smFirstTheoremPMeanNonneg q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5
      p67

end SafeAgents
