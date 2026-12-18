import SafeAgents.Power.Axioms.SMFirstPOne

/-!
# The claims `SMFirstTheoremPOne` and `SMFirstTheoremPOneC01`, proved

The claim `SMFirstTheoremPOne` of `Trial/Power/SMLevels.lean` and its variant with (C01)
`SMFirstTheoremPOneC01` of `Trial/Power/SMFirstPC01.lean` (ruling 112), moved here with their
statements unchanged, and their proofs `smFirstTheoremPOne` and `smFirstTheoremPOneC01`: the linear
form of the aggregate of one counted human (`SMIPC01.one_linear`,
`SafeAgents/Power/Axioms/SMFirstPOne.lean`), which does not use (C01).
-/

namespace SafeAgents

/-- **One counted human on the SemiMarkov domain** (the restatement of `FirstTheoremPOne`;
`notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: [proved] (`smFirstTheoremPOne`): the
level I has the logarithmic form on the filled profiles without (C01)
(`SMIPC01.logForm_filled`), the gadget realises every real power of one human, and the static
pairs of the gadget with a static situation (`SMIPC01.racePair`) give with (I7-S), (P8-S) and
(P1a) the shift relation; (P2a) and the shift lemma on the whole line (`shift_linear_line`) make
the aggregate linear (`SMIPC01.one_linear`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremIP` and (P1a), (P2a) and (P8-S)
with unit weights.

The result is that proposition: under them, `P = κ I` with `κ > 0` on the realised profiles of
one human. -/
def SMFirstTheoremPOne : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P →
    ∃ κ : ℝ, 0 < κ ∧ ∀ x v : ℝ, SMPPAt I P {x} v → v = κ * x

/-- **`SMFirstTheoremPOne` holds** [proved]: `SMIPC01.one_linear`.

It has no parameters; the result is the claim `SMFirstTheoremPOne`. -/
theorem smFirstTheoremPOne : SMFirstTheoremPOne :=
  fun hQ1 hQL hAO _ _ _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 =>
    SMIPC01.one_linear hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8

/-- **One counted human, with (C01)** (ruling 112, a variant of `SMFirstTheoremPOne`).
**Status**: [proved] (`smFirstTheoremPOneC01`): it adds a hypothesis to `SMFirstTheoremPOne`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPOne` and (C01).

The result is that proposition: under them, `P = κ I` with `κ > 0` on the realised profiles of
one human. -/
def SMFirstTheoremPOneC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P →
    ∃ κ : ℝ, 0 < κ ∧ ∀ x v : ℝ, SMPPAt I P {x} v → v = κ * x

/-- **`SMFirstTheoremPOneC01` holds** [proved]: `smFirstTheoremPOne`, with (C01) unused.

It has no parameters; the result is the claim `SMFirstTheoremPOneC01`. -/
theorem smFirstTheoremPOneC01 : SMFirstTheoremPOneC01 :=
  fun hQ1 hQL hAO C I P h1 h2 h3 h4 h5 _ hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 =>
    smFirstTheoremPOne hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8

end SafeAgents
