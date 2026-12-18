import Trial.Power.SMLevels
import SafeAgents.Power.Axioms.SMFirstIP
import SafeAgents.Power.Axioms.SMFirstPOneClaim

/-!
# Trial: the first theorems of the level P on the SemiMarkov domain with (C01) (wave 11)

Step Y7 of `notes/phase-a-g-semimarkov.md`, Section 6: the variants with (C01) (`AxiomC01SM`, the
capability in `[0, 1]` on the whole domain) of `SMFirstTheoremPOne`, `SMFirstTheoremPSum`,
`SMFirstTheoremPMean`, `SMFirstTheoremPMeanNonneg` and `SMFirstTheoremPWeightedScale`
(`Trial/Power/SMLevels.lean`), beside them (ruling 112).  Each follows from its claim
(`smFirstTheoremPOneC01_of` and the like) [proved].

`SMFirstTheoremPOneC01` is proved, with `SMFirstTheoremPOne` (`smFirstTheoremPOneC01`,
`SafeAgents/Power/Axioms/SMFirstPOneClaim.lean`; (C01) is not used).  The others are open, as
the claims.  The leak `SMLeak.leakC`, which refutes the first theorems of the level I, does not
reach these conclusions: they relate the aggregate to the realised individual powers, not to the
capabilities.  The library now has admissible static race products (`SMIPC01.race_staticPair`,
`SMIPC01.racePair`) and, without (C01), the logarithmic form of the level I on the filled
profiles (`SMIPC01.logForm_filled`); the claims with several humans need in addition
realisations of profiles of several humans, and `SMFirstTheoremPSum` and the weighted claim the
bystanders of (P4a).
-/

namespace SafeAgents

/-- **The log-sum form of the aggregate, with (C01)** (ruling 112, a variant of
`SMFirstTheoremPSum`). **Status**: [open]; follows from `SMFirstTheoremPSum`
(`smFirstTheoremPSumC01_of`); a proof needs realisations of several humans and the bystanders
of (P4a).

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

/-- **The log-mean form of the aggregate, with (C01)** (ruling 112, a variant of
`SMFirstTheoremPMean`). **Status**: [open]; follows from `SMFirstTheoremPMean`
(`smFirstTheoremPMeanC01_of`); a proof needs realisations of several humans.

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

/-- **The log-mean form with a witness `x₁ ≥ 0` of (P7a), with (C01)** (ruling 112, a variant of
`SMFirstTheoremPMeanNonneg`). **Status**: [open]; follows from `SMFirstTheoremPMeanNonneg`
(`smFirstTheoremPMeanNonnegC01_of`); a proof needs realisations of several humans.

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

/-- **The weighted log-sum form with the scaling of the weights, with (C01)** (ruling 112, a
variant of `SMFirstTheoremPWeightedScale`). **Status**: [open]; follows from
`SMFirstTheoremPWeightedScale` (`smFirstTheoremPWeightedScaleC01_of`); a proof needs
realisations of several humans and the bystanders of (P4a).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPWeightedScale` and (C01).

The result is that proposition: under them, `P` has `SMPPWeightedLogSumForm`. -/
def SMFirstTheoremPWeightedScaleC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    Weighted.AxiomP1a (SMWPPAt I P) → Weighted.AxiomSplit (SMWPPAt I P) → AxiomPWContSM I P →
    AxiomPWScaleSM I P →
    SMPPWeightedLogSumForm I P

/-- `SMFirstTheoremPOneC01` follows from `SMFirstTheoremPOne` [proved]: it adds a hypothesis.

* `h`: `SMFirstTheoremPOne`

The result is `SMFirstTheoremPOneC01`. -/
theorem smFirstTheoremPOneC01_of (h : SMFirstTheoremPOne) : SMFirstTheoremPOneC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8

/-- `SMFirstTheoremPSumC01` follows from `SMFirstTheoremPSum` [proved]: it adds a hypothesis.

* `h`: `SMFirstTheoremPSum`

The result is `SMFirstTheoremPSumC01`. -/
theorem smFirstTheoremPSumC01_of (h : SMFirstTheoremPSum) : SMFirstTheoremPSumC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5

/-- `SMFirstTheoremPMeanC01` follows from `SMFirstTheoremPMean` [proved]: it adds a hypothesis.

* `h`: `SMFirstTheoremPMean`

The result is `SMFirstTheoremPMeanC01`. -/
theorem smFirstTheoremPMeanC01_of (h : SMFirstTheoremPMean) : SMFirstTheoremPMeanC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67

/-- `SMFirstTheoremPMeanNonnegC01` follows from `SMFirstTheoremPMeanNonneg` [proved]: it adds a
hypothesis.

* `h`: `SMFirstTheoremPMeanNonneg`

The result is `SMFirstTheoremPMeanNonnegC01`. -/
theorem smFirstTheoremPMeanNonnegC01_of (h : SMFirstTheoremPMeanNonneg) :
    SMFirstTheoremPMeanNonnegC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67

/-- `SMFirstTheoremPWeightedScaleC01` follows from `SMFirstTheoremPWeightedScale` [proved]: it
adds a hypothesis.

* `h`: `SMFirstTheoremPWeightedScale`

The result is `SMFirstTheoremPWeightedScaleC01`. -/
theorem smFirstTheoremPWeightedScaleC01_of (h : SMFirstTheoremPWeightedScale) :
    SMFirstTheoremPWeightedScaleC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc wsc =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc wsc

end SafeAgents
