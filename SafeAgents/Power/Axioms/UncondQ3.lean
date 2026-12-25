import SafeAgents.Axiomatics.ClassicalProofs
import SafeAgents.Power.Axioms.SMFirstPWScale
import SafeAgents.Power.Axioms.SMIPC01
import SafeAgents.Power.Axioms.FirstPRoundSum

/-!
# Corollaries without the named hypothesis Q3

Q3 (`AdditiveOuter`) is proved (`additiveOuter_holds`, `SafeAgents/Axiomatics/ClassicalProofs`).
Each theorem here is a library theorem applied to that proof, so that the hypothesis `hAO`
disappears; the other named hypotheses (Q1) remain arguments (plan rule 8a).  The original
theorems are unchanged (ruling 112, variant).
-/

namespace SafeAgents

/-- `SMMulti.logMeanForm` without Q3.

* `C`, `I`, `P`: the capability, individual power and aggregate objects (implicit)
* `hQ1`, `hQL`: Q1 for sequences and for lotteries
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t), (C5a), read at the end of the event
* `hI1`, `hI2`, `hI3`, `hI4`, `hI7`: (I1a), (I2a), (I3a), (I4b) and (I7-S)
* `hP1`, `hP2`, `hP8`, `hP1b`, `hP3`, `hP5`: (P1a), (P2a), (P8-S), (P1b), (P3a) and (P5-S)
* `hP67`: (P6a) or (P7a)

The result is `SMPPLogMeanForm I P`. -/
theorem logMeanForm_uncond {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P)
    (hP2 : AxiomP2aSM I P) (hP8 : AxiomP8SSM P) (hP1b : AxiomP1bSM I P) (hP3 : AxiomP3aSM I P)
    (hP5 : AxiomP5SSM P) (hP67 : AxiomP6aSM I P ∨ AxiomP7aSM I P) : SMPPLogMeanForm I P :=
  SMMulti.logMeanForm hQ1 hQL additiveOuter_holds h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
    hP1b hP3 hP5 hP67

/-- `SMLat.logSumForm` without Q3.

* `C`, `I`, `P`: the capability, individual power and aggregate objects (implicit)
* `hQ1`, `hQL`: Q1 for sequences and for lotteries
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t), (C5a), read at the end of the event
* `hI1`, `hI2`, `hI3`, `hI4`, `hI7`: (I1a), (I2a), (I3a), (I4b) and (I7-S)
* `hP1`, `hP2`, `hP8`, `hP3`: (P1a), (P2a), (P8-S) and (P3a)
* `hP4`: (P4a) on the well-formed models
* `hP5`: (P5-SC)

The result is `SMPPLogSumForm I P`. -/
theorem logSumForm_uncond {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P)
    (hP2 : AxiomP2aSM I P) (hP8 : AxiomP8SSM P) (hP3 : AxiomP3aSM I P)
    (hP4 : AxiomP4aSMWF I P) (hP5 : AxiomP5SCSM P) : SMPPLogSumForm I P :=
  SMLat.logSumForm hQ1 hQL additiveOuter_holds h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
    hP3 hP4 hP5

/-- `SMWLat.weightedForm` without Q3.

* `C`, `I`, `P`: the capability, individual power and aggregate objects (implicit)
* `hQ1`, `hQL`: Q1 for sequences and for lotteries
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3t), (C4t), (C5a) at the end of time
* `hI1`, `hI2`, `hI3`, `hI4`, `hI7`: (I1a), (I2a), (I3a), (I4b) and (I7-S)
* `hP1`, `hP2`, `hP8`, `hP3`: (P1a), (P2a), (P8-S) and (P3a)
* `hP4`: (P4a) on the well-formed models
* `hP5`: (P5-SC)
* `hW1`, `hWS`: (P1a) and (Split) for weighted players on `SMWPPAt I P`
* `hWC`, `hWSc`: the continuity in a weight and the scaling of the weights

The result is `SMPPWeightedLogSumForm I P`. -/
theorem weightedForm_uncond {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P)
    (hP2 : AxiomP2aSM I P) (hP8 : AxiomP8SSM P) (hP3 : AxiomP3aSM I P)
    (hP4 : AxiomP4aSMWF I P) (hP5 : AxiomP5SCSM P) (hW1 : Weighted.AxiomP1a (SMWPPAt I P))
    (hWS : Weighted.AxiomSplit (SMWPPAt I P)) (hWC : AxiomPWContSM I P)
    (hWSc : AxiomPWScaleSM I P) : SMPPWeightedLogSumForm I P :=
  SMWLat.weightedForm hQ1 hQL additiveOuter_holds h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2
    hP8 hP3 hP4 hP5 hW1 hWS hWC hWSc

/-- `SMIPC01.separable_of_C01` without Q3.

* `C`, `I`: the capability and individual power objects (implicit)
* `hQ1`, `hQL`: Q1 for sequences and for lotteries
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t), (C5a), read at the end of the event
* `h01`: (C01)
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)

The result is `SMIPSeparable C I`. -/
theorem separable_of_C01_uncond {C : GACObject ℝ} {I : IPObject ℝ}
    (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (h01 : AxiomC01SM C) (hI1 : AxiomI1aSM C I)
    (hI2 : AxiomI2aSM C I) (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) :
    SMIPSeparable C I :=
  SMIPC01.separable_of_C01 hQ1 hQL additiveOuter_holds h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4

/-- `firstTheoremPRoundSum` (Round domain, many humans) without Q3.

* `hQ1`: Q1 for sequences
* `C`, `I`, `P`: the capability, individual power and aggregate objects on the Round domain
* `h1`, `h2`, `h3`, `h4`, `h5`, `h6`: (C1a), (C2a), (C3), (C4a), (C5a), (C6a)
* `i1`, `i2`, `i3`, `i4`, `i7`: (I1a), (I2a), (I3a), (I4a) and (I7-S)
* `hP1`, `hP2`, `hP8`, `hP3`, `hP4`, `hP5`: (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC)

The result is `PPLogSumForm I P (roundDomain ℝ)`. -/
theorem firstTheoremPRoundSum_uncond (hQ1 : QuasiArithRepSeq)
    (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ)
    (h1 : AxiomC1a C (roundDomain ℝ)) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (h6 : AxiomC6a C (roundDomain ℝ))
    (i1 : AxiomI1a C I (roundDomain ℝ)) (i2 : AxiomI2a C I (roundDomain ℝ))
    (i3 : AxiomI3a C I (roundDomain ℝ)) (i4 : AxiomI4a C I (roundDomain ℝ))
    (i7 : AxiomI7S I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hP2 : AxiomP2a I P (roundDomain ℝ)) (hP8 : AxiomP8S P (roundDomain ℝ))
    (hP3 : AxiomP3a I P (roundDomain ℝ)) (hP4 : AxiomP4a I P (roundDomain ℝ))
    (hP5 : AxiomP5SC P (roundDomain ℝ)) : PPLogSumForm I P (roundDomain ℝ) :=
  firstTheoremPRoundSum hQ1 additiveOuter_holds C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 hP1 hP2
    hP8 hP3 hP4 hP5

end SafeAgents
