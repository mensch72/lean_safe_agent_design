import SafeAgents.Axiomatics.ClassicalProofs
import SafeAgents.Axiomatics.ClassicalProofsLottery
import SafeAgents.Axiomatics.ClassicalProofsSeq
import SafeAgents.Axiomatics.ClassicalProofsShift
import SafeAgents.Power.Axioms.FirstIP7S
import SafeAgents.Power.Axioms.SMFirstGAC
import SafeAgents.Power.Axioms.SMFirstLEvClaim
import SafeAgents.Power.Axioms.SMFirstPSumClaim
import SafeAgents.Power.Axioms.SMFirstTEvClaim

/-!
# The main theorem of each level without any named hypothesis

All named hypotheses of `SafeAgents/Axiomatics/Classical.lean` are proved: Q1 for sequences and
for lotteries (`quasiArithRepSeq_holds`, `quasiArithRepLottery_holds`), Q2
(`invariantGeneratorShift_holds`) and Q3 (`additiveOuter_holds`). Each theorem here is a claim of
the library applied to those proofs: axioms alone force the form. One theorem per level:

* C: `firstTheoremGAC_uncond` (Round), `smFirstTheoremGACEnd_uncond` (SemiMarkov);
* I: `firstTheoremIPRound_uncond` (Round);
* P: `smFirstTheoremPSum_uncond`; T: `smFirstTheoremTEv_uncond`; L: `smFirstTheoremLEv_uncond`
  (SemiMarkov).

The original theorems keep their arguments (plan rule 8a; ruling 112, variant).
-/

namespace SafeAgents

/-- **Level C, Round domain**: `firstTheoremGAC` without a named hypothesis.

* `C`: the capability, an abstract object

The result: every capability object on the Round domain over ℝ with (C1a), (C2a),
(C3), (C4a), (C5a) and (C6a) has the form `GACForm`. -/
theorem firstTheoremGAC_uncond : ∀ C : RoundGACObject ℝ,
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    GACForm C (roundDomain ℝ) :=
  firstTheoremGAC quasiArithRepLottery_holds

/-- **Level C, SemiMarkov domain**: `smFirstTheoremGACEnd` without a named hypothesis.

* `C`: the capability, an abstract object

The result: every capability object with (C1c), (C2a), (C3-t), (C4-t) and (C5a),
read at the end of the event, has the form `SMGACForm`. -/
theorem smFirstTheoremGACEnd_uncond : ∀ C : GACObject ℝ,
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    SMGACForm C :=
  smFirstTheoremGACEnd quasiArithRepLottery_holds additiveOuter_holds

/-- **Level I, Round domain**: `firstTheoremIPRound` without a named hypothesis.

* `C`: the capability, an abstract object
* `I`: the individual power, an abstract object

The result: for every capability with (C1a) to (C6a) and every individual power
with (I1a) to (I4a) and (I7-S), the individual power has the form `IPLogForm`, and with (I5a) its
inner function is strictly convex on the realised capabilities. -/
theorem firstTheoremIPRound_uncond : ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    IPLogForm C I (roundDomain ℝ) ∧
      (AxiomI5a C I (roundDomain ℝ) → IPLogFormConvexRealised C I (roundDomain ℝ)) :=
  firstTheoremIPRound quasiArithRepSeq_holds additiveOuter_holds

/-- **Level P, SemiMarkov domain**: `smFirstTheoremPSum` without a named hypothesis.

* `C`: the capability, an abstract object
* `I`: the individual power, an abstract object
* `P`: the present aggregate power, an abstract object

The result: for `C`, `I` and `P` with the axioms listed in the statement
(level C: (C1c) to (C5a); level I: (I1a) to (I4b), (I7-S); level P: (P1a), (P2a), (P8-S), (P3a),
(P4a), (P5-SC)), the aggregate has the form `SMPPLogSumForm`. -/
theorem smFirstTheoremPSum_uncond : ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    SMPPLogSumForm I P :=
  smFirstTheoremPSum quasiArithRepSeq_holds quasiArithRepLottery_holds additiveOuter_holds

/-- **Level T, SemiMarkov domain**: `smFirstTheoremTEv` without a named hypothesis.

* `C`: the capability, an abstract object
* `I`: the individual power, an abstract object
* `P`: the present aggregate power, an abstract object
* `T`: the trajectory-specific aggregate power, an abstract object

The result: for `C`, `I`, `P` and `T` with the axioms listed in the statement, the
trajectory-specific aggregate power has the second or the third form, and with (T4a) the third. -/
theorem smFirstTheoremTEv_uncond :
    ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T →
    (SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧ (AxiomT4aEv P T → SMTPThirdFormEv P T) :=
  smFirstTheoremTEv quasiArithRepSeq_holds quasiArithRepLottery_holds additiveOuter_holds

/-- **Level L, SemiMarkov domain**: `smFirstTheoremLEv` without a named hypothesis.

* `C`: the capability, an abstract object
* `I`: the individual power, an abstract object
* `P`: the present aggregate power, an abstract object
* `T`: the trajectory-specific aggregate power, an abstract object
* `L`: the long-term aggregate power, an abstract object

The result: for `C`, `I`, `P`, `T` and `L` with the axioms listed in the statement (the full
chain from the level C to the level L), the long-term aggregate power has the first, the second or
the third form. -/
theorem smFirstTheoremLEv_uncond :
    ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L →
    SMLPFirstFormEv T L ∨ SMLPSecondFormEv T L ∨ SMLPThirdFormEv T L :=
  smFirstTheoremLEv quasiArithRepSeq_holds additiveOuter_holds quasiArithRepLottery_holds
    invariantGeneratorShift_holds

end SafeAgents
