import SafeAgents.Power.Axioms.SMSplitExposure

/-!
# Trial: the open claims of the level T under the instant reading (wave 11)

`notes/phase-a-g-semimarkov.md`, Section 3.6 (step Y11). The claims here are open; the proved
and the disproved ones of the same step are in the library, in
`SafeAgents/Power/Axioms/SMInstPath.lean` (`SMInstPathStepClaim`, false;
`SMInstPathStepExposed`, proved) and `SafeAgents/Power/Axioms/SMInstForms.lean`
(`SMFirstTheoremTStepEnd`, `SMFirstTheoremTStepZero`, proved).

* `SMInstPathStepEndClaim` and `SMSplitExposure` moved to
  `SafeAgents/Power/Axioms/SMSplitExposure*.lean`: the construction of splits proves exposure,
  and the equivalence `smInstPathStepEndClaim_iff` gives the path claim.
* `SMFirstTheoremTStep`, the first theorem of the level T on step plays with the end weight
  `1/(1 − γ)`, moved with its proof to `SafeAgents/Power/Axioms/SMInstTZero.lean`: it holds, but
  only because under its axioms every step play has the duration 0.
* `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd`, the first theorems under the instant
  reading with the end weights `1/(1 − γ)` and 1, open: the library realises instant paths only
  on plays of the duration 0 (`TimedSit.instPath_of_dur_zero`).
-/

namespace SafeAgents

open Set

/-- **The first theorem of the level T under the instant reading, end weight `1/(1 − γ)`**
(`notes/phase-a-g-semimarkov.md`, Section 3.6; ruling 112). **Status**: [open]. Split exposure
and the end-state path claim are proved in `SafeAgents/Power/Axioms/SMSplitExposure*.lean`; the
remaining issue is deriving the instant forms from the instant readings of (T1) to (T7), not
constructing the splits.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses on `C`, `I` and `P` are
those of `SMFirstTheoremTEv`, and on `T` the instant readings `AxiomT1Inst`, `AxiomT2Inst`,
`AxiomT3Inst`, `AxiomT5Inst`, `AxiomT6Inst`, `AxiomT7Inst` and the composition (T8-S).

The result is that proposition: under them, `T` has `SMTPSecondFormInst` or
`SMTPThirdFormInst`, and `SMTPThirdFormInst` if `AxiomT4aInst` holds as well. -/
def SMFirstTheoremTInst : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1Inst P T → AxiomT2Inst P T → AxiomT3Inst P T → AxiomT5Inst P T → AxiomT6Inst P T →
    AxiomT7Inst P T → AxiomT8SEv T →
    (SMTPSecondFormInst P T ∨ SMTPThirdFormInst P T) ∧
      (AxiomT4aInst P T → SMTPThirdFormInst P T)

/-- **The first theorem of the level T under the instant reading, end weight 1** (the variant
of `SMFirstTheoremTInst` with `instEndSum`). **Status**: [open], for the reason of
`SMFirstTheoremTInst`.

The claim has no parameters. Inside it, the hypotheses are those of `SMFirstTheoremTInst`.

The result is that proposition: under them, `T` has `SMTPSecondFormInstEnd` or
`SMTPThirdFormInstEnd`, and `SMTPThirdFormInstEnd` if `AxiomT4aInst` holds as well. -/
def SMFirstTheoremTInstEnd : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1Inst P T → AxiomT2Inst P T → AxiomT3Inst P T → AxiomT5Inst P T → AxiomT6Inst P T →
    AxiomT7Inst P T → AxiomT8SEv T →
    (SMTPSecondFormInstEnd P T ∨ SMTPThirdFormInstEnd P T) ∧
      (AxiomT4aInst P T → SMTPThirdFormInstEnd P T)

end SafeAgents
