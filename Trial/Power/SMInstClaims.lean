import SafeAgents.Power.Axioms.SMSplitExposure
import SafeAgents.Power.Axioms.SMInstTBend
import SafeAgents.Power.Axioms.UncondQ1

/-!
# Trial: the claims of the level T under the instant reading (wave 11), disproved

`notes/phase-a-g-semimarkov.md`, Section 3.6 (step Y11). The two claims here are false, with the
disproofs beside them; the settled claims of the same step are in the library, in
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
  reading with the end weights `1/(1 − γ)` and 1, are false (`not_SMFirstTheoremTInst`,
  `not_SMFirstTheoremTInstEnd`): only plays of the duration 0 have an instant path, and there the
  axioms leave T free where P is negative (`SafeAgents/Power/Axioms/SMInstTBend.lean`).
-/

namespace SafeAgents

open Set

/-- **The first theorem of the level T under the instant reading, end weight `1/(1 − γ)`**
(`notes/phase-a-g-semimarkov.md`, Section 3.6; ruling 112). **Status**: [disproved]
(`not_SMFirstTheoremTInst`). Under these axioms every play with an instant path has the duration
0 (`smInstZero_of_axioms`), and both forms say `T = κ P(end state)` there
(`smTPInstForms_iff`); the axioms on T do not force that where P is negative.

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

/-- **`SMFirstTheoremTInst` is false** [proved]: the objects of
`SMInstT.exists_axiomsTInst_not_linear` meet its hypotheses, and T is not `κ P(end state)` on the
plays of the duration 0, as both forms require (`smTPInstForms_iff`).

It has no parameters; the result is `¬ SMFirstTheoremTInst`. -/
theorem not_SMFirstTheoremTInst : ¬ SMFirstTheoremTInst := by
  intro H
  obtain ⟨C, I, P, T, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t2, t3,
    t5, t6, t7, t8, -, hZ, hn⟩ := SMInstT.exists_axiomsTInst_not_linear
  have h := (H quasiArithRepSeq_holds quasiArithRepLottery_holds additiveOuter_holds C I P T c1 c2
    c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6 t7 t8).1
  exact h.elim (fun h => hn ((smTPInstForms_iff hZ).1.1 h))
    fun h => hn ((smTPInstForms_iff hZ).2.1.1 h)

/-- **The first theorem of the level T under the instant reading, end weight 1** (the variant
of `SMFirstTheoremTInst` with `instEndSum`). **Status**: [disproved]
(`not_SMFirstTheoremTInstEnd`), for the reason of `SMFirstTheoremTInst`.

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

/-- **`SMFirstTheoremTInstEnd` is false** [proved], by the objects that disprove
`SMFirstTheoremTInst`.

It has no parameters; the result is `¬ SMFirstTheoremTInstEnd`. -/
theorem not_SMFirstTheoremTInstEnd : ¬ SMFirstTheoremTInstEnd := by
  intro H
  obtain ⟨C, I, P, T, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t2, t3,
    t5, t6, t7, t8, -, hZ, hn⟩ := SMInstT.exists_axiomsTInst_not_linear
  have h := (H quasiArithRepSeq_holds quasiArithRepLottery_holds additiveOuter_holds C I P T c1 c2
    c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6 t7 t8).1
  exact h.elim (fun h => hn ((smTPInstForms_iff hZ).2.2.1.1 h))
    fun h => hn ((smTPInstForms_iff hZ).2.2.2.1 h)

end SafeAgents
