import SafeAgents.Power.Axioms.FirstIP
import SafeAgents.Power.Axioms.FirstTheorems
import SafeAgents.Axiomatics.ClassicalProofsScale
import Trial.Power.Axioms.Paper

/-!
# Trial: Three statements of the EMPO paper's Proposition 2 on individual power

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Axiomatics/Classical.lean` and
`SafeAgents/Power/Axioms/FirstTheorems.lean`. What stays here: three claims (`def … : Prop`), all
of them settled since: `not_firstTheoremIP`, `not_firstTheoremIP4S`, `firstTheoremIP34E`.
`InvariantGeneratorScale` (stronger than its sources, so never a named
hypothesis, plan rule 8a) is proved and moved to
`SafeAgents/Axiomatics/ClassicalProofsScale.lean` (`invariantGeneratorScale_holds`, 24 December
2026). Added on 15 December 2026, for review (rule 37): the statements
of rulings 97 and 98, `FirstTheoremIP7S` and `FirstTheoremIP4SRound`, with the two definitions
the second needs, `RealisedCap` and `IPLogFormConvexRealised`.

Everything here is a `def … : Prop`, a statement; the theorems about it are in other files.

* **Named hypotheses** (plan rule 8a), with Mathlib's types only: `QuasiArithRepSeq` and
  `QuasiArithRepLottery` (Q1), `InvariantGeneratorScale` and `InvariantGeneratorShift` (Q2),
  `AdditiveOuter` (Q3).  They are written from the standard statements and from the form in
  which the EMPO paper uses them.  They were checked against their sources on 14 December 2026
  (plan task 2.1 (e)): all five are true, and all five are now proved in Lean
  (`SafeAgents/Axiomatics/ClassicalProofs*.lean`); the
  corrections the check proposes (uniqueness in Q1,
  no `OrdConnected`, restricted forms that the Round domain delivers) are for Phase A.
* **Forms**: `GACForm` (Proposition 1 of the EMPO paper), `IPSeparable`, `IPConvex`, `IPPower`,
  `IPPaperForm` (the four claims of its Proposition 2), and `IPLogForm`, `IPLogFormConvex` (the
  family that the composition with a static component leaves).
* **Statements of first theorems**: `FirstTheoremIP`, Proposition 2 of the EMPO paper, with the
  readings named in its doc comment; Proposition 1, `FirstTheoremGAC`, is proved and has moved to
  the library (`SafeAgents/Power/Axioms/FirstGAC.lean`, step T1).  The paper's claims are
  stated, not endorsed: `notes/phase-a-gac-ip.md` (Sections 4 to 7) and `Findings.lean` state
  which parts fail on the Round domain.
* **Corrected statements of Proposition 2** (the user's review of 13 December 2026: kept beside
  the original, with other axioms where the original does not hold or holds emptily):
  `FirstTheoremIP4S` (part 4 with (I7-S)), `FirstTheoremIP34E` (parts 3 and 4 with (I7-S) and
  (I6-E) or (I-RK)); `FirstTheoremIP7S`, the Round candidate for part 1 with (I7-S) (ruling 97),
  and `FirstTheoremIPRound` (ruling 103), proved and moved to the library
  (`SafeAgents/Power/Axioms/FirstIP7S.lean`, steps U12 to U14 of
  `notes/phase-a-ip-findings.md`); `FirstTheoremIP4SRound`, `FirstTheoremIP4S` with the
  conclusion of ruling 98 in its second part, proved and moved to the library with `RealisedCap`
  and `IPLogFormConvexRealised` (`SafeAgents/Power/Axioms/FirstIP.lean`, step T3);
  `FirstTheoremIPZ` and its corrected form
  `FirstTheoremIPZRel`, on the parallel evolution, are in `Trial/Power/Axioms/Parallel.lean`.
-/

namespace SafeAgents

/-! ### The forms of individual power (Proposition 2) -/

/-- **Statement of the necessity theorem at the level I, as the EMPO paper claims it**
(Proposition 2), with the readings (C1a) to (C6a) as in `FirstTheoremGAC` and (I1a), (I2a),
(I3a), (I4a), (I5a), (I6a), (I7), on the Round domain over the real numbers: (I1)–(I4) give
separability, (I5) convexity, (I6) the power form, (I7) the logarithm.  The same claim with other
readings is another statement.

Status (`notes/phase-a-gac-ip.md`, Section 4; `Findings.lean`): false (`not_firstTheoremIP_uncond`,
proved in Lean).  On the Round domain the first three of the four parts fail; the fourth holds
emptily.  The capabilities that occur are `[0, γ_C] ∪ {1}` with `γ_C < 1`,
and for every `C` with (C1a) to (C6a) the lexicographic power `k(m) + S(m) / (1 + S(m))` of the
profile `m` (`k(m)` its number of entries 1, `S(m)` the sum of the squares of its other entries)
satisfies (I1a) to (I6a) and is not separable.  So the first part fails, and with it the second and
the third, whose forms are separable; this finding is `FindingIPLexCounter`
(`Trial/Power/Axioms/Counters.lean`, step T2, proved in Lean).  The third part fails also with
separability: (I6a) asks nothing there (`FindingI6aEmpty`), and a counter-model satisfies (I1a) to
(I6a) without the power form (`FindingIPPowerCounter`).  The hypotheses of the fourth part
contradict each other (`ConflictI7Coverage`), so that part holds emptily.  The Round candidate for
the first part, with (I7-S) added, is `FirstTheoremIP7S` (ruling 97).

The claim has no parameters; inside it, the hypotheses Q1 (`QuasiArithRepSeq`), Q2
(`InvariantGeneratorScale`) and Q3 (`AdditiveOuter`) come first (all are theorems:
`quasiArithRepSeq_holds`, `invariantGeneratorScale_holds`, `additiveOuter_holds`; so the claim is
false outright, `not_firstTheoremIP_uncond`), then the capability `C` (the
level C) and the individual power `I` (the level I) on the Round domain over ℝ, the readings
(C1a), (C2a), (C3), (C4a), (C5a), (C6a) of the level C and the axioms (I1a) to (I4a).  Its
conclusion is nested: `IPSeparable`, and with (I5a) `IPConvex`, and with (I6a) further `IPPower`,
and with (I7) further `IPPaperForm`. -/
def FirstTheoremIP : Prop :=
  QuasiArithRepSeq → InvariantGeneratorScale → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    IPSeparable C I (roundDomain ℝ) ∧
    (AxiomI5a C I (roundDomain ℝ) → IPConvex C I (roundDomain ℝ) ∧
      (AxiomI6a C I (roundDomain ℝ) → IPPower C I (roundDomain ℝ) ∧
        (AxiomI7 I (roundDomain ℝ) → IPPaperForm C I (roundDomain ℝ))))

/-! ### Corrected statements of Proposition 2 -/

/-- **Part 4 of Proposition 2, corrected with (I7-S)**: with the readings of the level C as in
`FirstTheoremIP`, (I1a) to (I4a) and the separable form (the first part), composition with a
static component fixes the outer function: individual power is `λ ld ∑_g φ(C^g)` on the Round
domain over the real numbers, for some `φ` with `φ 0 = 0` and `φ 1 = 1`; with (I5a), `φ` is
strictly convex.  The inner function is left free; the EMPO paper's is `φ x = x^ζ`.

Status [by hand]: at the level C a static component multiplies the profile of every human by
the number `k` of goals that contain its state (with (C2a), (C3) and (C4a), by induction on the
rank), so (I7-S) reads `F(k X) = F(X) + F(k f(1))` on the values `X` of `∑ f` that occur, which
the static components close under multiplication by `k`; the logarithmic equation on these
multipliers (named hypothesis Q3) gives `F = λ ld (· / f(1))`.

Status of the second part (proved in Lean; `notes/phase-a-gac-ip.md`, Section 5.2): false as stated
on the Round domain.  No capability between `γ_C` and 1 occurs, so (I5a) says nothing of `φ` there,
and a counterexample meets every hypothesis (`FindingIP4SConvexCounter`,
`Trial/Power/Axioms/Counters.lean`, step T4).  By ruling 98 this printed conclusion is kept for the
SemiMarkov domain, where it is expected to hold [a sketch] and is not yet stated; on the Round
domain the conclusion of ruling 98 is stated in `FirstTheoremIP4SRound`.

Proved in Lean (`SafeAgents/Power/Axioms/FirstIP.lean`): the first part (step T3,
`ipLogForm_of_separable`), and `FirstTheoremIP4SRound` as `firstTheoremIP4SRound`.

The claim has no parameters; inside it, the named hypothesis Q3 (`AdditiveOuter`) comes first,
then the capability `C` and the individual power `I` on the Round domain over ℝ, the readings
(C1a) to (C6a) of the level C, the axioms (I1a) to (I4a), the separable form (`IPSeparable`) and
(I7-S).  Its conclusion is `IPLogForm`, and with (I5a) `IPLogFormConvex`. -/
def FirstTheoremIP4S : Prop :=
  AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    IPSeparable C I (roundDomain ℝ) → AxiomI7S I (roundDomain ℝ) →
    IPLogForm C I (roundDomain ℝ) ∧
      (AxiomI5a C I (roundDomain ℝ) → IPLogFormConvex C I (roundDomain ℝ))

/-- **Parts 3 and 4 of Proposition 2, corrected with (I7-S) and a delay gadget**: for the EMPO
paper's capability with `γ_h ∈ (0, 1)`, the separable form, (I5a), (I7-S), and the random
version of (I6-E) or (I-RK) give the EMPO paper's formula (2), `λ > 0` and `ζ > 1` left.

Status [proved in Lean, see the end; the remark on the sure version by hand]: a gadget with factor
`c` multiplies the profile at the state after it by `c` and adds entries fixed by the gadget; the
random gadgets realise every factor in `(0, γ_h)`, so the ordering kept by every such factor forces
`f(c x) = c^ζ f(x)` on the capabilities that occur, and (I7-S) fixes the outer function as in
`FirstTheoremIP4S`.  With the sure version of (I6-E) only, a log-periodic family of inner functions
remains, so the statement with `AxiomI6ESure` in place of the disjunction is not expected to hold.
Proved in Lean as `firstTheoremIP34E` (`Trial/Power/Axioms/FirstIP34E.lean`, step T6), without
`InvariantGeneratorScale`.

The claim has no parameters; inside it, the hypotheses Q2 (`InvariantGeneratorScale`) and
Q3 (`AdditiveOuter`) come first (both are theorems: `invariantGeneratorScale_holds`,
`additiveOuter_holds`), then the human's discount factor `γh ∈ (0, 1)` of the paper's
capability `paperC γh` and the individual power `I` on the Round domain over ℝ, the separable
form, (I5a), (I7-S), and the random version of (I6-E) (`AxiomI6ERandom`) or (I-RK) (`AxiomIRK`).
Its conclusion is the paper's formula (2), `IPPaperForm (paperC γh) I`. -/
def FirstTheoremIP34E : Prop :=
  InvariantGeneratorScale → AdditiveOuter →
  ∀ (γh : ℝ) (I : RoundIPObject ℝ), 0 < γh → γh < 1 →
    IPSeparable (paperC γh) I (roundDomain ℝ) → AxiomI5a (paperC γh) I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    (AxiomI6ERandom I (roundDomain ℝ) ∨ AxiomIRK I (roundDomain ℝ)) →
    IPPaperForm (paperC γh) I (roundDomain ℝ)

end SafeAgents
