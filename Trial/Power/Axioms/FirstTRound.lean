import SafeAgents.Power.Axioms.FirstT
import Trial.Power.Axioms.SumForm

/-!
# The first theorem of the level T on the Round domain: the claim of step X8

The candidate claim `FirstTheoremTRound` of step X8 of `notes/phase-a-ptl-findings.md` (Section
6.3), stated; it is false as stated (ruling 108): `not_firstTheoremTRound` [proved] refutes it,
under the named hypotheses Q1 and Q3, with the EMPO paper's capability `paperC (1/2)`, the sum
form `ldSumIP (paperC (1/2)) id`, the log-sum aggregate `logSumPP I 1 1` and the counter-model
`firstTCounterTP I` of `SafeAgents/Power/Axioms/FirstT.lean` (`firstTRound_counter`).  Beside it
(ruling 112), the repaired claim `FirstTheoremTRoundSC`, with the candidate axiom (T8-SC)
(`AxiomT8SC`) added to the hypotheses, is stated, not proved [open]; the counter-model fails
(T8-SC) (`firstTCounter_not_T8SC`).

The trial imports `Trial.Power.Axioms.SumForm` (for `ldSumIP` and `paperC`); it has no `sorry`.
-/

namespace SafeAgents

/-! ### The claim -/

section Claims

/-- **Candidate first theorem of the level T** (`notes/phase-a-ptl-findings.md`, Section 6.3):
the hypotheses of `FirstTheoremPRoundSum` for the capability, individual power and present
aggregate power, with (T1a), (T2a), (T3a), (T5b), (T6), (T7d) and (T8-S) for
trajectory-specific power, give the second or the third form of Proposition 5, and the third
under (T4a).  **Status**: false as stated (ruling 108), `not_firstTheoremTRound`.

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`) are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P` and trajectory-specific power `T` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremPRoundSum` ((C1a)–(C6a), (I1a)–(I4a), (I7-S), (P1a),
(P2a), (P8-S), (P3a), (P4a) and (P5-SC)), and (T1a), (T2a), (T3a), (T5b), (T6), (T7d) and
(T8-S) for `T`.

The result is that proposition: under them, `T` has `TPSecondForm` or `TPThirdForm` on the Round
domain, and `TPThirdForm` if (T4a) holds as well. -/
def FirstTheoremTRound : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP3a I P (roundDomain ℝ) →
    AxiomP4a I P (roundDomain ℝ) → AxiomP5SC P (roundDomain ℝ) →
    AxiomT1a P T (roundDomain ℝ) → AxiomT2a P T (roundDomain ℝ) →
    AxiomT3a P T (roundDomain ℝ) → AxiomT5b P T (roundDomain ℝ) →
    AxiomT6 P T (roundDomain ℝ) → AxiomT7d P T (roundDomain ℝ) → AxiomT8S T (roundDomain ℝ) →
    (TPSecondForm P T (roundDomain ℝ) ∨ TPThirdForm P T (roundDomain ℝ)) ∧
      (AxiomT4a P T (roundDomain ℝ) → TPThirdForm P T (roundDomain ℝ))

/-- **Repaired candidate first theorem of the level T** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.3): `FirstTheoremTRound` with the candidate axiom
(T8-SC) (`AxiomT8SC`, composition with a static component for several humans, cardinal, as
(P5-SC)) added to the hypotheses on `T`.  [open]

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`) are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P` and trajectory-specific power `T` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound` and (T8-SC) for `T`.

The result is that proposition: under them, `T` has `TPSecondForm` or `TPThirdForm` on the Round
domain, and `TPThirdForm` if (T4a) holds as well. -/
def FirstTheoremTRoundSC : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP3a I P (roundDomain ℝ) →
    AxiomP4a I P (roundDomain ℝ) → AxiomP5SC P (roundDomain ℝ) →
    AxiomT1a P T (roundDomain ℝ) → AxiomT2a P T (roundDomain ℝ) →
    AxiomT3a P T (roundDomain ℝ) → AxiomT5b P T (roundDomain ℝ) →
    AxiomT6 P T (roundDomain ℝ) → AxiomT7d P T (roundDomain ℝ) → AxiomT8S T (roundDomain ℝ) →
    AxiomT8SC T (roundDomain ℝ) →
    (TPSecondForm P T (roundDomain ℝ) ∨ TPThirdForm P T (roundDomain ℝ)) ∧
      (AxiomT4a P T (roundDomain ℝ) → TPThirdForm P T (roundDomain ℝ))

end Claims

/-! ### The claim is false as stated -/

section Disproof

/-- **`FirstTheoremTRound` is false** (ruling 108; `notes/phase-a-ptl-findings.md`, Section 6.3)
[proved]: under Q1 and Q3, the EMPO paper's capability `paperC (1/2)` (`PaperCSatisfies`), the
sum form `I = ldSumIP (paperC (1/2)) id` (`ldSumIP_axiomI1aI4a`, `ldSumIP_axiomI7S`), the
log-sum aggregate `logSumPP I 1 1` (`firstPRoundSum_necessity`, with `IPLogForm` from
`firstTheoremIPRound`) and the counter-model `firstTCounterTP I` meet all the hypotheses, and
`T` has neither the second nor the third form (`firstTRound_counter`).

* `hQ1`: the named hypothesis Q1 (`QuasiArithRepSeq`)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)

The result is `¬ FirstTheoremTRound`. -/
theorem not_firstTheoremTRound (hQ1 : QuasiArithRepSeq) (hAO : AdditiveOuter) :
    ¬ FirstTheoremTRound := by
  intro hF
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    PaperCSatisfies (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨i1, i2, i3, i4⟩ := ldSumIP_axiomI1aI4a (φ := id) h2 h3 h4 h5 continuousOn_id
    (strictMono_id.strictMonoOn _) rfl
  have i7 : AxiomI7S (ldSumIP (paperC (1 / 2)) id) (roundDomain ℝ) :=
    ldSumIP_axiomI7S h2 h3 h4 h5 (strictMono_id.strictMonoOn _) rfl rfl
  have hlog := (firstTheoremIPRound hQ1 hAO _ _ h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7).1
  obtain ⟨p1, p2, p8, p3, p4, p5, -⟩ :=
    firstPRoundSum_necessity (κ := 1) (ξ := 1) h1 h2 h3 hlog i1 i7 one_pos one_pos
  obtain ⟨t1, t2, t3, t5, t6, t7, t8, -, hno⟩ := firstTRound_counter h2 h3 h4 h5 hlog i7
  exact hno (hF hQ1 hAO _ _ _ _ h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5
    t6 t7 t8).1

end Disproof

end SafeAgents
