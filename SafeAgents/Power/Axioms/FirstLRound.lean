import SafeAgents.Power.Axioms.FirstTSC
import SafeAgents.Power.Axioms.FirstL
import SafeAgents.Power.Axioms.FirstPRoundSum
import SafeAgents.Power.Axioms.FirstLT

/-!
# The first theorem of the level L on the Round domain: steps X10 and X10T

The claims of step X10 of `notes/phase-a-ptl-findings.md` (Section 6.4), moved here from the
trial (`Trial/Power/Axioms/FirstLRound.lean`) with their statements unchanged, and proved:
`FirstTheoremLRound` (one of the three forms of Proposition 6) and, beside it,
`FirstTheoremLRoundRA` and `FirstTheoremLRoundT4`, with (L-RA), resp. (L-T4), added, concluding
the third form (with `λ > 0` under (L-RA)); and (ruling 112) the claims
`FirstTheoremLRoundSC`, `FirstTheoremLRoundSCRA` and `FirstTheoremLRoundSCT4`, with (T8-SC)
(`AxiomT8SC`) added to the hypotheses on `T`.

All six follow from the repaired first theorem of the level T, `FirstTheoremTRoundSC`, proved in
`SafeAgents/Power/Axioms/FirstTSC.lean` (`firstTheoremTRoundSC`). With (T8-SC):
`firstTheoremIPRound` and `firstTheoremPRoundSum` give the forms of `I` and `P`,
`FirstTheoremTRoundSC` with (T4a) the third form of `T`, and the library theorems `firstL_forms`,
`firstL_forms_RA`, `firstL_forms_T4` of `SafeAgents/Power/Axioms/FirstL.lean` the forms of `L`
(`firstTheoremLRoundSC_of_TRoundSC` and its two variants). Without (T8-SC): the hypotheses on
`L` give (T8-SC) to `T' = K ∘ T`, `K x = Ψ δ_x`, so `FirstTheoremTRoundSC` gives `T'` the third
form, and `firstLT_third` of `SafeAgents/Power/Axioms/FirstLT.lean` brings it back to `T`
(`firstTheoremLRound_of_TRoundSC` and its two variants). `FirstTheoremTRound`, on whose
conclusion the claims first rested, is false as stated (`not_firstTheoremTRound`, in the trial).
-/

namespace SafeAgents

/-! ### The claims -/

section Claims

/-- **Candidate first theorem of the level L** (`notes/phase-a-ptl-findings.md`, Section 6.4): the
hypotheses of `FirstTheoremTRound` with (T4a), and (L1a), (L2a), (L3c), (L4a), (L4-SC) and (L5-S)
for long-term power, give one of the three forms of Proposition 6. **Status**: it follows from
`FirstTheoremTRoundSC` (`firstTheoremLRound_of_TRoundSC`, proved), which is proved
(`firstTheoremTRoundSC`), so the claim is proved (`firstTheoremLRound`); the counter-model of
`not_firstTheoremTRound` does not refute it [by hand].

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`), Q3
(`AdditiveOuter`), Q1 for lotteries (`QuasiArithRepLottery`) and Q2 (`InvariantGeneratorShift`)
are arguments (rule 8a); for every capability object `C`, individual power object `I`, aggregate
`P`, trajectory-specific power `T` and long-term power `L` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound`, (T4a) for `T`, and (L1a), (L2a), (L3c),
(L4a), (L4-SC) and (L5-S) for `L`.

The result is that proposition: under them, `L` has `LPFirstForm`, `LPSecondForm` or
`LPThirdForm` against `T` on the Round domain. -/
def FirstTheoremLRound : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
    (L : RoundLPObject ℝ),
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
    AxiomT4a P T (roundDomain ℝ) →
    AxiomL1a T L (roundDomain ℝ) → AxiomL2a T L (roundDomain ℝ) → AxiomL3c T L (roundDomain ℝ) →
    AxiomL4a T L (roundDomain ℝ) → AxiomL4SC L (roundDomain ℝ) → AxiomL5S L (roundDomain ℝ) →
    LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
      LPThirdForm T L (roundDomain ℝ)

/-- **Candidate first theorem of the level L with (L-RA)** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.4): `FirstTheoremLRound` with (L-RA) (`AxiomLRA`, risk
aversion) added to the hypotheses on `L`, concluding the third form of Proposition 6 with `λ > 0`.
**Status**: it follows from `FirstTheoremTRoundSC` (`firstTheoremLRoundRA_of_TRoundSC`, proved),
which is proved (`firstTheoremTRoundSC`), so the claim is proved (`firstTheoremLRoundRA`).

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`), Q3
(`AdditiveOuter`), Q1 for lotteries (`QuasiArithRepLottery`) and Q2 (`InvariantGeneratorShift`)
are arguments (rule 8a); for every capability object `C`, individual power object `I`, aggregate
`P`, trajectory-specific power `T` and long-term power `L` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound`, (T4a) for `T`, and (L1a), (L2a), (L3c),
(L4a), (L4-SC) and (L5-S) for `L`, and (L-RA).

The result is that proposition: under them, `L` is `−λ ld E 2^(−ρT)` with `λ > 0` and `ρ > 0` on
the realised laws of `T` (`LPOfLaw`). -/
def FirstTheoremLRoundRA : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
    (L : RoundLPObject ℝ),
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
    AxiomT4a P T (roundDomain ℝ) →
    AxiomL1a T L (roundDomain ℝ) → AxiomL2a T L (roundDomain ℝ) → AxiomL3c T L (roundDomain ℝ) →
    AxiomL4a T L (roundDomain ℝ) → AxiomL4SC L (roundDomain ℝ) → AxiomL5S L (roundDomain ℝ) →
    AxiomLRA T L (roundDomain ℝ) →
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-- **Candidate first theorem of the level L with (L-T4)** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.4): `FirstTheoremLRound` with (L-T4) (`AxiomLT4`, the
analogue of (T4a)) added to the hypotheses on `L`, concluding the third form of Proposition 6.
**Status**: it follows from `FirstTheoremTRoundSC` (`firstTheoremLRoundT4_of_TRoundSC`, proved),
which is proved (`firstTheoremTRoundSC`), so the claim is
proved (`firstTheoremLRoundT4`).

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`), Q3
(`AdditiveOuter`), Q1 for lotteries (`QuasiArithRepLottery`) and Q2 (`InvariantGeneratorShift`)
are arguments (rule 8a); for every capability object `C`, individual power object `I`, aggregate
`P`, trajectory-specific power `T` and long-term power `L` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound`, (T4a) for `T`, and (L1a), (L2a), (L3c),
(L4a), (L4-SC) and (L5-S) for `L`, and (L-T4).

The result is that proposition: under them, `L` has `LPThirdForm` against `T` on the Round
domain. -/
def FirstTheoremLRoundT4 : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
    (L : RoundLPObject ℝ),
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
    AxiomT4a P T (roundDomain ℝ) →
    AxiomL1a T L (roundDomain ℝ) → AxiomL2a T L (roundDomain ℝ) → AxiomL3c T L (roundDomain ℝ) →
    AxiomL4a T L (roundDomain ℝ) → AxiomL4SC L (roundDomain ℝ) → AxiomL5S L (roundDomain ℝ) →
    AxiomLT4 T L (roundDomain ℝ) → LPThirdForm T L (roundDomain ℝ)

/-- **Repaired candidate first theorem of the level L** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.4): `FirstTheoremLRound` with the candidate axiom
(T8-SC) (`AxiomT8SC`) added to the hypotheses on `T`, as in `FirstTheoremTRoundSC`.
**Status**: it follows from `FirstTheoremTRoundSC` (`firstTheoremLRoundSC_of_TRoundSC`, proved),
which is proved (`firstTheoremTRoundSC`), so the claim is
proved (`firstTheoremLRoundSC`).

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`), Q3
(`AdditiveOuter`), Q1 for lotteries (`QuasiArithRepLottery`) and Q2 (`InvariantGeneratorShift`)
are arguments (rule 8a); for every capability object `C`, individual power object `I`, aggregate
`P`, trajectory-specific power `T` and long-term power `L` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound` and (T8-SC) (`AxiomT8SC`) and (T4a)
for `T`, and (L1a), (L2a), (L3c), (L4a), (L4-SC) and (L5-S) for `L`.

The result is that proposition: under them, `L` has `LPFirstForm`, `LPSecondForm` or
`LPThirdForm` against `T` on the Round domain. -/
def FirstTheoremLRoundSC : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
    (L : RoundLPObject ℝ),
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
    AxiomT4a P T (roundDomain ℝ) →
    AxiomL1a T L (roundDomain ℝ) → AxiomL2a T L (roundDomain ℝ) → AxiomL3c T L (roundDomain ℝ) →
    AxiomL4a T L (roundDomain ℝ) → AxiomL4SC L (roundDomain ℝ) → AxiomL5S L (roundDomain ℝ) →
    LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
      LPThirdForm T L (roundDomain ℝ)

/-- **Repaired candidate first theorem of the level L with (L-RA)** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.4): `FirstTheoremLRoundRA` with (T8-SC) (`AxiomT8SC`)
added to the hypotheses on `T`. **Status**: it follows from `FirstTheoremTRoundSC`
(`firstTheoremLRoundSCRA_of_TRoundSC`, proved), which is proved (`firstTheoremTRoundSC`), so the
claim is proved (`firstTheoremLRoundSCRA`).

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`), Q3
(`AdditiveOuter`), Q1 for lotteries (`QuasiArithRepLottery`) and Q2 (`InvariantGeneratorShift`)
are arguments (rule 8a); for every capability object `C`, individual power object `I`, aggregate
`P`, trajectory-specific power `T` and long-term power `L` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound` and (T8-SC) (`AxiomT8SC`) and (T4a)
for `T`, and (L1a), (L2a), (L3c), (L4a), (L4-SC) and (L5-S) for `L`, and (L-RA).

The result is that proposition: under them, `L` is `−λ ld E 2^(−ρT)` with `λ > 0` and `ρ > 0` on
the realised laws of `T` (`LPOfLaw`). -/
def FirstTheoremLRoundSCRA : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
    (L : RoundLPObject ℝ),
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
    AxiomT4a P T (roundDomain ℝ) →
    AxiomL1a T L (roundDomain ℝ) → AxiomL2a T L (roundDomain ℝ) → AxiomL3c T L (roundDomain ℝ) →
    AxiomL4a T L (roundDomain ℝ) → AxiomL4SC L (roundDomain ℝ) → AxiomL5S L (roundDomain ℝ) →
    AxiomLRA T L (roundDomain ℝ) →
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-- **Repaired candidate first theorem of the level L with (L-T4)** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.4): `FirstTheoremLRoundT4` with (T8-SC) (`AxiomT8SC`)
added to the hypotheses on `T`. **Status**: it follows from `FirstTheoremTRoundSC`
(`firstTheoremLRoundSCT4_of_TRoundSC`, proved), which is proved (`firstTheoremTRoundSC`), so the
claim is proved (`firstTheoremLRoundSCT4`).

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`), Q3
(`AdditiveOuter`), Q1 for lotteries (`QuasiArithRepLottery`) and Q2 (`InvariantGeneratorShift`)
are arguments (rule 8a); for every capability object `C`, individual power object `I`, aggregate
`P`, trajectory-specific power `T` and long-term power `L` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound` and (T8-SC) (`AxiomT8SC`) and (T4a)
for `T`, and (L1a), (L2a), (L3c), (L4a), (L4-SC) and (L5-S) for `L`, and (L-T4).

The result is that proposition: under them, `L` has `LPThirdForm` against `T` on the Round
domain. -/
def FirstTheoremLRoundSCT4 : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
    (L : RoundLPObject ℝ),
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
    AxiomT4a P T (roundDomain ℝ) →
    AxiomL1a T L (roundDomain ℝ) → AxiomL2a T L (roundDomain ℝ) → AxiomL3c T L (roundDomain ℝ) →
    AxiomL4a T L (roundDomain ℝ) → AxiomL4SC L (roundDomain ℝ) → AxiomL5S L (roundDomain ℝ) →
    AxiomLT4 T L (roundDomain ℝ) → LPThirdForm T L (roundDomain ℝ)

end Claims

/-! ### The repaired claims from the repaired claim of the level T -/

section Compose

/-- **`FirstTheoremLRoundSC` from `FirstTheoremTRoundSC`** (proved): `firstTheoremIPRound` gives
`IPLogForm`, `firstTheoremPRoundSum` gives `PPLogSumForm`, `FirstTheoremTRoundSC` with (T4a)
gives `TPThirdForm`, and `firstL_forms` the forms of `L`.

* `hT`: the repaired claim `FirstTheoremTRoundSC` of the level T

The result is `FirstTheoremLRoundSC`. -/
theorem firstTheoremLRoundSC_of_TRoundSC (hT : FirstTheoremTRoundSC) : FirstTheoremLRoundSC := by
  intro hQ1 hAO hQ hG C I P T L c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6
    t7 t8 t8sc t4 l1 l2 l3 l4 l4sc l5
  exact firstL_forms hQ hG c2 c3 c4 c5
    (firstTheoremIPRound hQ1 hAO C I c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7).1 i7
    (firstTheoremPRoundSum hQ1 hAO C I P c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5)
    ((hT hQ1 hAO C I P T c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6 t7 t8
      t8sc).2 t4) l1 l2 l3 l4 l4sc l5

/-- **`FirstTheoremLRoundSCRA` from `FirstTheoremTRoundSC`** (proved): as
`firstTheoremLRoundSC_of_TRoundSC`, with `firstL_forms_RA` for the form of `L`.

* `hT`: the repaired claim `FirstTheoremTRoundSC` of the level T

The result is `FirstTheoremLRoundSCRA`. -/
theorem firstTheoremLRoundSCRA_of_TRoundSC (hT : FirstTheoremTRoundSC) :
    FirstTheoremLRoundSCRA := by
  intro hQ1 hAO hQ hG C I P T L c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6
    t7 t8 t8sc t4 l1 l2 l3 l4 l4sc l5 lRA
  exact firstL_forms_RA hQ hG c2 c3 c4 c5
    (firstTheoremIPRound hQ1 hAO C I c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7).1 i7
    (firstTheoremPRoundSum hQ1 hAO C I P c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5)
    ((hT hQ1 hAO C I P T c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6 t7 t8
      t8sc).2 t4) l1 l2 l3 l4 l4sc l5 lRA

/-- **`FirstTheoremLRoundSCT4` from `FirstTheoremTRoundSC`** (proved): as
`firstTheoremLRoundSC_of_TRoundSC`, with `firstL_forms_T4` for the form of `L`.

* `hT`: the repaired claim `FirstTheoremTRoundSC` of the level T

The result is `FirstTheoremLRoundSCT4`. -/
theorem firstTheoremLRoundSCT4_of_TRoundSC (hT : FirstTheoremTRoundSC) :
    FirstTheoremLRoundSCT4 := by
  intro hQ1 hAO hQ hG C I P T L c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6
    t7 t8 t8sc t4 l1 l2 l3 l4 l4sc l5 lT4
  exact firstL_forms_T4 hQ hG c2 c3 c4 c5
    (firstTheoremIPRound hQ1 hAO C I c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7).1 i7
    (firstTheoremPRoundSum hQ1 hAO C I P c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5)
    ((hT hQ1 hAO C I P T c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6 t7 t8
      t8sc).2 t4) l1 l2 l3 l4 l4sc l5 lT4

end Compose

/-! ### The claims from the repaired claim of the level T, without (T8-SC) on `T` -/

section ComposeT

/-- **`FirstTheoremLRound` from `FirstTheoremTRoundSC`** (proved): `firstTheoremIPRound` gives
`IPLogForm` and `firstTheoremPRoundSum` gives `PPLogSumForm`; the hypotheses on `T` and `L`
give those of `FirstTheoremTRoundSC` and (T4a) to `T' = firstLTTP T L` (`firstLTTP_axiomT1a` to
`firstLTTP_axiomT8SC`), so `T'` has the third form; `firstLT_third` gives it to `T`, and
`firstL_forms` the forms of `L`.

* `hT`: the repaired claim `FirstTheoremTRoundSC` of the level T

The result is `FirstTheoremLRound`. -/
theorem firstTheoremLRound_of_TRoundSC (hT : FirstTheoremTRoundSC) : FirstTheoremLRound := by
  intro hQ1 hAO hQ hG C I P T L c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6
    t7 t8 t4 l1 l2 l3 l4 l4sc l5
  have hIP := (firstTheoremIPRound hQ1 hAO C I c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7).1
  have hPP := firstTheoremPRoundSum hQ1 hAO C I P c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3
    p4 p5
  have hT' := (hT hQ1 hAO C I P (firstLTTP T L) c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4
    p5 (firstLTTP_axiomT1a t1) (firstLTTP_axiomT2a c2 c3 c4 c5 hIP p1 t1 t2 l1 l2)
    (firstLTTP_axiomT3a c2 c3 c4 c5 hIP p1 t1 t3 l1 l2)
    (firstLTTP_axiomT5b c2 c3 c4 c5 hIP p1 t1 t5 l1 l2)
    (firstLTTP_axiomT6 c2 c3 c4 c5 hIP p1 t1 t6 l1 l2)
    (firstLTTP_axiomT7d c2 c3 c4 c5 hIP p1 t1 t7 l1 l2)
    (firstLTTP_axiomT8S c2 c3 c4 c5 hIP p1 t1 t8 l1 l5)
    (firstLTTP_axiomT8SC c2 c3 c4 c5 hIP p1 p5 t1 l1 l4sc)).2
    (firstLTTP_axiomT4a c2 c3 c4 c5 hIP p1 t1 t4 l1 l2)
  exact firstL_forms hQ hG c2 c3 c4 c5 hIP i7 hPP
    (firstLT_third c2 c3 c4 c5 hIP i7 hPP p1 t1 t2 t8 l1 l2 l4 l4sc hT') l1 l2 l3 l4 l4sc l5

/-- **`FirstTheoremLRoundRA` from `FirstTheoremTRoundSC`** (proved): as
`firstTheoremLRound_of_TRoundSC`, with `firstL_forms_RA` for the form of `L`.

* `hT`: the repaired claim `FirstTheoremTRoundSC` of the level T

The result is `FirstTheoremLRoundRA`. -/
theorem firstTheoremLRoundRA_of_TRoundSC (hT : FirstTheoremTRoundSC) :
    FirstTheoremLRoundRA := by
  intro hQ1 hAO hQ hG C I P T L c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6
    t7 t8 t4 l1 l2 l3 l4 l4sc l5 lRA
  have hIP := (firstTheoremIPRound hQ1 hAO C I c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7).1
  have hPP := firstTheoremPRoundSum hQ1 hAO C I P c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3
    p4 p5
  have hT' := (hT hQ1 hAO C I P (firstLTTP T L) c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4
    p5 (firstLTTP_axiomT1a t1) (firstLTTP_axiomT2a c2 c3 c4 c5 hIP p1 t1 t2 l1 l2)
    (firstLTTP_axiomT3a c2 c3 c4 c5 hIP p1 t1 t3 l1 l2)
    (firstLTTP_axiomT5b c2 c3 c4 c5 hIP p1 t1 t5 l1 l2)
    (firstLTTP_axiomT6 c2 c3 c4 c5 hIP p1 t1 t6 l1 l2)
    (firstLTTP_axiomT7d c2 c3 c4 c5 hIP p1 t1 t7 l1 l2)
    (firstLTTP_axiomT8S c2 c3 c4 c5 hIP p1 t1 t8 l1 l5)
    (firstLTTP_axiomT8SC c2 c3 c4 c5 hIP p1 p5 t1 l1 l4sc)).2
    (firstLTTP_axiomT4a c2 c3 c4 c5 hIP p1 t1 t4 l1 l2)
  exact firstL_forms_RA hQ hG c2 c3 c4 c5 hIP i7 hPP
    (firstLT_third c2 c3 c4 c5 hIP i7 hPP p1 t1 t2 t8 l1 l2 l4 l4sc hT') l1 l2 l3 l4 l4sc l5 lRA

/-- **`FirstTheoremLRoundT4` from `FirstTheoremTRoundSC`** (proved): as
`firstTheoremLRound_of_TRoundSC`, with `firstL_forms_T4` for the form of `L`.

* `hT`: the repaired claim `FirstTheoremTRoundSC` of the level T

The result is `FirstTheoremLRoundT4`. -/
theorem firstTheoremLRoundT4_of_TRoundSC (hT : FirstTheoremTRoundSC) :
    FirstTheoremLRoundT4 := by
  intro hQ1 hAO hQ hG C I P T L c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6
    t7 t8 t4 l1 l2 l3 l4 l4sc l5 lT4
  have hIP := (firstTheoremIPRound hQ1 hAO C I c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7).1
  have hPP := firstTheoremPRoundSum hQ1 hAO C I P c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3
    p4 p5
  have hT' := (hT hQ1 hAO C I P (firstLTTP T L) c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4
    p5 (firstLTTP_axiomT1a t1) (firstLTTP_axiomT2a c2 c3 c4 c5 hIP p1 t1 t2 l1 l2)
    (firstLTTP_axiomT3a c2 c3 c4 c5 hIP p1 t1 t3 l1 l2)
    (firstLTTP_axiomT5b c2 c3 c4 c5 hIP p1 t1 t5 l1 l2)
    (firstLTTP_axiomT6 c2 c3 c4 c5 hIP p1 t1 t6 l1 l2)
    (firstLTTP_axiomT7d c2 c3 c4 c5 hIP p1 t1 t7 l1 l2)
    (firstLTTP_axiomT8S c2 c3 c4 c5 hIP p1 t1 t8 l1 l5)
    (firstLTTP_axiomT8SC c2 c3 c4 c5 hIP p1 p5 t1 l1 l4sc)).2
    (firstLTTP_axiomT4a c2 c3 c4 c5 hIP p1 t1 t4 l1 l2)
  exact firstL_forms_T4 hQ hG c2 c3 c4 c5 hIP i7 hPP
    (firstLT_third c2 c3 c4 c5 hIP i7 hPP p1 t1 t2 t8 l1 l2 l4 l4sc hT') l1 l2 l3 l4 l4sc l5 lT4

end ComposeT

/-! ### The claims, proved -/

section Proved

/-- **`FirstTheoremLRound`, proved**: `firstTheoremLRound_of_TRoundSC` applied to
`firstTheoremTRoundSC`.

The result is `FirstTheoremLRound`. -/
theorem firstTheoremLRound : FirstTheoremLRound :=
  firstTheoremLRound_of_TRoundSC firstTheoremTRoundSC

/-- **`FirstTheoremLRoundRA`, proved**: `firstTheoremLRoundRA_of_TRoundSC` applied to
`firstTheoremTRoundSC`.

The result is `FirstTheoremLRoundRA`. -/
theorem firstTheoremLRoundRA : FirstTheoremLRoundRA :=
  firstTheoremLRoundRA_of_TRoundSC firstTheoremTRoundSC

/-- **`FirstTheoremLRoundT4`, proved**: `firstTheoremLRoundT4_of_TRoundSC` applied to
`firstTheoremTRoundSC`.

The result is `FirstTheoremLRoundT4`. -/
theorem firstTheoremLRoundT4 : FirstTheoremLRoundT4 :=
  firstTheoremLRoundT4_of_TRoundSC firstTheoremTRoundSC

/-- **`FirstTheoremLRoundSC`, proved**: `firstTheoremLRoundSC_of_TRoundSC` applied to
`firstTheoremTRoundSC`.

The result is `FirstTheoremLRoundSC`. -/
theorem firstTheoremLRoundSC : FirstTheoremLRoundSC :=
  firstTheoremLRoundSC_of_TRoundSC firstTheoremTRoundSC

/-- **`FirstTheoremLRoundSCRA`, proved**: `firstTheoremLRoundSCRA_of_TRoundSC` applied to
`firstTheoremTRoundSC`.

The result is `FirstTheoremLRoundSCRA`. -/
theorem firstTheoremLRoundSCRA : FirstTheoremLRoundSCRA :=
  firstTheoremLRoundSCRA_of_TRoundSC firstTheoremTRoundSC

/-- **`FirstTheoremLRoundSCT4`, proved**: `firstTheoremLRoundSCT4_of_TRoundSC` applied to
`firstTheoremTRoundSC`.

The result is `FirstTheoremLRoundSCT4`. -/
theorem firstTheoremLRoundSCT4 : FirstTheoremLRoundSCT4 :=
  firstTheoremLRoundSCT4_of_TRoundSC firstTheoremTRoundSC

end Proved

end SafeAgents
