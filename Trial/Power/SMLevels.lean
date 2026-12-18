import SafeAgents.Axiomatics.Classical
import SafeAgents.Power.Axioms.LevelCEnd
import SafeAgents.Power.Axioms.SMLevelsT
import SafeAgents.Power.Axioms.Weighted

/-!
# Trial: the first theorems of the levels I, P, T and L on the SemiMarkov domain (wave 10)

The restatements of the Round first theorems on the SemiMarkov domain that
`notes/phase-a-g-semimarkov.md`, Sections 3.3 to 3.7, proposes (steps Y5, Y7, Y8; ruling 82 (c):
the Round theorems stand beside them). The readings are in
`SafeAgents/Power/Axioms/SMLevels.lean` and `SafeAgents/Power/Axioms/SMLevelsT.lean`.

Level C enters through the hypotheses of `SMFirstTheoremGACEnd`
(`SafeAgents/Power/Axioms/SMFirstGAC.lean`, proved): (C1c), (C2a), (C3-t) and the readings of (C4-t)
and (C5a) at the end of the event (`AxiomC4tSMEnd`, `AxiomC5aSMEnd`). With the readings `AxiomC4tSM`
and `AxiomC5aSM` no object meets the hypotheses (`smFirstTheoremGAC` holds emptily), so the claims
use the repaired readings, which one object meets together (`exists_axiomsC1cC2aC3tC4tC5aEnd_SM`).
The named hypotheses are Q1 for sequences (`QuasiArithRepSeq`) and for lotteries
(`QuasiArithRepLottery`), Q3 (`AdditiveOuter`) and, at level L, Q2 (`InvariantGeneratorShift`), as
arguments (rule 8a).

## What is here

All claims are open: `SMFirstTheoremIPSep`, `SMFirstTheoremIP`, `SMFirstTheoremPOne`,
`SMFirstTheoremPSum`, `SMFirstTheoremPMean`, `SMFirstTheoremPMeanNonneg`, `SMFirstTheoremPWeighted`
(refuted up to (P4a) for the objects of `SafeAgents/Power/Axioms/SMSuffP.lean`,
`not_smFirstTheoremPWeighted_of_P4a` in `Trial/Power/SMCounter.lean`) with the repair
`SMFirstTheoremPWeightedScale`, `SMFirstTheoremTEvSC`, `SMFirstTheoremTEv` (expected to hold [a
sketch]: unlike on the Round domain, (T8-S) forces a linear outer function, `linear_of_shift_logb`)
and the six `SMFirstTheoremLEv…`. At levels T and L the compositions
(T8-S), (T8-SC), (L4-SC) and (L5-S) are read with a static second component, as on the Round
domain; the note names the race readings `AxiomT8wEv` and `AxiomL5wEv`, which stand beside them.
-/

namespace SafeAgents

/-! ### Level I -/

/-- **The separable form of individual power on the SemiMarkov domain** (the restatement of
`FirstTheoremIP7S` without (I7-S); `notes/phase-a-g-semimarkov.md`, Section 3.3). **Status**: false
under its named hypotheses (`not_smFirstTheoremIPSep`, `Trial/Power/SMFirstIP.lean`, wave 11): the
axioms of the level C bind the capability on the timed part only, so where no time is in the state a
realised profile can leave `[0, 1]` (`SMLeak.leakC`); the repair with (C01) is
`SMFirstTheoremIPSepC01`, proved (`smFirstTheoremIPSepC01`,
`SafeAgents/Power/Axioms/SMIPC01Claim.lean`, wave 11), without (I7-S). The sketch read only the
timed part: the profiles realised with `n` goals fill `[0, 1]^n`, so Q1 for sequences applies at
each size, and (I4b) glues the sizes. On the Round domain the separable form needs (I7-S)
(`FindingIPLexCounter`): a result that differs between the domains.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C` and individual power object `I`
over ℝ, the hypotheses are those of `SMFirstTheoremGACEnd` on `C` and (I1a), (I2a), (I3a) and
(I4b) on the SemiMarkov domain.

The result is that proposition: under them, `I` has the separable form `SMIPSeparable`. -/
def SMFirstTheoremIPSep : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I →
    SMIPSeparable C I

/-- **The first theorem of the level I on the SemiMarkov domain** (the restatement of
`FirstTheoremIPRound`; `notes/phase-a-g-semimarkov.md`, Section 3.3). **Status**: false under its
named hypotheses (`not_smFirstTheoremIP`, `Trial/Power/SMFirstIP.lean`, wave 11), as
`SMFirstTheoremIPSep`; the repair with (C01) is `SMFirstTheoremIPC01` [open; proved with static
multiples as a further hypothesis, `smFirstTheoremIPC01Static`, wave 11]. The sketch read only the
timed part: the steps P6 to P9 of `firstTheoremIP7S` on profiles that need not contain a 1; with
(I5a) the convexity holds on the whole `[0, 1]` (the printed form), not only on the realised
`[0, c]` as on the Round domain (`IPLogFormConvexRealised`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C` and individual power object `I`
over ℝ, the hypotheses are those of `SMFirstTheoremIPSep` and (I7-S) (`AxiomI7SSM`).

The result is that proposition: under them, `I` has `SMIPLogForm`, and `SMIPLogFormConvex` if
(I5a) holds as well. -/
def SMFirstTheoremIP : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    SMIPLogForm C I ∧ (AxiomI5aSM C I → SMIPLogFormConvex C I)

/-! ### Level P -/

/-- **One counted human on the SemiMarkov domain** (the restatement of `FirstTheoremPOne`;
`notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: [open]; expected to hold [a sketch]:
the proof of `firstTheoremPOne` carries, from `SMFirstTheoremIP`.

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

/-- **The log-sum form of the aggregate on the SemiMarkov domain** (the restatement of
`FirstTheoremPRoundSum`; `notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: [open];
expected to hold [a sketch]: `pRound_logSum` and the shift lemma carry, the latter on the whole
line, since under weak coverage the individual powers take every real value.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPOne` and (P3a), (P4a) and
(P5-SC) with unit weights.

The result is that proposition: under them, `P` has `SMPPLogSumForm`. -/
def SMFirstTheoremPSum : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    SMPPLogSumForm I P

/-- **The log-mean form of the aggregate on the SemiMarkov domain** (the restatement of
`FirstTheoremPRoundMean`, which is false on the Round domain, `not_firstTheoremPRoundMean`;
`notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: [open]; expected to hold [a sketch]:
negative powers are realised here, so (P7a) excludes the arithmetic mean, and the proof of
`firstTheoremPRoundMeanNonneg` applies; to check, that the profiles of (P7a) are realised
together. A result that differs between the domains (ruling 82 (c)).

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

/-- **The log-mean form with a witness `x₁ ≥ 0` of (P7a), on the SemiMarkov domain** (the
restatement of `FirstTheoremPRoundMeanNonneg`; `notes/phase-a-g-semimarkov.md`, Section 3.4).
**Status**: [open]; expected to hold [a sketch]: the proof of `firstTheoremPRoundMeanNonneg`
carries.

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

/-- **The weighted log-sum form on the SemiMarkov domain** (ruling 85 (b);
`notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: [open]; refuted up to (P4a) for the
objects `smLdSumIP` and `smWLogSumPP` (`not_smFirstTheoremPWeighted_of_P4a`,
`Trial/Power/SMCounter.lean`; outright for any objects that meet the hypotheses and realise one
human with the weights 1, 2 and 1/2, `not_smFirstTheoremPWeighted_of_witness`): (Split) relates only
profiles of the same total weight, so the aggregate of `SMPPWeightedLogSumForm` plus
`sin (π Σ_h w_h)` (`PPObject.sinWeight`) meets (P1a) and (Split) for weighted players, the
continuity in a weight and, since the total weight of a profile with unit weights is a whole number,
every hypothesis with unit weights; it differs from the form wherever a profile of a total weight
that is not a whole number is realised. A repair is `SMFirstTheoremPWeightedScale`. With the variant
`AxiomP4aSMWF` (the laws of the models) in place of (P4a), the claim is false outright
(`not_smFirstTheoremPWeightedWF`, `Trial/Power/SMCounterWF.lean`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPSum`, and (P1a) and (Split) for
weighted players (`Weighted.AxiomP1a`, `Weighted.AxiomSplit`) and the continuity in a weight
(`AxiomPWContSM`) on the realised weighted profiles (`SMWPPAt`).

The result is that proposition: under them, `P` has `SMPPWeightedLogSumForm`. -/
def SMFirstTheoremPWeighted : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    Weighted.AxiomP1a (SMWPPAt I P) → Weighted.AxiomSplit (SMWPPAt I P) → AxiomPWContSM I P →
    SMPPWeightedLogSumForm I P

/-- **The weighted log-sum form with the scaling of the weights** (ruling 112, the repair of
`SMFirstTheoremPWeighted`). **Status**: [open]; expected to hold [a sketch]: by (Split) a whole
multiple of a profile with whole weights is a profile with unit weights, so the change under the
scaling by `c` (`AxiomPWScaleSM`) is `−κ ld c` at whole `c`, hence at rational `c`, and with it
the form holds at rational weights, then by the continuity in a weight.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPWeighted` and the scaling
(`AxiomPWScaleSM`).

The result is that proposition: under them, `P` has `SMPPWeightedLogSumForm`. -/
def SMFirstTheoremPWeightedScale : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    Weighted.AxiomP1a (SMWPPAt I P) → Weighted.AxiomSplit (SMWPPAt I P) → AxiomPWContSM I P →
    AxiomPWScaleSM I P →
    SMPPWeightedLogSumForm I P

/-! ### Level T, per event -/

/-- **The first theorem of the level T per event, with (T8-SC)** (the restatement of
`FirstTheoremTRoundSC`; `notes/phase-a-g-semimarkov.md`, Section 3.5). **Status**: [open];
expected to hold [a sketch]: the forms of `firstTheoremTRoundSC` give a weighted quasi-arithmetic
sum with a weight `A(t) w(d)` per event; stationarity gives `A(t) = γ^t`, the merge
`w(d + d') = w(d) + γ^d w(d')`, so `w(d) = [d]` with `w(1) = 1` [by hand]. The forms meet (T0-w)
and the merge (`evDiscSum_zero_dur`, `evDiscSum_merge`) and are the Round forms on unit
durations (`evDiscSum_unit`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses are those of
`SMFirstTheoremPSum`, and (T1-w), (T0-w), the merge, (T2-w), (T3-w), (T5-w), (T6-w), (T7-w),
(T8-S) and (T8-SC) per event.

The result is that proposition: under them, `T` has `SMTPSecondFormEv` or `SMTPThirdFormEv`,
and `SMTPThirdFormEv` if (T4a) per event holds as well. -/
def SMFirstTheoremTEvSC : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    (SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧ (AxiomT4aEv P T → SMTPThirdFormEv P T)

/-- **The first theorem of the level T per event, without (T8-SC)** (the restatement of
`FirstTheoremTRound`, which is false, `not_firstTheoremTRound`; `notes/phase-a-g-semimarkov.md`,
Section 3.5). **Status**: [open]; expected to hold [a sketch]: the counter-model X8
(`firstTRound_counter`) does not extend. On this domain the powers of one counted human fill the
line, so (T8-S) asks of the outer function `Ψ` the shift identity `Ψ(v + s ld k) = Ψ v + Ψ(s ld k)`
on the whole line (`s = κ ξ λ`), which the kink of X8 fails (`not_shift_firstTKink`) and which makes
a continuous `Ψ` linear (`linear_of_shift_logb`, `SafeAgents/Power/Axioms/SMSuffT.lean`); the proof
of `firstTheoremTRoundSC` then applies.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses are those of
`SMFirstTheoremTEvSC` without (T8-SC).

The result is that proposition: under them, `T` has `SMTPSecondFormEv` or `SMTPThirdFormEv`,
and `SMTPThirdFormEv` if (T4a) per event holds as well. -/
def SMFirstTheoremTEv : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T →
    (SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧ (AxiomT4aEv P T → SMTPThirdFormEv P T)

/-! ### Level L, on T per event -/

/-- **The first theorem of the level L per event** (the restatement of `FirstTheoremLRound`;
`notes/phase-a-g-semimarkov.md`, Section 3.7). **Status**: [open]; expected to hold [a sketch]:
the proofs of `firstTheoremLRound` (through `firstL_forms` and `firstLT_third`) use lotteries over
plays, which the gadgets give with durations 0.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremTEv`, (T4a) per event, and (L1a), (L2a), (L3c), (L4a),
(L4-SC) and (L5-S) per event.

The result is that proposition: under them, `L` has `SMLPFirstFormEv`, `SMLPSecondFormEv` or
`SMLPThirdFormEv`. -/
def SMFirstTheoremLEv : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L →
    SMLPFirstFormEv T L ∨ SMLPSecondFormEv T L ∨ SMLPThirdFormEv T L

/-- **The first theorem of the level L per event, with (L-RA)** (the restatement of
`FirstTheoremLRoundRA`). **Status**: [open]; expected to hold [a sketch], as
`SMFirstTheoremLEv`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEv` and (L-RA) per event.

The result is that proposition: under them, `L = −λ ld E 2^(−ρT)` with `λ > 0`, `ρ > 0` on the
realised laws (`SMLPOfLawEv`). -/
def SMFirstTheoremLEvRA : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLRAEv T L →
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ SMLPOfLawEv T L fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-- **The first theorem of the level L per event, with (L-T4)** (the restatement of
`FirstTheoremLRoundT4`). **Status**: [open]; expected to hold [a sketch], as
`SMFirstTheoremLEv`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEv` and (L-T4) per event.

The result is that proposition: under them, `L` has `SMLPThirdFormEv`. -/
def SMFirstTheoremLEvT4 : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLT4Ev T L →
    SMLPThirdFormEv T L

/-- **The first theorem of the level L per event, with (T8-SC)** (the restatement of
`FirstTheoremLRoundSC`). **Status**: [open]; expected to hold [a sketch]: it follows from
`SMFirstTheoremTEvSC` as `firstTheoremLRoundSC_of_TRoundSC` on the Round domain.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEv` and (T8-SC) per event.

The result is that proposition: under them, `L` has `SMLPFirstFormEv`, `SMLPSecondFormEv` or
`SMLPThirdFormEv`. -/
def SMFirstTheoremLEvSC : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L →
    SMLPFirstFormEv T L ∨ SMLPSecondFormEv T L ∨ SMLPThirdFormEv T L

/-- **The first theorem of the level L per event, with (T8-SC) and (L-RA)** (the restatement of
`FirstTheoremLRoundSCRA`). **Status**: [open]; expected to hold [a sketch], as
`SMFirstTheoremLEvSC`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEvSC` and (L-RA) per event.

The result is that proposition: under them, `L = −λ ld E 2^(−ρT)` with `λ > 0`, `ρ > 0` on the
realised laws (`SMLPOfLawEv`). -/
def SMFirstTheoremLEvSCRA : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLRAEv T L →
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ SMLPOfLawEv T L fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-- **The first theorem of the level L per event, with (T8-SC) and (L-T4)** (the restatement of
`FirstTheoremLRoundSCT4`). **Status**: [open]; expected to hold [a sketch], as
`SMFirstTheoremLEvSC`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEvSC` and (L-T4) per event.

The result is that proposition: under them, `L` has `SMLPThirdFormEv`. -/
def SMFirstTheoremLEvSCT4 : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLT4Ev T L →
    SMLPThirdFormEv T L

end SafeAgents
