import SafeAgents.Axiomatics.Classical
import SafeAgents.Power.Axioms.LevelCEnd
import SafeAgents.Power.Axioms.SMLevelsT
import SafeAgents.Power.Axioms.Weighted
import SafeAgents.Power.Axioms.SMFirstPOneClaim
import SafeAgents.Power.Axioms.SMFirstPMeanClaim
import SafeAgents.Power.Axioms.SMFirstPSumClaim
import SafeAgents.Power.Axioms.SMFirstPWScaleClaim
import SafeAgents.Power.Axioms.SMFirstTEvClaim
import SafeAgents.Power.Axioms.SMFirstLEvClaim

/-!
# Trial: Three claims on the forms of individual and present power on models with durations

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

`SMFirstTheoremPOne` was proved and moved verbatim to
`SafeAgents/Power/Axioms/SMFirstPOneClaim.lean`, `SMFirstTheoremPMean` and
`SMFirstTheoremPMeanNonneg` to `SafeAgents/Power/Axioms/SMFirstPMeanClaim.lean`,
`SMFirstTheoremPSum` to `SafeAgents/Power/Axioms/SMFirstPSumClaim.lean` and
`SMFirstTheoremPWeightedScale` to `SafeAgents/Power/Axioms/SMFirstPWScaleClaim.lean` (wave 11,
S3SH), `SMFirstTheoremTEvSC` and `SMFirstTheoremTEv` to
`SafeAgents/Power/Axioms/SMFirstTEvClaim.lean` and the six `SMFirstTheoremLEv…` to
`SafeAgents/Power/Axioms/SMFirstLEvClaim.lean` (wave 11, S3SE). `SMFirstTheoremIPSep` and
`SMFirstTheoremIP` are false under their named hypotheses (`Trial/Power/SMFirstIP.lean`), with the
repairs with (C01) proved, and so is `SMFirstTheoremPWeighted` (`not_smFirstTheoremPWeighted`,
`Trial/Power/SMCounterP4.lean`), with the repair `SMFirstTheoremPWeightedScale` proved. At levels T
and L the compositions (T8-S), (T8-SC), (L4-SC) and (L5-S) are read with a static second component,
as on the Round domain; the note names the race readings `AxiomT8wEv` and `AxiomL5wEv`, which stand
beside them. -/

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
`SMFirstTheoremIPSep`; the repair with (C01) is `SMFirstTheoremIPC01`, proved
(`smFirstTheoremIPC01`, `SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`, wave 11). The sketch read
only the timed part: the steps P6 to P9 of `firstTheoremIP7S` on profiles that need not contain a 1;
with (I5a) the convexity holds on the whole `[0, 1]` (the printed form), not only on the realised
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

/-- **The weighted log-sum form on the SemiMarkov domain** (ruling 85 (b);
`notes/phase-a-g-semimarkov.md`, Section 3.4). **Status**: false under its named hypotheses
(`not_smFirstTheoremPWeighted`, `Trial/Power/SMCounterP4.lean`, wave 11): the objects `smLdSumIP`
and `smWLogSumPP` meet (P4a) (`smWLogSumPP_axiomP4aSM`,
`SafeAgents/Power/Axioms/SMSuffP4Plain.lean`), so the refutation up to (P4a) applies
(`not_smFirstTheoremPWeighted_of_P4a`, `Trial/Power/SMCounter.lean`; outright for any objects that
meet the hypotheses and realise one human with the weights 1, 2 and 1/2,
`not_smFirstTheoremPWeighted_of_witness`): (Split) relates only profiles of the same total weight,
so the aggregate of `SMPPWeightedLogSumForm` plus `sin (π Σ_h w_h)` (`PPObject.sinWeight`) meets
(P1a) and (Split) for weighted players, the continuity in a weight and, since the total weight of a
profile with unit weights is a whole number, every hypothesis with unit weights; it differs from the
form wherever a profile of a total weight that is not a whole number is realised. A repair is
`SMFirstTheoremPWeightedScale`, proved (`SafeAgents/Power/Axioms/SMFirstPWScaleClaim.lean`, wave
11). With the variant `AxiomP4aSMWF` (the laws of the models) in place of (P4a), the claim is false
outright (`not_smFirstTheoremPWeightedWF`, `Trial/Power/SMCounterWF.lean`).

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

/-! ### Level T, per event

`SMFirstTheoremTEvSC` and `SMFirstTheoremTEv` were proved and moved verbatim to
`SafeAgents/Power/Axioms/SMFirstTEvClaim.lean` (wave 11, S3SE). -/

/-! ### Level L, on T per event

The six `SMFirstTheoremLEv…` were proved and moved verbatim to
`SafeAgents/Power/Axioms/SMFirstLEvClaim.lean` (wave 11, S3SE). -/

end SafeAgents
