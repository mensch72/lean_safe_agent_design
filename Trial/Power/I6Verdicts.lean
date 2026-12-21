import Trial.Power.LevelCEnd
import SafeAgents.Power.Axioms.SMFirstIPTick
import SafeAgents.Power.Axioms.SMScaledReal
import SafeAgents.Power.Axioms.TickScaledReal
import SafeAgents.Power.Axioms.SMPowMono
import SafeAgents.Power.Axioms.TickPowMono
import SafeAgents.Power.Axioms.I6VerdictsClaim

/-!
# Trial: the restated claims (I6a) and (I6d) with the power form, and the zero power (wave 11)

The sum form (A-I) on the SemiMarkov domain (`SMIPSumForm`) and on the Tick domain
(`TickIPSumForm`) asks `F` strictly increasing on the positive reals only (ruling 100) and does
not ask `f` increasing: the zero individual power `SMLeak.zeroI` has both with
`f x = −(x − x²)²` and `F z = max z 0`, and meets (I6a) and (I6d) emptily, but `f` is no power
(`SMLeak.not_power_negSq`; `Trial/Power/SMFirstIPPow.lean` for `FindingI6aPowerSM` and
`FindingI6dPowerSM`).  With `levelCEndGAC 1`, which meets the level-C hypotheses of the restated
claims, the counter-model refutes them; where a claim assumes that the scaled profiles are
realised, the disproof `…_of` takes that closure for `levelCEndGAC 1` as a hypothesis, and the
outright disproof beside it has the closure from `SMScaled.scaledRealisedSM_levelCEndGAC` and
`TickScaled.scaledRealised_levelCEndGAC` (18 December 2026).

## What is here

* `levelCEndGAC_capv_eq_selCPaperSM`, `levelCEndGAC_capv_eq_selCPaperTick` [proved]: at the start
  states, `levelCEndGAC ω` is `selCPaper ω`; so `levelCEndGAC 1` meets (CD-t), (CF-t) on the timed
  part and (CD-t), (CD-tr) on the Tick domain (`levelCEndGAC_axiomCDtSM`,
  `levelCEndGAC_axiomCFtSM`, `levelCEndGAC_axiomCDtTick`, `levelCEndGAC_axiomCDtrTick`).
* `tickGACPowForm_levelCEndGAC` [proved]: `levelCEndGAC 1` has `TickGACPowForm`, `s = 1`.
* `not_findingI6dPowerSMCDtEnd`, `not_findingI6dPowerSMCFtEnd` [proved]: false under Q1 for
  lotteries and Q3, which they assume.
* `not_findingI6aPowerSMCDtEnd_of`, `not_findingI6aPowerSMCFtEnd_of`, `not_findingI6aPowerWC_of`,
  `not_findingI6aPowerWCCDtEnd_of`, `not_findingI6aPowerWCCDtrEnd_of` [proved]: false if the scaled
  profiles of `levelCEndGAC 1` are realised.
* `not_findingI6aPowerSMCDtEnd`, `not_findingI6aPowerSMCFtEnd` [proved]: false under Q1 for
  lotteries and Q3; `not_findingI6aPowerWC` [proved]: false; `not_findingI6aPowerWCCDtEnd`
  [proved]: false under Q1 for lotteries; `not_findingI6aPowerWCCDtrEnd` [proved]: false under Q1
  for lotteries and Q3.
* The repairs with `f` strictly increasing on `[0, 1]` (ruling 112):
  `FindingI6aPowerSMCDtEndMono`, `FindingI6dPowerSMCDtEndMono`, `FindingI6aPowerSMCFtEndMono`,
  `FindingI6dPowerSMCFtEndMono` [proved] (`findingI6aPowerSMCDtEndMono` and the three beside it,
  by `SMPowMono.power_of_i6a` and `SMPowMono.power_of_i6d`, 18 December 2026);
  `FindingI6aPowerWCMono`, `FindingI6aPowerWCCDtrEndMono` [proved] (`findingI6aPowerWCMono`, by
  `TickPowMono.power_of_i6a`, and `findingI6aPowerWCCDtrEndMono` by
  `findingI6aPowerWCCDtrEndMono_of_mono`); `FindingI6aPowerWCCDtEndMono` [open].

In wave 11, round 8, all the supporting lemmas, disproofs and proved repairs moved verbatim to
`SafeAgents/Power/Axioms/I6VerdictsClaim.lean`. Only `FindingI6aPowerWCCDtEndMono` remains here,
open; the file has no `sorry`.

The claims of `Trial/Power/LevelCSelection.lean` with (C4-t) and (C5a) read at the start of the
event (`FindingI6aPowerSMCDt`, `FindingI6dPowerSMCDt`, `FindingI6aPowerSMCFt`,
`FindingI6dPowerSMCFt`, `FindingI6aPowerWCCDt`, `FindingI6aPowerWCCDtr`) hold emptily there, so
the counter-model does not touch them.  `SMZ2`, `TickZ2` and their restatements assume (I5a), which
the zero power fails for `levelCEndGAC 1` (`SMScaled.not_axiomI5aSM_zeroI`,
`TickScaled.not_axiomI5aTick_zeroI`): the counter-model does not refute them.
-/

namespace SafeAgents

/-- **`FindingI6aPowerWCCDtEnd` with an increasing inner function** (the repair of
`FindingI6aPowerWCCDtEnd`). **Status**: [open].  It does not follow from
`FindingI6aPowerWCMono` as the others do, since `TickFirstTheoremGACPowEnd` fails given Q1 for
lotteries (`not_tickFirstTheoremGACPowEnd`): for its log-periodic `C`, a random wait need not
scale every capability alike, so the argument of `TickPowMono.power_of_i6a` does not apply;
whether a counter-model exists is open.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries is an argument
(rule 8a); for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are those of
`FindingI6aPowerWCCDtEnd` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α` and
`ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerWCCDtEndMono : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6aTick C I →
    ScaledRealised C I → (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

end SafeAgents
