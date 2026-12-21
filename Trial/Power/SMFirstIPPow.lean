import Trial.Power.SemiMarkovReadings
import SafeAgents.Power.Axioms.SMFirstIPPow
import SafeAgents.Power.Axioms.SMScaledReal
import SafeAgents.Power.Axioms.SMPowMono
import SafeAgents.Power.Axioms.SMFirstIPPowClaim

/-!
# Trial: the power form of the inner function on the SemiMarkov domain (wave 11)

Verdicts on `FindingI6aPowerSM` and `FindingI6dPowerSM` of `Trial/Power/SemiMarkovReadings.lean`
(step Y6 of `notes/phase-a-g-semimarkov.md`, Section 6), and their repairs (ruling 112).  The sum
form (A-I) (`SMIPSumForm`) asks `F` strictly increasing on the positive reals only (ruling 100)
and does not ask `f` increasing: the zero individual power has the sum form with
`f x = −(x − x²)²` and `F z = max z 0` (`SMLeak.smIPSumForm_zeroI`), and (I6a) and (I6d) hold
for it emptily, but `f` is no power (`SMLeak.not_power_negSq`).

Every claim stated here is settled and lives in
`SafeAgents/Power/Axioms/SMFirstIPPowClaim.lean`, moved verbatim in wave 11, round 8:
`smGACPowForm_levelCEndGAC`, the outright disproofs `not_findingI6aPowerSM` and
`not_findingI6dPowerSM` (with `not_findingI6aPowerSM_of`), and the proved repairs
`FindingI6aPowerSMMono` and `FindingI6dPowerSMMono` with their theorems.

The file is kept for the imports of the audit; it holds no claim and no `sorry`.

**Status**: no open claim.
-/

namespace SafeAgents


end SafeAgents
