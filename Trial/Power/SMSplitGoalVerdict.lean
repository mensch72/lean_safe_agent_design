import Trial.Power.SMSplitGoalGac

/-!
# Trial: the verdicts on the goal-coupled split of waits (ruling 112 variant)

The weak coverage of the split with the record is proved (`SMSplitGoal.goalSplitCoverage`,
`Trial/Power/SMSplitGoalGac.lean`), so the claims that were derived from it hold without a
hypothesis. All eight are proved here:

* the first repair (situations with unit weights): `smGoalSplitExposureUnit`,
  `smGoalInstPathStepEndClaimUnit`;
* the second repair (no condition on the weights): `smGoalSplitExposureW`,
  `smGoalInstPathStepEndClaimW`;
* the strict variants (targets false at the new states): `smGoalStrictSplitExposureW`,
  `smGoalStrictInstPathStepEndClaimW`, `smGoalStrictSplitExposureUnit`,
  `smGoalStrictInstPathStepEndClaimUnit`.

The two claims read verbatim, with unit weights asked of the split model only, stay false
(`not_SMGoalSplitExposure`, `not_SMGoalInstPathStepEndClaim`, `Trial/Power/SMSplitGoal.lean`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents
open SMSplitGoal

/-- **The exposure by goal-coupled splits with unit weights holds**, for the situations with unit
weights (the first repair of `SMGoalSplitExposure`).

It has no parameters; the result is the claim `SMGoalSplitExposureUnit`. -/
theorem smGoalSplitExposureUnit : SMGoalSplitExposureUnit :=
  smGoalSplitExposureUnit_of_cover goalSplitCoverage

/-- **The claim with P at the end state holds**, read with goal-coupled splits with unit weights,
for the situations with unit weights (the first repair of `SMGoalInstPathStepEndClaim`).

It has no parameters; the result is the claim `SMGoalInstPathStepEndClaimUnit`. -/
theorem smGoalInstPathStepEndClaimUnit : SMGoalInstPathStepEndClaimUnit :=
  smGoalInstPathStepEndClaimUnit_of_cover goalSplitCoverage

/-- **The exposure by goal-coupled splits holds**, with no condition on the weights (the second
repair of `SMGoalSplitExposure`).

It has no parameters; the result is the claim `SMGoalSplitExposureW`. -/
theorem smGoalSplitExposureW : SMGoalSplitExposureW :=
  (goalW_of_cover goalSplitCoverage).1

/-- **The claim with P at the end state holds**, read with goal-coupled splits, with no condition
on the weights (the second repair of `SMGoalInstPathStepEndClaim`).

It has no parameters; the result is the claim `SMGoalInstPathStepEndClaimW`. -/
theorem smGoalInstPathStepEndClaimW : SMGoalInstPathStepEndClaimW :=
  (goalW_of_cover goalSplitCoverage).2

/-- **The exposure by strict goal-coupled splits holds**, with no condition on the weights.

It has no parameters; the result is the claim `SMGoalStrictSplitExposureW`. -/
theorem smGoalStrictSplitExposureW : SMGoalStrictSplitExposureW :=
  (strict_of_cover goalSplitCoverage).1

/-- **The claim with P at the end state holds**, read with strict goal-coupled splits, with no
condition on the weights.

It has no parameters; the result is the claim `SMGoalStrictInstPathStepEndClaimW`. -/
theorem smGoalStrictInstPathStepEndClaimW : SMGoalStrictInstPathStepEndClaimW :=
  (strict_of_cover goalSplitCoverage).2.1

/-- **The exposure by strict goal-coupled splits with unit weights holds**, for the situations
with unit weights.

It has no parameters; the result is the claim `SMGoalStrictSplitExposureUnit`. -/
theorem smGoalStrictSplitExposureUnit : SMGoalStrictSplitExposureUnit :=
  (strict_of_cover goalSplitCoverage).2.2.1

/-- **The claim with P at the end state holds**, read with strict goal-coupled splits with unit
weights, for the situations with unit weights.

It has no parameters; the result is the claim `SMGoalStrictInstPathStepEndClaimUnit`. -/
theorem smGoalStrictInstPathStepEndClaimUnit : SMGoalStrictInstPathStepEndClaimUnit :=
  (strict_of_cover goalSplitCoverage).2.2.2

end SafeAgents
