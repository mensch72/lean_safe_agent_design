# S3TF, round 4: the coverage of the goal-coupled split; all repairs proved
Branch `wave12-a`. The agent stopped at a usage limit after its last proof; the session lead
checked the file, wrote the verdict file and this report.
## Items
- proved `SMSplitGoal.split_gacBelow_old`, `split_gacBelow_mid`, `split_gac_old`,
  `split_gac_mid` (`Trial/Power/SMSplitGoalGac.lean`): for the plain policies, the capability of a
  reach goal (target false at the new states) is that of the original world at the old states, and
  at the midpoint of a cut move that of the original world at the destination of the move.
- proved `aimSit_profile`, `aimSit_plain`, `gsit_gac` (same file): the same two equalities for the
  policy of the split with the record while a counted human aims at a goal.
- **proved** `SMSplitGoal.goalSplitCoverage : GoalSplitCoverage` (same file). No counter-model:
  the claim holds as stated in round 2.
- The eight dependent claims, each now a theorem without a hypothesis
  (`Trial/Power/SMSplitGoalVerdict.lean`):

| claim (a `def … : Prop`) | verdict | theorem |
|---|---|---|
| `SMGoalSplitExposureUnit` | proved | `smGoalSplitExposureUnit` |
| `SMGoalInstPathStepEndClaimUnit` | proved | `smGoalInstPathStepEndClaimUnit` |
| `SMGoalSplitExposureW` | proved | `smGoalSplitExposureW` |
| `SMGoalInstPathStepEndClaimW` | proved | `smGoalInstPathStepEndClaimW` |
| `SMGoalStrictSplitExposureW` | proved | `smGoalStrictSplitExposureW` |
| `SMGoalStrictInstPathStepEndClaimW` | proved | `smGoalStrictInstPathStepEndClaimW` |
| `SMGoalStrictSplitExposureUnit` | proved | `smGoalStrictSplitExposureUnit` |
| `SMGoalStrictInstPathStepEndClaimUnit` | proved | `smGoalStrictInstPathStepEndClaimUnit` |

- unchanged: the two claims read verbatim are false (`not_SMGoalSplitExposure`,
  `not_SMGoalInstPathStepEndClaim`, `Trial/Power/SMSplitGoal.lean`): they ask unit weights of the
  split model while the coupling keeps the weights of the original.
- Nothing is open in the task S3TF as the brief states it.
## Text changes in earlier files (no statement or proof changed)
The notes `[open]` on the repairs, on `AimSitWorld` and on `GoalSplitCoverage` in
`SMSplitGoal.lean`, `SMSplitGoalUnit.lean`, `SMSplitGoalSit.lean`, `SMSplitGoalCover.lean` now
name the proofs.
## Checks
- `leancheck`: `SMSplitGoalGac.lean` and `SMSplitGoalVerdict.lean` 0 errors, 0 warnings;
  `lake build Trial.Power.SMSplitGoalVerdict` completed (it rebuilds the whole chain).
- `#print axioms` of `goalSplitCoverage`, `smGoalSplitExposureUnit`,
  `smGoalInstPathStepEndClaimUnit`, `smGoalSplitExposureW`,
  `smGoalStrictInstPathStepEndClaimW`: `[propext, Classical.choice, Quot.sound]`; not run for the
  other three verdicts, which are projections of the same conjunction.
- New names of the verdict file were grepped for clashes in `SafeAgents` and `Trial`: none; those
  of `SMSplitGoalGac.lean` are in the namespace `SMSplitGoal` and were not grepped one by one.
## To merge
- `Trial.lean`: `import Trial.Power.SMSplitGoalGac`, `import Trial.Power.SMSplitGoalVerdict`.
- `Trial/README.md` row: `Power/SMSplitGoalVerdict.lean`: the goal-coupled exposure and the claim
  with P at the end state hold in all repaired readings (unit weights; general weights; targets
  false at the new states).
- Move to `SafeAgents/`: possible only after the user's review of `GoalSplitOf`,
  `GoalSplitOfStrict` and `gsit`, which carry meaning.
## Points for the user's review
1. Which coupling the text should use: targets free at the new states (`GoalSplitOf`) or false
   there (`GoalSplitOfStrict`). Both hold, so the choice changes no verdict.
2. Whether unit weights should be asked at all: without the condition the claims hold too.
