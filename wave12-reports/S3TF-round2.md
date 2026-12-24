# S3TF, round 2: the repairs of the goal-coupled split
Files (new, no `sorry`): `Trial/Power/SMSplitGoalUnit.lean` (variants, generic readings),
`Trial/Power/SMSplitGoalSit.lean` (the split with the pulled-back record). Round 1's file is
unchanged. Nothing moved to `SafeAgents/`.
**Result in one line: neither unit-weight repair is decided.** Both exposures (and the
no-`σ'.Unit` and strict variants) are reduced to two closed open claims; no counter-model
exists by hand. The path repairs are stated only (one direction of the equivalence proved).
## Items
- **stated (meaning for review)** `TimedSit.GoalSplitOfStrict` (`SMSplitGoalUnit.lean`):
  `σ.GoalSplitOf σ' ι new μ γ ∧ ∀ h g z, new z = true → σ'.target (μ h) (γ g) z = false`.
- **stated** the readings for a split condition `Q : SplitCond` and a class `A` of
  situations: `ExposesBy`, `InstValueBy`, `InstPathBy`, `StepConstantBy`,
  `SplitExposureBy A Q`, `InstPathStepEndBy A Q`; conditions `unitSplit` (library),
  `goalUnit` (round 1), `goalW` (second repair: no `σ'.Unit`), `goalStrictUnit`, `goalStrictW`.
- **stated, open** the variant claims: `SMGoalSplitExposureW`, `SMGoalInstPathStepEndClaimW`,
  `SMGoalStrictSplitExposureW`, `SMGoalStrictSplitExposureUnit`,
  `SMGoalStrictInstPathStepEndClaimW`, `SMGoalStrictInstPathStepEndClaimUnit`.
- **proved** `SplitExposureBy.mono`; `InstPathStepEndBy.exposure` (path claim ⇒ exposure, any
  `A`, `Q`); `smGoalSplitExposureUnit_iff` (round 1's repair is
  `SplitExposureBy (·.Unit) goalUnit`).
- **stated (meaning for review)** `SMSplitGoal.gsit σ T` with `gRecord`, `gStart`, `aimSit`
  (`SMSplitGoalSit.lean`): world, profile, times of `splitSit`; humans, weights, volumes of
  `σ`; target of `g` at `z` is `!z.isNew && σ.target h g z.base`; `cond h g` is `splitJoint`
  of `σ` with `joint := cond h g`; start states: old starts and midpoints of cut moves only.
- **proved** `gStartStates`, `gsit_goalSplitOfStrict` (strict goal-coupled along `id`, `id`),
  `gsit_unit`.
- **proved from `AimSitWorld`** `gsit_isSemiMarkov` (all fields of `IsSemiMarkov`).
- **stated, open** `SMSplitGoal.AimSitWorld`:
  `∀ σ T h g, splitWorld (aimSit σ h g) T = splitWorld σ T`. True by unfolding by hand (the
  world does not read the record), but `rfl` fails, also after destructuring `σ`; `congr!`
  over-decomposes. Cause not found. Technical, not a modelling question.
- **stated, open** `SMSplitGoal.GoalSplitCoverage`: `∀ σ T, σ.Adm → WeakCoverage
  (splitWorld σ T) (gRecord σ) (splitProfile σ) σ.humans (gStart σ T)`.
- **proved from both** (`hW : AimSitWorld`, `hC : GoalSplitCoverage`): `gsit_adm`,
  `gsit_exposes`, `exposure_strictW_of_coverage : SMGoalStrictSplitExposureW`,
  `exposure_strictUnit_of_coverage : SMGoalStrictSplitExposureUnit`,
  `smGoalSplitExposureW_of_coverage`, `smGoalSplitExposureUnit_of_coverage`.
- **open** `SMGoalSplitExposureUnit`, `SMGoalInstPathStepEndClaimUnit` (round 1) and all the
  variant claims above. Not done: exposure ⇒ path claim for a general `Q` (the library proof
  `instPath_stepPath_iff` would be redone for `InstPathBy`).
## By hand on the coverage `[a sketch]`
`StartStates.wp_lands` of `σ` makes the destination of every cut move a start state of `σ`,
so weak coverage of `σ` holds there. By induction on the rank with `gacBelow_eq`: the
capability of `gsit` at `old x` is that of `σ` at `x` (first half of a cut move does not hit,
targets being false at midpoints; the second half hits exactly when the move hits in `σ`),
and at `cutMid m` it is that at `m.dst`. The move laws under the aimed policy are those of
`split_moveLaw_old`/`_mid` applied to `aimSit σ h g` (this again uses `AimSitWorld`).
## Checks
- `leancheck Trial/Power/SMSplitGoalUnit.lean: rc=0 errors=0 warnings=0`
- `leancheck Trial/Power/SMSplitGoalSit.lean: rc=0 errors=0 warnings=0 seconds=5`
- both modules built with `lake build`.
- `#print axioms` of `smGoalSplitExposureUnit_of_coverage`, `exposure_strictW_of_coverage`,
  `InstPathStepEndBy.exposure`: `[propext, Classical.choice, Quot.sound]`.
## To merge
- `Trial.lean`: `import Trial.Power.SMSplitGoalUnit`, `import Trial.Power.SMSplitGoalSit`.
- `Trial/README.md` rows: `Power/SMSplitGoalUnit.lean` (repairs side by side, generic
  readings); `Power/SMSplitGoalSit.lean` (split with the record; repairs from
  `AimSitWorld` and `GoalSplitCoverage`, both open).
- `NAMES.md` rows: `GoalSplitOfStrict`, `SplitCond`, `SplitExposureBy`, `InstPathStepEndBy`,
  `SMSplitGoal.gsit`, `GoalSplitCoverage`, `AimSitWorld`.
## Points for the user's review
1. `gsit`: targets false at all new states; midpoints of uncut moves are not start states.
2. Which reading is the intended one: `goalStrictW` (general weights, strict) is the strongest
   and follows from the same two claims as the others.
## Next round
Close `AimSitWorld` (find why `rfl` fails, or define `cond` by a lift with an explicit
policy argument), prove `GoalSplitCoverage` by the rank induction, then exposure ⇒ path.
