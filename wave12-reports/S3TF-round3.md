# S3TF, round 3: the repairs from the weak coverage alone
File (new, no `sorry`): `Trial/Power/SMSplitGoalCover.lean` (imports round 2's files, which
are unchanged). Round 2's report trimmed to 60 lines. Nothing moved to `SafeAgents/`.
**Result in one line:** `AimSitWorld` is proved and the exposure gives the path claim for
every split condition, so both unit-weight repairs (and all variants) now follow from the one
closed claim `SMSplitGoal.GoalSplitCoverage`, which is **still open**: the repairs are not
decided.
## Items
- **proved** `SMSplitGoal.aimSitWorld : AimSitWorld`. Cause of the failed `rfl` in round 2:
  the matchers of `splitWorld` (`splitWorld.match_1 σ …`) carry the situation as an argument
  and do not unfold on a variable state; the proof is `unfold`, `congr`, then cases on the
  refined states.
- **proved** `SplitExposureBy.instPathStepEnd : SplitExposureBy A Q → InstPathStepEndBy A Q`
  (any class `A`, any split condition `Q`; the second half of
  `TimedSit.instPath_stepPath_iff` with `stepPath_eventPairs`). With round 2's
  `InstPathStepEndBy.exposure` the two claims are equivalent for every `A`, `Q`.
- **proved** `goalInstValue_iff` (round 1's `GoalInstValue` is `InstValueBy goalUnit`) and
  `smGoalInstPathStepEndClaimUnit_of_by : InstPathStepEndBy (·.Unit) goalUnit →
  SMGoalInstPathStepEndClaimUnit`.
- **proved from `hC : GoalSplitCoverage` only** (namespace `SMSplitGoal`):
  `smGoalSplitExposureUnit_of_cover : SMGoalSplitExposureUnit`,
  `smGoalInstPathStepEndClaimUnit_of_cover : SMGoalInstPathStepEndClaimUnit`,
  `strict_of_cover` (the four strict claims), `goalW_of_cover`
  (`SMGoalSplitExposureW ∧ SMGoalInstPathStepEndClaimW`).
- **open** `SMSplitGoal.GoalSplitCoverage` (`Trial/Power/SMSplitGoalSit.lean`); not attempted
  in Lean this round (usage). Hence **open**: `SMGoalSplitExposureUnit`,
  `SMGoalInstPathStepEndClaimUnit`, `SMGoalSplitExposureW`, `SMGoalInstPathStepEndClaimW` and
  the four strict claims.
## Plan for the coverage `[a sketch]`, with the names found
For `h ∈ σ.humans` and `hM.listed`, `cap` of `gRecord` at `g` is
`(splitWorld σ T).gac 1 (aimed') tgt' 0`, and `aimed'` is the plain policy of
`splitRecord (aimSit σ h g)`, so `split_moveLaw_old`/`split_moveLaw_mid` apply to
`aimSit σ h g` (rewriting with `aimSitWorld`). To prove, by strong induction on `σ.W.rank`
with `EventGameForm.gacBelow_eq` (needs `RankLaw`, `OnMenu` of both aimed policies):
1. `gacBelow'` at `old x` equals `gacBelow` of `σ` at `x`: `liftFirst` maps a move to
   `oldMove` (same hit), `cutSubMove` (no hit on both sides) or `firstMove` (no hit, target
   false at the midpoint; then one more unfolding at `cutMid m` with the pure `secondMove`,
   which hits exactly when `m` hits in `σ`).
2. Hence `gac'` at `old x` is `gac` at `x`, and `gac'` at `cutMid m` (cut) is `gac` at
   `m.dst`; `m.dst` is a start state of `σ` by `StartStates.wp_lands`, so weak coverage of
   `σ` gives the goal. Missing pieces to look up: congruence of `FinDist.expect` on charged
   elements, `moveLawAt` under `FinDist.map`, charged moves are moves.
## Checks
- `leancheck Trial/Power/SMSplitGoalCover.lean: rc=0 errors=0 warnings=0 seconds=5`; built.
- `#print axioms` of `aimSitWorld`, `SplitExposureBy.instPathStepEnd`,
  `smGoalInstPathStepEndClaimUnit_of_cover`: `[propext, Classical.choice, Quot.sound]`.
- Name clashes: grep over `SafeAgents` and `Trial` for the new names before use, none.
## To merge
- `Trial.lean`: `import Trial.Power.SMSplitGoalCover`.
- `Trial/README.md` row: `Power/SMSplitGoalCover.lean`: `AimSitWorld` proved; exposure ⇔ path
  claim for every split condition; all goal-coupled repairs from `GoalSplitCoverage` (open).
- `AimSitWorld` (def in `SMSplitGoalSit.lean`) is now proved; the hypothesis `hW` of round
  2's theorems can be discharged by `aimSitWorld` (not edited: the file stays as merged).
## Next round
Prove `GoalSplitCoverage` by the plan above; then every repair is proved outright.
