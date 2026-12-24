# S3TF, round 1: a goal-coupled split of waits

File: `Trial/Power/SMSplitGoal.lean` (new, 330 lines, no `sorry`). Nothing moved to `SafeAgents/`
(every result names the new relation, a meaning for review).

## Items
- **stated (meaning for review)** `TimedSit.GoalSplitOf`, `Trial/Power/SMSplitGoal.lean`:
  ```lean
  def GoalSplitOf (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool)
      (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ) : Prop :=
    σ.SplitOf σ' ι new ∧
    σ'.humans = σ.humans.map μ ∧
    (∀ x, σ'.H.relevant (ι x) = (σ.H.relevant x).map μ) ∧
    (∀ h, σ'.H.weight (μ h) = σ.H.weight h) ∧
    (∀ h g, (σ'.H.goals (μ h)).carrier (γ g) ↔ (σ.H.goals h).carrier g) ∧
    (∀ h g', (σ'.H.goals (μ h)).carrier g' → ∃ g, γ g = g') ∧
    (∀ h g, (σ'.H.goals (μ h)).volume (γ g) = (σ.H.goals h).volume g) ∧
    ∀ h g x, σ'.target (μ h) (γ g) (ι x) = σ.target h g x
  ```
  A relation (ruling 107); `μ`, `γ` because the signature and labels of a split may differ.
- **stated** the readings with it, same file: `TimedSit.GoalSplitExposes`,
  `TimedSit.GoalStepExposed`, `GoalInstValue`, `GoalInstPath`, `GoalStepConstant` (each the
  library definition with `GoalSplitOf` for `SplitOf`, `σ'.Adm ∧ σ'.Unit` kept).
- **proved** `TimedSit.GoalSplitOf.splitOf`, `TimedSit.GoalSplitExposes.splitExposes`,
  `SMGoalSplitExposure.smSplitExposure` (coupled ⇒ uncoupled).
- **proved** `TimedSit.GoalSplitOf.unit`: a goal-coupled split with unit weights has an
  original with unit weights.
- **proved** `SMGoalInstPathStepEndClaim.exposure : SMGoalInstPathStepEndClaim →
  SMGoalSplitExposure` (aggregate 0, as in `smInstPathStepEndClaim_iff`).
- **disproved** `SMGoalSplitExposure` (exposure, verbatim): `not_SMGoalSplitExposure`.
- **disproved** `SMGoalInstPathStepEndClaim` (path-step-end, verbatim):
  `not_SMGoalInstPathStepEndClaim`.
  Counter-model `SMSplitGoal.sit2` = `SMWLat.wsit (SMEvChain.sit spec 1) (fun _ => 2)` (chain,
  one link of duration 1, weight 2): admissible (`sit2_adm`), not unit (`sit2_not_unit`), its
  play lasts 1, no age is exposed (`sit2_not_exposes`). Cause: exposure asks `σ'.Unit`, the
  coupling keeps weights.
- **stated, open** the repairs (ruling 112), restricted to `σ.Unit`:
  `SMGoalSplitExposureUnit`, `SMGoalInstPathStepEndClaimUnit`.

## By hand on the repairs `[a sketch]`
Candidate split: `SMSplitExposure.splitSit σ T` with the record of `σ` instead of `splitRecord`
(`humans := σ.humans`, goals `listed` with the old targets on `old x`, `cond`/`joint` lifted as
`splitJoint`). `SplitOf` is unchanged (it reads only joint and profile). The obstacle is
`σ'.Adm`: `splitStart` makes every `cutMid m` a start state, also for moves that are not cut
(terminal there), so weak coverage is asked there for each counted human. With targets on new
states `false` this fails at an uncut `cutMid m`; it needs either `splitStart` narrowed to cut
moves whose destination is a start state of `σ`, or targets on new states set freely.
`GoalSplitOf` leaves targets on new states free, so a split may declare every midpoint a goal
state: that satisfies the relation but changes hitting times. See review point 1.

## Checks
- `leancheck Trial/Power/SMSplitGoal.lean: rc=0 errors=0 warnings=0 seconds=7`
- `lake build Trial.Power.SMSplitGoal`: built.
- `#print axioms` of `not_SMGoalSplitExposure`, `not_SMGoalInstPathStepEndClaim`,
  `TimedSit.GoalSplitOf.unit`: `[propext, Classical.choice, Quot.sound]`.

## To merge
- `Trial.lean`: `import Trial.Power.SMSplitGoal`. No trial copies to remove, no moves.
- `Trial/README.md` row: `Power/SMSplitGoal.lean`: goal-coupled split (`GoalSplitOf`); verbatim
  exposure and path-step-end claims false (weight 2 chain); unit repairs open.
- `NAMES.md` rows: `TimedSit.GoalSplitOf` (split carrying humans, goals, weights),
  `SMGoalSplitExposure` / `SMGoalInstPathStepEndClaim` (false), `…Unit` (open repairs).
- `SMSplitExposureCore.lean` header could point to this file (not edited: read only).

## Points for the user's review
1. Should `GoalSplitOf` also fix the goals on the new states (for example target `false`
   there, or the law of hitting times of each goal kept)? As stated they are free.
2. The disproof rests on `σ'.Unit` in `SplitExposes`/`InstValue`. Variant not yet stated: drop
   `σ'.Unit` from the coupled reading instead of restricting to `σ.Unit`.
3. `relevant` is coupled at old states only; weights and goals are coupled for all movers.

## Next round
Decide `SMGoalSplitExposureUnit`: build the split with the pulled-back record (new start set),
prove its admissibility (weak coverage at midpoints from that at the destination) or find the
counter-model where a midpoint's destination is not covered; then the path-step-end repair by
the equivalence (as `smInstPathStepEndClaim_iff`).
