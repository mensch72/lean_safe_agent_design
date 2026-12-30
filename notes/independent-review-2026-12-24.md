# Independent review note: split exposure and pair-capability claim

24 December 2026. Reviewed commit: `21bb5a6` (public `main`). Focus: the mathematical
changes and qualifications in `517762b` and the module split in `0482f18`, with the
original results in `0e01418` and `44e8646`.

## Verdict in brief

The pair-capability counterexample is mathematically sound under the current definitions
and the qualification is directionally right, but its wording about `WF` conflicts with
the plan's settled treatment of `UnitWeight`. The split-exposure proof is sound as a
proof of the present existential `SplitOf` statement, but its construction counts no
human (`humans := []`, `relevant := []`), which is stronger than the recorded wording
about a "universal unit-weight goal record". These are statement/documentation findings,
not failures of the Lean proofs.

## 1. Pair-capability repair and its disproof

### Statement checked

`Trial/Parallel/OriginalCap.lean` defines `ParAGacPairGeOfWaypointEnd` with the same
quantifiers and hypotheses as `parA_gac_pair_ge_of_waypointEnd` in
`Trial/Parallel/Relations.lean` (task 2.19(d)). It asserts that, under `WF`,
`WaypointBeforeEnd`, `TimeInState WaitLaw.fixed`, `EventTimes`, persistent goals and
non-negative `ω`, the product of the two component GAC values is at most the race
product's GAC value at `(x₁, x₂, .fresh)`. `not_ParAGacPairGeOfWaypointEnd` is its
negation at the concrete counterexample.

### Mathematical check

The counterexample uses
`badWait = FinDist.pure [WaitPiece.cut 2 1 (1 / 2)]`. This is a well-formed law because
`0 < 2`, `0 < 1` and `0 < 1/2 < 1` satisfy `WaitPiece.WF`. Its rate-1 discount is

`(2 / (2 + 1)) * ((1 - (1 / 2) e^{-1}) / (1 - 1 / 2))
  = 4/3 - (2/3) e^{-1} ≈ 1.088080 > 1`.

`form` has a sub-move `Q.a → Q.b` with that wait and a zero-duration waypoint
`Q.b → Q.c` into the persistent goal; `terminalForm` is terminal with the all-states
goal. The product has `prodWF`, `prod_unitWeight` and `pair_cap_le_one`; its component-1
capability is `badDiscount`, while component 2's capability is `1`. At `ω = 1`, this
contradicts the claimed inequality. I rechecked the discount algebra and the hypotheses
by hand; the formal proof structure is consistent with the declarations.

### Finding: `WF` versus `UnitWeight`

`plan.md:1492` states that `UnitWeight` (weights in `[0, 1]`) is a hypothesis of
statements that need it, not a law of a world model; `notes/model-design.md:690` and the
decision table at `notes/model-design.md:4823` repeat this. The new qualification in
`DECISIONS.md:3336`, `Trial/Parallel/OriginalCap.lean` and `notes/parallel-evolution.md`
says that whether
`WF` should require discounts in `[0, 1]` is an open model-design question.

The disproof is valid because `WF` does not control the metric's discount weight, and
the plan already answers that `UnitWeight` belongs in a theorem's hypotheses rather than
in `WF`. The open choice is whether to state a strengthened unit-discount variant with
an explicit `UnitWeight` hypothesis (or a separate domain predicate), not whether to
change `WF` to know a metric-specific weight. Recommend rewording the qualification and
checking the Wave 12 S3TE unit-discount variant against this plan decision.

## 2. Split exposure and the end-state instant-path claim

### Statements checked

`SafeAgents/Power/Axioms/SMSplitExposureCore.lean` defines
`SMInstPathStepEndClaim` and `SMSplitExposure` and proves
`smInstPathStepEndClaim_iff`. `SMSplitExposureAdmissibility.lean` proves
`SMSplitExposure.smSplitExposure` and `.smInstPathStepEndClaim`. The statements match the
exposition in `notes/phase-a-g-semimarkov.md` and task 3.8(d): exposure of each age of
every admissible play by some split, and its equivalence with the instant path being the
step path when the state is constant and the end value agrees.

### Construction check

`splitSit σ T` has `humans := []`; `splitRecord` has `relevant := fun _ => []`, one
universal reach goal per mover, and `weight := fun _ => 1`. Thus `splitSit_unit` and the
human clauses of admissibility and weak coverage are vacuous. The construction still
proves `SplitOf` genuinely: `split_startTimesLaw` matches the filtered start-times law
and `split_splitOf` establishes the four clauses of `SplitOf`; `splitExposes_at` then
places a refined start state at every age `u`. The proof of the equivalence uses
`zeroPP` in one direction and `StepConstant` plus the end-state hypothesis in the
other, which is valid.

### Finding: qualification is understated

The public qualification says that the split uses "a universal unit-weight goal record"
and does not couple split humans' goals to the original ones. It should also say that
the constructed split has **no counted humans and no relevant humans** (`humans := []`,
`relevant := []`). Consequently `SMSplitExposure` establishes the current existential
`SplitOf` claim, but exposes ages in a refinement with vacuous human data; it does not
establish a human-preserving or goal-coupled split. The recorded qualification in
`DECISIONS.md:3368-3374`, `notes/phase-a-g-semimarkov.md:1027-1030` and the docstring in
`SMSplitExposureCore.lean:13-17` should be sharpened in this respect. `SMInstPathStepEndClaim`
inherits exactly this scope.

## 3. Module splits in `0482f18`

The diff splits `ParPathTime`, `ParSyncRound` and `SMSplitExposure` into import chains
and leaves the root modules as import shims. I checked the diff for statement changes:
the only changes outside the new submodules are documentation/module-path updates in
`SMInstForms.lean`, `SMInstPath.lean`, `Trial/Parallel/Relations.lean`,
`Trial/Power/SMInstClaims.lean`, `Trial/README.md` and the notes. No declaration
signature is changed. `scripts/audit.sh` is ok and `scripts/check_sources.py` reports
240 files ok.

## 4. Minor documentation defect

`NAMES.md:521` names the counter-model
`parAGacPairGeOfWaypointEndCounter`, but no such declaration exists; the actual
namespace in `Trial/Parallel/OriginalCap.lean` is `parOriginalCapCounter`. Fix the row
(or provide the promised alias, if one is intended).

## Checks and limits

Run locally: `scripts/audit.sh` (ok); `scripts/check_sources.py` (ok, 240 files);
`scripts/check_cites.py --lib SafeAgents --lib Trial` (ok, 122 citations in 46
documents, using the source index because the committed declaration dump is stale);
exact symbolic/numeric check of the discount above; textual search found no `sorry`,
`admit`, `axiom` or `native_decide` in the audited files.

Not run: a full Lean build or `#print axioms`. This container has Lean 4.33.1 and no
`.lake`, while the repository pins Lean/Mathlib 4.36.0. The Lean proof claims above are
therefore a source-level review and arithmetic check, not an independent kernel check.

## Recommended next actions

1. Reconcile the `WF` wording in the three qualification passages with `plan.md:1492`;
   state any unit-discount strengthening with the existing `UnitWeight` hypothesis.
2. Add `humans := []` / `relevant := []` to the split-exposure qualification, or state
   and prove the human-preserving coupling as a separate open claim.
3. Fix the `NAMES.md` counter-model name.
4. Keep `SMInstPathStepEndClaim` described as proved only for the current existential
   `SplitOf`; do not promote it to a goal-coupled claim without the new construction.
