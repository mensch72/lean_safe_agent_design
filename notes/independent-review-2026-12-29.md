# Independent review note: changes through batch 155 and the current paper draft

29 December 2026. Reviewed public `main` at `d2f7e0b31` (batch 155), compared with `909eb3c1`
(batch 103, the baseline of the 27 December review). Checked the private paper draft at sandbox
`main` `b8a8c95817e6dd911b3f367a6e04765d8e0634d6`. The working tree also carries the three
requested `notes/readings.md` wording fixes, staged on top of `d2f7e0b31`; nothing was committed or
pushed.

## Verdict in brief

The new main-library results (`FixedPoint`, `CompoundRank`, `DecisionNames`) and the strengthened
statements without a finite-action assumption have no statement-level contradiction with their
docstrings or with `notes/readings.md`. I found several stale passages left by the removal of the
finite-action assumptions, a stale count in the readings introduction, and paper-draft errors
including one genuinely invalid `\lean{V_L}` index entry. No full Lean build is possible in this
container (Lean 4.33.1 and no `.lake`, against a v4.36.0 pin), so all of this is source, dump and
arithmetic inspection, not kernel checking. The `GATE-OK` and standard-axioms claims come from
`HANDOVER.md` and were not reproduced here.

## 1. Checks run and coverage

- `scripts/audit.sh` → `audit: ok`; `scripts/check_sources.py` → `ok (687 files)`;
  `scripts/check_cites.py --lib SafeAgents --lib Trial` → `158 citation(s) in 78 document(s)
  checked against the dump (35199 declarations): ok`.
- `MAP.md` still marks exactly 58 main theorems. All 58 resolve to declarations in `SafeAgents/`,
  all 58 occur in `notes/readings.md`, and each `MAP.md` link line lies at the start of the
  theorem's docstring block.
- Compared `909eb3c1..d2f7e0b31`: 130 commits, 184 new `Trial/` files, 16 changed/new files in
  `SafeAgents/`. Only two main-theorem files changed: `SafeAgents/Rules/EndlessRuleExists.lean`
  and `SafeAgents/Rules/HierProposal.lean`. Of the 58 main theorems, only
  `OpenHier.steady_exists` changed statement: it drops `[Finite Ar]`. `HierProposal.own_picked`
  (not one of the 58) also drops `[Finite Ar]`.
- All backticked name/file citations in `notes/readings.md` resolve: 1,239 occurrences, 1,152
  distinct name/file pairs, 0 missing.
- Read the new main files and changed statements: `SafeAgents/Rules/FixedPoint.lean`,
  `SafeAgents/Power/CompoundRank.lean`, `SafeAgents/Power/DecisionNames.lean`, and the diffs in
  `EndlessRuleExists.lean`, `StepRule.lean`, `HierOwn.lean`, `HierProposal.lean`,
  `HierWorstRule.lean`, `ProposalBrouwer.lean`, `ReferenceStart.lean`.
- The new readings material—“The unit of a loss of power”, the expanded bounds paragraph, and the
  `OpenHier.finest_state` / `own_forecast_iff` entry—was compared with the cited Lean statements
  (`Present.bits_weak`, `Present.bits_sturdy`, `Present.hours_fooled`, `Present.steady_uniform`,
  `OpenHier.limited_hours_picked`, `OpenHier.KeepsAccount.hours_le`, `Team.Thrifty.hours`,
  `OpenHier.timeOver`, `OpenHier.aheadLack`, `OpenHier.nowLack`, and the bounds results). No
  contradiction found.
- Paper draft: `main.tex` is 7,937 lines (built from `parts/`, matches `build.sh` output); the
  PDF has 174 pages and `main.log` has no LaTeX errors or undefined references. All 501 distinct
  path-valued `\lean{...}` arguments resolve under the appendix's stated abbreviation rules
  (`P`, `R`, `Ax`, `AP`, `GF`, leading `T`). Of 1,412 distinct name-valued arguments, 1,411
  resolve; the exception is `\lean{V_L}`, below.

## 2. Findings in the repository

### 2.1 Stale finite-actions wording after the `[Finite Ar]` removals

Three places still demand finitely many actions in total, although the corresponding theorems now
assume only finite menus:

1. `SafeAgents/Rules/HierProposal.lean:33-36`: the module header says “For **`own_picked`** the
   robot has finitely many actions in all”, but the theorem `own_picked` no longer has
   `[Finite Ar]`.
2. `notes/readings.md:1449-1451`: “at least one behaviour fits, provided that there are finitely
   many actions (for models in rounds also finitely many states) and that `b_L` does not jump…”.
   In rounds, `Constrained.Proposal.obeys_exists` now needs only `[Finite St]`; on a hierarchy,
   the menus are finite lists. This should say that each menu is finite (and in rounds the states
   are finite), not that there are finitely many actions in all.
3. `notes/weighted-metric.md:821`: “(`steady_exists`, by Brouwer's theorem; finitely many actions
   of the robot)”—the parenthetical is now wrong; `OpenHier.steady_exists` has no `[Finite Ar]`.

`notes/proposed-rule.md:444` and the `HierOwn.lean` / `StepRule.lean` / `ProposalBrouwer.lean` /
`EndlessRuleExists.lean` headers were updated correctly and say that only each menu is finite.

### 2.2 Stale count in the readings introduction

`notes/readings.md:16-18` still says “(146 entries)” for *In Lean*. Upstream added one bold
definition entry (`**The unit of a loss of power**`) and one *In Lean, too* paragraph. The file now
has 171 bold definition entries: 147 with an *In Lean* paragraph (one of which also has
*In Lean, too*), 11 *In Lean, in part*, 2 *Not in Lean*, and 11 remaining. The figure should read
147; the 11/2/11 figures are still right.

### 2.3 New external dependency and stale `lakefile.toml` comment

`SafeAgents/Rules/FixedPoint.lean` imports `FixedPointTheorems.brouwer`; `lake-manifest.json`
lists the inherited package `fixed-point-theorems` (MIT; upstream LICENSE is “Copyright (c) 2026
harfe”). The source of `FixedPointTheorems.brouwer` states ordinary Brouwer fixed point in the
expected finite-dimensional normed-space form and has no visible `sorry` or added axiom, but I
could not kernel-check its axiom profile.

`lakefile.toml:13-16` still says only `Trial/GameTheoryBridge.lean` imports GameTheory “so the
default build compiles nothing of it”. `README.md:118-121` correctly adds that GameTheory brings
`fixed-point-theorems`, which the default library now uses. The `lakefile.toml` comment should be
updated so it does not suggest the default build is independent of the GameTheory dependency
closure. Because the new package is fetched rather than vendored, `NOTICE` was not changed; that
is probably fine, but it is worth a deliberate licensing check if the built library is distributed
with dependencies.

## 3. Findings in the paper draft (`b8a8c958`)

1. **Invalid index entry `\lean{V_L}`.** At `main.tex:7792` and
   `parts/12-appendix.tex:2248`, the name cell of Proposition `prop:bitshours` contains
   `\lean{V_L}`. `V_L` is a mathematical quantity, not a Lean declaration. This is the only one of
   1,913 distinct `\lean{...}` arguments that does not resolve. It was not caught by
   `check_names.py` because that script skips names shorter than six characters. Replace it with
   the intended declaration (probably `OpenHier.VL` in `SafeAgents/Rules/HierRule.lean`, or
   `Hierarchy.metricVL` in `SafeAgents/Power/CompoundMetric.lean`—the file cell would need to
   match) or remove it and re-align the name/file cells of that row.
2. **The blanket “checked in the same way” sentence conflicts with E42.** The updated
   “How the results were checked” paragraph (`parts/01-question.tex:199-200` / `main.tex:254`)
   says “The short calculations in the text and the numbers of the examples are checked in the
   same way” (i.e. by Lean). But `claims.md:584` (E42, the flat/ice example) says “not in Lean:
   computed by `figures/flat.py`”, and the old `\byhand` marking and `sec:byhand` appendix were
   removed in this range. The figure caption says “The numbers are computed and rounded”, which
   helps, but the blanket sentence in Section 1 is still false as written. Qualify the sentence
   with the script-computed flat example (or restore a non-Lean marker).
3. **The draft still covers fewer than the 58 main theorems.** The same 30 of 58 main-theorem
   names as in the 27 December review are absent from `main.tex`:
   `Aspiration.exists_rule_of_sourceDetermined`, `firstTheoremPRoundSum_uncond`,
   `firstTheoremLRoundSC`, `firstTheoremCountTree`, `firstTheoremCountKinds`,
   `Steerability.eventProp3a`, `Steerability.prop1b`, `Steerability.fleet_iff`,
   `Steerability.kindForm_iff`, `Steerability.kind_sP8_iff`, `Steerability.powerWeight_iff`,
   `Resp.treeView_wf`, `Resp.viewRb_lbods_allAgents`, `Resp.noVoid_clbodm`,
   `Mind.agree_iff_propOn`, `Mind.fixedPoint_model_existsUnique`, `CIRL.cirlStep_exact_rule`,
   `CIRL.Kitchen.reduction_rounds`, `Mind.bayes_believesSuccessors`,
   `Mind.classicalEFE_le_sum_cost`, `BldgExample.mixed_exact`, `linValueRepl_macro_mean`,
   `isLeast_coarseGamma`, `Discretise.waitValue_roundUp_mem`, `agreement_laws`,
   `Truncate.cut_error_horizon`, `InterpMap.CommutesOpen.filter_exact`,
   `InterpMap.Comparable.gac_error_le`, `InterpMap.ComparableOn.gac_error_le`,
   `MisspecExample.chain_error`. The “What else is in the library” appendix (`K3`) is a prose
   overview and `claims.md` lists 10 of these names, but `main.tex` does not name them. Either
   add the missing references or state the narrower scope explicitly.
4. **Still-unresolved minor paper items from the previous review:** the four claim IDs `I13`,
   `K2`, `V4`, `V7` in `claims.md` are still unused (558 of 562 used); `claims.md:88` still writes
   `WholeMetricRival.lean` and `WholeMetricIndep.lean` without the `T/P/` prefix; and
   `check_names.py:5` still hard-codes `/home/user/lean_safe_agent_design`. In addition,
   `check.py` now reports two uncited bibliography entries (`dima2024nonmaximizing`,
   `epstein1983stationary`) and the same stale macro allowlist (46 macro lines; no brace,
   environment, label/reference, citation, table or claim-ID errors).

## 4. Recommended actions

1. Fix the three stale finite-action passages (Section 2.1) and the readings count (Section 2.2).
2. Update the `lakefile.toml` GameTheory comment; keep the README paragraph as it is.
3. Fix `\lean{V_L}` and qualify the E42 computation in the paper; resolve `claims.md:88`, the four
   unused claim IDs, the hard-coded path in `check_names.py`, and the `check.py` allowlist.
4. Decide whether the paper's scope is deliberately the power/rule strands; if so, say so where
   the 58-theorem library is described, rather than leaving 30 main theorems unmentioned.

## Verification limits

This container has Lean 4.33.1 and no `.lake` directory, while the repository pins Lean/Mathlib
4.36.0. No `lake build`, `#print axioms` or kernel check was run. All statements above are from
source inspection, the committed declaration dump, exact text/arithmetic checks, and the fetched
private draft. The three staged `notes/readings.md` fixes were not committed or pushed by this
review.


## 5. Follow-up: Lean 4.36.0 build, full gate, and paper commit `fae3a401`

After the source-level review above, Lean 4.36.0 was installed via elan in `$HOME/.elan` (the
container had 4.33.1) and the Mathlib cache for the pinned v4.36.0 revision was fetched (9,117
files). The kernel results below supersede the “no full Lean build” limitation for the public
checkout at `d2f7e0b31`.

### 5.1 Kernel and gate results

- `lake build`: completed successfully, 19,705 jobs.
- `scripts/gate.sh`: passed with `GATE-OK`. It reported `map: 1778 modules, 56 topics, every
  module has one`; the `SafeAgents` build succeeded; `lake build Trial Audit` completed 22,211
  jobs; `Audit/Axioms.lean` reports `28017 declarations in SafeAgents.*; axioms reached:
  [Quot.sound, Classical.choice, propext]`; `Audit/Sketch.lean` reports `38249 declarations in
  Trial.*; axioms reached: [Quot.sound, Classical.choice, propext]`; `scripts/audit.sh` says
  `audit: ok`.
- An additional kernel check of the 58 main theorems confirms all 58 have type `#check`s as
  expected and `#print axioms` lists only `[propext, Classical.choice, Quot.sound]`.
- The kernel types of the changed declarations confirm the finite-action assumptions are gone:
  `OpenHier.steady_exists` has no `[Finite Ar]`; `HierProposal.own_picked`,
  `OpenHier.limited_picked`, `OpenHier.moveRule_picked`, `HierProposal.own_const_picked`,
  `StepRule.best_exists` and `StepRule.picked_exactly_one` have no `[Finite Ar]` / `[Finite A]`;
  `Constrained.obeys_exists` and `own_obeys_exists` have only `[Finite St]`.
- `#print axioms brouwer_fixed_point` lists only `[propext, Classical.choice, Quot.sound]`; the
  external fixed-point dependency is therefore axiom-clean in the built environment.
- `#check V_L` fails with `unknown identifier V_L`, while `OpenHier.VL` and
  `Hierarchy.metricVL` exist; this confirms the paper's old `\lean{V_L}` index entry was not a
  declaration.
- A kernel check of 42 `Trial` declarations cited in the new readings sections (`Present.*`,
  `OpenHier.*`, `Ramp.*`, `Team.*`, `HierProposal.*`, `isBudget_iff_forall`,
  `Vase.least_in_plays`, etc.) finds no errors and only the three standard axioms.

The three public-repository findings in Section 2 (stale finite-actions prose in
`SafeAgents/Rules/HierProposal.lean`, `notes/readings.md`, `notes/weighted-metric.md`; the stale
`146 entries` count in `notes/readings.md`; and the stale `lakefile.toml` GameTheory comment)
still stand because public `main` remains at `d2f7e0b31`.

### 5.2 Paper draft `fae3a401` (fixed review points)

The new private paper commit `fae3a401` (“Paper draft: review points of 29 December”) resolves the
paper findings of Section 3:

- All 2,004 distinct `\lean{...}` arguments resolve (541 path-valued and 1,463 name-valued), and
  `\lean{V_L}` is gone from the `prop:bitshours` index row; its name and file cells now align.
- `check_names.py` has been given a repository-root argument and a proper source index; it reports
  `2004 names and files in main.tex; 311 rows of the index; 58 main theorems; 34365 declarations`
  and `no errors found`. All 58 main theorems are now named in `main.tex`, and the new
  `tab:libmain` lists the main theorems the paper does not otherwise use.
- `check.py` reports 8,070 lines, 340 labels, 100 citations, `565 of 565 claims used`, no uncited
  entries, and `no errors found`. The four old unused claim IDs (`I13`, `K2`, `V4`, `V7`) are now
  used, and `claims.md:92` has the `T/P/` prefixes.
- The E42 flat/ice example is now marked `\computed` in the text and caption, `claims.md` tags it
  `[computed]`, and the paper has explicit `\byhand` / `\computed` marks with an appendix note
  saying those numbers are not Lean-checked. The new `check_numbers.py` recomputes all 19 marked
  numbers and reports all are in the text; `figures/flat.py` covers the flat figure.
- `main.tex` matches the concatenation of `parts/`, the PDF has 178 pages, and `main.log` has no
  LaTeX errors or undefined references. The only residuals reported by `check.py` are 14 unused
  labels and the one author `\todo` placeholder (`to do: 1`).

A spot-check of the new `tab:libmain` statement descriptions against the corresponding Lean
statements/docstrings (`cut_error_horizon`, `waitValue_roundUp_mem`, `gac_error_le`,
`ComparableOn.gac_error_le`, `prop1b`, `kindForm_iff`, `powerWeight_iff`, `treeView_wf`, etc.)
found no mismatch. The newly added prose on I13 (`TrajPowerAt.*`, `not_TrajPower*`), V4
(`weightTheorem`, `weightTheorem_two`) and V7 (`eventRule_*`, `capRule_*`, `g5_exponent_one`)
also matches its Lean statements. No blocker requiring a decision from the user was encountered.
