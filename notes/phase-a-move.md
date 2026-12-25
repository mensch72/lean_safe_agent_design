# Phase A, step 1: the move of the power strand into the library (specification)

Specification of 15 December 2026 for plan task 3.8, paragraph "Phase A: axioms": "A definition (the
domain in the representation fixed at Checkpoint 2, an abstract object, an operation, an axiom as a
predicate) moves from `Trial/` into `Models/` or `Power/Axioms` at the start of the phase; a theorem
moves when it is proved, since the library admits no `sorry`. Neither is reworded on the way (rule
37)." Frame: plan rules 35, 37 to 39 and 8a, the layout of plan Section 7.3, rulings 78 (a domain is
a class of models), 82 to 85 (the SemiMarkov, Tick and Round domains) and 96 (the core is frozen;
nothing under `SafeAgents/Core/` changes). The move was carried out on the same day as specified
here (Section 7 lists the checks).

**Status marks.** [checked]: checked by a script or by the build on 15 December 2026; [by hand]:
read off by hand.

## 1. The rule

The power strand is `Trial/Power/**` with what it imports from other trial folders:
`Trial/Models/{Discount,World,Goals,Humans}` and
`Trial/Parallel/{Product,Clocks,Relations,TickProduct,SemiMarkovProduct}`, 38 files with 1359
declarations [checked] (a structure counts once, with its fields; `example` commands are not
counted).

A declaration **moves now** if it is a definition, or a theorem whose proof and everything it uses
are free of `sorry` [checked, through the constants each declaration uses], and it is in none of the
groups that stay. **Stays in `Trial/`**:

1. statements whose proofs are left as `sorry`, and what uses them (94);
2. *claims*: closed statements `def … : Prop` (no arguments), the statements of the first theorems
   and of the findings stated as claims (22); they are statements of theorems, which move when they
   are proved;
3. the formulas of the EMPO paper and what reads them (42): `Trial/Power/Axioms/Paper.lean` except
   `discSum`, `paperGAC`, the namespace `SMConcrete` (the paper's formulas on the general layer) and
   the theorems on them in `Trial/Power/RoundCopy.lean`; formulas enter the library in Phase B
   ("axioms first, formulas later", the user, 3 December 2026);
4. examples (162, and 46 `example` commands): the namespaces `RoundExample`, `TickExample`,
   `SemiMarkovExample` and `Toy`, the files `Trial/Power/TickExamples.lean` and
   `Trial/Power/SemiMarkovExamples.lean`, and every `example`;
5. the shape tests of plan task 2.1 (f), `Trial/Power/Shape.lean` (112), which Phase A does not use;
6. the helpers of `Trial/Power/Data.lean` (12), which no moved declaration uses
   (`Trial/Levels/Entity.lean` uses them);
7. `InvariantGeneratorScale` (1): as its docstring records (the check of 14 December 2026), it is
   stronger than the results seen and true by a direct argument not yet in Lean; a result of this
   project is no named hypothesis (rule 8a), so it stays a trial statement until it is a theorem.

Everything else moves: 914 declarations [checked]. The proved findings (the implications between
readings, `ReadingRelationsC` and the others) move as theorems; the *forms* (`GACForm`, `IPSumForm`,
`PPExpForm`, `TPFirstForm` and the others) move as definitions, since they are predicates on the
abstract objects that the statements of the theorems use.

**Verbatim.** A declaration moves as its whole command, with its documentation comment and its
modifiers; an `attribute` command goes with the declaration it names; a section heading (`/-! … -/`)
goes to every file that receives a declaration under it, except four headings that would mislead in
the new place (Section 6). Names, namespaces, statements and proofs are unchanged; the namespaces
are those of the trial (`SafeAgents`, `SafeAgents.EventGameForm` and the others), as in
`Power/Metrics` already, not `SafeAgents.Power`. No exception to rule 37 is needed. The `namespace`,
`section`, `variable` and `open` commands are copied around the declarations they scope; a block
that receives no declaration is left out with its contents.

**Imports.** A new library file imports the modules of what its declarations use: the new modules of
the declarations they use, the library modules they use, and the Mathlib modules of the constants
they use, each found in the compiled environment, then reduced (a module that another import already
brings is left out) [checked]. A trial file from which declarations move imports what it imported
before, with a deleted trial file replaced by the new modules of its declarations and by its own
imports, and the new modules of its own moved declarations, so that it sees every declaration it saw
before; a trial file that keeps only `example` commands adds no declaration and is passed through in
this computation. A trial file from which nothing moves keeps its imports, except an import of a
deleted file.

## 2. Where the declarations go

The layout of plan Section 7.3: model data, domains and operations in `Models/`; the abstract
objects, the axioms as predicates, their readings, the forms and the proved relations in
`Power/Axioms`; the named hypotheses in `Axiomatics/Classical`. Each trial file has a target module;
a declaration whose target is in `Models/` but which reads `Power/Metrics` (the layout forbids that
import to `Models/`) goes to a module of `Power/Axioms` instead:

- the capability of a goal read from the record (`HumanModel.capability`, `HumanModel.cap`, Section
  6.4 of `notes/model-design.md`) reads `gac` and `seqCap`: `Power/Axioms/Capability`;
- weak coverage (ruling 59 (a)) reads `HumanModel.cap`, so the admissible pairs of the Tick and the
  SemiMarkov domain (`TickAdm`, `SemiMarkovAdm`), the SemiMarkov domain on the general layer
  (`semiMarkovDomain`), the inclusions into them and the positivity lemmas on `gac` they use go to
  `Power/Axioms/Domains`; the clauses of the domains (`IsTick`, `IsSemiMarkov`, coverage, goal
  persistence, the inclusions Round ⊂ Tick ⊂ SemiMarkov of the clauses) stay in `Models/Domains`;
- the capabilities of the round copy and the candidate axiom `AxiomRoundCopy`:
  `Power/Axioms/RoundCopy`; the copy itself: `Models/Domains/RoundCopy`.

The representation of domains (`RoundDomain`, `GenDomain`, `roundDomain`, `SubDomain`, `Adm`) and
the two named domains of the axiom files (`RoundModel.GoalsAbsorbing` with `absorbingDomain`;
`coverageDomain`) go to `Models/Domains/Basic`, since the layout puts domains into `Models/Domains`;
nothing of them reads `Power/`. `discSum`, the discounted sum of a sequence, which the forms of
level T use, goes from `Paper.lean` to `Power/Axioms/Common`. The goal sets and the record (layout
row `Models/Goals`) form the new modules `Models/GoalSets` and `Models/Humans` beside the existing
`Models/Goals`, which is not changed. The four named hypotheses other than `InvariantGeneratorScale`
go to `Axiomatics/Classical`, with `finLotteries`.

## 3. Fate of every declaration, by trial file

Counts of declarations; module paths below `SafeAgents/`. A file marked (deleted) keeps nothing and
is removed.

- `Trial/Models/Discount.lean`: 53 to `Models/Discount`; stay: 6 `example` commands.
- `Trial/Models/World.lean` (deleted): 5 to `Models/World`.
- `Trial/Models/Goals.lean`: 17 to `Models/GoalSets`; stay: 1 `example` command.
- `Trial/Models/Humans.lean`: 22 to `Models/Humans`, 2 to `Power/Axioms/Capability`; stay: 2
  `example` commands.
- `Trial/Power/Waypoints.lean` (deleted): 2 to `Models/Waypoints`.
- `Trial/Power/Round.lean`: 67 to `Models/Round`; stay: 15 examples, 6 with `sorry`, 6 `example`
  commands.
- `Trial/Power/Operations.lean`: 61 to `Models/Domains/Operations`; stay: 2 examples, 4 with
  `sorry`.
- `Trial/Parallel/Product.lean`: 30 to `Models/Domains/Parallel/Product`; stay: 4 with `sorry`.
- `Trial/Parallel/Clocks.lean`: 15 to `Models/Domains/Parallel/Clocks`; stay: 8 with `sorry`.
- `Trial/Parallel/Relations.lean`: 7 to `Models/Domains/Parallel/Relations`; stay: 6 with `sorry`.
- `Trial/Power/TickDomain.lean` (deleted): 20 to `Models/Domains/Tick`, 13 to
  `Power/Axioms/Domains`.
- `Trial/Power/Objects.lean`: 33 to `Power/Axioms/Objects`; stay: 1 `example` command.
- `Trial/Power/Axioms/Common.lean` (deleted): 16 to `Power/Axioms/Common`, 5 to
  `Models/Domains/Basic`.
- `Trial/Power/SemiMarkovDomain.lean` (deleted): 15 to `Models/Domains/SemiMarkov`, 6 to
  `Power/Axioms/Domains`.
- `Trial/Parallel/TickProduct.lean`: 12 to `Models/Domains/Parallel/TickProduct`; stay: 7 with
  `sorry`.
- `Trial/Parallel/SemiMarkovProduct.lean`: stay: 7 with `sorry`.
- `Trial/Power/Axioms/C.lean` (deleted): 23 to `Power/Axioms/C`.
- `Trial/Power/Axioms/Gadgets.lean` (deleted): 6 to `Power/Axioms/Gadgets`.
- `Trial/Power/Axioms/I.lean` (deleted): 34 to `Power/Axioms/I`.
- `Trial/Power/Axioms/P.lean` (deleted): 34 to `Power/Axioms/P`.
- `Trial/Power/Axioms/T.lean` (deleted): 25 to `Power/Axioms/T`.
- `Trial/Power/Axioms/Duration.lean`: 20 to `Power/Axioms/Duration`; stay: 1 with `sorry`.
- `Trial/Power/Axioms/L.lean` (deleted): 22 to `Power/Axioms/L`.
- `Trial/Power/Axioms/Paper.lean`: 1 to `Power/Axioms/Common`; stay: 14 formulas.
- `Trial/Power/Axioms/FirstTheorems.lean`: 5 to `Axiomatics/Classical`, 8 to
  `Power/Axioms/FirstTheorems`; stay: 4 claims, 1 by rule 8a.
- `Trial/Power/Axioms/Findings.lean`: 15 to `Power/Axioms/Findings`, 2 to `Models/Domains/Basic`;
  stay: 33 with `sorry`, 4 claims.
- `Trial/Power/Axioms/Parallel.lean`: 13 to `Power/Axioms/Parallel`, 1 to `Models/Domains/Basic`;
  stay: 1 formula, 1 claim.
- `Trial/Power/Axioms/Weighted.lean` (deleted): 35 to `Power/Axioms/Weighted`.
- `Trial/Power/Bases.lean`: 37 to `Power/Axioms/Bases`; stay: 1 with `sorry`.
- `Trial/Power/Data.lean`: stay: 12 helpers, 8 examples.
- `Trial/Power/TickModel.lean`: 22 to `Models/Domains/TickModel`; stay: 6 with `sorry`.
- `Trial/Power/SemiMarkovModel.lean`: 24 to `Models/Domains/SemiMarkovModel`; stay: 7 with `sorry`.
- `Trial/Power/TickReadings.lean`: 68 to `Power/Axioms/TickReadings`; stay: 2 with `sorry`, 6
  claims.
- `Trial/Power/SemiMarkovReadings.lean`: 65 to `Power/Axioms/SemiMarkovReadings`; stay: 14 formulas,
  2 with `sorry`, 7 claims.
- `Trial/Power/SemiMarkovExamples.lean`: stay: 45 examples, 3 `example` commands.
- `Trial/Power/RoundCopy.lean`: 38 to `Models/Domains/RoundCopy`, 15 to `Power/Axioms/RoundCopy`;
  stay: 13 formulas, 1 example.
- `Trial/Power/Shape.lean`: stay: 112 tests.
- `Trial/Power/TickExamples.lean`: stay: 91 examples, 27 `example` commands.

The declarations that stay, by name [checked]:

- `sorry`: `RoundForm.toGame_wf`, `RoundForm.toGame_waypointBeforeEnd`,
  `RoundForm.probAtDraws_of_isJoint`, `RoundForm.toGame_nextWaypointAt`,
  `RoundModel.toGame_isRound`, `RoundModel.toGame_inRoundDomain` (Round); `RoundModel.addHuman_wf`,
  `RoundModel.prod_wf`, `RoundModel.prod_stepLaw`, `IsRound.prod_nextWaypointAt` (Operations);
  `EventGameForm.parA_rankLaw`, `parA_timeInState`, `parA_waypointBeforeEnd`, `parA_wf` (Product);
  `EventGameForm.parC_rankLaw`, `parC_rates`, `parC_wf`, `parC_gac_terminal_right`,
  `parC_gac_pair_ge`, `parC_gac_pair_eq_rate_zero`, `parC_gac_and_add_or`, `parC_gac_decided`
  (Clocks); `parA_sync_round`, `parA_sync_gac`, `parA_stateAt_prod`, `parA_statesAt_prod`,
  `parA_gac_pair_ge`, `parA_gac_decided` (Relations); `EventGameForm.parA_eventPersistent`,
  `parA_isTick`, `parA_weak_of_persistent`, `parA_static_cap`, `parA_decided_cap`, `parA_pair_ge`,
  `syncProd_isTick` (TickProduct); the seven statements of `SemiMarkovProduct.lean`;
  `Duration.FindingTicks`; the 33 findings stated as theorems in `Findings.lean`
  (`ConflictI7Coverage` to `PaperTLCorrected`, and `ReadingRelationsTFirst`);
  `gacMinOver_le_profile` (Bases); `TickModel.toWorld_isTick`, `addHuman_weak`, `delay_weak`,
  `delay_cap`, `insertCopy_weak`, `insertCopy_cap` and the seven like statements of
  `SemiMarkovModel`; `FindingC3StatesC1c`, `FindingC4aC3t` and their `SM` forms (Readings).
- claims: `FirstTheoremGAC`, `FirstTheoremIP`, `FirstTheoremIP4S`, `FirstTheoremIP34E`,
  `FirstTheoremIPZ`; `ConflictC3I7Absorbing`, `PaperL2bFails`, `PaperL3bFails`, `FindingC1aFromC4a`;
  `TickFirstTheoremGAC`, `FindingI6nI2aTick`, `FindingI6aPowerWC`, `FindingP5aExpWC`, `TickZ2`,
  `TickP8Z`; `SMFirstTheoremGAC`, `FindingI6nI2aSM`, `FindingI6aPowerSM`, `FindingI6dPowerSM`,
  `FindingP5aExpSM`, `SMZ2`, `SMP8Z`.
- formulas: `paperC`, `ldSumIP`, `paperI`, `ldSumPP`, `paperP`, `paperT`, `paperL`, `paperIP`,
  `paperPP`, `paperTP`, `paperLP`, `PaperRange`, `counterI`, `counterP`; `paperGAC`; `SMConcrete.*`
  (14 in the Readings, 13 in RoundCopy).
- examples: `RoundExample.*` (17: 15 in Round, `chanceToHuman` and
  `syncProd_not_hidden_of_not_injective` in Operations), `Toy.*` (8),
  `SemiMarkovExample.Ungraded.copy_isTick` (RoundCopy), and the two example files.

## 4. The new modules, in the order of their imports

Each line: the module, the number of declarations it receives, its imports [checked].

- `Axiomatics/Classical` (5): `Mathlib.Analysis.SpecialFunctions.Log.Base`.
- `Models/Discount` (53): `Core/Wait`.
- `Models/World` (5): `Core/Fin`, `Models/Discount`.
- `Models/GoalSets` (17): `Models/Goals`, `Models/World`.
- `Models/Humans` (22): `Models/GoalSets`.
- `Models/Round` (67): `Models/Humans`.
- `Models/Domains/Basic` (8): `Models/Round`.
- `Models/Domains/Operations` (61): `Models/Round`.
- `Models/Domains/Parallel/Product` (30): `Models/Domains/Operations`.
- `Models/Domains/Parallel/Clocks` (15): `Models/Domains/Parallel/Product`.
- `Models/Domains/Parallel/Relations` (7): `Models/Domains/Parallel/Product`.
- `Models/Domains/Tick` (20): `Models/Domains/Parallel/Clocks`, `Models/Domains/Parallel/Relations`.
- `Models/Domains/Parallel/TickProduct` (12): `Models/Domains/Tick`.
- `Models/Domains/RoundCopy` (38): `Models/Domains/Tick`.
- `Models/Domains/SemiMarkov` (15): `Models/Domains/Tick`.
- `Models/Domains/TickModel` (22): `Models/Domains/Operations`.
- `Models/Domains/SemiMarkovModel` (24): `Models/Domains/TickModel`.
- `Models/Waypoints` (2): `Core/Fin`.
- `Power/Axioms/Common` (17): `Models/Domains/Operations`.
- `Power/Axioms/Gadgets` (6): `Models/Domains/Operations`.
- `Power/Axioms/Objects` (33): `Models/Round`.
- `Power/Axioms/P` (34): `Models/Domains/Basic`, `Power/Axioms/Common`, `Power/Axioms/Gadgets`,
  `Power/Axioms/Objects`.
- `Power/Axioms/L` (22): `Power/Axioms/P`.
- `Power/Axioms/Bases` (37): `Power/Axioms/L`.
- `Power/Axioms/C` (23): `Models/Domains/Basic`, `Power/Axioms/Common`, `Power/Axioms/Objects`.
- `Power/Axioms/Capability` (2): `Models/Humans`, `Power/Metrics`.
- `Power/Axioms/Domains` (19): `Models/Domains/Basic`, `Models/Domains/SemiMarkov`,
  `Power/Axioms/Capability`.
- `Power/Axioms/T` (25): `Models/Domains/Basic`, `Power/Axioms/Common`, `Power/Axioms/Gadgets`,
  `Power/Axioms/Objects`.
- `Power/Axioms/Duration` (20): `Power/Axioms/T`.
- `Power/Axioms/I` (34): `Models/Domains/Basic`, `Power/Axioms/Common`, `Power/Axioms/Gadgets`,
  `Power/Axioms/Objects`.
- `Power/Axioms/Findings` (15): `Power/Axioms/C`, `Power/Axioms/I`, `Power/Axioms/L`,
  `Power/Axioms/T`.
- `Power/Axioms/FirstTheorems` (8): `Axiomatics/Classical`, `Models/Domains/Basic`,
  `Power/Axioms/Objects`.
- `Power/Axioms/Parallel` (13): `Models/Domains/Basic`, `Models/Domains/Parallel/Clocks`,
  `Power/Axioms/Objects`.
- `Power/Axioms/TickReadings` (68): `Models/Domains/Parallel/TickProduct`,
  `Models/Domains/TickModel`, `Power/Axioms/Common`, `Power/Axioms/Domains`, `Power/Axioms/Objects`.
- `Power/Axioms/RoundCopy` (15): `Models/Domains/RoundCopy`, `Power/Axioms/TickReadings`.
- `Power/Axioms/SemiMarkovReadings` (65): `Models/Domains/SemiMarkovModel`, `Power/Axioms/Parallel`,
  `Power/Axioms/TickReadings`.
- `Power/Axioms/Weighted` (35): `Power/Axioms/P`.

The root files import them: `SafeAgents/Models.lean` the modules of `Models/`,
`SafeAgents/Power.lean` those of `Power/Axioms`, `SafeAgents/Axiomatics.lean` (which already imports
`Axiomatics/Steps`) `Axiomatics/Classical`; `SafeAgents.lean` imports all three roots.

## 5. The trial files after the move

- **Deleted** (everything moves): `Trial/Models/World.lean`, `Trial/Power/Waypoints.lean`,
  `Trial/Power/TickDomain.lean`, `Trial/Power/SemiMarkovDomain.lean`,
  `Trial/Power/Axioms/{Common,Gadgets,C,I,P,T,L,Weighted}.lean`.
- **Reduced** (21 files): what stays, in the original order, with the original header and one
  inserted paragraph that names the new modules and says what stays.
- **Unchanged** except imports of deleted files: `Trial/Parallel/SemiMarkovProduct.lean`,
  `Trial/Power/SemiMarkovExamples.lean`; **unchanged**: `Trial/Power/Shape.lean`,
  `Trial/Power/Data.lean`, `Trial/Power/TickExamples.lean`.
- Outside the strand, `Audit/Sketch.lean` no longer imports `Trial.Power.Waypoints` (its
  declarations are in the library and audited by `Audit/Axioms.lean`); the other importers
  (`Trial/Models/Inputs.lean`, `Trial/Steer/Sequential.lean`, `Trial/Levels/Entity.lean`,
  `Trial/Parallel/Examples.lean`, `Trial/Examples/Design.lean`, `Trial/CIRL/Utility.lean`) import
  files that remain and do not change.

`Trial/README.md` and `NAMES.md` give the new places. No located citation of the documents
(`scripts/check_cites.py`) points to a moved declaration, so `--fix` has nothing to rewrite. The
notes, the plan and `HANDOVER.md` name trial files of the strand in their records of earlier steps;
those records are left as they are.

## 6. Section headings left out

Four section headings of the trial are not copied into one of the new modules, since there they
would head declarations they do not describe: "The EMPO paper's formulas as objects" (`Paper.lean`,
over `discSum`, in `Power/Axioms/Common`); "The conflicts of (I7) and (P8) with the levels below"
(`Findings.lean`, over `absorbingDomain`) and "The corrected statement of Proposition 2 in the world
model with continuous time" (`Parallel.lean`, over `coverageDomain`), both in
`Models/Domains/Basic`; "Weak coverage keeps the paper's metrics finite" (`TickDomain.lean`, over
`EventGameForm.expect_moveLawAt`, in `Models/Domains/Tick`). The headings stay where the trial keeps
declarations under them.

## 7. Checks

- **Text** [checked]: every moved declaration, with its documentation comment and its attributes,
  occurs in its new module as often as in the trial file it came from, character for character; what
  is new in a module is its header, the copied `namespace`, `section`, `variable` and `open`
  commands, and its imports. No moved text contains `sorry`, `admit` or `native_decide`, and no line
  of the library declares an `axiom`.
- **Counts** [checked]: 914 declarations move and 445 stay (94 + 22 + 42 + 162 + 112 + 12 + 1), 1359
  in all; no declaration is lost or added, and every one moves to one module.
- **Imports and layers** [checked]: no cycle among the new modules; `python3
  scripts/check_sources.py`: "ok (53 files)", so every library file is reachable from
  `SafeAgents.lean`, no library file imports `Trial`, and the layers hold.
- **Builds** [checked]: `lake build`: "Build completed successfully (18358 jobs)", without warnings;
  `lake build Trial Audit`: completed, with no warnings in the strand other than "declaration uses
  `sorry`".
- **Audit** [checked]: `Audit/Axioms.lean`: "audit: 4040 declarations in SafeAgents.*; axioms
  reached: [Quot.sound, Classical.choice, propext]" (1628 before the move; the count includes the
  declarations that the compiler generates); `Audit/Sketch.lean`: "audit: 2316 declarations in
  Trial.*; axioms reached: [Quot.sound, Classical.choice, propext]" (2565 before; it audits only the
  trial files without `sorry` that it imports, and the declarations of `Trial/Models/Discount.lean`
  and `Trial/Power/Waypoints.lean` are now counted above); `scripts/audit.sh`: "audit: ok".
- **`sorry`** [checked]: none in the library; the warnings "declaration uses `sorry`" of `lake build
  Trial Audit`: 152 before and 152 after the move, 93 of them in the strand before and after.
- **Citations** [checked]: `python3 scripts/check_cites.py --lib SafeAgents --lib Trial`: "113
  citation(s) in 37 document(s) checked against the source text (4608 declarations): ok" (111 in 36
  documents before this note; no document changed by `--fix`).

## 8. The examples of the domains: now or later

Recommended: **later**, when the statements they illustrate are proved. The examples
(`Trial/Power/TickExamples.lean`, `Trial/Power/SemiMarkovExamples.lean`, the namespace
`RoundExample`) are free of `sorry` and could move to `SafeAgents/Examples/` now (layer 4 imports
everything). But most of them evaluate the paper's formulas or witness findings and counter-models
of trial statements (weak coverage lost by the race product, the readings that fail), which stay in
`Trial/` until Phase A proves or corrects them (rulings 97 and 98 already change statements on the
Round domain), and the layout's `Examples/` holds the exact examples of the paper's situations, not
tests of statements. Moved together with the theorems they illustrate, they would not have to be
moved twice.

## 9. Points for the main session and the user

1. **`Power/Axioms` imports `Power/Metrics`** (`Power/Axioms/Capability` reads `gac`, `seqCap`),
   because weak coverage, and with it the admissible pairs of the Tick and SemiMarkov domains and
   `semiMarkovDomain`, read the capability. The layout table gives `Power/Axioms` the dependencies
   `Models/` and `Axiomatics/Classical` only, and lets `Power/Metrics` import `Power/Axioms` from
   Phase A on; at the level of modules no cycle arises while `Power/Metrics.lean` imports no module
   of `Power/Axioms`. Alternative, later and without renaming: move `gac`, `gacBelow`, `hit`,
   `seqCap` and what they need from `Power/Metrics` to `Models/`, and the capability-reading parts
   after them. No decision is needed for this step.
2. **Order of the layout rows.** The table lists `Models/Round` as depending on `Models/Domains`;
   the move needs the opposite (the operations and the Tick and SemiMarkov types are on
   `RoundModel`). The table may also name the new modules (Section 4).
3. **Named hypotheses.** Four of the five moved to `Axiomatics/Classical` as the plan asks. As their
   docstrings record, they are implied by the cited results rather than stated exactly as there,
   which rule 8a asks: `QuasiArithRepSeq` and `QuasiArithRepLottery` leave out the uniqueness
   clause, `QuasiArithRepLottery` asks `OrdConnected`, which its source does not need, and
   `AdditiveOuter` follows from Cauchy's result by an elementary step. Plan task 2.1 (e) schedules
   their replacement in Phase A by the forms the domain delivers. `InvariantGeneratorScale` stays in
   `Trial/` (rule 8a, Section 1). To decide: whether these four may stay in `Axiomatics/Classical`
   in this form until then.
   *Decided* (ruling 99, 15 December 2026): they stay in this form until then.
   *Since* (25 December 2026): all five are proved (`quasiArithRepSeq_holds`,
   `quasiArithRepLottery_holds`, `invariantGeneratorShift_holds`, `invariantGeneratorScale_holds`,
   `additiveOuter_holds`; `SafeAgents/Axiomatics/ClassicalProofs*.lean`); the four definitions stay
   in `Classical.lean`, and `InvariantGeneratorScale` stands beside its proof
   (`ClassicalProofsScale.lean`).
4. **Examples later** (Section 8).
5. **Library comments that name trial files, unchanged by rule 37.** Two documentation comments of
   moved declarations point into the trial: the section heading over `HumanModel.capability` in
   `Power/Axioms/Capability` names `capabilityRepl` (`Trial/Models/Inputs.lean`), and the docstring
   of `IsRound.toTick'` in `Models/Domains/SemiMarkov` names the example
   `SemiMarkovExample.Ungraded.no_time` and the copy of that example (`Trial/Power/RoundCopy.lean`).
   Both still hold, since what they name stays in the trial; they can be reworded when it moves. The
   header of each new module names the trial files it came from. The headers of the reduced trial
   files are kept and describe what they held before; their inserted paragraph says what moved.

## 10. Changes after the move

- 15 December 2026, ruling 100: `SMIPSumForm` and `TickIPSumForm` ask `F` continuous and strictly
  increasing on the positive reals, not `StrictMono F` on the whole line (a slip of the trial).
- 15 December 2026, under the standing rule (`HANDOVER.md`, Section 7; the same slip as ruling
  100): `SMPPSumForm` and `TickPPSumForm` ask `f` continuous on the line and `F` strictly
  increasing on the set of the sums of the realised profiles, not `StrictMono F` on the whole line
  with nothing of `f`, which the EMPO paper's `P` cannot meet (`notes/phase-a-gac-ip.md`,
  Section 12).
- 15 December 2026, step T1 of Phase A: the claim `FirstTheoremGAC` is proved and has moved,
  unchanged, to `SafeAgents/Power/Axioms/FirstGAC.lean`, with the theorem `firstTheoremGAC`; it
  is no longer among the claims that stay (Section 3).
- 15 December 2026, step T3 of Phase A: `RealisedCap`, `IPLogFormConvexRealised` and the claim
  `FirstTheoremIP4SRound` have moved, unchanged, to `SafeAgents/Power/Axioms/FirstIP.lean`, with
  the theorem `firstTheoremIP4SRound`; `FirstTheoremIP4S` stays in the trial.
- 15 December 2026: `FindingProfileHasOne` and `FindingI6aEmpty` are proved (agent S3S) and have
  moved, with their statements unchanged, to `SafeAgents/Power/Axioms/Findings.lean`.
- 15 December 2026, step T5 of Phase A: `PaperCSatisfies` is proved and has moved, with its
  statement unchanged, within the trial to `Trial/Power/Axioms/PaperC.lean`; it stays in the trial
  with the paper's formulas (Section 1, group 3) until Phase B.
- Later moves are recorded with their steps, not here. Of the claims and formulas that Section 3
  lists as staying, `ConflictC3I7Absorbing`, `FindingC1aFromC4a`, `FindingI6aPowerWC`,
  `FindingI6aPowerSM`, `FindingI6dPowerSM` and `paperGAC` are in the library now; the statements
  left with `sorry` there are since proved, or refuted and restated under other names.
