# Notes on `responsibility_theory` (plan task 0.3)

Draft for `notes/responsibility_theory.md`, 3 December 2026. Status: for Checkpoint 0; Section 4.5 holds
the measurements of the trial build and of the dependency probe.

**Status after Checkpoint 0.** The user answered question A1 on 3 December 2026 with option C,
changed so that the copy is the live one: the library's Lean sources are now the Lake library
`Responsibility` of the framework repository, and the original repository is frozen (plan
Section 8.6). The recommendations of Section 5 below are kept as written.

**Publication note.** This draft is written so that it can go into the public repository. It
therefore gives no details of the state of the paper that the library backs and does not
name the library's export repository. Those details are in the private report `rt-process.md`
(its Sections 1.2, 1.7 and 5), which must stay in private storage.

## 0. Sources, method, conventions

- Inputs: the reports `rt-core.md`, `rt-results.md`, `rt-process.md` in `/home/user/stage0/reports/`.
  Each ends with a section "Verification" by an independent checker. No claim of a report was
  refuted; partly confirmed claims are carried here in their corrected form.
- Own checks: every statement on which a recommendation rests was re-read in the sources
  (2 and 3 December). Nothing was compiled; no Lean, Lake or elan command was run. Counts come from
  text search and from a walk of the `import` lines.
- The library was read at commit `3b9918d` (branch `main`, `git log`).
- Abbreviations. `RT/` = the working repository `responsibility_theory`
  (`/home/user/responsibility_theory`). Lean paths without a prefix are relative to
  `RT/Responsibility/` (`Tree.lean` = `RT/Responsibility/Tree.lean`); `R/` =
  `RT/Responsibility/Results/`. `FW/` = the framework repository (`/home/user/lean_safe_agent_design`);
  "plan l. n" = line n of `FW/plan.md`. `GT/` = `/home/user/elazarg/gametheory`. `TC/` = the sources
  of the Lean `v4.36.0` toolchain. "Closure n" = number of library modules that a module imports
  transitively, itself included (my script over the `import` lines).
- "H&H" = Heitzig and Hiller (2020); the paper's source is `RT/eap_responsibility.tex`.
- Statements are marked **Fact**, **Proposal**, **Guess** or **Not established** where the kind is
  not obvious from the context.

## 1. The library at a glance (facts)

| Item | Value | Source |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.35.0-rc3` | `RT/lean-toolchain` |
| Mathlib | tag `v4.35.0-rc3`, commit `c55e6e78` | `RT/lakefile.toml:14`; `RT/lake-manifest.json` |
| Lake package / library | `responsibility` / `Responsibility` | `RT/lakefile.toml:1`, `:16`–`17` |
| Lean options | `pp.unicode.fun`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`; the same three as in the framework | `RT/lakefile.toml:6`–`9`; `FW/lakefile.toml:6`–`9` |
| Framework and GameTheory | Lean `v4.36.0`, Mathlib tag `v4.36.0` (commit `fc4f59e5` in the framework's manifest) | `FW/lean-toolchain`; `FW/lakefile.toml:14`; `FW/lake-manifest.json`; `GT/lean-toolchain`; `GT/lakefile.lean:42` |
| Files | 342 `.lean` files under `RT/Responsibility/`; 341 are imported by the root file `RT/Responsibility.lean` (332 import lines); one is not (`Examples/clbodm_GA_Standalone.lean`) | counted; `RT/paper_v2/supplement/S4_repository.tex:13`–`14` |
| Lines | 125,290 in the 342 built modules (root file included) | my script; same figure from `RT/tools/lean_stats.py` in `rt-results.md` |
| Namespace | every declaration is inside `namespace Responsibility` | `Tree.lean:35`; `InfoModel.lean:24`; `RF.lean:18`, `:62` |
| Universes | `Type` throughout (`Ix`, `Sig.Y`, `GTree S O K`); only `lmin`/`lmax` are universe polymorphic | `Tree.lean:40`, `:98`, `:131`; `ListMinMax.lean:19` |
| Module system | none of the 343 files (342 and the root file) starts with `module` | text search |
| `sorry`, `native_decide`, added axioms | none in `RT/Responsibility/` and the root file | text search; `RT/THEOREMS.md:4`–`8` |
| Kernel computations | 1,880 occurrences of `decide +kernel` in 152 files; single files need 8 to 12 GB | `rt-results.md` Section 3; `RT/HANDOVER.md:531`, `:652` |
| Licence | Apache License 2.0; the file is identical to GameTheory's; no Lean file has a copyright header; the appendix template of the licence is unfilled | `RT/LICENSE` (`:189`); `diff -q` with `GT/LICENSE`; 0 hits for "Copyright" under `RT/Responsibility/` |

Sizes by directory (`RT/tools/lean_stats.py`, reported in `rt-results.md` Section 1 and confirmed by
its verification):

| Directory | Files | Lines | Theorems |
|---|---:|---:|---:|
| core (`ListMinMax`, `Tree`, `Likelihood`, `InfoModel`, `Values`, `RF`, and `PRIMA.lean`) | 7 | 1,273 | 104 |
| `Transform/` | 2 | 423 | 7 |
| `Axioms/` | 4 | 650 | 1 |
| `Examples/` | 5 (+1 outside the build) | 1,163 | 226 |
| `PRIMA/` | 7 | 2,774 | 307 |
| `Results/` | 316 | 118,675 | 11,224 |

## 2. Inventory (a)

**Result in one sentence.** Nothing needs a rename. The six core files, `Transform/` and `Axioms/`
can be imported as they are; `Results/` is reused module by module, on demand; `PRIMA/`, the root
file and the stand-alone example are not needed.

Clash check (fact): the names `lmin`, `lmax`, `pmin`, `pmax`, `rmin`, `rmax`, `cmax`, `likeAt`,
`GTree`, `InfoModel`, `OwnerMap`, `positionsWithLabel` do not occur as declarations in Mathlib
`v4.36.0` or in GameTheory, and neither has a namespace `Responsibility` (`rt-core.md` Section 5,
confirmed; my search for `namespace Responsibility` found nothing). Mathlib has root-level `Group`
and `Path`, and GameTheory has `GameTheory.Profile` (`GT/GameTheory/Core/Signature.lean:45`). The
library's `Group`, `Path`, `Event`, `Step`, `Profile`, `Res` (`Tree.lean:118`–`274`) are therefore
safe only while the namespace `Responsibility` is not opened. That `open Responsibility` makes
`Group` and `Path` ambiguous follows from Lean's name resolution; it was not tested.

| Unit | Size; closure | Content | Judgement | Reason |
|---|---|---|---|---|
| `RT/Responsibility.lean` (root file) | 332 import lines | imports every module | not needed | importing it pulls in 341 modules with all kernel computations; import single modules instead |
| `ListMinMax.lean` | 220 lines; `import Mathlib` (`:1`) | `lmin`, `lmax` over lists (`:22`, `:27`), with `0` on the empty list, and their order lemmas (`:109`–`218`) | reuse as it is | needed wherever the library's measures occur. For the framework's own statements Mathlib's `Finset.inf'`/`sup'` are the standard choice (proposal), because the value `0` on the empty list is a convention made for kernel evaluation (`ListMinMax.lean:9`–`11`) |
| `Tree.lean` | 341 lines; closure 2 | index shapes `Ix`, signatures `Sig`, `GTree`, `Step`, `Path`, `GTree.wfB`/`WF`, `Profile`, `Res` and their enumerations | reuse as it is; names connected in `NAMES.md` | the target of the extensive-form view; see the clash check for the short names |
| `InfoModel.lean` | 62 lines; closure 3 | `InfoModel` with the two models `ownerInfo` (`:39`) and `groupRecall` (`:56`); `Path.gHist` (`:46`) | reuse as it is | these are the library's two group-information models; neither is the plan's "product of the members' information maps" (Section 6, E14) |
| `Likelihood.lean` | 148 lines; closure 3 | `like` (`:22`), `likeAt` (`:96`), the `wf_*_iff` lemmas, bounds in [0, 1] | reuse as it is | `like` is the quantity that the unfolding's correctness theorem must match |
| `Values.lean` | 368 lines; closure 5 | `pmin`, `pmax`, `rmin`, `rmax`, `cmax` (`:36`–`44`); γ, λ, μ, ρ, influence (`:153`–`221`) | reuse as it is | use qualified names: `gamma`, `mu`, `lam`, `rho` share their letters with EMPO parameters (no declaration clashes) |
| `RF.lean` | 118 lines; closure 6 (1,257 lines) | H&H's variants 0 to 4 as functions (`:35`–`58`) and as objects `clbodm`, `lbods`, `quwods`, `odquws`, `odquwns : RF K` (`:92`–`116`); `InfoModels` (`:82`) | reuse as it is | the cheapest degrees to apply in trial task 2.3 |
| `Transform/` (`Ctx`, `Local`) | 423 lines; closures 7 and 8 | `SigHom`, `GTree.relabel` (`Transform/Ctx.lean:29`, `:61`); the local rewrites behind the invariance axioms, e.g. `Reindex`, `IZP` (`Transform/Local.lean:29`, `:61`); `GTree.mapO` (`:246`) | reuse as it is | needed to state that encoding choices of the unfolding (label names, branch order) do not change values |
| `Axioms/` (`Basic`, `Axioms`, `NRVSum`, `Paradigmatic`) | 650 lines; closure of `Axioms.Axioms` 10 (2,180 lines) | `RF.InvariantUnder` (`Axioms/Basic.lean:89`), `GTree.SameShape` (`:107`), the axioms as predicates on `RF K` (e.g. `Relabel`, `Reindex`, `Axioms/Axioms.lean:55`, `:78`) | reuse as it is | `Paradigmatic` imports `Examples/Fig1` and `Fig1cd` (`Axioms/Paradigmatic.lean:1`–`3`); `NRVSum` imports `Mathlib.Order.Partition.Finpartition` |
| `Results/`: infrastructure (`Lemmas`, `General`, `Sim`, `GlobalSim`, `ReachSim*`, `AddLabel`, `Recursion`, `TreeIso`, `TIsoBase`, `Convention`, `Logic`) | 12 files, 6,797 lines | recursion for γ, renaming of trees (`TIso`, `RF.IsoInv`), the conventions `GTree.NoUnary` | reuse as it is | first needs of the view: `Convention` (closure 11), `TIsoBase` (21), `Recursion` (22), `TreeIso` (61) |
| `Results/`: lifting (`Cast*`, `LiftK`, `LiftK2`, `ClaimsK`, `ConsistencyK`, `PContNegK`) | 24 files, 7,793 lines | transfer along field embeddings and the lifted verdicts (Section 3) | reuse as it is, for responsibility only | specific to `GTree` and `RF`; closures from 79 (`CastTransport`) to 220 (`ConsistencyK`); not usable for the framework's `Core/` |
| `Results/`: recall (`Recall*`) | 14 files, 8,548 lines | `GTree.PerfectGroupRecall`, `GTree.chanceLate`, `GTree.ReachUnique` (`R/RecallJFR.lean:57`–`91`), `GTree.pgrB` (`:1051`), weak forms of the axioms under recall | reuse as it is (Stage 4.3) | the predicates sit behind 96 other modules (closure of `RecallJFR` 97, 49,446 lines) |
| `Results/`: measure constructions and the main measure (`Closure`, `LabelClosure`, `IGCminus`, `Cap`, …; `Weighted*`, `PAMweighted`) | 22 and 10 files | `RF.closure`, `RF.atomClosure` (`R/IGCminus.lean:249`), `eodpsuw`, `eodpsuw_t` (`R/Weighted.lean:152`, `:158`) | reuse as it is, on demand | needed only if the measure chosen for Stage 4 is a closure or the paper's main measure `eodpsuw_t` (closure 91, 45,075 lines) |
| `Results/`: H&H's tables (`Table1`, `Prop2*`, `Printed`, `Voting`, `Majority`, `Family`, `Separation`) | 8 files, 3,241 lines | verdicts on H&H's variants (Proposition 1 and 2, Table 2) | reuse as it is, on demand | light: closures 14 (`Table1`), 20 (`Prop2`), 21 (`Printed`) |
| `Results/`: per-axiom files, orbit files, batches (`Gaps*`, `Sweep*`, `Claims*`), `eodksuw`, `Variant_*`, `ForwardF`, impossibility theorems | about 226 files | verdicts for single measures and axioms; most kernel computations | not needed at first; reuse as it is where one theorem is applied | heavy to build (Section 1); Lake compiles a module only when something imports it |
| `Examples/` (`Fig1`, `Fig1cd`, `Climate`, `Counterexamples`, `Hook`) | 1,163 lines; closures 7, 7, 7, 7, 93 | the H&H figures and the hook tree, with values computed by the kernel | reuse as it is | the plan's own `Examples/` lists "the Heitzig–Hiller figures" (plan l. 1132): they exist here and need not be rebuilt |
| `Examples/clbodm_GA_Standalone.lean` | outside the build | a self-contained copy of one proof, importing only Mathlib | not needed | as written it declares `inductive GTree (S : Sig) (O : Type)` with constructors of type `GTree S O ℚ` (`:109`–`110`), which is ill-typed; a defect of that file, independent of the Lean version |
| `PRIMA/` and `PRIMA.lean` | 7 files, 2,774 lines; closure of `PRIMA` 131 | Hiller, Israel and Heitzig (PRIMA 2022): member contributions, aggregation functions, outcome axioms, composite measures (`PRIMA.lean:9`–`16`) | not needed | no stage of the plan uses it. `PRIMA/Agg.lean` (439 lines, imports only Mathlib) is general: aggregation functions on `List K` |
| `RT/tools/genericK/` | 29 files | scripts that carried out the change from ℚ to `K` in this repository | not needed | repository-specific (`rt-core.md` Section 3, verified) |
| `RT/tools/browser/`, `check_cites.py`, `check_paper_names.py`, `CheckRat.lean`, `lean_stats.py` | — | tooling | copy the design, not the files | Section 8 |

**Proposal on aliases** (plan item 25, l. 1525–1527). Start with no Lean-level aliases. Framework
files refer to the library by qualified names (`Responsibility.GTree`, `Responsibility.Path`) and
never open the namespace at file level; `NAMES.md` records the vocabulary (position = `Path`,
undesired outcome set = `Event`, pure profile = `Profile`, resolution = `Res`, coalition = `Group`).
Add an alias only when trial task 2.3 shows a need, and check first how it is displayed: the
library's own note warns that "an `abbrev` alone may be unfolded in displayed types"
(`RT/HANDOVER.md:383`–`385`).

## 3. Generic-field set-up and transfer lemmas (b)

### 3.1 Facts

- **Set-up.** There is no class or abbreviation for the scalars, only the variable bundle
  `[Field K] [LinearOrder K] [IsStrictOrderedRing K]` (`Likelihood.lean:18`; `RF.lean:20`). `K` is
  the third parameter of `GTree` and the parameter of `RF` (`Tree.lean:131`; `RF.lean:73`). Minima
  and maxima need only `[LinearOrder K] [Zero K]` (`ListMinMax.lean:19`); `GTree.wfB` needs
  `[Field K] [LinearOrder K]` (`Tree.lean:228`); the types `GTree`, `Path`, `Res`, `Profile`,
  `InfoModel`, `RF` assume nothing about `K`. There is no default `K := ℚ` and no default instance
  (`RT/paper_v2/GENERIC_FIELD.md:22`–`25`, `:36`–`37`); two docstrings still say otherwise
  (`RF.lean:70`–`72`, `:85`–`86`).
- **`[Archimedean K]`** is used only for the fuzzy maximum of the measure `eodksuw` and for lifting
  refutations of the continuity axioms: 62 occurrences in 4 files, 51 of them in `R/LiftK.lean`
  (`rt-results.md` Section 2, as corrected by its verification).
- **Transfer ("cast") scheme.** A ring homomorphism `φ : K →+* L` that is strictly monotone; the
  image tree `GTree.mapP φ t` (`R/CastMap.lean:28`); the relation "`t'` is the `φ`-image of `t`",
  `GTree.SameShape.IsMap φ` (`R/CastTransport.lean:34`); values commute with `φ`: `like_isMap`
  (`R/CastTransport.lean:106`), and per measure `RF.IsCast φ R R'` (`R/CastMap.lean:125`) with 16
  lemmas `<measure>_isCast` (my count; 15 of them in the `Cast*` files, e.g. `odrsuw_isCast`,
  `R/CastMap.lean:177`); well-formedness is preserved (`GTree.SameShape.IsMap.wf`,
  `R/CastMap.lean:101`). Per axiom there is a lemma "the axiom over `L` implies it over `K`", so a
  counterexample over ℚ refutes the axiom over every ordered field, with `φ = Rat.castHom K` and
  `castQ_strictMono` (`R/CastExamples.lean:152`).
- **Lifted results.** `R/LiftK.lean` holds 866 theorems of the form
  `theorem lbods_not_AMF_K : ¬ (lbods K).AMF := RF.IsCast.not_amf (lbods_isCast φ hφ) hφ lbods_not_AMF`
  (`R/LiftK.lean:131`–`132`); `LiftK2`, `ConsistencyK`, `ClaimsK` add 41, 8 and 63. The generator
  `RT/tools/genlift.py` no longer reproduces the committed `LiftK.lean`, and the library's note says
  not to regenerate it (`RT/paper_v2/GENERIC_FIELD.md:452`–`454`).
- **What can be lifted.** Only refutations and values on concrete trees. A positive universal
  statement proved over ℚ does not follow for `K` by this route; it needs a generic proof.
  Continuity statements need symbolic proofs over `K` (`RT/LESSONS_LEAN.md:21`–`23`).
- **How generic the results are.** The definitions are generic. Of 12,902 theorems, 8,986 (70 %) do
  not mention ℚ, 1,890 are kernel computations over ℚ, and 2,026 are other statements over ℚ
  (`RT/tools/rat_theorems.txt:1`–`2`; figures of 29 October, `RT/paper_v2/GENERIC_FIELD.md:540`–`544`).
  Example of a general positive result stated over ℚ only: `clbodm_NSR : (clbodm ℚ).NSR`
  (`R/SweepHH.lean:159`). The consistency theorem of the main measure exists over ℚ with nine
  properties (`R/WeightedSEQ.lean:1070`) and over `K` with seven (`R/ConsistencyK.lean:46`).
- **General-purpose lemmas.** Independent of trees are only `foldr_max_map`, `foldr_min_map`,
  `lmax_map_mono`, `lmin_map_mono` (`R/CastTransport.lean:60`–`84`; they need `Monotone φ` and
  `φ 0 = 0`), `pos_iff_of_strictMono` (`R/CastTransport.lean:161`), `map_map_eq`
  (`R/CastMap.lean:51`), `castQ_strictMono`, `castQ_monotone` (`R/CastExamples.lean:152`–`153`). They
  are a few lines each and sit in files whose closure is 79 and more modules (31,232 lines for
  `CastTransport`).
- **Not in the library:** a type of finite distributions (a distribution exists only as the pair
  `(ι, p : ι.T → K)` inside the `chance` constructor, `Tree.lean:135`; expectation is the inline sum
  at `Likelihood.lean:29`), `return`/`bind`, supports, values in a module, behavioural strategies.
- **Well-formedness pattern.** The Boolean function `GTree.wfB` is the definition and
  `GTree.WF t := (t.wfB = true)` (`Tree.lean:228`, `:240`); the propositional reading is given per
  constructor by `GTree.wf_outcome`, `wf_decision_iff`, `wf_ambiguity_iff`, `wf_chance_iff`
  (`Likelihood.lean:58`–`82`). `wfB` also contains a structural condition, not only probability
  laws (Section 6, E2).

### 3.2 What is general enough for the framework's own core

| Item | Usable in `Core/`? | Note |
|---|---|---|
| The typeclass bundle | yes | identical to plan rule 1 (plan l. 1428–1430); nothing to import |
| The scheme `φ : K →+* L`, `StrictMono φ`, `Rat.castHom K`, `Rat.cast_strictMono` | yes, as a pattern | plan rule 4 and Stage 1.7; the framework proves its own transfer lemmas for its own definitions (distributions, the solution of V = c + KV) |
| The architecture "image object, `IsCast` predicate, one transfer lemma per property, generated file of lifted results" | yes, as a pattern | a model for lifting the framework's counterexamples over ℚ (plan rule 4) |
| The eight general lemmas above | not by import | importing them into `Core/` would make `Core/` depend on 79 library modules |
| `lmin`, `lmax` | only at the interface to the library | see the inventory |
| `wfB` / `WF` | pattern only, reversed | plan rule 2 makes the proposition the reference and the Boolean checker secondary (plan l. 1433–1434); the plan should cite `GTree.WF` and the `wf_*_iff` lemmas, not `GTree.wfB`, as the model for L7 |
| `RT/tools/CheckRat.lean` (52 lines) | yes, as a tool | lists theorems whose statement mentions ℚ; enforces plan rule 1 mechanically (Section 8) |

**Proposal.** `Core/` imports nothing from the library. The plan's expectation that the
generic-field set-up and the transfer lemmas can be reused (plan l. 1553–1555) reduces to reusing the
bundle and the scheme. The cast files are imported only by the responsibility part of the framework.

## 4. Version pins and the adaptation to Lean and Mathlib `v4.36.0` (c)

### 4.1 Pins (facts)

See Section 1. The library is on a release candidate of 4.35; the framework and GameTheory are on
the stable 4.36.0. Lake allows one version of each package in a project (plan l. 1474–1476), so
reuse by import needs the library's sources to compile with Lean and Mathlib `v4.36.0`.

Established by experiment before this note (given to me, not re-run): the core modules (`Tree`,
`InfoModel`, `Values`, `Likelihood`, `ListMinMax`, `RF`, `Transform`, `Axioms`) build with Lean and
Mathlib `v4.36.0` without source changes.

### 4.2 Rules that govern a change inside the library's repository (facts)

The framework project never edits that repository (plan l. 1537–1544; `FW/HANDOVER.md:115`). If the
adaptation is made there, these rules of the library apply:

1. Build discipline: single files with `lake env lean <file>`; one `lake build` per batch; no casual
   edits of core files (`RT/CLAUDE.md:3`–`4`; `RT/LESSONS_LEAN.md:29`–`35`).
2. Never write `.olean` files with `lean -o` (`RT/HANDOVER.md:529`–`530`).
3. Memory 15 GB: one Lean-building process at a time, `LEAN_NUM_THREADS=2`, the heavy modules on
   their own (`RT/HANDOVER.md:531`–`532`). A full build takes about 25 minutes
   (`RT/HANDOVER.md:966`–`969`).
4. Continuous integration is switched off; "verify with a full local `lake build` before every
   commit that changes imports" (`RT/HANDOVER.md:959`–`962`).
5. Generated files are regenerated by their scripts, never edited by hand (`RT/CLAUDE.md:12`–`13`).
6. Every claim of the paper stays a Lean theorem, cited by name and checked with
   `tools/check_paper_names.py` and `tools/check_cites.py` (`RT/CLAUDE.md:8`–`9`). Both checks must
   pass afterwards. Baseline on 2 December: 0 problems except two known false positives, and
   "missing: 0" (`rt-process.md` Section 1.6, re-run by its verification).
7. Branch and commit identity: the hard rule names one working branch and forbids pull requests
   unless asked (`RT/HANDOVER.md:922`–`926`). The head of `main` is a merged pull request of
   8 November (`git log`), which the notes do not record, and `RT/CLAUDE.md:6` points to the state
   section of 24 October, which now lies below newer sections (`RT/HANDOVER.md:216`). The library
   has no written upgrade procedure. **The user must confirm branch, base commit and commit
   identity before any change there.**

### 4.3 What the adaptation involves (facts, except where marked)

| Step | Content | Source |
|---|---|---|
| Pins | `lean-toolchain`; `rev` in `lakefile.toml:14`; `lake-manifest.json` through Lake, never by hand | `RT/lean-toolchain`; `RT/lakefile.toml` |
| Lake warning | Mathlib `v4.36.0` sets `requiresModuleSystem`; a file without a `module` header that imports it gets a warning unless the importing package or library sets `allowNonModules = true` | `FW/.lake/packages/mathlib/lakefile.lean:69`; `TC/src/lean/lake/Lake/Config/LeanConfig.lean:283`–`299` |
| Source changes forced by the new versions | size: see Section 4.5 | trial build |
| Deprecations | the library uses lemmas that Lean `v4.36.0` marks as deprecated since 21 July 2026, e.g. `if_pos` (224 occurrences in 49 files) and `if_neg` (180 in 43) (`TC/src/lean/Init/Core.lean:1177`–`1187`; my word count, comments included). They are warnings now and become errors when the names are removed. Four files switch the deprecation linter off (`R/RecallPAMpgr.lean:34` and three siblings) | text search |
| Three Lean programs in `tools/` must compile under the new version | `tools/browser/Dump.lean` (237 lines), `tools/CheckRat.lean` (52), `tools/lean2py/Lean2Py.lean` (1,203) | **Not established** whether they do |
| Version text | the appendix states "Lean `v4.35.0-rc3`" and "about 9,300 jobs" | `RT/paper_v2/supplement/S4_repository.tex:113`, `:120` |

Generated artefacts to regenerate after a successful build (`rt-process.md` Section 2.2, confirmed):

| Artefact | Generator | Changes when |
|---|---|---|
| `tools/browser/out/` (about 14 MB) | `lake build`, then `python3 tools/browser/build.py` | always (pretty-printed types, source ranges) |
| Verdict tables `S5_verdicts.tex`, `S5_index.tex` | `python3 tools/verdict_table.py` (reads the browser dump) | should not change; compare before and after |
| Worked examples `S6_examples.tex` | `sh tools/s6/graphs.sh && python3 tools/s6/build_s6.py` | if cited lines move |
| About 555 `file:line` citations of the appendix (335 `\leanloc`, about 220 `\leanfile`; 36 each into `Tree.lean` and `Axioms/Axioms.lean`) | `tools/fix_cites.py`, then `tools/check_cites.py` | only where source lines move; edits within a line move nothing |
| `paper_v2/main/lean_stats.tex`, `tools/rat_theorems.txt` | `tools/lean_stats.py --macros`; `lake env lean tools/CheckRat.lean` | if counts change |
| `tools/lean2py/out/` (about 11 MB) | `tools/lean2py/lean2py.py` | always |
| `R/LiftK.lean`, `R/LiftK2.lean` | by hand for `LiftK` (its generator is out of date); `tools/genlift2.py` | only if a lifted proof breaks |
| The exports of the code that the paper refers to | — | **not to be refreshed by this project** |

### 4.4 Risks for the paper

- **Fact.** The Lean sources of `main` (`3b9918d`) are those of the cited state: the later
  commits change no Lean file, no file of `paper_v2/` and no browser data
  (`rt-process.md`, verification, first row of "Not simply confirmed"; a query of the hosting
  service, not repeatable in the local shallow clone). The appendix cites these
  sources by file and line and states the Lean version.
- **Fact.** One fragile point is known: `tools/browser/build.py` recovers measure names from
  pretty-printed expressions by regular expressions (`rt-process.md` Section 2.2). A change in
  Lean's pretty-printer can change rows of the verdict tables without any mathematical change.
- **Assessment.** A version change on a separate branch of the library is harmless for the
  paper as long as no export is refreshed. It becomes a cost at the next paper milestone
  (revision or final version): if that version is built from the upgraded tree, the whole cycle of
  Section 4.3 has to run, including the version text.
- **Fact and guess.** Some kernel computations need up to 12 GB of the 15 GB limit
  (`RT/HANDOVER.md:531`, `:652`). A kernel that is slower or needs more memory would be a build
  risk, not a correctness risk (guess; not measured here).
- **Consequence for plan rule 13a** (monthly upgrades, plan l. 1474–1481). Each upgrade of the
  library costs at least a full build, a comparison of the browser dump and verdict tables, and the
  version text. Proposal: the monthly cadence applies to the framework; the library follows on an
  upgrade branch, and its paper branch moves only at a paper milestone, by the user's decision.
- **Wording of the plan.** "One version behind" (plan l. 1156–1157) should read "on a release
  candidate of the previous version"; the path rc3 → 4.35.0 → 4.36.0 that rule 13a suggests may be
  empty in its first step, given the trial of the core modules.

### 4.5 Measured size of the adaptation

Measured on 2 and 3 December 2026 in a scratch copy of the library at commit `3b9918d`, with the
toolchain file and the Mathlib `rev` set to `v4.36.0` and the manifest replaced (the library's
repository itself was not touched):

| Quantity | Result |
|---|---|
| Modules that compile with Lean and Mathlib `v4.36.0` without any change | all 341 modules that the root file imports, and the root file ("Build completed successfully") |
| Source files of the library changed | 0 |
| Statements changed; declarations whose line number moves | 0; 0 |
| Axioms reached from the library's declarations under `v4.36.0` | `propext`, `Classical.choice`, `Quot.sound` only |
| Changes needed in the library's repository for its own build | two lines (`lean-toolchain`, the Mathlib `rev`) and the regenerated manifest; one further line (`allowNonModules = true`) silences Lake's notice about ordinary files |
| Deprecation warnings (the next upgrades' breakages) | 400 in 54 files: `if_pos` 205, `if_neg` 163, `if_true` 9, `dif_pos` 9, `if_false` 4, `push_neg` 4, six other names once each; only `Finset.sup_eq_union` is new with `v4.36.0`; the replacements are mechanical and stay within their lines |
| Compile time | 102 minutes of Lean time in total, built with at most two threads |
| Memory | 21 heavy modules were built alone with one thread; peaks of 13.3 GB (`Results.Sweep12K1`, 602 s), 13.4 GB (`Sweep12K2`), 13.0 GB (`ClaimsHookQ`), 12.1 GB (`WeightedInvPAM`), 10.9 GB (`Claims12HookI`, 540 s); about 6.5 GB of each figure are memory-mapped Mathlib files |
| The file outside the root import, `Examples/clbodm_GA_Standalone.lean` | does not compile, independently of the version: it declares its own two-parameter copies of the definitions and uses them with three parameters (36 lines; with these reverted it builds) |
| Generators | the browser generator was run on the upgraded copy: types and verdict tables identical; the other generators were not run |

As a dependency (measured in a probe project that requires a copy of the sources by path, with the
framework's pins): a file that imports `Responsibility.RF` makes Lake compile 6 modules of the
library (about 30 s); with `Responsibility.Axioms.Axioms` and `Responsibility.Results.Convention`
11 modules; the other modules stay uncompiled, and the default build compiles none. Each Lean
process loads all of Mathlib (about 6.6 GB mapped, under 1 GB of other memory), so "light" refers
to the number of modules, not to the memory per process. Seven `decide +kernel` theorems on a
small tree over ℚ in an importing file took 0.8 s. `open Responsibility` makes `Group` and bare
`Path` ambiguous with Mathlib's root-level names ("Ambiguous term"); `open Responsibility hiding
Group Path` avoids it. A file with a `module` header cannot import `Responsibility.RF`
("cannot import non-`module` Responsibility.RF from `module`").

Not measured: that Lake builds the library at its present commit, with its own older pin files,
when it is required by a root package on `v4.36.0` (the probe used a copy with changed pins).

## 5. The way of reuse (d)

### 5.1 Constraints (facts)

- **C1 Visibility.** The library's working repository and its export repository are private; the
  framework repository is public (`FW/HANDOVER.md:19`–`21`; GitHub query in the verification of
  `rt-process.md`, row D1). Lake obtains a dependency by cloning it, so a public framework that
  requires a private repository cannot be built by anybody without access (`FW/HANDOVER.md:102`–`103`
  records this as open).
- **C2 Versions.** Section 4.
- **C3 Module system.** A file that starts with `module` cannot import a file that does not; an
  ordinary file can import module files (both established by experiment under Lean `v4.36.0`). None
  of the library's 343 files is a module file; all 991 files of `GT/GameTheory/` are. GameTheory
  and Mathlib set `requiresModuleSystem`, which makes Lake warn about importers that are not
  module files (`GT/lakefile.lean:30`; `FW/.lake/packages/mathlib/lakefile.lean:69`). The framework's two Lean
  files are ordinary files today (`FW/SafeAgents.lean`, `FW/SafeAgents/Basic.lean`). Consequences:
  every framework file that imports the library must be an ordinary file, and so must every file
  that imports such a file, the root import file included, unless all 343 library files are
  converted.
- **C4 Licence.** Apache License 2.0 on both sides (Section 1); a copy needs the licence text and a
  notice of origin, because the Lean files carry no headers.
- **C5 Content of the working repository.** Besides the Lean code it holds paper sources,
  bibliographies and working notes (`RT/paper_v2/`, `RT/eap_responsibility.tex`, `RT/*.bib`,
  `RT/HANDOVER.md`). Making it public as it is would publish these and its history.
- **C6 The paper.** Its code references must not be refreshed by this project
  (plan l. 1542–1544), and the public repository must not point to the export that the paper refers to (private report `rt-process.md`, Sections 1.4 and 5).
- **C7 Build weight.** Lake compiles the modules of a library only when a target imports them
  (general behaviour of Lake; not tested here). Entry points are light: `Responsibility.RF` has
  closure 6, `Responsibility.Axioms.Axioms` 10, `Responsibility.Results.Convention` 11; the main
  measure needs 91 and the lifted verdicts 219.
- **C8 The plan's preferences.** Use unchanged by import first; move with only import changes if
  the code has to live in the new repository; one live copy (plan l. 1523–1533, 1548–1550).
- **C9 Archived version.** The library's notes record an archived snapshot of the Lean code under
  Apache 2.0 (`RT/HANDOVER.md:22`–`23`, `:126`–`129`). **Not established:** whether it is published.
  It has the library's old pins.

### 5.2 Options and their consequences

| | Option | Change to the library's Lean files | Can outsiders build the framework? | Copies of the code | Remarks |
|---|---|---|---|---|---|
| A | Lake dependency on the private working repository at a fixed commit (plan item 24 as written) | none | no | 1 | fails C1. **Not established:** whether Lake can build the rest of a project when one required package cannot be fetched (guess: no) |
| B | Lake dependency on a **new public export** of the library: its Lean sources, a `lakefile.toml` with the framework's pins, the licence; generated by script from a fixed commit of the working repository; required at a fixed commit | none (pin files only) | yes | 1 live, 1 generated | realises plan item 24. Needs a further public repository and the user's decision to publish the sources now. The library has an export script that can serve as a model (`rt-process.md` Section 1.8); the existing export itself is never used |
| C | **Read-only copy** inside the framework repository: directory `Responsibility/` and all module names unchanged, as a second `lean_lib` that is not a default target; refreshed only by a script; source commit recorded; `LICENSE` and `NOTICE` | none, not even import lines | yes | 1 live, 1 copy in the public history | realises plan item 26 without its import changes. Adds up to 125,000 lines (or only the closure in use) to the public history for good; the same decision to publish; a rule "the copy is never edited by hand". Options can be set per library (`leanOptions`, `allowNonModules`; `LeanLibConfig` extends `LeanConfig`, `TC/src/lean/lake/Lake/Config/LeanLibConfig.lean:21`) |
| D | Code moved into the framework's module hierarchy (plan item 26 as written, e.g. under `SafeAgents/`) | module names change, hence the import lines of 339 files and every cited path; the generated files `LiftK*.lean` lose their generators | yes | 2 diverging | nothing is gained over C |
| E | Conversion of the library to the module system (on top of B or C) | all 343 files; **guess:** it also changes what importers see, and it moves every cited line unless `module` is put on an existing line | — | — | removes C3. Far more than "only import lines"; a decision for the library, not for this project. `rt-process.md` (verification, missed point 2) |
| F | Wait: no file of the public repository imports the library until publication is allowed | none | yes | 1 | no risk; trial task 2.3 and Stage 4 are the first that need the library (plan l. 1232–1234, 1306–1312); Stages 1 and 3 do not |

### 5.3 Recommendation (proposals)

1. **Keep the library a separate unit with unchanged module names and unchanged file contents, in
   every option.** Framework files then write `import Responsibility.RF` whether the carrier is B
   or C, and the carrier can be changed later by editing `lakefile.toml` only. This replaces the
   words "to place it in the framework's module hierarchy" of plan item 26 (plan l. 1528–1530).
2. **Carrier: option B**, a Lake dependency on a public export at a fixed commit, once the user
   allows the sources to be public. Option C is the fallback if no further repository is wanted.
   Until the user has decided, option F holds. Options A, D and E are not recommended; the
   export that the paper refers to is never a source.
3. **Ordinary files in a library of their own.** Every framework file that imports
   `Responsibility.*` (the extensive-form view, the responsibility metrics, the H&H examples, and
   later the hierarchy results on responsibility) is an ordinary file and goes into a separate
   Lake library of the framework, with `allowNonModules = true`. `Core/` and the other strands then
   do not depend on the library, stay free to become module files (to be settled under L8 together
   with `notes/gametheory.md`), and never trigger the compilation of library modules.
4. **Import single modules, never the root file.** First imports: `Responsibility.RF`,
   `Responsibility.Axioms.Axioms`, `Responsibility.Results.Convention`; then `Results.TIsoBase` and
   `Results.Recursion` (Section 7).
5. **Source commit.** Fix `3b9918d` as the source commit. Its Lean files are those of the
   paper (Section 4.4), so the line numbers of the export agree with the paper's
   citations.

### 5.4 The adaptation inside this recommendation

1. The export (B) or the copy (C) is compiled with the framework's pins. The library's own pin
   files play no role in C and are written by the export script in B.
2. **If the trial build (Section 4.5) shows that the modules in use compile unchanged**, nothing
   has to change in the library's repository now: the export consists of the Lean files of
   `3b9918d`, byte for byte. The library's own move to `v4.36.0` (pins, regenerated artefacts,
   version text) can then wait for a paper milestone.
3. **If source changes are needed**, they are made in the library's repository on a new upgrade
   branch from `3b9918d`, under its rules (Section 4.2), and the export is generated from that
   branch. The paper's branch does not move. This keeps one live copy (plan l. 1548–1550).
4. The same holds for later versions: the deprecated lemmas of Section 4.3 will need within-line
   renames on the upgrade branch before Lean removes the old names.

### 5.5 What only the user can decide

| | Decision | Needed by |
|---|---|---|
| U1 | Whether and when the library's Lean sources may be public under the user's name, given the state of the paper and of its archived versions (details in the private report) | before trial task 2.3 is pushed |
| U2 | Carrier: public export as a Lake dependency (B), read-only copy (C), or wait (F) | Checkpoint 0 (plan question 3, l. 1663–1666) |
| U3 | Where an adaptation lives: branch, base commit `3b9918d`, commit identity; and whether the library follows the monthly upgrades or only paper milestones | before any change in the library |
| U4 | Whether `Core/` uses Lean's module system; the responsibility part stays ordinary files either way | L8 |
| U5 | Whether the library may receive small moves in the same batch as an adaptation (the four list lemmas into `ListMinMax.lean`; the recall predicates into a light module). They save the framework 79 to 97 imported modules and shift cited lines in the files they are taken from | Stage 4 |
| U6 | Whether statements about the paper's status should stay in the public `plan.md` (plan l. 1537–1544) and in the history of the public repository (private report, verification, missed point 3) | now |

Until U1 is answered, the trial file of task 2.3 and the lakefile entry it needs should live in the
project's private storage (`FW/HANDOVER.md:20`), not in the public `Trial/` folder (proposal).

## 6. The extensive-form view: what it must produce to target `GTree` (e)

Plan references: Section 5.7 (l. 737–744), Section 5.8 (l. 771), `Views/EFG` (l. 1124), trial task
2.3 (l. 1232–1234), Stage 4.1 to 4.4 (l. 1306–1315), Appendix A (l. 1766–1780).

### 6.1 The target (facts)

- **Nodes** (`Tree.lean:131`–`135`): `outcome (o : O)`; `decision (y : S.Y) (child : S.Act y → …)`;
  `ambiguity (ι : Ix) (child : ι.T → …)`; `chance (ι : Ix) (p : ι.T → K) (child : ι.T → …)`.
- **Labels.** A signature `S : Sig` has a label type `Y : Type` with decidable equality, a list
  `ys` of all labels and an action shape `act : Y → Ix` (`Tree.lean:96`–`104`). The actions of
  label `y` are `(S.act y).T`, a non-empty type of the shape `Fin (n+1)`, sum or `Option`
  (`Tree.lean:40`–`52`, `:86`, `:109`). Two decision nodes are in the same information set iff they
  carry the same label (`Tree.lean:18`–`20`). Who owns a label is the separate map
  `ag : OwnerMap S I` (`Tree.lean:126`). Chance and ambiguity nodes have neither label nor owner.
- **Strategies** are pure: `Profile S := (y : S.Y) → S.Act y` (`Tree.lean:254`). In `like`, members
  of the group play `σ` and all other agents play `τ` (`Likelihood.lean:26`). The measures take
  minima and maxima over `τ` and over resolutions (`Values.lean:153`–`154`, `:177`–`178`): the other
  agents' decisions are quantified, not held fixed.
- **Resolutions.** `Res t` chooses a successor at every ambiguity node separately
  (`Tree.lean:274`–`278`), hence as a function of the history, as H&H's scenarios do
  (`RT/eap_responsibility.tex:473`–`476`).
- **Probability.** `like ag G ε σ τ t r : K` is the probability of the outcome set `ε : O → Prop`,
  which must be decidable (`Likelihood.lean:22`–`29`). The core has no outcome distribution.
- **Well-formedness.** `GTree.WF` holds iff at every chance node the probabilities are non-negative
  and sum to one, and no label of a decision node occurs below that node (`Tree.lean:228`–`240`).
  The definitions of the measures do not need `WF`; the axioms and theorems assume it (for example
  `RF.InvariantUnder`, `Axioms/Basic.lean:89`–`93`).
- **Conventions of the library.** Trees carry no edges of probability zero and no nodes with a
  single successor (`RT/HANDOVER.md:864`–`868`). The predicates are `GTree.NoUnary`
  (`R/Convention.lean:29`) and `GTree.PosProb` (`R/PContPos.lean:52`).
- **Group information.** An `InfoModel` gives, for a tree, an owner map, a group and a position,
  the positions the group cannot tell apart (`InfoModel.lean:29`–`32`). The library's two models are
  computed from the tree alone. An `RF` object needs `InfoModels K`, one model for all agent types,
  signatures and outcome types (`RF.lean:82`–`83`); the main measure is fixed to `ownerInfos`
  (`R/Weighted.lean:158`–`159`).

### 6.2 What the view must produce (proposal, derived from 6.1)

Inputs: a finite model (plan Appendix A), a start state, its rate-0 kernels, the undesired outcome
set, and, new with respect to the plan, **which movers are opened** (their moves become decision
nodes) **and which are closed by a behaviour model** (their moves become chance nodes).

1. A signature: labels (i, b_i(y)) for the opened players i, with decidable equality and a list of
   all labels; for every label a shape with as many elements as its availability set.
2. An agent type `I` with decidable equality and the owner map (first component of the label).
3. An outcome type `O` (terminal histories or terminal states) and a decidable `ε`.
4. The tree, by recursion on the rank. Per event: a chance node for the pre-event kernel over the
   pairs (e, y) of positive probability; then, by the kind of the owner, a decision node with label
   (owner e, b(y)), or an ambiguity node whose children are the chance nodes of the distributions
   that can be selected, or a chance node (chance, closed players); then a chance node for the
   post-event kernel. Terminal states become outcome leaves. Nodes with one successor are
   contracted.
5. Proofs of `T.WF`, `T.NoUnary` and `T.PosProb`.
6. Correspondences: positions and histories; `Profile S` and pure policy profiles of the opened
   players; `Res T` and resolutions of ambiguity.
7. Correctness: for every decidable `ε`, `like ag G ε σ τ T r` equals the probability of `ε` in the
   model closed with the corresponding pure profile and resolution.
8. Independence of the encoding choices (label names, order of branches) for the measure in use,
   from its (Reindex), (Relabel) or `RF.IsoInv` theorem.
9. The hypotheses of the theorems to be applied, derived from the information maps: no label
   twice on a path; complete information (`T.countLabel y ≤ 1`); `GTree.PerfectGroupRecall ag G`;
   `GTree.chanceLate ag G`.

### 6.3 Obstacles

"Handling" entries are proposals.

| | Obstacle | Evidence | Handling |
|---|---|---|---|
| E1 | **Action sets are tied to labels.** The action type depends on the label only; the plan gives availability per event type and state | `Tree.lean:109`, `:133`; plan l. 1775; H&H require A_v = A_v′ for v ∼ v′ (`RT/eap_responsibility.tex:354`–`356`) | a named predicate on the finite model, "availability is determined by (owner, information state)", as a hypothesis of the view |
| E2 | **No label twice on a path.** `WF` fails if a player moves twice with the same information state in one history; the plan allows forgetful information maps and names perfect recall where `WF` needs only this weaker condition | `Tree.lean:231`; plan l. 286–287, 740–741, 1311–1312 | a named predicate, hypothesis of the view. Perfect recall of the owner implies it (derivation by the checker of `rt-core.md`; no library lemma states it) |
| E3 | **Action sets are never empty, and `act` is total** on the label type, also for labels that never occur | `Tree.lean:86`, `:104` | restrict the label type to labels that occur, or give a default shape |
| E4 | **Enumerations.** Children are indexed by shapes in a fixed order, and `Sig` needs a list of all labels. From `Fintype` or `Finset` data alone the bijections to `Fin n` are noncomputable in Mathlib `v4.36.0`. **Guess:** unfolded examples can then not be evaluated by the kernel (not tested) | `Tree.lean:68`, `:101`–`102`; `Mathlib/Data/Fintype/EquivFin.lean:79`; `Mathlib/Data/Finset/Dedup.lean:169` | the finite layer carries explicit enumerations (lists, `FinEnum`, or linear orders) of states, labels, actions and supports; record under L2 and L3 |
| E5 | **The order of branches and the label names are encoding choices** | plan rule 3 (l. 1435–1437) | per measure: (Reindex) (`Axioms/Axioms.lean:78`), `RF.IsoInv` (`R/TIsoBase.lean:139`); e.g. `eodpsuw_t_Reindex` (`R/WeightedInv.lean:638`), `clbodm_IsoInv` to `odrsuw_IsoInv` (`R/TreeIso.lean:855`–`873`) |
| E6 | **Universes.** The library is in `Type`; Appendix A uses `Type*` | `Tree.lean:40`, `:98`, `:131`; plan l. 1766–1774 | only `K` must itself be in `Type`; other types could be replaced by equivalent `Fin n` types at the price of an encoding (correction by the checker). Simplest: finite layer in `Type`, or the view stated for `Type`; record under L2 |
| E7 | **Decidability.** Labels and agents need decidable equality, `ε` a decision procedure; Appendix A has no such instances | `Tree.lean:99`; `RF.lean:75`–`76` | add the instances to the view's hypotheses |
| E8 | **Kinds of movers.** Decision, ambiguity and chance are different constructors; Appendix A has one type of movers. The user has since decided that the ambiguity agent of the finite layer is an ordinary mover with finitely many actions, each selecting one distribution | plan l. 1769–1771; `FW/HANDOVER.md:59`–`60` | the finite model needs a field that tells players, chance and the ambiguity agent apart |
| E9 | **Resolutions per node or per state.** `Res` chooses per history. In the framework the ambiguity agent acts through an information map on states. If two histories reach the same state, the tree has more resolutions than the model, and nested minima and maxima can differ (an example by the checker of `rt-results.md`, row D7; reasoning, no Lean witness) | `Tree.lean:274`–`278`; plan l. 281–285, 438–439 | to decide in Stage 2: history-dependent resolutions in the responsibility metrics, or an information map of the ambiguity agent that separates histories, or an agreement proof for the measure in use |
| E10 | **Pure strategies only; the others are quantified.** The plan makes behavioural strategies primitive and speaks of varying one agent "while the rest stays fixed" | plan l. 278–280, 975–977 | the opened/closed input of 6.2. Closing an outsider by a behaviour model changes the degrees: (OCMci) (`R/OCM.lean:106`) holds for `clbodm` (`R/OCM.lean:415`–`420`) and fails over every ordered field for the other measures examined (`R/OCMVerdicts.lean:256`–`278`), so the worst case over an outsider's pure actions is not an upper bound for a randomising outsider |
| E11 | **Only event probabilities.** No distribution type. Path weights exist outside the core: `Path.prob`, `Path.reachP` (`R/Weighted.lean:43`, `:51`), `wlike` (`R/ForwardF.lean:53`), `GTree.play` (`R/CalbSeq.lean:831`) | Section 3.1 | state "same path law" (Stage 4.1) as item 7 of 6.2 |
| E12 | **Successors of probability zero change values.** (IZP) fails for the main measure `eodpsuw_t` over ℚ and over every ordered field; it holds for `odrsuw` and `eodpsuw` | `R/WeightedFail.lean:285`; `R/LiftK.lean:2672`; `R/GapsA1.lean:456`, `:463` | follow the library's convention: list successors of positive probability only and prove `GTree.PosProb`. L1 then needs a computable support |
| E13 | **Forced moves and single successors change values.** (IST) fails for `eodpsuw_t`; it holds for H&H's variants 1 to 4 and for `eodpsuw` | `R/GapsBIST.lean:189` (ℚ); `R/LiftK.lean:992` (`K`); `R/Prop2.lean:254`–`269`; `R/Weighted.lean:2326` | follow the convention: no node with one successor (deterministic kernels, a single available action); prove `GTree.NoUnary` |
| E14 | **Group information.** The tree stores only the mover's information. The plan's "product of the members' information maps" is neither `ownerInfo` nor `groupRecall`. A model-specific class function can be passed to the value-level functions (`Rb_quwods` and others, `RF.lean:43`–`58`) but not to an `RF` object, so no axiom or theorem would apply to it | `InfoModel.lean:39`–`60`; `RF.lean:82`–`89`; plan l. 513–515, 1004–1005 | read decision 9 as "each member conditions on its own information", which is `ownerInfo`; pooled information would need an extension of the library. Question Q5 |
| E15 | **Total mass one.** `wfB` demands that probabilities sum to one, so only the undiscounted kernels unfold | `Tree.lean:235` | none needed: responsibility uses rate 0 (plan l. 535) |
| E16 | **Size.** The tree is exponential in the depth; all profiles and all resolutions are enumerated. The hook tree (three agents, four labels) already needs about 8 GB per file | `Tree.lean:257`–`258`, `:281`–`292`; `Examples/Hook.lean:69`–`74`; `RT/HANDOVER.md:531` | obtain results through theorems; kernel evaluation through the view only for very small models |
| E17 | **No time structure; reordering.** `GTree` has no event types, holding times or waypoint flags. The library has no theorem about reordering moves that the movers cannot observe; an axiom for it is only planned (`RT/HANDOVER.md:118`–`120`). In rock throwing, of two agents who cannot see each other's move, strict causation gives the second mover 0 and the first 1: `Rb_clbodm_v6`, `Rb_clbodm_v6_j` (`Examples/Fig1.lean:144`–`145`). That the mirrored tree swaps the values is an inference, not a Lean theorem. For `eodpsuw_t` both get 1 in this example (`R/LiftK.lean:2609`; `R/Cap.lean:653`, over ℚ); the general question is open | plan l. 1314–1315 | Stage 4.4 cannot claim invariance "of every metric": restrict it to the waypoint chain and the linear metrics, and treat responsibility per measure. Question Q4 |
| E18 | **Degrees are not monotone under coarser information.** Merging two information sets of a member lowers `odrsuw` (forward 1/4 to 0, backward 5/4 to 1, over ℚ). Refining outsiders' information never lowers the degree for `odrsuw` and `eodpsuw_t` ((OIM)) but can for `lbods`, `quwods`, `odquwns`, `eodksuw`, `eodksuw_t` | `R/Coarsen.lean:61`–`64`; `R/OIM.lean:599`, `:609`; `R/OIMVerdicts.lean:413`–`420` | brackets of Stage 6.4 bound the likelihood of the undesired set per option profile (as plan l. 779 says), not the degrees; bounds on degrees per measure, starting from (OIM) |
| E19 | **The converse embedding** (a tree as an event game form with b_i = label) needs a value of b_i where i does not move; the tree has none | plan l. 737–739 | a convention, e.g. one constant value "not moving" |
| E20 | **Module system and import weight** | Section 5.1, C3 and C7 | Section 5.3, items 3 and 4 |
| E21 | **Words with two meanings.** "Event" (plan: something that happens at a time, e ∈ E; library and H&H: a set of outcomes), "path" (plan: path law; library: a position), "profile" (pure in the library), and the letter `K` (the field in the library; also the kernel of V = c + KV in the plan) | `Tree.lean:122`, `:165`, `:254`; plan l. 231–234, 574–584 | `NAMES.md`: keep "event" for the plan's meaning and write "undesired outcome set" for `ε`; "position" for `Path`; another letter for the kernel. No library name is renamed |

## 7. Candidate theorems to apply first in Stage 4.2 (f)

Selection criteria: stated for every ordered field `K`; general in the tree; hypotheses that can
be derived from a framework model; small closure. All entries were re-read in the sources. The list
is a proposal for plan question 7 (l. 1672); the user chooses.

| # | Theorem (file:line) | Statement in words | Hypotheses the view must supply | Closure | Why early |
|---|---|---|---|---:|---|
| 1 | `like_nonneg`, `like_le_one` (`Likelihood.lean:101`, `:119`); `gamma_le_one`, `mu_le_one`, `rho_le_one`, `influence_le_one` (`Values.lean:312`–`360`) | likelihoods and the values built from them lie in [0, 1] | `T.WF` | 3 to 5 | tests that the unfolding gives a well-formed tree; comes with the correctness theorem of Stage 4.1 |
| 2 | `gammaT_decision_eq`, `gammaT_ambiguity_eq`, `gammaT_chance_eq` (`R/Recursion.lean:103`, `:112`, `:127`) | the guaranteed likelihood γ is a minimum over children at decision and ambiguity nodes and an expectation at chance nodes | `WF` at decision nodes; none at ambiguity nodes; at chance nodes `0 ≤ p i` and no label shared by two different children | 22 | the backward induction for the lower bracket of the undesired set (plan Section 5.4). It shows which information condition the recursion needs: the lemma does not apply at a chance node whose outcome a later mover does not observe, because two children then share a label |
| 3 | `eodpsuw_t_Reindex` (`R/WeightedInv.lean:638`); `clbodm_IsoInv` to `odrsuw_IsoInv` (`R/TreeIso.lean:855`–`873`), `eodpsuw_t_IsoInv` (`R/Weighted.lean:3200`), with `RF.IsoInv` (`R/TIsoBase.lean:139`) | values do not change under injective renaming of labels, bijective renaming of actions, renaming of outcomes compatible with `ε`, and reordering of chance and ambiguity successors | `T.WF`; an injective label map; compatible owner maps | 61 (92 for `eodpsuw_t`) | makes the encoding choices of the unfolding harmless (plan rule 3; Stage 3.3). It does not cover zero-probability successors or forced moves (E12, E13) |
| 4 | `odrsuw_NSR`, `Rb_odrsuw_eq_zero_of_safe` (`R/NSR_odrsuw.lean:199`, `:168`) | a group with complete information and a strategy that excludes the undesired set has backward responsibility 0 at the outcomes this strategy allows | `T.WF`; `∀ y, ag y ∈ G → T.countLabel y ≤ 1`; a safe profile | 45 | a safety statement whose hypothesis is a property of the information maps |
| 5 | `RF.closure_GSM`, `RF.closure_least` (`R/Closure.lean:188`, `:192`); `odrsuw_t_GSM` (`R/IGCminus.lean:382`), `eodpsuw_t_GSM` (`R/Weighted.lean:775`) | the subgroup closure is monotone in the group and is the least such function above its base; atom closures are monotone | none for monotonicity; `T.WF` for leastness | 45 to 91 | group results without information hypotheses; a first test of coalitions (Stage 4.7) |
| 6 | `Rb_odrsuw_ratCast`, `Rf_odrsuw_ratCast` (`R/CastTransport.lean:262`, `:258`); `RF.IsCast` (`R/CastMap.lean:125`) | a value computed over ℚ on a rational tree is the value on its image over every ordered field | an image tree under `Rat.castHom K`; no well-formedness hypothesis | 79 to 121 | the library's instance of the plan's transfer lemmas; needs the unfolding to commute with `GTree.mapP` |
| 7 | `odrsuw_JFRpgr`, `candidates_JFRpgr_JFRci` (`R/RecallJFR.lean:995`, `:1034`); `candidates_GSApgr` (`R/RecallGSAcap.lean:67`); `candidates_PAMpgr` (`R/RecallPAMpgrCap.lean:44`) | under perfect group recall: backward responsibility is at most 1; weak forms of group subadditivity and past-agency monotonicity | `T.WF`; `T.PerfectGroupRecall ag G`; for (JFRpgr) also `T.chanceLate ag G` (no chance node above a decision of the group) | 97 to 133 | the case the plan names (Stage 4.3). Caution: `chanceLate` fails in most multi-round stochastic models and cannot be dropped (`learn_pgr_not_cap`, `R/ClaimsK.lean:405`) |
| 8 | `odrsuw_OIM`, `eodpsuw_t_OIM` (`R/OIM.lean:599`, `:609`) | splitting an information set of an agent outside the group never lowers the group's backward responsibility | both trees `WF`; a label merge that spares the group's labels | 128 | a one-sided bound under refinement of others' information (Stage 6.4); see E18 for the measures where it fails |
| 9 | `no_GSM_NSR` (`R/GSMlimit.lean:132`); `GA_diffusion` (`R/Diffusion.lean:79`); `GA_diffusion_throw` (`R/ClaimsDDiffusion.lean:44`) | no responsibility function has the listed axioms together; under the listed axioms group additivity forces the value `≤ 0` (respectively `= 0`) for one of two jointly sufficient agents | axioms of the function only | 47 to 99 | they hold for every `RF K`, need no unfolding, and limit what Stage 4 can ask of any responsibility metric |

Further candidates for later stages (facts from the verification of `rt-results.md`):

- Stage 6.6 (entities as players): merging two members of a group leaves `clbodm`, `lbods`,
  `odrsuw`, `eodpsuw`, `eodksuw` unchanged but not the atom closures (`eodpsuw_t_not_IGC_K`,
  `R/LiftK.lean:2621`); these satisfy the one-sided forms (IGC⁻) and (ASM): `eodpsuw_t_IGCminus`,
  `eodpsuw_t_ASM` (`R/Weighted.lean:776`, `:778`), with (ASM) defined at `R/ASM.lean:46`.
- Stage 4.8 (decision 3, randomising outsiders): the (OCM) family of E10.

**Proposed order.** 1 with Stage 4.1; then 2, 3, 4, 5; then 6, 7, 8; 9 as corollaries.

**Which measure first** (proposal; the choice sets the import cost). Trial task 2.3: a variant of
`RF.lean` (closure 6). Stage 4.2: `odrsuw (ownerInfos K)` (closure 24), for which candidates 3, 4,
7 and 8 exist over `K`; the paper's main measure `eodpsuw_t K` (closure 91, 495 kernel computations
in its closure according to `rt-results.md`) once a result specific to it is wanted.

## 8. Tooling worth copying (g)

### 8.1 What the library has (facts)

- **Declaration browser.** `RT/tools/browser/Dump.lean` (237 lines) imports the compiled modules
  with `importModules` (`:224`), walks all constants under the root namespace (`:41`–`48`,
  `:230`–`232`) and writes per declaration: name, kind, pretty-printed type, module, source range,
  docstring and the library constants used by type and value (`:169`–`195`). The rest of the file
  detects "verdict" theorems and is specific to the library. `RT/tools/browser/build.py` (382
  lines) snapshots the `.olean` files, runs the dump, and writes `out/data/decls.json`,
  `out/data/src.json` and `out/index.html`; repository URL and branch are hard-coded
  (`build.py:29`–`30`). Cost: "one Lean process, ~3-5 min, ~5 GB RAM" (`RT/tools/browser/README.md:39`).
  The committed output is about 14 MB for 15,325 declarations (`rt-process.md` Section 3.1).
  The dump also feeds the verdict tables, the dependency graphs and the statistics.
- **`RT/tools/check_cites.py`** (88 lines) checks `\leanloc{Name}{File}{Line}` and `\lean{Name}` …
  `\leanfile{File}{Line}`. A citation passes if the cited lines contain a declaration keyword
  followed by the last component of the name, **or contain that component anywhere** (`:56`–`57`).
  The script always exits with code 0 (it has no exit call; last line `:88`).
- **`RT/tools/check_paper_names.py`** (23 lines) indexes only lines that start with `theorem`,
  `lemma`, `def`, `abbrev` or `noncomputable def` (`:9`), ignores namespaces (`:19`–`20`), and exits
  with code 1 if a name is missing (`:23`).
- Names cited without a location are checked by neither tool (about 1,080 uses of `\lean{` in the
  appendix sections against about 555 located citations; `rt-process.md`, verification of D5).
- **`RT/tools/CheckRat.lean`** (52 lines) lists the theorems whose statement mentions ℚ, split
  into kernel computations and others. **`RT/tools/lean_stats.py`** counts files, lines and
  declarations of the imported modules. **`RT/tools/genlift.py`** generates lifted statements from a
  table of cast lemmas.
- The framework already has `FW/scripts/check.sh` (single-file check) and `FW/scripts/audit.sh` (a
  textual search for `sorry`, `admit`, `native_decide`, `axiom`).

### 8.2 Minimal design for the new repository (proposal)

| Tool | Content | Size (estimate) |
|---|---|---|
| `tools/browser/Dump.lean` | the generic part of the library's file: helpers (its lines 15–71), `dumpDecl` without the verdict part (165–195), `main` (217–237); the root namespaces are arguments (`SafeAgents`, optionally `Responsibility`) | about 100 lines |
| `tools/browser/build.py` | snapshot of the `.olean` files, module list, dump call, `decls.json`, optional `src.json`, page from a template without the verdict matrix; repository URL and branch in one configuration place | about 150 lines |
| `scripts/check_cites.py` | one checker for Markdown and TeX. A citation is a full declaration name with `path:line`. It resolves the name in the dump and compares file and line; without a dump it falls back to a source index that tracks namespaces and all declaration keywords. It checks names cited without a location, has a `--fix` mode for line numbers, and exits non-zero on any problem. A table of prefixes (for example `RT/`) lets it check citations into other local repositories when they are present | about 150 lines |
| Scalar audit | modelled on `CheckRat.lean`: lists theorems of the main library whose statement mentions ℚ or ℝ outside the modules where that is intended | about 50 lines |

Rules of use:

- Run the dump as the only Lean process (plan rule 11).
- Commit the generated browser data at checkpoints only, or publish it outside the main history; a
  single-line JSON file that is rewritten at every regeneration bloats the history (plan rule 18
  says "commit the generated page").
- Add a claims audit to the checkpoint criteria: for every claim of a document, compare its scope
  with the cited statement. The mechanical checks cover names and lines only.

**Not established**, to test in Stage 0.6: whether the API calls of `Dump.lean` compile under Lean
`v4.36.0`; and, if framework files become module files, whether `importModules` still sees proof
bodies (**guess:** it may not, which would shorten the "uses" lists).

## 9. Lessons and rules missing from plan Section 8 (h)

Covered by the plan already: lessons 1 to 8, 10 to 12, 14 to 16 and 19 of `RT/LESSONS_LEAN.md`
(plan rules 1 to 5, 7 to 11, 14 to 19). Missing or only partly covered:

| | Rule | Source | Add to |
|---|---|---|---|
| H1 | Never write `.olean` files with `lean -o`; Lake then skips modules that must be rebuilt | `RT/CLAUDE.md:11`; `RT/HANDOVER.md:529`–`530` | 8.2 |
| H2 | Without continuous integration: a full local `lake build` before every commit that changes imports | `RT/HANDOVER.md:959`–`961`; the framework has no continuous integration (`FW/HANDOVER.md:51`) | 8.2 |
| H3 | The middle option `lake build <Module>`, with indicative timings | `RT/HANDOVER.md:966`–`969` | 8.2, rule 9 |
| H4 | The root import file and shared documents are changed by one integrating agent at a time | `RT/HANDOVER.md:932`–`933` | 8.3 |
| H5 | Commit work in progress after each finished theorem or about every 30 minutes; commit only one's own files (`git commit --only <files>`); retry when `.git/index.lock` exists; never commit another agent's files | `RT/HANDOVER.md:927`–`932`, `:535` | 8.3 (rule 12 covers part) |
| H6 | Agents in worktrees must push, or their work stays local | `RT/LESSONS_LEAN.md:39`–`40` | 8.3 |
| H7 | Check long-running agents hourly; profile agent transcripts when progress is slow | `RT/HANDOVER.md:533`–`534`; `RT/LESSONS_LEAN.md:51` | 8.3 |
| H8 | Generated files are never edited by hand | `RT/CLAUDE.md:12`–`13` | 8.4 (rule 20 says it for verdict tables only) |
| H9 | Claims audit: compare the scope of each claim with the cited statement | `RT/paper_v2/CLAIMS.md` (method paragraph) | 8.4, 9.1 |
| H10 | "Checked mechanically" must mean: full names, the declaration's own line, names without location, non-zero exit code | Section 8.1 | 8.1 rule 7, 8.4 rule 19 |
| H11 | Citation convention: names everywhere, file and line once per document, at the first occurrence | `RT/paper_v2/supplement/CONVENTIONS.md:24` | 8.1 rule 7 |
| H12 | Only "n/a", with a reason, may remain unproved in a verdict table | `RT/LESSONS_LEAN.md:65`–`66` | 8.1 |
| H13 | A rename is one scripted batch: an explicit old-to-new table, a dry run, one build, regeneration, the checks, and every reference outside Lean updated in the same pass; historical records are not rewritten | `RT/LESSONS_LEAN.md:99`–`104`; `rt-process.md` Section 1.5 | 8.6 (rule 27 only records renames; plan 9.3 covers batch and build) |
| H14 | Before introducing aliases in bulk, check how the pretty-printer and the browser show them; keep aliases definitionally equal | `RT/HANDOVER.md:383`–`385` | 8.6, item 25 |
| H15 | Never open the namespace `Responsibility` at file level; use qualified names | Section 2 | 8.6 |
| H16 | Import single modules of the library, never its root file | Sections 2 and 5 | 8.6, item 24 |
| H17 | Framework files that import the library are ordinary (non-module) files in a Lake library of their own | Section 5 | 8.6, L8 |
| H18 | The library is reused as a unit with unchanged module names; a copy is never edited by hand and records its source commit | Section 5 | 8.6, item 26 |
| H19 | The public repository refers only to public artefacts of the library | private report `rt-process.md` Section 5 | 8.6 |
| H20 | `LICENSE` in the framework repository now; `NOTICE` when third-party code is copied. Neither exists yet (`git ls-files`), although Apache 2.0 is declared (`FW/HANDOVER.md:50`) | plan task 0.7 (l. 1176–1178) lists neither | 8.5, task 0.7 |
| H21 | A short `CLAUDE.md` in the framework repository that points to plan Section 8 and to `HANDOVER.md`. The lessons file is meant to be copied "into the next project's `CLAUDE.md`"; the framework has none | `RT/LESSONS_LEAN.md:3`–`4`; `git ls-files` | task 0.7 |
| H22 | Apply only theorems of the library that are stated for `K`; "generic field" describes its definitions and about 70 % of its theorems | Section 3.1 | Stage 4.2 |
| H23 | The monthly upgrade cadence binds the framework; the library follows on an upgrade branch and moves its paper branch only at paper milestones. Write an upgrade procedure; the library has none | Section 4.4 | 8.2, rule 13a |
| H24 | Replace "frozen exports (see its `HANDOVER.md`)" (plan l. 1542–1544): that file has neither the term nor a rule against refreshing. List the protected objects and the prohibitions instead | private report `rt-process.md` Sections 1.4 and 1.7 | 8.6 |
| H25 | Propositions are the reference and Boolean checkers get an agreement lemma (plan rule 2); cite `GTree.WF` with the `wf_*_iff` lemmas, not `GTree.wfB`, as the model | Section 3.1 | 3.2, L1, L7, Appendix A |
| H26 | Paper-related lessons not yet in the plan: contents of a supplement (repository section; one positive and one negative worked example with code and dependency graph; axioms with a source tag); figures (line styles encode real differences, no red–green contrasts, precise legend); anonymised submissions | `RT/LESSONS_LEAN.md:68`–`87`, `:105`–`112` | 8.4, rule 20 |
| H27 | The Lean pitfalls collected in the library (for example: `decide` fails with free variables; `decide +kernel` for rational arithmetic) | `RT/HANDOVER.md:969`–`981` | a file in `notes/` |

## 10. Open questions (i)

For the user:

| | Question | Needed by |
|---|---|---|
| Q1 | Reuse: decisions U1 to U6 of Section 5.5 (publication of the sources, carrier, home of the adaptation, module system, small moves in the library, statements in the public repository) | Checkpoint 0 |
| Q2 | Which measure does the framework apply first: a variant of `RF.lean`, `odrsuw`, or the main measure `eodpsuw_t`? (plan question 7) | Stage 2.3, Stage 4 |
| Q3 | Unfolding conventions: confirm that the view follows the library's conventions, i.e. lists successors of positive probability only and creates no node with a single successor (E12, E13) | Stage 2.3 |
| Q4 | Reordering of moves that the movers cannot observe: should Stage 4.4 claim invariance for the waypoint chain and the linear metrics only, with responsibility treated per measure (a new axiom in the library, expected to fail for `clbodm`)? (E17) | Stage 4 |
| Q5 | Group information: does "product of the members' information maps" (decision 9) mean that each member conditions on its own information, as in `ownerInfo`, and not that members pool what they know? (E14) | Stage 4.7 |
| Q6 | Resolutions of ambiguity: per history, as `Res`, or per state or information state of the ambiguity agent? (E9) | Stage 2 |
| Q7 | Finite layer: explicit enumerations and universe `Type`, as in the library, so that unfolded examples can be evaluated; or `Type*` with `Fintype` and a noncomputable view restricted to `Type`? (E4, E6) | L2, L3 |
| Q8 | Decision 3 and Stage 4.8: do the (OCM) results suffice as the answer ("all measures examined except `clbodm` can rise when an outsider randomises"), or is a version of the measures with mixed scenarios wanted? The library notes that this needs a limit form (`RT/HANDOVER.md:453`–`456`) | Stage 4.8 |

Not established in Stage 0 (to test or to look up):

1. The measured size of the adaptation (Section 4.5).
2. Whether Lake compiles only the imported modules of a second `lean_lib` that is not a default
   target, and of a required package (Section 5.1, C7).
3. Whether `open Responsibility` makes `Group` and `Path` ambiguous (Section 2).
4. Whether `Fintype`-based bijections block kernel evaluation of unfolded examples (E4).
5. Whether the tools `Dump.lean`, `CheckRat.lean` and `Lean2Py.lean` compile under Lean `v4.36.0`
   (Sections 4.3 and 8.2).
6. Whether the archived snapshot of the library is published (C9).
7. For which measures per-history and per-state resolutions give the same values (E9).
8. Whether any measure other than `clbodm` depends on the order of unobserved moves; a hand
   computation by the checker of `rt-core.md` says `lbods` does (not a Lean theorem).

## Appendix. Corrections to `plan.md` that follow from this note

Identifiers refer to the discrepancy tables of the three reports.

| Plan place | Correction | Report id |
|---|---|---|
| 5.7 (l. 739–743); 8.6 (l. 1556–1558); Stage 4.1–4.2 | the unfolding exists, and the library's theorems apply, only under E1 and E2; say that `WF` needs "no label twice on a path", not perfect recall | rt-core-D1, D10; rt-results-D3, D4 |
| Stage 4.1 (l. 1306–1309) | "same path law, outcomes and information structure" does not determine the degrees; add the conventions of E12 and E13 and the opened/closed input (E10); state correctness as in 6.2, item 7 | rt-core-D2, D3 |
| Stage 4.4 (l. 1314–1315); overview row 4 (l. 1098) | not "every metric" (E17) | rt-results-D1 |
| 5.2 (l. 513–515); decision 9; Stage 4.7 | wording of group information (E14) | rt-core-D4; rt-results-D6 |
| 4.3 (l. 281–285); 5.1; Appendix A (l. 1769–1775) | kinds of movers; resolutions per history or per state (E8, E9) | rt-core-D5; rt-results-D7 |
| L2, L3; Appendix A (l. 1766–1775) | universes, enumerations, decidability (E4, E6, E7) | rt-core-D6, D7; rt-results-D2, D12 |
| 5.4 (l. 621–623); 5.7 (l. 743–744); Stage 6.4 | brackets bound likelihoods, not degrees (E18) | rt-results-D8 |
| 8.6 (l. 1553–1555); principle 5 | what "generic-field set-up and transfer lemmas" can be reused (Section 3.2) | rt-core-D8; rt-results-D5 |
| 3.1 table (l. 126) | the library's definitions are generic; about 70 % of its theorems are | rt-results-D9 |
| 3.2 (l. 141–142); L1; L7; Appendix A (l. 1764–1765) | cite `GTree.WF`; rule 2 (H25) | rt-core-D11 |
| 8.6 items 24 and 26; L8 (l. 1047–1053); 7.3 (l. 1125); question 3 | the options of Section 5.2; module system; package name `responsibility` | rt-process-D1, D6; rt-core-D14 |
| 8.6 first constraint (l. 1537–1544) | one paper, not "papers"; "frozen exports" (H24); the library's own rules are partly out of date (Section 4.2, item 7) | rt-process-D2, D4, D13 |
| 8.2 rule 13a (l. 1474–1481); task 0.2 (l. 1156–1157) | cadence and wording (Section 4.4) | rt-process-D3, D9 |
| 8.1 rule 7; 8.4 rules 18 and 19; 9.1 | what the mechanical checks must do; committed browser data (Section 8) | rt-process-D5, D10, D12 |
| Section 8 as a whole; task 0.7 (l. 1176–1178) | rules H1 to H27; `LICENSE`, `NOTICE`, `CLAUDE.md` | rt-process-D8, D14 |
| Stage 0.3 list (l. 1160–1162) | add `RF.lean`, `Examples/`, `PRIMA/` | rt-results-D11 |
| 4.2, 4.4, 5.4 | words and letters with two meanings (E21) | rt-core-D9, D12, D13 |
