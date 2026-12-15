# Project browser

A static page that shows the Lean code of the project as one typed graph read from the compiled
libraries: every declaration with its statement as Lean prints it, the architecture of the
libraries, the relations between the entity types, the hierarchies of structures and predicates,
the theorems between named predicates, the verdict matrices and the documents that cite the code.
The same data feeds the citation checker `scripts/check_cites.py`. The design is
`notes/browser-design.md`.

## Running it

```bash
lake build && lake build Trial      # the browser reads compiled modules; it builds nothing itself
tools/browser/build.py              # one Lean process per library, one at a time, then Python
```

Each Lean process takes the lock `/tmp/lean.lock` itself (plan Section 8.2), for that process
only; do not run the script under `flock`. The raw dump of a library is kept in
`tools/browser/.cache/` (ignored by git) and reused while the library's compiled modules and
`Dump.lean` are unchanged, so after a change to `SafeAgents` only that library is dumped again.

Output, in `tools/browser/out/`:

| File | Content |
|---|---|
| `index.html` | the page with the project data (modules, imports, claims, verdicts, documents) |
| `data/<library>.js` | the declarations of one library, loaded by the page when needed |
| `decls.json` | the records of `SafeAgents` and `Trial` (`declsJson`); read by `check_cites.py` |
| `summary.md` | counts; concrete scalars; `sorry` and added axioms; layers; claims; verdicts |

After a refactoring, the usual sequence is `lake build`, `tools/browser/build.py`, then
`scripts/check_cites.py --lib SafeAgents --lib Trial` (with `--fix` to rewrite line numbers that
moved).

All of these are generated: never edit them by hand. They are committed at checkpoints only
(rule 18); the shard of the responsibility library is large (below).

Needs: finished builds of the libraries to be shown; `lake` on the `PATH` or in `~/.elan/bin`;
Python 3 (standard library only). The page needs no network access, no external script and no
font, and works when opened from disk.

Options of `build.py`:

Libraries not dumped in a run are taken from the cache if it has them.

| Option | Effect |
|---|---|
| `--library NAME` | dump this library (may be repeated); default: those marked `default` |
| `--fresh` | do not reuse cached dumps |
| `--no-cache` | show only the libraries dumped in this run |
| `--allow-stale` | continue although Lake reports compiled modules that are not current |
| `--no-lake` | do not ask Lake at all; every module then counts as not checked |
| `--modules M1 M2 ...` | dump exactly these modules, by namespace (`--root`) |
| `--from-source` | take the module list from the sources; report modules not compiled |
| `--dump FILE` | reuse the raw output of an earlier `Dump.lean` run; Lean is not started |
| `--out DIR` | write somewhere else (for experiments) |
| `--branch NAME` | branch or commit for the source links |
| `--strict` | exit code 1 if a record of `decls.json` depends on `sorryAx` or an added axiom |
| `--min-free-gb G` | refuse to start Lean with less available memory (default 3; 0 disables) |

Before a dump, `build.py` asks Lake whether the compiled modules are current (`lake build
--no-build`; it compares content hashes and compiles nothing). If they are not, it stops with exit
code 2 and writes nothing, unless `--allow-stale` is given; then the page and `summary.md` carry a
warning, and the citation checker will not trust `decls.json`.

The dump can be run alone:

```bash
lake env lean --run tools/browser/Dump.lean out.json [--root NS] [--by-module] [--project P] \
  [--cap N] [--no-analysis] [--modules FILE] Module ...
```

Without `--by-module` it lists the declarations under the namespace `--root` (as before); with
it, the declarations of the given modules, whatever their namespace (`Trial` uses `SafeAgents`,
the responsibility library several namespaces), and `--root` is only the namespace relative to
which names are printed. References to declarations of the modules under a `--project` prefix are
recorded across libraries.

## Configuration: `config.json`

The only file written by hand. It holds the repository address, the standard axioms, the lock,
and:

- `libraries`: the Lake libraries, each with the namespace for printing, whether it is dumped by
  default, whether the page loads it at start (`load`; the responsibility library is loaded on
  request), and whether its records go into `decls.json`. `RevealingGoals` is configured but
  not dumped by default.
- `folders`: the folders of the architecture view (the first two components of a module name),
  the layers of plan Section 7.3 (the same as `scripts/check_sources.py`), the root files that
  may import anything, and forbidden imports by module prefix.
- `hierarchies.modelTypes`: the types between which the hierarchies view draws maps.
- `verdicts`: the verdict matrices, rows and columns selected by library, kind, namespace, name
  pattern, result type, sort and argument types (below).
- `documents`: the documents scanned for citations, and the files whose task items are sections.

## The views

1. **Declarations.** The list with search and filters, as before, over the loaded libraries.
   The panel of a declaration shows its statement, documentation, status (proved, `sorry`, added
   axiom), the binder telescope of its type (hypotheses with their predicate heads and polarity,
   explicit arguments, conclusion or result type), and every edge in both directions: parents,
   fields, children, constructors, instances of and for it, the functions from and into a type,
   the predicates on it, the theorems that conclude it, its negation or assume it, the claims a
   theorem settles, the verdict cells, the uses and users, and the document sections that cite
   or mention it.
2. **Architecture.** The import graph collapsed to folders, with the number of imports on each
   arrow, the counts of modules, declarations, theorems and `sorry`, and the layer check (a matrix
   of the layered folders; an import against the rule is red). A folder opens into its modules,
   a module into its imports and importers. This view needs no library to be loaded.
3. **Types.** The entity-relationship graph of structures, classes, inductive types and
   definitions of types: `extends`, `field` (with the field names), constructor arguments, `map`
   (a function from one type to another, with its name), instances (type → class), and
   "defined from". Centred on one type, with depth 1 to 3 and a filter by edge kind; at most 90
   vertices.
4. **Hierarchies.** The forest of `extends` (parents above); the predicates on a chosen type
   with the theorems between them (an arrow P → Q is a theorem with the single premise P among
   these predicates and the conclusion Q; options for several premises, negated conclusions and
   transitive reduction), for example the domains `IsRound`, `IsTick`, `IsSemiMarkov` on
   `WorldModel`; the maps between model types (`config.json`).
5. **Logic.** The ledger of claims (a definition `X : Prop` without explicit arguments) with
   their status, proved, refuted, `sorry`, conditional or open, and the theorems that settle them;
   the hypergraph of the theorems that assume or conclude a chosen predicate.
6. **Verdicts.** The configured matrices, rows × columns, each cell linked to its theorems.
7. **Documents.** For each document (top-level notes, `notes/`, `checkpoints/`, `Trial/README.md`,
   this file), its sections with the declarations they cite or mention; the reverse is in the
   panel of each declaration.

Graphs are drawn by the page in SVG: layers by longest path after reversing the edges that close
a cycle, the order in a layer by barycentres over six sweeps, long edges through dummy vertices.

## What is recorded

For every listed declaration (under `--root`, or of the given modules with `--by-module`) that
has a source position of its own, the fields of the earlier dump:

- `name`, `kind` (theorem, def, abbrev, instance, structure, class, inductive, constructor, field,
  axiom, opaque), `module`, `file`;
- `type`: the pretty-printed type, names relative to the namespace, cut after 4,000 characters
  (`typeCut` marks a cut);
- `line`: the line of the declared name, which is the line to cite; `firstLine` to `lastLine`:
  the whole declaration with its documentation comment and attributes;
- `doc`: the documentation comment;
- `usesType`, `usesBody`: the other declarations of the project that the type, respectively the
  definition body or proof, refers to; `usedBy` is the reverse (over all libraries of the build);
- `scalars`, `scalarsBody`, `scalarsVia`: the concrete scalar types `Rat`, `Real`, `NNRat`,
  `NNReal`, `ENNReal`, `EReal` in the type, in the body of a definition, and the declarations
  through which they enter the type;
- `axioms`: what `#print axioms` reports; `private` for private declarations;

and the new structural records, read from the elaborated terms (types, constructor types,
structure and instance information), never from the printed text:

- the binder telescope of the type: `tTypes` (binders that are types), `tInsts` (classes of the
  instance binders), `tHyps` (binders whose type is a proposition), `tArgs` (type heads of the
  explicit data binders), and the result: `tConcl` (a proposition), `tRes` (the type heads of a
  type) or `tSort` (`Prop` for a predicate, `Type` for a definition of a type);
- a predicate entry is `[head, polarity, via, argument heads, skeletons]`: the head constant of
  the proposition, looking through `¬` (polarity −1), `∧`, `↔`, `∃` and nested `∀`/`→`
  (marked in `via`), the heads of its explicit arguments and, if one of them has constant
  parameters, its skeleton (`odrsuw(ownerInfos)` for `odrsuw (ownerInfos ℚ)`);
- `parents` and `fields` (`[name, kind, heads]`, kind `data`, `prop`, `pred`, `type` or `inst`)
  of a structure; `ctors` (`[name, heads]`) of an inductive type; `instOf` (`[class, subject
  heads]`) of an instance; `alias` (the type heads of the body of a definition of a type);
  `defProp` (the predicate heads of a predicate defined by `¬`, `∧`, `↔` from others);
- the direct imports of every module (`imports` in the raw dump).

A *type head* is a constant at the head of an application that is a type former, collected from
the result, the explicit domains and the explicit arguments of an applied type former, to depth
2. Declarations that Lean generates without a source position are listed by name only, under
`generated`.

Derived by `build.py`: `usedBy`, `scalarsVia`; the claims and the theorems that settle them; the
verdict cells; the folders, import edges and the layer check; the citations and mentions of the
documents.

## Verdicts

A verdict is a theorem whose conclusion, after the binders of types and instances, is `P s …` or
`¬ P s …` (directly or as a conjunct), with `P` a column and the head of the subject argument `s`
a row; with further hypotheses (binders whose type is a proposition) it is conditional. The
subject is the first explicit argument, or with `"subject": "lastRow"` the last explicit argument
whose head is a row. A row with constant parameters is split by them (`quwods(ownerInfos)`,
`quwods(groupRecalls)`, also when the argument is elaborated under `fun` binders); the row
`quwods` alone holds the theorems for a variable parameter. A cell is "holds", "fails",
"holds/fails with `sorry`", "conditional" (only theorems with hypotheses) or "both"
(unconditional proofs of both, which would deserve a look); all theorems of a cell are listed.

Configured: the responsibility functions × axioms (rows: definitions whose value is an `RF` and
that take no `RF`; columns: predicates `RF K → Prop` in `Responsibility.RF`), and the power
metrics × axioms (rows: definitions whose value is an object of a level, `RoundGACObject`, ...;
columns: `Axiom…`). Lifted verdicts over every ordered field are recognised by the same rule,
the field being a binder.

## Cost (measured 15 December 2026, Lean v4.36.0, two threads)

| Library | Modules | Declarations | Lean process | Peak memory | Shard |
|---|---:|---:|---|---|---:|
| `SafeAgents` | 54 | 1,958 | 8 to 16 s | 8.5 GB | 3.1 MB |
| `Trial` | 52 | 3,044 | 10 to 14 s | 8.6 GB | 3.8 MB |
| `Responsibility` | 342 | 15,230 | 33 to 52 s | 8.8 GB | 28 MB |

The counts of `SafeAgents` and `Trial` are of the build of that day, while files moved from one to
the other; times are of the Lean process alone, peaks per process.

The peak is the resident size, most of it memory-mapped `.olean` files of Mathlib (about 6.6 GB).
From cached dumps the Python part takes about 1.5 s, and the up-to-date check
(`lake build --no-build`) about 15 s more; `decls.json` of `SafeAgents` and `Trial` is about
7.5 MB, `index.html` about 1 MB. The page loads `SafeAgents` and `Trial` at start; the
responsibility shard is loaded on request.

## Known limits

- It reads build output and compiles nothing. A source file without a compiled module is missing
  from the page, with a warning. Do not run it while `lake build` is running (the lock prevents
  it in this project).
- The structural records are syntactic: they show which named constants a statement connects,
  not a semantic implication. A step by definitional unfolding (`rfl`, `decide`, `simp` with a
  lemma that holds by `rfl`) leaves no trace in the uses; a predicate written through an
  abbreviation keeps the abbreviation as its head; a hypothesis `P → False` is not read as `¬ P`.
- Type heads go to depth 2 and see only constants that are type formers; a field of type `α → K`
  with both variables has no head.
- A verdict needs the subject to be a constant (or a constant applied to parameters); a theorem
  about a variable `R` with hypotheses is a statement between predicates, shown in the logic
  view, not a verdict. Operations such as `RF.closure` are not rows.
- Mentions in documents are resolved by unique full name or unique ending of a name; a short
  name that several declarations end with is not linked, and a unique ending can still be a
  different object than the author meant.
- `theorem` and `lemma` are both shown as theorem; a definition marked `@[reducible]` is shown as
  abbrev. An `example` creates no declaration and does not appear.
- Private declarations are shown under their source names; two with the same name in different
  modules get the same name, and links lead to the first.
- Module system: the dump was tested on one small file with a `module` header (earlier version);
  the structural records were not tested on module files.
- The axiom lists rely on the data Lean v4.36.0 stores in each `.olean`.
- Source links work once the branch is pushed, and point to the right lines only if the pushed
  files are the ones that were compiled.

## Files

| File | Role |
|---|---|
| `Dump.lean` | Lean program: imports compiled modules and writes the raw dump |
| `build.py` | finds modules, runs the dumps, derives the edges, writes the output |
| `config.json` | libraries, folders and layers, verdict matrices, documents |
| `template.html` | the page without data; edit this, not `out/index.html` |
