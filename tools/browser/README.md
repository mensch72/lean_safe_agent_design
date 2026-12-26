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
| `data/src/<module>.js` | the source text of one module with its highlighting and links, loaded when shown |
| `decls.json` | the records of `SafeAgents` and `Trial` (`declsJson`); read by `check_cites.py` and `check_argdocs.py`; not committed (about 80 MB) |
| `decls.json.gz` | the same, packed (about 8 MB); the scripts read the newer one of the two (`scripts/declsfile.py`) |
| `summary.md` | counts by kind and by folder, with the statements over concrete scalars; `sorry` and added axioms; layers; claims; verdicts; files with an argument that has no explanation |

After a refactoring, the usual sequence is `lake build`, `tools/browser/build.py`, then
`scripts/check_cites.py --lib SafeAgents --lib Trial` (with `--fix` to rewrite line numbers that
moved); `scripts/check_argdocs.py` lists, per file, the arguments without an entry in their
docstring (ruling 102; `--strict` exits with code 1 if there are any, `--counts` for one line
per file). Both scripts say so if Lean files have changed since the dump was made. Then
`tools/map/map.py` writes the map of the trial layer, `Trial/MAP.md`, from the same dump.

All of these are generated: never edit them by hand. `index.html`, `summary.md` and `decls.json.gz`
are committed at checkpoints only (rule 18); the shards in `data/` are never committed.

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
   The panel of a declaration shows its statement (names linked), documentation, its
   **arguments** (below), its **source** (the whole text from the documentation comment and the
   attributes to the end of the declaration, highlighted, names linked; below), status (proved,
   `sorry`, added axiom), the binder telescope of its type (hypotheses with their predicate heads
   and polarity, conclusion or result type), and every edge in both directions: parents,
   fields, children, constructors, instances of and for it, the functions from and into a type,
   the predicates on it, the theorems that conclude it, its negation or assume it, the claims a
   theorem settles, the verdict cells, the uses and users, and the document sections that cite
   or mention it.
2. **Architecture.** The import graph collapsed to folders, with the number of imports on each
   arrow, the counts of modules, declarations, theorems and `sorry`, and the layer check (a matrix
   of the layered folders; an import against the rule is red). A folder opens into its modules,
   a module into its imports and importers and its whole source text, each declaration anchored
   (`#arch:Module|Name` marks one and scrolls to it). This view needs no library to be loaded.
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
- `typeLinks`: the links of the printed type (`[start, end, constant]`, in characters);
  `consts`: the constants that the type and the value use (at most 600; raw dump only);
- `args`: the arguments `[name, kind, type, links, head]` (kind `e`, `i`, `s`, `c`), `res` the
  result `[type, links, head]`; `fieldArgs` (with the field's docstring), `ctorArgs`
  (`[name, docstring, arguments]`) and `nParams` of a constructor; `headDocs` (top level of the
  raw dump) the docstrings of the head constants of argument types;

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

Derived by `build.py`: `usedBy`, `scalarsVia`; the docstring entry of each argument (a sixth
element), `argNeed`, `argMissing`, `argIssues`, `resDoc` (above); the claims and the theorems that settle them; the
verdict cells; the folders, import edges and the layer check; the citations and mentions of the
documents.

## Arguments and their roles

The section ARGUMENTS lists every argument of a declaration in order: implicit, strict implicit,
instance and explicit, section variables included, each with its binder as in the source
(`(d)`, `{K}`, `⦃x⦄`, `[Zero K]`), its type as Lean prints it with the names linked, and its
role. The binders are read from the telescope of the type, so their names are the source's also
where the printed type drops them (`Meas : (K : Type) → Type → [Zero K] → Type` has the binders
`K`, `α` and `[Zero K]`). The arguments end before an anonymous explicit binder (an arrow of a
result type `A → B` after the colon); the rest is the result, the last row. A constructor lists
its parameters too, marked as such.

The role of an argument is, in this order: (a) its entry in the argument list of the docstring
(ruling 102 of `DECISIONS.md`); (b) the first sentence of the docstring of the head constant of
its type, marked "(from the type)" (the head of `Meas K α` is `Meas`; a function type has none);
otherwise "no role given". The result row shows the docstring's sentence on the result. Fields of
a structure are listed the same way, with the field's own docstring as its role; the
constructors of an inductive type with their docstrings and their arguments after the
parameters.

Parsing (`roles` in `build.py`): a list item (`*`, `-` or `+`, continuation lines indented) that
begins with one or more names in backticks, separated by commas or "and", then `:` or a dash, is
an entry for each of them: a binder name, or an instance in brackets, matched by its printed type
(`` `[Zero K]` ``), else by its class if exactly one instance argument has that class, or by a
name (`` `[h : C x]` ``). The sentence on the result is the first sentence that begins with "The
result", "Result", "Returns" or "The value". A name that is no argument, or a second entry for an
argument, is reported (`argIssues`, by `check_argdocs.py` and in the panel). Instance binders that Lean
named `inst` count as anonymous.

The filter "arguments without a role" keeps the declarations with an argument (or a field)
without an entry. `summary.md` counts, per library and for each file with a gap, the arguments that need an entry
(all arguments; for a constructor those after the parameters; every field; projections and the
constructor of a structure need none), those without an entry, and those without any role.

## Source and links

`data/src/<module>.js` holds the lines of a module with spans per line: comments, documentation
comments, strings, keywords and links. The links are those the compiler resolved: Lake writes
beside each compiled module an `.ilean` file with the position of every reference to a constant
(the data of the editor's "go to definition"), after namespaces, `open`, dotted access
(`d.sum` is `Finsupp.sum`) and the lemmas of `simp [..]`. A constant of a project module links to
its declaration in the page (a generated name such as `Foo.rec` to `Foo`), any other to the
Mathlib documentation (`.../mathlib4_docs/find/?pattern=NAME#doc`). The declared name of each
declaration links to itself. Names in backticks in comments are resolved by name, and only where
the result is unique: among the constants that the enclosing declaration uses (`consts` of the
dump, read from the type and the value), then those the file refers to, then the declarations of
the project by full name or ending (an ending only for names of three characters or more, so
that a variable such as `F` stays unlinked). `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ` link to `Nat`, `Int`, `Rat`, `Real`,
`Complex` (a fixed table). Not linked: local variables and binders, other notation (`→₀`, `∑`,
`•`), attributes, namespaces in `namespace` and `open`, and names in comments that are not unique.
In printed types (the statement, the arguments) the pretty-printer's own tags give the links, and
the text of a notation links to the head constant it prints (`•` to `HSMul.hSMul`).

## Docstrings

Docstrings are shown as Markdown wherever they appear (the documentation comment of a
declaration, the module docstrings above the source of the module view, the docstrings of fields
and constructors, the roles of the arguments): paragraphs, headings, lists with `-`, `*`, `+` or
numbers (nested by indentation), fenced code blocks, `**bold**`, `*italic*`, `_italic_`, code
spans, `[text](url)` (only `http`, `https` and `#` addresses) and `$…$`, which stays monospace
text. The renderer in `template.html` builds the page from text nodes, so no docstring text is
read as HTML. A code span that is exactly a name links to its declaration: by full name,
relative to the namespaces of the declaration shown, or as the unique ending of a loaded
declaration (three characters or more); a Mathlib or Lean name that the loaded shards link
elsewhere links to its documentation.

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
| `SafeAgents` | 58 | 2,134 | 20 to 22 s | 8.5 GB | 5.5 MB |
| `Trial` | 55 | 3,183 | 23 to 26 s | 8.6 GB | 7.1 MB |
| `Responsibility` | 342 | 15,230 | 88 to 96 s | 8.8 GB | 47 MB |

Times are of the Lean process alone, peaks per process. Since the arguments are recorded (one
pretty-printing with links per argument) the dumps take about twice as long as before and the
shards are about 1.7 times as large.

The peak is the resident size, most of it memory-mapped `.olean` files of Mathlib (about 6.6 GB).
From cached dumps the Python part takes about 1.5 s, and the up-to-date check
(`lake build --no-build`) about 15 s more. On 26 December 2026 `decls.json` of `SafeAgents` and
`Trial` has about 79 MB and `index.html` 2.3 MB, for 1,287 modules. The page loads `SafeAgents` and `Trial` at start; the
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
- The source view shows the files as they are on disk; if a file changed after it was compiled,
  the links of its `.ilean` file can be off. A file without `.ilean` gets only the links of
  comments. The sources of `RevealingGoals` are not shown (`"sources": false`).
- Argument types are cut after 1,000 characters. An instance argument that the docstring names by
  a class that several instance arguments have is not matched.
- Source links work once the branch is pushed, and point to the right lines only if the pushed
  files are the ones that were compiled.

## Files

| File | Role |
|---|---|
| `Dump.lean` | Lean program: imports compiled modules and writes the raw dump |
| `build.py` | finds modules, runs the dumps, derives the edges, writes the output |
| `config.json` | libraries, folders and layers, verdict matrices, documents |
| `template.html` | the page without data; edit this, not `out/index.html` |
