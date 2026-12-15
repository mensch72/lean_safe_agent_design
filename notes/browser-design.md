# The project browser: design (15 December 2026)

A side project asked by the user on 15 December 2026: make the Lean code explorable, and extend
the declaration browser `tools/browser/` so that it shows not only verdict tables but the logical
structure of the whole project: the architecture of the libraries, the hierarchies of models and
domains, and the relationships between the entity types. The browser of the responsibility
library's original repository had a verdict matrix and dependency graphs
(`notes/responsibility_theory.md`, Section 8.1); `tools/browser/` copied its design without the
verdict part. The original repository is not touched; this extends `tools/browser/` here, which
can also read the compiled copy `Responsibility/` (reading and building it is allowed, editing it
is not).

## 1. One data model: a typed graph from the compiled terms

Every view is a view of one graph `G = (V, E)`, extracted from the elaborated terms of the
compiled modules (never from the source text and never from pretty-printed strings, the weak
point of the earlier verdict tables, `notes/responsibility_theory.md`, Section 4.4). Only the
configuration (Section 4) is written by hand.

Vertices: modules; declarations (with kind, statement, source range, documentation, axioms, as
now); document sections (a note's section, a ruling of `DECISIONS.md`, a task of `plan.md`, a
checkpoint note), from the citations that `scripts/check_cites.py` already parses.

Edges, each with its kind:

| Kind | From → to | Read from |
|---|---|---|
| `imports` | module → module | the module headers |
| `usesType`, `usesBody` | declaration → declaration | as now |
| `extends` | structure → parent structure | the structure information |
| `field` | structure → type (with the field's name) | the head constants of the field types |
| `ctorArg` | inductive → type | the constructor argument types |
| `instanceOf` | instance → class, and the type it is for | the instance's type |
| `map` | function `f : A₁ → … → B` → entity types `Aᵢ`, `B` | explicit binders and result |
| `hyp`, `concl` | theorem → predicate (with polarity) | the binder telescope of the type |
| `settles` | theorem → claim `X : Prop` (proves `X`, or refutes: `¬ X`) | the theorem's type |
| `verdict` | theorem → (predicate, subject, polarity, conditional?) | Section 3 |
| `cites` | document section → declaration | the citation parser |

A theorem `∀ x, H₁ → … → Hₖ → C` is read as the hyperedge `{head H₁, …, head Hₖ} ⇒ head C`,
with `head` looking through `¬`, `∧` and `↔` (marked); binders whose types are types or instances
are not hypotheses. This is syntactic: it shows which named predicates a theorem connects, not a
semantic implication between them, and unfolding by `rfl` or `decide` leaves no trace (the known
limit of the uses, `tools/browser/README.md`).

Status of a declaration: proved (no `sorryAx`), `sorry` (transitively), or an added axiom (as
now). Status of a claim (a `def … : Prop` used as a statement): proved, refuted, `sorry`, open,
from the `settles` edges.

## 2. Views (tabs of one page)

1. **Declarations**: the present list, with a panel per declaration that shows all its edges in
   both directions, and the documents that cite it.
2. **Architecture**: the import graph collapsed to folders (`Core`, `Models`, `Power`,
   `Axiomatics`, `Trial/…`, `Responsibility/…`), with counts, `sorry` counts and the layer rule of
   plan Section 7.3 checked (an import that the configured matrix forbids is marked); a folder
   opens into its modules.
3. **Types**: the entity-relationship graph of structures, classes, inductive types and
   definitions of types, with `extends`, `field`, `ctorArg` and `map` edges; centred on one type,
   with a depth `k` and filters by edge kind.
4. **Hierarchies**: the forest of `extends`; the inclusions between predicates on one type (for
   example the domains `IsRound`, `IsTick`, `IsSemiMarkov` and the theorems between them); the
   maps between model types (embeddings, copies such as the copy by round count).
5. **Logic**: the ledger of claims with their status and the theorems that settle them; the
   hypergraph of theorems between named predicates (axioms ⇒ forms, inclusions), centred on a
   predicate; for a predicate, the theorems that assume it and those that conclude it.
6. **Verdicts**: matrices subjects × predicates (Section 3), each cell linked to its theorems.
7. **Documents**: for each document section, the declarations it cites, and the reverse; a ruling
   shows what in the library carries it.

Graphs are drawn in SVG by the page itself (no external script, as now): a layered layout
(layers by longest path, order by barycentres over a few sweeps). Graphs above a few hundred
vertices are shown collapsed (folders, namespaces) or as the neighbourhood of a chosen vertex.

## 3. Verdicts, generically

A *verdict* is a theorem whose conclusion, after the binders of types and instances, is
`P s …` or `¬ P s …`, where `P` is a predicate of a configured column set and `s` a constant of
a configured row set (a measure of the responsibility library, a candidate metric of
`Power/Metrics`). With further hypotheses it is a conditional verdict, shown as such. A cell is
"holds", "fails", "holds with `sorry`", "conditional" or empty; several theorems per cell are
listed. Lifted verdicts (over every ordered field from ℚ) are recognised by the same rule, with
the field a binder.

## 4. Configuration and output

- `tools/browser/config.json`: the libraries to dump and how to select their declarations (by
  module, since `Trial` and `Responsibility` use several namespaces), the folder layer matrix, the
  verdict matrices (columns and rows by namespace, name pattern or type), the documents to scan.
- Output in `tools/browser/out/`: `index.html` and one data file per library as a script
  (`data/<library>.js`), loaded on demand, so the page opens from disk with no server and the
  responsibility library (about 23,000 declarations) does not slow the others; `decls.json` keeps
  its present fields (the citation checker reads it), new fields are added.
- One Lean process per library, one at a time, under the lock (plan Section 8.2).
- Generated files are never edited by hand (rule 33) and are committed at checkpoints only
  (rule 18).

## 5. Status

Implemented in `tools/browser/` (15 December 2026; `tools/browser/README.md`). The libraries
`SafeAgents`, `Trial` and `Responsibility` are dumped (the last has 15,230 listed declarations
and 924 generated names, not about 23,000); `RevealingGoals` is configured but dumped only on
request. What it does not do: semantic implication between predicates, the content of proofs,
or anything the compiled terms do not show.

## 6. Changes made in the implementation

Each with its reason; the rest is as above.

- **Heads** look also through `∃` and through a nested `∀`/`→` (the conclusion of an implication
  inside a hypothesis), marked like `¬`, `∧` and `↔`: many statements of the trial are
  existential ("some model of the domain ..."), and their predicate would otherwise be hidden.
- **Predicates** include structures and classes valued in `Prop`: the domains `IsRound`,
  `IsTick`, `IsSemiMarkov` are such structures, not definitions.
- **Verdict subject**: the head of the first explicit argument, or (per matrix,
  `"subject": "lastRow"`) of the last explicit argument whose head is a row, since an axiom of
  the level I takes the capability object and the IP object, and is about the second. A subject
  with constant parameters is a row of its own (`quwods(ownerInfos)`, `quwods(groupRecalls)`):
  the information model changes the function, and one cell for both showed contradictions that
  were none. Operations (functions that take an `RF`, such as `RF.closure`) are not rows.
- **`cites`** are of two kinds: citations as `scripts/check_cites.py` reads them, and mentions
  (a name in backticks that is the unique full name or the unique ending of a declaration name),
  since rulings and notes mostly name declarations without their namespace. Mentions are marked
  as such.
- **`decls.json`** holds the libraries marked `declsJson` (`SafeAgents`, `Trial`), which the
  citation checker resolves; the responsibility library is in its shard only (27 MB).
- **Cache**: the raw dump of a library is reused while its compiled modules and `Dump.lean` are
  unchanged, so a rebuild after a change to `SafeAgents` starts one Lean process.
- **Hierarchies of predicates** draw by default only theorems with a single premise among the
  predicates of the type, with positive conclusions, after transitive reduction; the full
  hypergraph of the predicates on `RF` (148 predicates, about 500 edges) is unreadable, and the
  logic view shows every theorem around one predicate.

## 7. Source text and argument roles (15 December 2026)

Asked by the user on 15 December 2026: show the source of each declaration "like in the
responsibility browser, where the whole code for an item is shown with all keywords linked", and
say what every argument is ("Meas is of Type `(K : Type) → Type → [Zero K] → Type`, but what are
those four things?"). What changed, and why:

- **Source.** The panel of a declaration has a section SOURCE with its whole text (documentation
  comment, attributes, declaration), highlighted and linked; the module view of the architecture
  shows the whole file, each declaration anchored. The text is read from the source files, the
  only place where the browser reads them (the graph stays read from the compiled terms).
- **Links from the compiler, not from a guess.** The links of the source are the references that
  Lean itself records in the `.ilean` file of each compiled module (position → constant, after
  namespaces, `open` and dotted access). This is more exact than matching tokens against the
  constants a declaration uses, which the plan had in mind; those constants (`consts`, read from
  the type and the value) are recorded too and serve the names in backticks in comments, which
  the compiler does not resolve, linked only where one name matches. In printed types the links
  come from the tags of the pretty-printer.
- **Arguments.** The section ARGUMENTS replaces EXPLICIT ARGUMENTS: every argument with its
  binder name (taken from the binder telescope, since the printed type drops non-dependent
  names), kind, linked type and role. The role is the entry of the docstring's argument list
  (ruling 102), else the first sentence of the docstring of the type's head constant, marked as
  such, else "no role given"; so a missing entry is visible, not hidden.
- **Coverage.** A filter "arguments without a role", counts per library and per file in
  `summary.md`, and `scripts/check_argdocs.py` (per file, the arguments without an entry; exit
  code 1 with `--strict`) let the retrofit of the docstrings be tracked.
- **Cost.** One `ppExprWithInfos` per argument: the dumps take longer (`tools/browser/README.md`);
  the sources are one small script per module, loaded when shown, so the page stays light.
- **Docstrings as Markdown** (asked the same day: the documentation comment showed raw `**…**`,
  `*…*` and backticks): a small renderer in the page (paragraphs, headings, lists, fenced code,
  bold, italic, code spans, links, `$…$` as monospace) for every docstring the page shows. It
  builds text nodes only, so no docstring is read as HTML; a code span that is exactly a
  declaration name links to it (short names such as `F` only by full name, since they are
  usually variables).
