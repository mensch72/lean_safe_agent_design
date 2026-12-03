# Declaration browser

A static page that lists every declaration of the library with its statement, as Lean prints it
from the compiled library: what was actually proved, not what the source text suggests. The same
data feeds the citation checker `scripts/check_cites.py`.

## Running it

```bash
lake build                 # the browser reads the compiled modules; it builds nothing itself
tools/browser/build.py     # one Lean process, then Python
```

Output, in `tools/browser/out/`:

| File | Content |
|---|---|
| `index.html` | the browser: one self-contained page, data embedded; open it from disk |
| `decls.json` | one record per declaration (one per line); read by `scripts/check_cites.py` |
| `summary.md` | counts by kind and by file; statements over concrete scalars; `sorry` and added axioms |

After a refactoring, the usual sequence is `lake build`, `tools/browser/build.py`, then
`scripts/check_cites.py` (with `--fix` to rewrite line numbers that moved).

All three are generated: never edit them by hand. Commit them together with the Lean changes they
describe, so that readers need no Lean installation.

Needs: a finished `lake build`; `lake` on the `PATH` or in `~/.elan/bin`; Python 3 (standard
library only). The page needs no network access, no external script and no font.

Options of `build.py`:

| Option | Effect |
|---|---|
| `--library NAME` | dump another Lake library (may be repeated), e.g. `--library Trial` |
| `--modules M1 M2 ...` | dump exactly these compiled modules |
| `--from-source` | take the module list from the source tree and report modules that are not compiled |
| `--allow-stale` | continue although Lake reports compiled modules that are not current |
| `--dump FILE` | reuse the raw output of an earlier `Dump.lean` run; Lean is not started |
| `--out DIR` | write somewhere else (for experiments) |
| `--branch NAME` | branch or commit for the source links |
| `--strict` | exit code 1 if any declaration depends on `sorryAx` or on an added axiom |
| `--min-free-gb G` | refuse to start Lean with less available memory (default 3; 0 disables) |

Before the dump, `build.py` asks Lake whether the compiled modules are current
(`lake build --no-build`; it compares content hashes and compiles nothing). If they
are not, it stops with exit code 2 and writes nothing, unless `--allow-stale` is given; then the
page and `summary.md` carry a warning, and the citation checker will not trust `decls.json`.

Configuration (repository address, fallback branch, library, root namespace, standard axioms) is
at the top of `build.py`. Source links have the form `<address>/blob/<branch>/<file>#L<line>`;
the branch is the checked-out one.

The dump can be run alone:

```bash
lake env lean --run tools/browser/Dump.lean out.json [--root NS] [--cap N] [--modules FILE] Module ...
```

## What is recorded

For every declaration under the namespace `SafeAgents` that has a source position of its own:

- `name`, `kind` (theorem, def, abbrev, instance, structure, class, inductive, constructor, field,
  axiom, opaque), `module`, `file`;
- `type`: the pretty-printed type, names relative to `SafeAgents`, cut after 4,000 characters
  (`typeCut` marks a cut);
- `line`: the line of the declared name, which is the line to cite; `firstLine` to `lastLine`:
  the whole declaration with its documentation comment and attributes;
- `doc`: the documentation comment;
- `usesType`, `usesBody`: the other listed declarations that the type, respectively the
  definition body or proof, refers to; `usedBy` is the reverse;
- `scalars`: which of `Rat`, `Real`, `NNRat`, `NNReal`, `ENNReal`, `EReal` occur in the type;
  `scalarsBody`: the same for the body of a definition; `scalarsVia`: declarations in the type
  through which such a type enters (for example an abbreviation for the rationals);
- `axioms`: what `#print axioms` reports, for every declaration;
- `private` for private declarations.

Declarations that Lean generates without a source position (recursors, `casesOn`, `injEq`,
`eq_def`, ...) are listed by name only, under `generated`.

## Cost (measured with Lean v4.36.0, one thread)

| Input | Lean process | Peak memory |
|---|---|---|
| the two placeholder modules of the library, 0 declarations | 4.5 to 4.9 s | 3.5 GB |
| two test modules, 48 declarations, importing the real numbers and `linarith` | 4.6 to 5.1 s | 3.6 GB |

Lake's check that the build is current added 1.5 to 1.7 s; a whole run of `build.py` on the
placeholder library took 6.2 s.

The time is almost entirely the import of Mathlib modules; the peak is the resident size reported
by the operating system, most of it memory-mapped `.olean` files. The cost per declaration was too
small to measure at this size and has not been measured on a large library. The Python part took
1 s for 15,000 synthetic declarations; that page was 17 MB and loaded in 0.6 s.

## Known limits

- It reads build output and compiles nothing. A source file of the library without a compiled
  module (not imported by the root file, or not built) is missing from the page, with a warning.
  Do not run it while `lake build` is running.
- The references come from the elaborated terms. A step by definitional unfolding (`rfl`,
  `decide`, `simp` with a lemma that holds by `rfl`) leaves no reference to the unfolded
  definition. Compiler-generated auxiliaries (matchers, abstracted proofs, the internal form of a
  recursive definition, equation lemmas) are looked through.
- The scalar flag sees the listed type names only. A statement can still depend on a concrete
  field in other ways, for example through a type from another library that is built on the reals.
- `theorem` and `lemma` are both shown as theorem; a definition marked `@[reducible]` is shown as
  abbrev. An `example` creates no declaration and does not appear.
- Private declarations are shown under their source names. Two private declarations with the same
  name in different modules get the same name; links then lead to the first.
- A declaration generated by an attribute appears as a record only if the attribute gives it a
  source position; otherwise it is in `generated`. This was not tested for particular attributes.
- Module system: tested on one small file with a `module` header (private and non-exposed bodies,
  ranges, documentation and axioms were all visible); not tested on a whole library.
- The axiom lists rely on the data Lean v4.36.0 stores in each `.olean`; compared with
  `#print axioms` on 17 declarations of the test module, all equal.
- Source links work once the branch is pushed, and point to the right lines only if the pushed
  files are the ones that were compiled.
- The page keeps all data in memory and shows 400 rows at a time.

## Files

| File | Role |
|---|---|
| `Dump.lean` | Lean program: imports compiled modules and writes the raw dump |
| `build.py` | finds modules, runs the dump, writes the three output files |
| `template.html` | the page without data; edit this, not `out/index.html` |
