# S3TI, round 1 (wave 12, Group A, branch `wave12-a`)

Scope of the round (shortened on the coordinator's instruction): the two Round statements of
Proposition 2. `FirstTheoremIPZRel` is left for round 2.

## Items

- **disproved** `FirstTheoremIP` (`Trial/Power/Axioms/FirstTheorems.lean`):
  `not_firstTheoremIP (hQ1 : QuasiArithRepSeq) (hQ2 : InvariantGeneratorScale)
  (hAO : AdditiveOuter) : ¬ FirstTheoremIP`, in `Trial/Power/Axioms/FirstIPVerdict.lean`.
  Already the first part (separability) fails: `lexIP C` (`FindingIPLexCounter`) at
  `paperC (1/2)` (`PaperCSatisfies`).
- **disproved** `FirstTheoremIP4S` (same trial file):
  `not_firstTheoremIP4S (hAO : AdditiveOuter) : ¬ FirstTheoremIP4S`, same new file. The second
  part fails: `convexCounterIP C` (`FindingIP4SConvexCounter`) at `paperC (1/2)`.
- **proved**, general forms: `not_firstTheoremIP_of`, `not_firstTheoremIP4S_of` (same file): each
  claim is false as soon as some Round capability meets (C1a) to (C6a) (hypothesis
  `hC : ∃ C : RoundGACObject ℝ, AxiomC1a C (roundDomain ℝ) ∧ … ∧ AxiomC6a C (roundDomain ℝ)`).
- **open** `FirstTheoremIPZRel` (`Trial/Power/Axioms/Parallel.lean`): not started in Lean; only
  the statement and its docstring were read.

The named hypotheses are kept as hypotheses: each claim is an implication from them, so the
unconditional `¬` is not available without proofs of Q1, Q2, Q3 (Q2, Q3: task S3TK; Q1 out of
scope). Once S3TK delivers `AdditiveOuter`, `¬ FirstTheoremIP4S` becomes unconditional by one
line; `¬ FirstTheoremIP` still needs Q1.

## Repairs (ruling 112)

No new statement: both repairs exist and are proved, and the new file's header names them.
`FirstTheoremIP` → `FirstTheoremIP7S` (ruling 97; `firstTheoremIP7S`,
`SafeAgents/Power/Axioms/FirstIP7S.lean`); `FirstTheoremIP4S` → `FirstTheoremIP4SRound`
(ruling 98; `firstTheoremIP4SRound`, `SafeAgents/Power/Axioms/FirstIP.lean`), and its first part
alone is `ipLogForm_of_separable`. No new definition that carries meaning.

## Files, moves, imports

- New: `Trial/Power/Axioms/FirstIPVerdict.lean` (95 lines; imports
  `Trial.Power.Axioms.Counters`, `Trial.Power.Axioms.PaperC`). Import line for `Trial.lean`:
  `import Trial.Power.Axioms.FirstIPVerdict`.
- No move to `SafeAgents/` (disproofs; the claims stay in the trial file as closed `def`s with
  `not_…` beside them, ruling 108). No trial copy to remove.
- Docstrings of `FirstTheoremIP` and `FirstTheoremIP4S` (not my file): the status lines could
  now say "false under its named hypotheses, proved in Lean: `not_firstTheoremIP…`".

## Checks

    leancheck Trial/Power/Axioms/FirstIPVerdict.lean: rc=0 errors=0 warnings=0 seconds=242
    lake build Trial.Power.Axioms.FirstIPVerdict: Build completed successfully (18389 jobs)
    'SafeAgents.not_firstTheoremIP' depends on axioms: [propext, Classical.choice, Quot.sound]
    'SafeAgents.not_firstTheoremIP4S' depends on axioms: [propext, Classical.choice, Quot.sound]

(The `#print axioms` lines were removed from the file after the check; the build above is of the
file as committed.)

## Proposed rows

- `NAMES.md` / `Trial/README.md`: `not_firstTheoremIP`, `not_firstTheoremIP4S` (and the `_of`
  forms), `Trial/Power/Axioms/FirstIPVerdict.lean`: "Proposition 2 as printed, and its part 4
  with (I7-S) and convexity on `[0, 1]`, are false on the Round domain under Q1 to Q3
  (resp. Q3); proved".
- `notes/phase-a-gac-ip.md`, Sections 4 and 5.2: the verdicts are now Lean theorems.

## Points for review

- The verdicts are conditional on the named hypotheses by the shape of the claims, not by a gap
  in the counter-models (these are unconditional: `FindingIPLexCounter`,
  `FindingIP4SConvexCounter`, `PaperCSatisfies`).

## Next round

`FirstTheoremIPZRel`: work out by hand whether parts (a) and (b) hold as stated (the sketch of
15 December leaves `F` free below `f 1` and asks the form only at relevant humans), then prove or
disprove in Lean; proof to `SafeAgents/Power/Axioms/FirstIPRel*.lean` only if everything named
is in the library, else to `Trial/Power/Axioms/FirstIPVerdictZ.lean`.
