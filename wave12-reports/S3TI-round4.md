# S3TI, round 4 (wave 12, Group A, branch `wave12-a`)

## Verdict
`FirstTheoremIPZRel` holds as stated, but only emptily: no `I` meets the hypotheses of either part.
The same is true of the repair `FirstTheoremIPZRelRec`. A third version, `FirstTheoremIPZFaithful`,
is proved in full, and the paper's own power meets its hypotheses. Capabilities outside `[0, 1]` do
occur, but they are not the reason: the reason is that (I7-Zr) and (I7-Sr) admit a matching of an
own mover with a believed one. `HumanModel.par` makes such a mover believed, so two components that
differ only in who is own have the same product; the separable form gives them different powers.

## Items (all in `Trial/Power/Axioms/`, unless a path is given)
- **proved** `coverageDomain_cap_any` (`FirstIPVerdictZCap.lean`): for every real `c` a member of
  `coverageDomain` (one human, two states, one action) where a relevant human has a capability `c`.
  It has two goals, not one: coverage at the root, where the human is relevant, needs the second.
- **proved** `not_coverageRecDomain_cap_mem` (same file): the laws of the record do not give `hC`
  either. `WaitPiece.WF` accepts a cut clock with a wrong survival probability (weight above 1).
- **holds emptily** `firstTheoremIPZRel : FirstTheoremIPZRel` and `firstTheoremIPZRelRec :
  FirstTheoremIPZRelRec` (`FirstIPVerdictZEmpty.lean`): the separable form excludes (I7-Zr), and it
  excludes (I7-Sr), on both domains (`FindingIPZRelEmpty`, `FindingIPZRelRecEmpty`).
- **proved** `FindingI6DGenEmpty`, `FindingI6DGenCoverageEmpty` (`FirstIPVerdictZWait.lean`): the
  separable form also excludes the library's `AxiomI6D`, with exact waits and on `coverageDomain`: it
  speaks of every mover, and the laws of the record do not bind `cond` for a mover relevant nowhere.
- **proved** `FindingIPZRelExactEmpty`, `FindingIPZWaitInside` (`FirstIPVerdictZSub.lean`): the same with
  exact waits; and additivity fails where a wait lies inside an event, which the product does not read.
- **proved** `firstTheoremIPZFaithful : FirstTheoremIPZFaithful` (`FirstIPVerdictZMain.lean`), both parts.
- **proved** `firstTheoremIPZFaithful_nonempty`, `paperForm_iff` (`FirstIPVerdictZSat.lean`): the paper's
  power meets all hypotheses; for a separable `I`, (I7-Zf) ⟺ formula (2) ⟺ (I7-Sf) and (I6-Dr).
- **proved** `hC` and `hge` for relevant humans if the weights lie in `[0, 1]`, which exact waits give
  (`ExactWaits.unitWeight`): `paperGAC_mem_Icc`, `one_le_sum_paperGAC`; and
  `paperGAC_par_static`, `paperGAC_par_decided`, `coverageDomain_par`, `paperGAC_wait`,
  `paperGAC_past` (`SafeAgents/Power/Axioms/FirstIPRelCap.lean`, `FirstIPRelPar.lean`, `FirstIPRelWait.lean`).

## New definitions, for review (rule 37), in `FirstIPVerdictZFaithful.lean`
- `coverageExactDomain := coverageRecDomain W H π ∧ W.ExactWaits`; `ExactWaits`: every cut clock
  `cut Λ d s` in a wait has `s = expFactor Λ d` (`WaitPiece.Exact`).
- `ParFaithful W₁ H₁ W₂ H₂ μ`: `∀ i, H₂.own (μ i) = H₁.own i`; no wait on a move inside an event, and
  `WaypointBeforeEnd`, in both components.
- (I7-Zf) `AxiomI7ZGenFaithful`, (I7-Sf) `AxiomI7SGenFaithful`: `AxiomI7ZGenRel`, `AxiomI7SGenRel` with the
  added hypothesis `ParFaithful`. (I6-Dr) `AxiomI6DGenRel`: `AxiomI6D` for humans relevant before and after the wait.
- `FirstTheoremIPZFaithful`: `FirstTheoremIPZRel` with these three axioms on `coverageExactDomain`, without Q3.
- `genPaperIP C lam ζ` (`FirstIPVerdictZSat.lean`): `λ log₂ ∑ᶠ g, C^ζ` over the goals of the human.

## Not checked, open
- [by hand] `ParFaithful.ends₂` and exact waits are needed; `own` and `sub₁` have a finding in Lean.
  `sub₂` and `ends₁` are used by no proof: they weaken the axioms, so they may be dropped on review.
- [by hand] `AxiomI6dSM` also speaks of every mover, so the paper's power may fail it on the SemiMarkov
  domain; the theorems there are not empty for this reason (their sum form binds counted humans only).
- `check_argdocs.py` not run (it needs the browser build); a rough script found no missing entry.
- One commit, 00b7848, held a version of `FirstIPVerdictZWait.lean` that did not compile; 615a20f repairs it.

## Checks
`leancheck`: rc=0, 0 errors, 0 warnings for the 12 files of the round, no `sorry`; all modules built.
`#print axioms` of the main results above: `[propext, Classical.choice, Quot.sound]`.

## To merge
- Imports, `Trial.lean`: `Trial.Power.Axioms.FirstIPVerdictZCap`, `…ZEmpty`, `…ZWait`, `…ZSub`, `…ZSat` (the
  rest follows). `SafeAgents/Power.lean`: `SafeAgents.Power.Axioms.FirstIPRelWait` (imports the other two).
- `Trial/Power/Axioms/Parallel.lean`: the docstring of `FirstTheoremIPZRel` should say "holds emptily".
- `NAMES.md`: (I7-Zf), (I7-Sf), (I6-Dr), `ParFaithful`, `coverageExactDomain`, `ExactWaits`.
- Next round: findings for `ends₂` and exact waits; (I6-d) on the SemiMarkov domain for counted humans.
