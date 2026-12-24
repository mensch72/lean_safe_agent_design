# S3TI, round 2 (wave 12, Group A, branch `wave12-a`)

## Items

- **proved** `not_firstTheoremIP4S' : ¬ FirstTheoremIP4S` (no hypothesis) and
  `not_firstTheoremIP' (hQ1 : QuasiArithRepSeq) (hQ2 : InvariantGeneratorScale) :
  ¬ FirstTheoremIP`, in `Trial/Power/Axioms/FirstIPVerdictUncond.lean` (Q3 by
  `additiveOuter_holds`). `¬ FirstTheoremIP` still needs Q1 and Q2.
- **proved** `ipPaperFormGenRel_of_forms` (`Trial/Power/Axioms/FirstIPVerdictZ.lean`): the last
  step of `FirstTheoremIPZRel`. From `IPSumFormGen C I 𝒟 f F`, `f x = α x^ζ` on `[0, 1]`,
  `F X = λ log₂ (X / α)` for `X ≥ α`, capabilities of carried goals in `[0, 1]` (`hC`) and
  `∑ C^ζ ≥ 1` for a relevant human (`hge`), it gives `IPPaperFormGenRel C I 𝒟 0`.
- **open** `FirstTheoremIPZRel` (`Trial/Power/Axioms/Parallel.lean`): neither proved nor
  disproved. No trial copy to remove, no move to `SafeAgents/`.

## `FirstTheoremIPZRel`: what remains [by hand]

The analysis exists in the library: `logOuter_of_multipliers` (`Axiomatics/Steps.lean`),
`power_of_mul`, `power_of_scale` (`Power/Axioms/SMPowMonoScale.lean`). Open are the steps in the
general layer, for `C = paperGAC (RuleFamily.paper dr (Discount.ofRate ω))` on
`coverageDomain` (listed in the header of `FirstIPVerdictZ.lean`):

1. `hC` and `hge` above for this `C` on `coverageDomain`;
2. outer function: members with a relevant human of any sum `X ≥ f 1`, static members with `k`
   goals at the state, their parallel evolution in `coverageDomain` with the sum `k X`
   (`parA_static_cap_of_carrier'`), so (I7-Sr) gives `F (k X) = F X + F (k f 1)`; for part (a)
   the static member must also be decided at once;
3. inner function: part (a), a member decided at once with profile `{1, p}`
   (`parSG_gac_decided`), giving `f (p y) f 1 = f p · f y`; part (b), waits of every duration
   with (I6-D), giving the order of sums kept under every factor `e^(−ω d)`.

Steps 2 and 3 are proved for the SemiMarkov axioms (`logForm_of_static`, `power_of_i6d`); their
models must be shown members of `coverageDomain` (coverage at every state, not weak coverage).

## Point for review: a doubt about the statement [by hand, not checked in Lean]

`coverageDomain` asks `W.WF`, `π.IsPolicy`, listed reach goals with themselves as aims and
coverage; it asks nothing of the record's policies `H.cond` and `H.joint`, and a `FinDist` is a
weighted list with any weights. The capability of a goal is `gac` under `H.aimed`, which uses
`H.cond`. So step 1 (`hC`) may fail: with a believed mover whose `H.cond` has a weight outside
`[0, 1]`, a capability outside `[0, 1]`, possibly negative, seems to occur in `coverageDomain`.
There `IPSeparableGen` says nothing of `f`, and formula (2) reads `x ^ ζ` at a negative `x` (a
convention of `Real.rpow`). If so, the claim is unprovable as stated and probably false; a
disproof needs the product formulas for all members of `coverageDomain`, which the library has
only under `IsSemiMarkov`. The sensible repair (ruling 112): the same claim on the domain
`coverageDomain` with the record's policies well-formed (as `IsSemiMarkov` asks), or with the
conclusion asked only where the capabilities lie in `[0, 1]`. Not stated in Lean this round: I
did not read `HumanModel.aimed` to confirm that no clause normalises the weights.

## Files, checks

- New: `Trial/Power/Axioms/FirstIPVerdictUncond.lean` (imports `Trial.Power.Axioms.FirstIPVerdict`,
  `SafeAgents.Axiomatics.ClassicalProofs`), `Trial/Power/Axioms/FirstIPVerdictZ.lean` (imports
  `Trial.Power.Axioms.Parallel`). Import lines for `Trial.lean`: both modules.
- `leancheck Trial/Power/Axioms/FirstIPVerdictUncond.lean: rc=0 errors=0 warnings=0 seconds=7`
- `leancheck Trial/Power/Axioms/FirstIPVerdictZ.lean: rc=0 errors=0 warnings=0 seconds=7`
- Both modules built by `scripts/leanslot.sh lake build` (completed successfully).
- `'SafeAgents.not_firstTheoremIP4S'' depends on axioms: [propext, Classical.choice, Quot.sound]`
- Round-1 report corrected: `¬ FirstTheoremIP` needs Q1 and Q2.

## Next round

First settle the doubt: a small member of `coverageDomain` with a capability outside `[0, 1]`
(or the proof that none exists). Then either the repair with its proof along steps 1 to 3, or
steps 1 to 3 for the claim as stated.
