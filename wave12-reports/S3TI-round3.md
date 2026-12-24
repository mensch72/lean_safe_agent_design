# S3TI, round 3 (wave 12, Group A, branch `wave12-a`)

## Items

- **open** `FirstTheoremIPZRel` (`Trial/Power/Axioms/Parallel.lean`): neither proved nor
  disproved. The doubt of round 2 is **not tested in Lean**: no counter-model was built.
- **stated** (for review, rule 37) `coverageRecDomain` and `FirstTheoremIPZRelRec`, the repair
  with the missing constraint, in `Trial/Power/Axioms/FirstIPVerdictZRec.lean`. Open.

## What was found by reading [by hand]

- `HumanModel.aimed H G π h a = G.closeWith H.own π (H.cond h a)`, and `closeWith` uses the lift
  of `H.cond` at every event whose owner is believed, with no normalisation. `coverageDomain`
  asks `W.WF`, `π.IsPolicy`, the goal clauses and coverage, nothing of `H.cond`. So the doubt
  stands: a believed mover with a conditioned policy of total weight `c` should give a
  capability `c` times a probability, for any real `c`.
- Why no disproof this round: (i) a member of `coverageDomain` with such a capability needs a
  new record with coverage at every state (the gadget `SMFirstIP.world` has the state `root`
  outside the goal `none`), its `W.WF`, and the value of `gac` under a policy that is not
  `pol`; (ii) a disproof of the claim needs more: an `I` that meets (I7-Zr) or (I7-Sr) and
  (I6-D) for all members of `coverageDomain`, hence the product formula of the capability for
  all of them; the library has it under `IsSemiMarkov` (`parA_static_cap_of_carrier'`) or under
  side conditions that `coverageDomain` does not give (`parSG_gac_decided`: `WaypointBeforeEnd`,
  no wait off waypoints). So the claim as stated may be neither provable nor refutable with the
  present lemmas; the repair is the statement to work on.

## New statements (full text)

    def coverageRecDomain : GenDomain ℝ := fun _ _ _ W H π =>
      coverageDomain W H π ∧ H.WF W.toEventGameForm GoalSet.toGoalFamily

    def FirstTheoremIPZRelRec : Prop :=
      AdditiveOuter →
      ∀ (I : IPObject ℝ) (ω : ℝ) (dr : Discount ℝ), 0 < ω →
        let C := paperGAC (RuleFamily.paper dr (Discount.ofRate ω))
        (IPSeparableGen C I coverageRecDomain → AxiomI7ZGenRel I coverageRecDomain →
          IPPaperFormGenRel C I coverageRecDomain 0) ∧
        (IPSeparableGen C I coverageRecDomain → AxiomI7SGenRel I coverageRecDomain →
          AxiomI6D I coverageRecDomain → IPPaperFormGenRel C I coverageRecDomain 0)

Meaning: `HumanModel.WF` makes `H.joint` and `H.cond` policies of the believed players, so the
capability is a discounted probability. Points for review: whether `HumanModel.WF` is the
right constraint (it also asks the relevant humans to be believed and listed once), and whether
the product of two members stays in `coverageRecDomain` (not checked; the axioms ask it as a
hypothesis, so the repair is well-formed either way).

## Files, checks

- New: `Trial/Power/Axioms/FirstIPVerdictZRec.lean` (imports `Trial.Power.Axioms.Parallel`);
  import line for `Trial.lean`: `import Trial.Power.Axioms.FirstIPVerdictZRec`.
- `leancheck Trial/Power/Axioms/FirstIPVerdictZRec.lean: rc=0 errors=0 warnings=0 seconds=6`;
  module built. Definitions only, no theorem, no `sorry`.
- Names checked for clashes by grep before use (`coverageRecDomain`, `FirstTheoremIPZRelRec`).

## Next round

(1) The small member of `coverageDomain` with a capability outside `[0, 1]` (confirms that
`hC` of `ipPaperFormGenRel_of_forms` fails there). (2) For the repair: `hC` and `hge` on
`coverageRecDomain` (`gac_nonneg` and its upper bound; a relevant human has a goal at the
state), then the realisation steps 2 and 3 of the round-2 report.
