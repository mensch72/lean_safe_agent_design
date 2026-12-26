import Trial.Power.Axioms.FirstIPVerdict
import SafeAgents.Axiomatics.ClassicalProofsScale
import SafeAgents.Axiomatics.ClassicalProofsSeq

/-!
# Trial: The EMPO paper's Proposition 2 on individual power fails as stated, and so does one repair

`AdditiveOuter` (Q3) is proved in `SafeAgents/Axiomatics/ClassicalProofs.lean`
(`additiveOuter_holds`), so the verdicts of `Trial/Power/Axioms/FirstIPVerdict.lean` lose that
hypothesis: `not_firstTheoremIP4S'` is unconditional, and `not_firstTheoremIP'` keeps Q1 and Q2.
Q2 in the form for factors (`InvariantGeneratorScale`) is proved too
(`invariantGeneratorScale_holds`), so `not_firstTheoremIP''` has Q1 as its only hypothesis.
Q1 for sequences is proved as well (`quasiArithRepSeq_holds`): `not_firstTheoremIP_uncond` is
unconditional.
-/

namespace SafeAgents

/-- **`FirstTheoremIP4S` is false** [proved], with no hypothesis: `not_firstTheoremIP4S` with Q3
supplied by `additiveOuter_holds`.

The result is `¬ FirstTheoremIP4S`. -/
theorem not_firstTheoremIP4S' : ¬ FirstTheoremIP4S :=
  not_firstTheoremIP4S additiveOuter_holds

/-- **`FirstTheoremIP` is false** [proved], under Q1 and Q2: `not_firstTheoremIP` with Q3
supplied by `additiveOuter_holds`.

* `hQ1`: Q1 for sequences
* `hQ2`: Q2 in the form for factors

The result is `¬ FirstTheoremIP`. -/
theorem not_firstTheoremIP' (hQ1 : QuasiArithRepSeq) (hQ2 : InvariantGeneratorScale) :
    ¬ FirstTheoremIP :=
  not_firstTheoremIP hQ1 hQ2 additiveOuter_holds

/-- **`FirstTheoremIP` is false** [proved], under Q1 only: `not_firstTheoremIP` with Q2 (the
form for factors) supplied by `invariantGeneratorScale_holds` and Q3 by `additiveOuter_holds`.

* `hQ1`: Q1 for sequences

The result is `¬ FirstTheoremIP`. -/
theorem not_firstTheoremIP'' (hQ1 : QuasiArithRepSeq) : ¬ FirstTheoremIP :=
  not_firstTheoremIP hQ1 invariantGeneratorScale_holds additiveOuter_holds

/-- **`FirstTheoremIP` is false** [proved], with no hypothesis: `not_firstTheoremIP''` with Q1
supplied by `quasiArithRepSeq_holds`.

It has no parameters; the result is `¬ FirstTheoremIP`. -/
theorem not_firstTheoremIP_uncond : ¬ FirstTheoremIP :=
  not_firstTheoremIP'' quasiArithRepSeq_holds

end SafeAgents
