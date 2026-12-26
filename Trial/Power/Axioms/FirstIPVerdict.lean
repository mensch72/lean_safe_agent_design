import Trial.Power.Axioms.Counters
import Trial.Power.Axioms.PaperC

/-!
# Trial: The EMPO paper's Proposition 2 on individual power fails as stated: the counterexamples

Both claims of `Trial/Power/Axioms/FirstTheorems.lean` are false under their named hypotheses.
The counter-models are those of `Trial/Power/Axioms/Counters.lean` (`FindingIPLexCounter`,
`FindingIP4SConvexCounter`), and the EMPO paper's capability `paperC (1/2)` supplies an object of
the level C that meets (C1a) to (C6a) (`PaperCSatisfies`).

* `not_firstTheoremIP_of`, `not_firstTheoremIP4S_of` [proved]: each claim is false as soon as
  some capability meets (C1a) to (C6a) on the Round domain.
* `not_firstTheoremIP` [proved]: `QuasiArithRepSeq → InvariantGeneratorScale → AdditiveOuter →
  ¬ FirstTheoremIP`; already the first part (separability) fails.
* `not_firstTheoremIP4S` [proved]: `AdditiveOuter → ¬ FirstTheoremIP4S`; the second part (strict
  convexity of the inner function on all of `[0, 1]`) fails, the first part is the theorem
  `ipLogForm_of_separable`.

The hypotheses Q1, Q2 and Q3 stay arguments here: each claim is an implication from them, so its
negation needs them.  All three are theorems (`quasiArithRepSeq_holds`,
`invariantGeneratorScale_holds`, `additiveOuter_holds`);
`Trial/Power/Axioms/FirstIPVerdictUncond.lean` has the verdicts without hypotheses,
`not_firstTheoremIP_uncond` and `not_firstTheoremIP4S'`.  The repairs exist already
and are not restated here: for `FirstTheoremIP` the candidate with (I7-S) added,
`FirstTheoremIP7S` (ruling 97); for `FirstTheoremIP4S` the statement with convexity on the
realised capabilities only, `FirstTheoremIP4SRound` (ruling 98), proved as
`firstTheoremIP4SRound` (`SafeAgents/Power/Axioms/FirstIP.lean`).
-/

namespace SafeAgents

/-- **`FirstTheoremIP` is false as soon as some capability meets its hypotheses** [proved]: for
such a `C` the lexicographic power `lexIP C` satisfies (I1a) to (I4a) and is not separable
(`FindingIPLexCounter`), against the first part of the claim.

* `hQ1`: Q1 for sequences
* `hQ2`: Q2 in the form for factors
* `hAO`: Q3
* `hC`: some Round capability object over ℝ meets (C1a), (C2a), (C3), (C4a), (C5a) and (C6a)

The result is `¬ FirstTheoremIP`. -/
theorem not_firstTheoremIP_of (hQ1 : QuasiArithRepSeq) (hQ2 : InvariantGeneratorScale)
    (hAO : AdditiveOuter)
    (hC : ∃ C : RoundGACObject ℝ, AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧
      AxiomC3 C (roundDomain ℝ) ∧ AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧
      AxiomC6a C (roundDomain ℝ)) :
    ¬ FirstTheoremIP := by
  intro hc
  obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := hC
  obtain ⟨i1, i2, i3, i4, -, -, hn⟩ := FindingIPLexCounter C c1 c2 c3 c4 c5 c6
  exact hn (hc hQ1 hQ2 hAO C (lexIP C) c1 c2 c3 c4 c5 c6 i1 i2 i3 i4).1

/-- **`FirstTheoremIP` is false** [proved], under its named hypotheses: `paperC (1/2)` meets
(C1a) to (C6a) (`PaperCSatisfies`), so `not_firstTheoremIP_of` applies.

* `hQ1`: Q1 for sequences
* `hQ2`: Q2 in the form for factors
* `hAO`: Q3

The result is `¬ FirstTheoremIP`. -/
theorem not_firstTheoremIP (hQ1 : QuasiArithRepSeq) (hQ2 : InvariantGeneratorScale)
    (hAO : AdditiveOuter) : ¬ FirstTheoremIP :=
  not_firstTheoremIP_of hQ1 hQ2 hAO ⟨paperC (1 / 2), PaperCSatisfies (1 / 2) (by norm_num)
    (by norm_num)⟩

/-- **`FirstTheoremIP4S` is false as soon as some capability meets its hypotheses** [proved]:
for such a `C` the power `convexCounterIP C` has the separable form and satisfies (I1a) to (I5a)
and (I7-S), and `IPLogFormConvex` fails for it (`FindingIP4SConvexCounter`), against the second
part of the claim.

* `hAO`: Q3
* `hC`: some Round capability object over ℝ meets (C1a), (C2a), (C3), (C4a), (C5a) and (C6a)

The result is `¬ FirstTheoremIP4S`. -/
theorem not_firstTheoremIP4S_of (hAO : AdditiveOuter)
    (hC : ∃ C : RoundGACObject ℝ, AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧
      AxiomC3 C (roundDomain ℝ) ∧ AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧
      AxiomC6a C (roundDomain ℝ)) :
    ¬ FirstTheoremIP4S := by
  intro hc
  obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := hC
  obtain ⟨hs, i1, i2, i3, i4, i5, i7, hn⟩ := FindingIP4SConvexCounter C c1 c2 c3 c4 c5 c6
  exact hn ((hc hAO C (convexCounterIP C) c1 c2 c3 c4 c5 c6 i1 i2 i3 i4 hs i7).2 i5)

/-- **`FirstTheoremIP4S` is false** [proved], under its named hypothesis: `paperC (1/2)` meets
(C1a) to (C6a) (`PaperCSatisfies`), so `not_firstTheoremIP4S_of` applies.

* `hAO`: Q3

The result is `¬ FirstTheoremIP4S`. -/
theorem not_firstTheoremIP4S (hAO : AdditiveOuter) : ¬ FirstTheoremIP4S :=
  not_firstTheoremIP4S_of hAO ⟨paperC (1 / 2), PaperCSatisfies (1 / 2) (by norm_num)
    (by norm_num)⟩

end SafeAgents
