import SafeAgents.Power.Axioms.SMIPC01Race

/-!
# The claim `SMFirstTheoremIPC01`, proved

The repair `SMFirstTheoremIPC01` of `Trial/Power/SMFirstIP.lean` (ruling 112), moved here with its
statement unchanged, and its proof `smFirstTheoremIPC01`: the variant with static multiples
(`smFirstTheoremIPC01Static`, `SMIPC01.lean`) and the static multiples of every capability object
that meets the level C (`smStaticMultiples`, `SMIPC01Race.lean`).
-/

namespace SafeAgents

/-- **The first theorem of the level I with (C01)** (ruling 112, the repair of
`SMFirstTheoremIP`). **Status**: [proved] (`smFirstTheoremIPC01`): the level C gives the form
`SMGACForm` (`smFirstTheoremGACEnd`) and the values in `[0, 1]` on the timed part
(`SMLeak.capv_mem_Icc_of_axioms`), hence static multiples (`smStaticMultiples`: the static
situation `SMIPC01.stat k` raced with the gadget `SMIPC01.sit`, an admissible race product), and
with them `smFirstTheoremIPC01Static` applies.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C` and individual power object `I`
over ℝ, the hypotheses are those of `SMFirstTheoremIP` and (C01) (`AxiomC01SM`).

The result is that proposition: under them, `I` has `SMIPLogForm`, and `SMIPLogFormConvex` if
(I5a) holds as well. -/
def SMFirstTheoremIPC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C → AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I →
    AxiomI7SSM I → SMIPLogForm C I ∧ (AxiomI5aSM C I → SMIPLogFormConvex C I)

/-- **The first theorem of the level I with (C01)** [proved]: `smFirstTheoremIPC01Static` with
the static multiples `smStaticMultiples` of the level C.

It has no parameters; the result is the claim `SMFirstTheoremIPC01`. -/
theorem smFirstTheoremIPC01 : SMFirstTheoremIPC01 :=
  fun hQ1 hQL hAO C I h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4 hI7 =>
    smFirstTheoremIPC01Static hQ1 hQL hAO C I h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4 hI7
      (smStaticMultiples I (smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5)
        (SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5))

end SafeAgents
