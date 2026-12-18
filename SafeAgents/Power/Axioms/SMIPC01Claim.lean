import SafeAgents.Power.Axioms.SMIPC01

/-!
# The claim `SMFirstTheoremIPSepC01`, proved

The repair `SMFirstTheoremIPSepC01` of `Trial/Power/SMFirstIP.lean` (ruling 112), moved here with
its statement unchanged, and its proof `smFirstTheoremIPSepC01`; the argument is in
`SMIPC01.lean`.  This module stays outside `SafeAgents/Power.lean` while the trial copy exists:
`Audit/Sketch.lean` imports both the library and that trial file, and the two copies have the
same name.
-/

namespace SafeAgents

/-- **The separable form of the level I with (C01)** (ruling 112, the repair of
`SMFirstTheoremIPSep`). **Status**: [proved] (`smFirstTheoremIPSepC01`): with (C01) and (C2a)
every realised profile lies in `[0, 1]^n` with a positive entry (`SMIPC01.fill_of_smIPAt`), which
the timed part realises (`SMIPC01.realised_of_fill`), and the separable form holds on these
profiles (`SMIPC01.separable_of_fill`); its counter-model fails (C01)
(`SMLeak.not_axiomC01SM_leakC`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C` and individual power object `I`
over ℝ, the hypotheses are those of `SMFirstTheoremIPSep` and (C01) (`AxiomC01SM`).

The result is that proposition: under them, `I` has the separable form `SMIPSeparable`. -/
def SMFirstTheoremIPSepC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C → AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I →
    SMIPSeparable C I

/-- **The separable form of the level I with (C01)** [proved]: `SMIPC01.separable_of_C01`.

It has no parameters; the result is the claim `SMFirstTheoremIPSepC01`. -/
theorem smFirstTheoremIPSepC01 : SMFirstTheoremIPSepC01 :=
  fun hQ1 hQL hAO _ _ h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4 =>
    SMIPC01.separable_of_C01 hQ1 hQL hAO h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4

end SafeAgents
