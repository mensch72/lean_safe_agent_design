import Trial.Power.SMFirstIP
import SafeAgents.Power.Axioms.SMIPC01

/-!
# Trial: the first theorem of the level I with (C01), from static multiples (wave 11)

`SMFirstTheoremIPC01` (`SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`) follows from its variant
`SMFirstTheoremIPC01Static` [proved] (`SafeAgents/Power/Axioms/SMIPC01.lean`) as soon as every
pair of objects that meets its hypotheses has static multiples (`SMStaticMultiples`):
`smFirstTheoremIPC01_of_staticMultiples` [proved].  The static multiples are now built in the
library (`smStaticMultiples`, `SafeAgents/Power/Axioms/SMIPC01Race.lean`: the static situation
`SMIPC01.stat k` raced with the gadget `SMIPC01.sit` realises `k • m`), and the claim is proved
there directly (`smFirstTheoremIPC01`, `SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`).
-/

namespace SafeAgents

/-- **`SMFirstTheoremIPC01` from static multiples** [proved]: `smFirstTheoremIPC01Static` with
the static multiples given for every pair of objects that meets the hypotheses of the claim.

* `hS`: every capability object `C` and individual power object `I` over ℝ that meet the
  hypotheses of `SMFirstTheoremIPC01` (the level C, (C01), (I1a) to (I4b) and (I7-S)) have
  static multiples (`SMStaticMultiples C I`)

The result is `SMFirstTheoremIPC01`. -/
theorem smFirstTheoremIPC01_of_staticMultiples
    (hS : ∀ (C : GACObject ℝ) (I : IPObject ℝ),
      AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
      AxiomC01SM C → AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I →
      AxiomI7SSM I → SMStaticMultiples C I) :
    SMFirstTheoremIPC01 :=
  fun hQ1 hQL hAO C I h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4 hI7 =>
    smFirstTheoremIPC01Static hQ1 hQL hAO C I h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4 hI7
      (hS C I h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4 hI7)

end SafeAgents
