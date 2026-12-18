import SafeAgents.Power.Axioms.SMSuffPMean
import Trial.Power.SMLevels
import SafeAgents.Power.Axioms.SMFirstPSumClaim

/-!
# Trial: the log-sum form with (P4a) on well-formed models (wave 11)

The variant `SMFirstTheoremPSumWF` of `SMFirstTheoremPSum`, with the reading (P4a) with the laws
of the models (`AxiomP4aSMWF`, `SafeAgents/Power/Axioms/SMLevelsWF.lean`) in place of
`AxiomP4aSM`, beside it (ruling 112). Both were proved and moved verbatim to
`SafeAgents/Power/Axioms/SMFirstPSumClaim.lean` (wave 11, S3SH). The variant asks less of the
aggregate, so it gives the claim (`smFirstTheoremPSum_of_WF`, kept here); its hypotheses are met
together (`exists_axiomsPSumWF`, `SafeAgents/Power/Axioms/SMSuffPMean.lean`), and so are those
of the claim (`exists_axiomsPSum`, `SafeAgents/Power/Axioms/SMSuffP4Plain.lean`).
-/

namespace SafeAgents

/-- **The variant gives the claim** [proved]: (P4a) gives (P4a) with the laws of the models
(`axiomP4aSMWF_of_axiomP4aSM`).

* `h`: `SMFirstTheoremPSumWF`

The result is `SMFirstTheoremPSum`. -/
theorem smFirstTheoremPSum_of_WF (h : SMFirstTheoremPSumWF) : SMFirstTheoremPSum := by
  intro hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5
  exact h hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3
    (axiomP4aSMWF_of_axiomP4aSM p4) p5

end SafeAgents
