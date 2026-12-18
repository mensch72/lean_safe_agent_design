import SafeAgents.Power.Axioms.SMFirstTEv
import Trial.Power.SMLevels

/-!
# Trial: the first theorems of the level T per event from the realisation per event (wave 11)

Step Y9 of `notes/phase-a-g-semimarkov.md`, Section 6. The claims `SMFirstTheoremTEvSC` and
`SMFirstTheoremTEv` of `Trial/Power/SMLevels.lean` follow from one open statement about the
domain, `SMEvRealisationClaim`: under the hypotheses of `SMFirstTheoremPOne`, every list of a play
(`EvValid`) is realised with one counted human, together with its shifts by the values `c₀ ld j`
of static components (`SMEvRealisation`, `SafeAgents/Power/Axioms/SMFirstTEv.lean`). The proofs
(`smFirstTheoremTEv_of_realisation`, `smFirstTheoremTEvSC_of_realisation`) use no form of the
level P: (P3a), (P4a), (P5-SC), (T7-w) and (T8-SC) are not used, and (P1a), (P2a), (P8-S) enter
only through the claim.

The claim is expected to be false [by hand]; its repair `SMEvRealisationFresh`
(`SafeAgents/Power/Axioms/SMFirstTEvFresh.lean`), with the race products read at their fresh
pairs of start states, is proved (`SMEvChain.smEvRealisationFresh`,
`SafeAgents/Power/Axioms/SMEvChainReal.lean`), and the two claims of the level T per event are
proved from it in `SafeAgents/Power/Axioms/SMFirstTEvClaim.lean`.
-/

namespace SafeAgents

/-- **The realisation per event on the SemiMarkov domain** (step Y9). **Status**: [open];
expected to be false [by hand]: the last clause asks the race product `σ₁.par σ₂ μ κ` to be
admissible, with weak coverage at every state of `parStart`, the phases `pend₁` and `pend₂`
included. With `σ₂` static, a state `(x₁, x₂, pend₁ p)` with a draw `p` that `x₁` does not charge
has no move, so weak coverage there asks `x₁` to lie in a target of the counted human, who then
has a capability 1 at `x₁`; lists whose first value is negative are then not expected to be
realised. The repair `SMEvRealisationFresh` (`SafeAgents/Power/Axioms/SMFirstTEvFresh.lean`)
reads the race product at its fresh pairs of start states; it is proved from the same hypotheses
(`SMEvChain.smEvRealisationFresh`, `SafeAgents/Power/Axioms/SMEvChainReal.lean`) with chains of
events of prescribed durations and values, and gives the same forms per event
(`smTEv_forms_of_realisationFresh`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPOne`.

The result is that proposition: under them, `SMEvRealisation P`. -/
def SMEvRealisationClaim : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P →
    SMEvRealisation P

/-- **The first theorem of the level T per event, from the realisation**: `SMEvRealisationClaim`
gives `SMFirstTheoremTEv` (`smTEv_forms_of_realisation`).

* `hR`: the claim `SMEvRealisationClaim`

The result is the claim `SMFirstTheoremTEv`. -/
theorem smFirstTheoremTEv_of_realisation (hR : SMEvRealisationClaim) : SMFirstTheoremTEv :=
  fun hQ1 hQL hAO C I P _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 _ _ _ hT1 hT0 hTM hT2
    hT3 hT5 hT6 _ hT8 =>
  smTEv_forms_of_realisation hQ1 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT8
    (hR hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8)

/-- **The first theorem of the level T per event with (T8-SC), from the realisation**:
`SMEvRealisationClaim` gives `SMFirstTheoremTEvSC`; (T8-SC) is not used.

* `hR`: the claim `SMEvRealisationClaim`

The result is the claim `SMFirstTheoremTEvSC`. -/
theorem smFirstTheoremTEvSC_of_realisation (hR : SMEvRealisationClaim) : SMFirstTheoremTEvSC :=
  fun hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM
    hT2 hT3 hT5 hT6 hT7 hT8 _ =>
  smFirstTheoremTEv_of_realisation hR hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1
    hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8

end SafeAgents
