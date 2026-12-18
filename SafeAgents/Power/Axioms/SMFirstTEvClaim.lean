import SafeAgents.Power.Axioms.SMEvChainReal

/-!
# The claims `SMFirstTheoremTEvSC` and `SMFirstTheoremTEv`, proved

The claims `SMFirstTheoremTEvSC` and `SMFirstTheoremTEv` of `Trial/Power/SMLevels.lean` (the
first theorems of the level T per event on the SemiMarkov domain), moved here with their
statements unchanged, and their proofs `smFirstTheoremTEvSC` and `smFirstTheoremTEv`.

Under the hypotheses of `SMFirstTheoremPOne` the chains of
`SafeAgents/Power/Axioms/SMEvChainWorld.lean` realise every list of a play with one counted
human, together with its shifts by static components, the race products read at their fresh
pairs of start states (`SMEvChain.smEvRealisationFresh`); the forms per event then follow
(`smTEv_forms_of_realisationFresh`, `SafeAgents/Power/Axioms/SMFirstTEvFresh.lean`). The
hypotheses (P3a), (P4a), (P5-SC), (T7-w) and (T8-SC) are not used.

* `SMEvRealisationFreshClaim`, `smEvRealisationFreshClaim`: that realisation as a claim without
  parameters, the repair of `SMEvRealisationClaim` (`Trial/Power/SMFirstTEv.lean`).
* `SMFirstTheoremTEv`, `smFirstTheoremTEv`, `SMFirstTheoremTEvSC`, `smFirstTheoremTEvSC`.
-/

namespace SafeAgents

/-- **The realisation per event with the fresh race products** (the repair of
`SMEvRealisationClaim`, ruling 112). **Status**: [proved] (`smEvRealisationFreshClaim`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPOne`.

The result is that proposition: under them, `SMEvRealisationFresh P`. -/
def SMEvRealisationFreshClaim : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P →
    SMEvRealisationFresh P

/-- **`SMEvRealisationFreshClaim` holds** [proved]: `SMEvChain.smEvRealisationFresh`.

It has no parameters; the result is the claim `SMEvRealisationFreshClaim`. -/
theorem smEvRealisationFreshClaim : SMEvRealisationFreshClaim :=
  fun hQ1 hQL hAO _ _ _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 =>
    SMEvChain.smEvRealisationFresh hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8

/-- **The first theorem of the level T per event, without (T8-SC)** (the restatement of
`FirstTheoremTRound`, which is false, `not_firstTheoremTRound`; `notes/phase-a-g-semimarkov.md`,
Section 3.5). **Status**: [proved] (`smFirstTheoremTEv`): the fresh realisation
(`smEvRealisationFreshClaim`) gives the hypotheses of the core per event
(`smFirstTEvHypFresh`), whose forms are those of `smTEv_forms_of_realisationFresh`; (P3a),
(P4a), (P5-SC) and (T7-w) are not used. The counter-model X8 (`firstTRound_counter`) does not
extend: on this domain the powers of one counted human fill the line.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses are those of
`SMFirstTheoremTEvSC` without (T8-SC).

The result is that proposition: under them, `T` has `SMTPSecondFormEv` or `SMTPThirdFormEv`,
and `SMTPThirdFormEv` if (T4a) per event holds as well. -/
def SMFirstTheoremTEv : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T →
    (SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧ (AxiomT4aEv P T → SMTPThirdFormEv P T)

/-- **`SMFirstTheoremTEv` holds** [proved]: `smTEv_forms_of_realisationFresh` with
`smEvRealisationFreshClaim`.

It has no parameters; the result is the claim `SMFirstTheoremTEv`. -/
theorem smFirstTheoremTEv : SMFirstTheoremTEv :=
  fun hQ1 hQL hAO C I P _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 _ _ _ hT1 hT0 hTM hT2
    hT3 hT5 hT6 _ hT8 =>
  smTEv_forms_of_realisationFresh hQ1 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT8
    (smEvRealisationFreshClaim hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8)

/-- **The first theorem of the level T per event, with (T8-SC)** (the restatement of
`FirstTheoremTRoundSC`; `notes/phase-a-g-semimarkov.md`, Section 3.5). **Status**: [proved]
(`smFirstTheoremTEvSC`): it adds (T8-SC) to `SMFirstTheoremTEv`, which does not use it. The
forms are a weighted quasi-arithmetic sum with a weight `γ^t [d]` per event; they meet (T0-w)
and the merge (`evDiscSum_zero_dur`, `evDiscSum_merge`) and are the Round forms on unit
durations (`evDiscSum_unit`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses are those of
`SMFirstTheoremPSum`, and (T1-w), (T0-w), the merge, (T2-w), (T3-w), (T5-w), (T6-w), (T7-w),
(T8-S) and (T8-SC) per event.

The result is that proposition: under them, `T` has `SMTPSecondFormEv` or `SMTPThirdFormEv`,
and `SMTPThirdFormEv` if (T4a) per event holds as well. -/
def SMFirstTheoremTEvSC : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    (SMTPSecondFormEv P T ∨ SMTPThirdFormEv P T) ∧ (AxiomT4aEv P T → SMTPThirdFormEv P T)

/-- **`SMFirstTheoremTEvSC` holds** [proved]: `smFirstTheoremTEv`, with (T8-SC) unused.

It has no parameters; the result is the claim `SMFirstTheoremTEvSC`. -/
theorem smFirstTheoremTEvSC : SMFirstTheoremTEvSC :=
  fun hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM
    hT2 hT3 hT5 hT6 hT7 hT8 _ =>
  smFirstTheoremTEv hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4
    hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8

end SafeAgents
