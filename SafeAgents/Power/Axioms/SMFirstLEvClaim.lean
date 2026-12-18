import SafeAgents.Power.Axioms.SMFirstLGadget

/-!
# The first theorems of the level L per event, proved

The six claims `SMFirstTheoremLEv`, `SMFirstTheoremLEvRA`, `SMFirstTheoremLEvT4`,
`SMFirstTheoremLEvSC`, `SMFirstTheoremLEvSCRA` and `SMFirstTheoremLEvSCT4` of
`Trial/Power/SMLevels.lean` (the first theorems of the level L per event on the SemiMarkov
domain), moved here with their statements unchanged, and their proofs.

The objects below L have the forms of the lower levels (`SMLGadget.forms`, with
`smFirstTheoremTEv` and (T4a) per event). The gadgets `SMIPC01.sit` with the durations
`log_a f(c)` realise every lottery on the real line as the law of T per event, and their race
products with the static situations `SMIPC01.stat k`, read with the fresh pairs of start states,
shift a sure law by `λ_T η κ λ ld k` (`SMLGadget.realise`, `SMLGadget.realise_race`). With (L1a)
and (L5-S) per event this gives the hypotheses of the abstract core of the level L
(`SMLGadget.lHyp`), whose forms are those of `LCore.forms_pos`, `LCore.forms_RA` and
`LCore.forms_T4` (`SafeAgents/Power/Axioms/FirstLCore.lean`). The hypotheses (L4-SC) and
(T8-SC) are not used.
-/

namespace SafeAgents

/-- **The first theorem of the level L per event** (the restatement of `FirstTheoremLRound`;
`notes/phase-a-g-semimarkov.md`, Section 3.7). **Status**: [proved] (`smFirstTheoremLEv`): the
gadgets `SMIPC01.sit` realise every lottery on the real line as the law of T per event, and their
race products with `SMIPC01.stat k` shift a sure law by `λ_T η κ λ ld k`; with (L1a) and (L5-S)
the value `Ψ` of the laws has `Ψ δ_0 = 0` and the shift equation (`SMLGadget.lHyp`), and the steps
of `firstL_forms` hold for the realised laws (`LCore.forms_pos`). (L4-SC) is not used.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremTEv`, (T4a) per event, and (L1a), (L2a), (L3c), (L4a),
(L4-SC) and (L5-S) per event.

The result is that proposition: under them, `L` has `SMLPFirstFormEv`, `SMLPSecondFormEv` or
`SMLPThirdFormEv`. -/
def SMFirstTheoremLEv : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L →
    SMLPFirstFormEv T L ∨ SMLPSecondFormEv T L ∨ SMLPThirdFormEv T L

/-- **`SMFirstTheoremLEv` holds** [proved]: `SMLGadget.forms`, `SMLGadget.lHyp` and
`LCore.forms_pos`.

It has no parameters; the result is the claim `SMFirstTheoremLEv`. -/
theorem smFirstTheoremLEv : SMFirstTheoremLEv :=
  fun hQ1 hAO hQL hG _ _ _ T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
    hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4 hL1 hL2 hL3 hL4 _ hL5 => by
  obtain ⟨F⟩ := SMLGadget.forms hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3
    hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4
  obtain ⟨hreal, hK0, hsh⟩ := SMLGadget.lHyp (L := L) F hL1 hL5
  rcases LCore.forms_pos (R := SMLPAtEv T L) hQL hG (fun _ _ h => smLPAtEv_mem h) hreal hL1 hL2.1
      hL2.2 hL3 hL4 hK0 hsh with
    ⟨lam, hl, h⟩ | ⟨lam, ρ, hl, hρ, h⟩ | ⟨lam, ρ, hl, hρ, h⟩
  · exact Or.inl ⟨lam, hl.ne', h⟩
  · exact Or.inr (Or.inl ⟨lam, ρ, hl.ne', hρ, h⟩)
  · exact Or.inr (Or.inr ⟨lam, ρ, hl.ne', hρ, h⟩)

/-- **The first theorem of the level L per event, with (L-RA)** (the restatement of
`FirstTheoremLRoundRA`). **Status**: [proved] (`smFirstTheoremLEvRA`), as `SMFirstTheoremLEv`,
with `LCore.forms_RA`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEv` and (L-RA) per event.

The result is that proposition: under them, `L = −λ ld E 2^(−ρT)` with `λ > 0`, `ρ > 0` on the
realised laws (`SMLPOfLawEv`). -/
def SMFirstTheoremLEvRA : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLRAEv T L →
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ SMLPOfLawEv T L fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-- **`SMFirstTheoremLEvRA` holds** [proved]: `SMLGadget.forms`, `SMLGadget.lHyp` and
`LCore.forms_RA`.

It has no parameters; the result is the claim `SMFirstTheoremLEvRA`. -/
theorem smFirstTheoremLEvRA : SMFirstTheoremLEvRA :=
  fun hQ1 hAO hQL hG _ _ _ T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
    hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4 hL1 hL2 hL3 hL4 _ hL5 hRA => by
  obtain ⟨F⟩ := SMLGadget.forms hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3
    hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4
  obtain ⟨hreal, hK0, hsh⟩ := SMLGadget.lHyp (L := L) F hL1 hL5
  exact LCore.forms_RA (R := SMLPAtEv T L) hQL hG (fun _ _ h => smLPAtEv_mem h) hreal hL1 hL2.1
    hL2.2 hL3 hL4 hK0 hsh hRA

/-- **The first theorem of the level L per event, with (L-T4)** (the restatement of
`FirstTheoremLRoundT4`). **Status**: [proved] (`smFirstTheoremLEvT4`), as `SMFirstTheoremLEv`,
with `LCore.forms_T4`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEv` and (L-T4) per event.

The result is that proposition: under them, `L` has `SMLPThirdFormEv`. -/
def SMFirstTheoremLEvT4 : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLT4Ev T L →
    SMLPThirdFormEv T L

/-- **`SMFirstTheoremLEvT4` holds** [proved]: `SMLGadget.forms`, `SMLGadget.lHyp` and
`LCore.forms_T4`.

It has no parameters; the result is the claim `SMFirstTheoremLEvT4`. -/
theorem smFirstTheoremLEvT4 : SMFirstTheoremLEvT4 :=
  fun hQ1 hAO hQL hG _ _ _ T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
    hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4 hL1 hL2 hL3 hL4 _ hL5 hLT4 => by
  obtain ⟨F⟩ := SMLGadget.forms hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3
    hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4
  obtain ⟨hreal, hK0, hsh⟩ := SMLGadget.lHyp (L := L) F hL1 hL5
  exact LCore.forms_T4 (R := SMLPAtEv T L) hQL hG (fun _ _ h => smLPAtEv_mem h) hreal hL1 hL2.1
    hL2.2 hL3 hL4 hK0 hsh hLT4

/-- **The first theorem of the level L per event, with (T8-SC)** (the restatement of
`FirstTheoremLRoundSC`). **Status**: [proved] (`smFirstTheoremLEvSC`): `SMFirstTheoremLEv`, whose
hypotheses it contains; (T8-SC) is not used.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEv` and (T8-SC) per event.

The result is that proposition: under them, `L` has `SMLPFirstFormEv`, `SMLPSecondFormEv` or
`SMLPThirdFormEv`. -/
def SMFirstTheoremLEvSC : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L →
    SMLPFirstFormEv T L ∨ SMLPSecondFormEv T L ∨ SMLPThirdFormEv T L

/-- **`SMFirstTheoremLEvSC` holds** [proved]: `smFirstTheoremLEv`.

It has no parameters; the result is the claim `SMFirstTheoremLEvSC`. -/
theorem smFirstTheoremLEvSC : SMFirstTheoremLEvSC :=
  fun hQ1 hAO hQL hG C I P T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
    hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 _ hT4 =>
  smFirstTheoremLEv hQ1 hAO hQL hG C I P T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4
    hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4

/-- **The first theorem of the level L per event, with (T8-SC) and (L-RA)** (the restatement of
`FirstTheoremLRoundSCRA`). **Status**: [proved] (`smFirstTheoremLEvSCRA`): `SMFirstTheoremLEvRA`,
whose hypotheses it contains; (T8-SC) is not used.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEvSC` and (L-RA) per event.

The result is that proposition: under them, `L = −λ ld E 2^(−ρT)` with `λ > 0`, `ρ > 0` on the
realised laws (`SMLPOfLawEv`). -/
def SMFirstTheoremLEvSCRA : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLRAEv T L →
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ SMLPOfLawEv T L fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-- **`SMFirstTheoremLEvSCRA` holds** [proved]: `smFirstTheoremLEvRA`.

It has no parameters; the result is the claim `SMFirstTheoremLEvSCRA`. -/
theorem smFirstTheoremLEvSCRA : SMFirstTheoremLEvSCRA :=
  fun hQ1 hAO hQL hG C I P T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
    hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 _ hT4 =>
  smFirstTheoremLEvRA hQ1 hAO hQL hG C I P T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3
    hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4

/-- **The first theorem of the level L per event, with (T8-SC) and (L-T4)** (the restatement of
`FirstTheoremLRoundSCT4`). **Status**: [proved] (`smFirstTheoremLEvSCT4`): `SMFirstTheoremLEvT4`,
whose hypotheses it contains; (T8-SC) is not used.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences, Q3, Q1 for
lotteries and Q2 are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P`, trajectory-specific object `T` and long-term object `L` over ℝ, the
hypotheses are those of `SMFirstTheoremLEvSC` and (L-T4) per event.

The result is that proposition: under them, `L` has `SMLPThirdFormEv`. -/
def SMFirstTheoremLEvSCT4 : Prop :=
  QuasiArithRepSeq → AdditiveOuter → QuasiArithRepLottery → InvariantGeneratorShift →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → AxiomT8SCEv T →
    AxiomT4aEv P T →
    AxiomL1aEv T L → AxiomL2aEv T L → AxiomL3cEv T L → AxiomL4aEv T L → AxiomL4SCEv L →
    AxiomL5SEv L → AxiomLT4Ev T L →
    SMLPThirdFormEv T L

/-- **`SMFirstTheoremLEvSCT4` holds** [proved]: `smFirstTheoremLEvT4`.

It has no parameters; the result is the claim `SMFirstTheoremLEvSCT4`. -/
theorem smFirstTheoremLEvSCT4 : SMFirstTheoremLEvSCT4 :=
  fun hQ1 hAO hQL hG C I P T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
    hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 _ hT4 =>
  smFirstTheoremLEvT4 hQ1 hAO hQL hG C I P T L h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3
    hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 hT4

end SafeAgents
