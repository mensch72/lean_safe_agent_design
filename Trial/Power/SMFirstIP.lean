import Trial.Power.SMLevels
import SafeAgents.Power.Axioms.SMFirstIP
import SafeAgents.Power.Axioms.SMSuffI

/-!
# Trial: the separable and the logarithmic form of the level I on the SemiMarkov domain (wave 11)

Verdicts on `SMFirstTheoremIPSep` and `SMFirstTheoremIP` of `Trial/Power/SMLevels.lean` (step Y6
of `notes/phase-a-g-semimarkov.md`, Section 6), and their repairs (ruling 112).  The counter-models
are in `SafeAgents/Power/Axioms/SMFirstIP.lean`: the readings of the level I range over every
admissible situation of the SemiMarkov domain, the axioms of the level C bind the capability on the
timed part only (and its zeros everywhere), so where no time is in the state a realised profile can
have the entry 5.

## What is here

* `not_smFirstTheoremIPSep` [proved]: `SMFirstTheoremIPSep` is false, under Q1 for sequences and
  for lotteries and Q3 (which it assumes).
* `not_smFirstTheoremIP_of` [proved]: `SMFirstTheoremIP` is false as soon as some objects meet its
  hypotheses; `smFirstTheoremIP_iff` [proved]: it holds exactly where no objects meet them, that
  is only emptily.
* `not_smFirstTheoremIP` [proved]: `SMFirstTheoremIP` is false, under Q1 for sequences and for
  lotteries and Q3 (which it assumes): `levelCEndGAC 1` and `smLdSumIP (levelCEndGAC 1) 1`
  (`SafeAgents/Power/Axioms/SMSuffI.lean`) meet its hypotheses.
* `SMFirstTheoremIPSepC01`, `SMFirstTheoremIPC01` [open]: the repairs, with (C01)
  (`AxiomC01SM`, the capability in `[0, 1]` on the whole domain), which the counter-models fail
  (`SMLeak.not_axiomC01SM_leakC`).
-/

namespace SafeAgents

/-- **`SMFirstTheoremIPSep` is false** [proved], under its named hypotheses: the leak of
`levelCEndGAC 1` and of `logSumI (levelCEndGAC 1)` meets the hypotheses of the claim without the
separable form (`SMLeak.exists_not_smIPSeparable`).  The sketch of the claim reads the realised
profiles on the timed part only; where no time is in the state they leave `[0, 1]`.

* `hQ1`: Q1 for sequences
* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `¬ SMFirstTheoremIPSep`. -/
theorem not_smFirstTheoremIPSep (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) : ¬ SMFirstTheoremIPSep := by
  intro hc
  obtain ⟨C, I, c1, c2, c3, c4, c5, i1, i2, i3, i4, hn⟩ := SMLeak.exists_not_smIPSeparable
  exact hn (hc hQ1 hQL hAO C I c1 c2 c3 c4 c5 i1 i2 i3 i4)

/-- **`SMFirstTheoremIP` is false as soon as some objects meet its hypotheses** [proved]: the
claim at those objects gives them the logarithmic form, and then their leak meets the same
hypotheses without it (`SMLeak.exists_not_smIPLogForm`).

* `hQ1`: Q1 for sequences
* `hQL`: Q1 for lotteries
* `hAO`: Q3
* `hCI`: some objects `C` and `I` meet the hypotheses of the claim

The result is `¬ SMFirstTheoremIP`. -/
theorem not_smFirstTheoremIP_of (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter)
    (hCI : ∃ (C : GACObject ℝ) (I : IPObject ℝ), AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧
      AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧ AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧
      AxiomI4bSM C I ∧ AxiomI7SSM I) :
    ¬ SMFirstTheoremIP := by
  intro hc
  obtain ⟨C₀, I₀, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7⟩ := hCI
  obtain ⟨C, I, d1, d2, d3, d4, d5, j1, j2, j3, j4, j7, hn⟩ := SMLeak.exists_not_smIPLogForm c1 c2
    c3 c4 c5 (hc hQ1 hQL hAO C₀ I₀ c1 c2 c3 c4 c5 i1 i2 i3 i4 i7).1
  exact hn (hc hQ1 hQL hAO C I d1 d2 d3 d4 d5 j1 j2 j3 j4 (j7 i7)).1

/-- **`SMFirstTheoremIP` holds only emptily** [proved]: under its named hypotheses it holds
exactly when no objects meet its hypotheses (`not_smFirstTheoremIP_of` one way, the empty case the
other).

* `hQ1`: Q1 for sequences
* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `SMFirstTheoremIP ↔ ¬ ∃ C I`, with `C` and `I` meeting the hypotheses of the
claim. -/
theorem smFirstTheoremIP_iff (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) :
    SMFirstTheoremIP ↔ ¬ ∃ (C : GACObject ℝ) (I : IPObject ℝ), AxiomC1cSM C ∧ AxiomC2aSM C ∧
      AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧ AxiomI1aSM C I ∧ AxiomI2aSM C I ∧
      AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I := by
  refine ⟨fun hc hCI => not_smFirstTheoremIP_of hQ1 hQL hAO hCI hc, fun hn => ?_⟩
  intro _ _ _ C I c1 c2 c3 c4 c5 i1 i2 i3 i4 i7
  exact absurd ⟨C, I, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7⟩ hn

/-- **`SMFirstTheoremIP` is false** [proved], under its named hypotheses: `levelCEndGAC 1` meets
the hypotheses of the level C (`SafeAgents/Power/Axioms/LevelCEndSat.lean`) and
`smLdSumIP (levelCEndGAC 1) 1` those of the level I with (I7-S)
(`smLdSumIP_axiomsI`, `smLdSumIP_axiomI7S`), so `not_smFirstTheoremIP_of` applies.

* `hQ1`: Q1 for sequences
* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `¬ SMFirstTheoremIP`. -/
theorem not_smFirstTheoremIP (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) : ¬ SMFirstTheoremIP := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  exact not_smFirstTheoremIP_of hQ1 hQL hAO ⟨levelCEndGAC 1, smLdSumIP (levelCEndGAC 1) 1,
    levelCEndGAC_axiomC1cSM 1, levelCEndGAC_axiomC2aSM zero_le_one,
    levelCEndGAC_axiomC3tSM one_pos, levelCEndGAC_axiomC4tSMEnd zero_le_one,
    levelCEndGAC_axiomC5aSMEnd zero_le_one, i1, i2, i3, i4, smLdSumIP_axiomI7S zero_le_one⟩

/-- **The separable form of the level I with (C01)** (ruling 112, the repair of
`SMFirstTheoremIPSep`). **Status**: [open]; expected to hold [a sketch]: with (C01) and (C2a)
every realised profile lies in `[0, 1]^n` with a positive entry, which the timed part realises
already [by hand], so by (I1a) the leak adds no profile and the sketch of `SMFirstTheoremIPSep`
applies; its counter-model fails (C01) (`SMLeak.not_axiomC01SM_leakC`).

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

/-- **The first theorem of the level I with (C01)** (ruling 112, the repair of
`SMFirstTheoremIP`). **Status**: [open]; expected to hold [a sketch], as
`SMFirstTheoremIPSepC01`, with the steps P6 to P9 of `firstTheoremIP7S`.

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

end SafeAgents
