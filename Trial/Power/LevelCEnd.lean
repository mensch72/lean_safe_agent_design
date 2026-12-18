import Trial.Power.LevelCSelection
import SafeAgents.Power.Axioms.LevelCEndSat

/-!
# Trial: the level-C claims with the steps read at the end of the event (wave 9)

No capability object meets (C1c), (C2a) and (C5a) on the Tick domain, nor on the timed part of the
SemiMarkov domain, with the steps read by `TickSit.nextLaw` and `TimedSit.nextLaw`
(`not_axiomsC1cC2aC5aTick`, `not_axiomsC1cC2aC5aSM`, `SafeAgents/Power/Axioms/LevelCDead.lean`).
So the first theorems of the level C on these domains hold emptily: `tickFirstTheoremGAC` and
`smFirstTheoremGAC`, here.  The second reading of the next start state, at the end of the event
(`TickSit.nextLawEnd`, `TimedSit.nextLawEnd`, with the step readings `TickGACStepEnd`,
`SMGACStepEnd` and the axioms `AxiomC4aTickEnd`, `AxiomC4tEnd`, `AxiomC5aTickEnd`,
`AxiomC4aSMEnd`, `AxiomC4tSMEnd`, `AxiomC5aSMEnd`), is in
`SafeAgents/Power/Axioms/LevelCEnd.lean`.  With it (C1c), (C2a), (C3-t), (C4-t) and (C5a) are met
together, by one object on each domain (`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`,
`exists_axiomsC1cC2aC3tC4tC5aEnd_SM`, `SafeAgents/Power/Axioms/LevelCEndSat.lean`), so the
claims below whose hypotheses on the object are these do not hold emptily for that reason.

Here every claim of `Trial/Power/LevelCSelection.lean`, `Trial/Power/TickReadings.lean` and
`Trial/Power/SemiMarkovReadings.lean` whose hypotheses include (C4a), (C4-t) or (C5a) on these
domains is stated again with the readings at the end of the event, with the suffix `End`; the
old statements stand as they are (ruling 109).  The relations `SureWait`, `FailRisk` and
`RandWait` of `Trial/Power/LevelCSelection.lean`, which read `nextLaw`, are kept as they are
(ruling 107), and so are the axioms (CD-t), (CF-t), (CR-t) and (CD-tr) that read them.

## What is here

* Proved, emptily: `tickFirstTheoremGAC`, `smFirstTheoremGAC`.
* The claims with the readings at the end of the event, all open: `SMFirstTheoremGACEnd`,
  `TickFirstTheoremGACEnd` (the first theorems), `FindingC4aC3tEnd`, `FindingC4aC3tSMEnd` (M3);
  `SMFirstTheoremGACPowEnd`, `SMFirstTheoremGACIdEnd`, `FindingCRtSMEnd`,
  `TickFirstTheoremGACPowEnd`, `TickFirstTheoremGACIdEnd`, `FindingCRtTickEnd`,
  `TickFirstTheoremGACPowRandEnd` (ruling 101 and 104); `FindingI6aPowerSMCDtEnd`,
  `FindingI6dPowerSMCDtEnd`, `SMZ2CDtEnd`, `FindingP5aExpSMCDtEnd`, `SMP8ZCDtEnd`,
  `FindingI6aPowerSMCFtEnd`, `FindingI6dPowerSMCFtEnd`, `SMZ2CFtEnd`, `FindingP5aExpSMCFtEnd`,
  `SMP8ZCFtEnd`, `FindingI6aPowerWCCDtEnd`, `TickZ2CDtEnd`, `FindingP5aExpWCCDtEnd`,
  `TickP8ZCDtEnd`, `FindingI6aPowerWCCDtrEnd`, `TickZ2CDtrEnd`, `FindingP5aExpWCCDtrEnd`,
  `TickP8ZCDtrEnd` (the statements of the levels I and P restated by rulings 101, 104 and 105).
-/

namespace SafeAgents

/-! ### The first theorems of the level C hold emptily -/

/-- **`TickFirstTheoremGAC` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not
used.

It has no parameters; the result is the claim `TickFirstTheoremGAC`. -/
theorem tickFirstTheoremGAC : TickFirstTheoremGAC := by
  intro _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`SMFirstTheoremGAC` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part of the SemiMarkov domain (`not_axiomsC1cC2aC5aSM`); the
other hypotheses are not used.

It has no parameters; the result is the claim `SMFirstTheoremGAC`. -/
theorem smFirstTheoremGAC : SMFirstTheoremGAC := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-! ### The claims with the steps read at the end of the event -/

/-- **`SMFirstTheoremGAC` with the steps read at the end of the event** (wave 9): the claim
`SMFirstTheoremGAC` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open].
The sketch of `notes/phase-a-g-semimarkov.md`, Section 3.2, is meant for this reading (step Y4); its
hypotheses on `C` are met together (`exists_axiomsC1cC2aC3tC4tC5aEnd_SM`), by an object that
has the form `SMGACForm` (`levelCEndGAC_smGACForm`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`SMFirstTheoremGAC`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def SMFirstTheoremGACEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → SMGACForm C

/-- **`TickFirstTheoremGAC` with the steps read at the end of the event** (wave 9): the claim
`TickFirstTheoremGAC` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].
The sketch of `notes/phase-a-g-semimarkov.md`, Section 3.2, with the durations 0 and 1, is meant
for this reading; its hypotheses on `C` are met together
(`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`), by an object that has the form `TickGACForm`
(`levelCEndGAC_tickGACForm`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGAC`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def TickFirstTheoremGACEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → TickGACForm C

/-- **`SMFirstTheoremGACPow` with the steps read at the end of the event** (wave 9): the claim
`SMFirstTheoremGACPow` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, the argument of `SMFirstTheoremGACPow` (`notes/phase-a-level-c-selection.md`, Section 3), with
`SMFirstTheoremGACEnd` for its step (i).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`SMFirstTheoremGACPow`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def SMFirstTheoremGACPowEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → AxiomCDtSM C → SMGACPowForm C

/-- **`SMFirstTheoremGACId` with the steps read at the end of the event** (wave 9): the claim
`SMFirstTheoremGACId` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, the argument of `SMFirstTheoremGACId` (`notes/phase-a-level-c-selection.md`, Section 3), with
`SMFirstTheoremGACEnd` for its step (i).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`SMFirstTheoremGACId`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def SMFirstTheoremGACIdEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → AxiomCFtSM C → SMGACIdForm C

/-- **`FindingCRtSM` with the steps read at the end of the event** (wave 9): the claim
`FindingCRtSM` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, the argument of `FindingCRtSM` (`notes/phase-a-level-c-selection.md`, Section 3), with
`SMFirstTheoremGACEnd` for its step (i).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingCRtSM`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingCRtSMEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → AxiomCRtSM C

/-- **`FindingI6aPowerSMCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerSMCDt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, it follows from `FindingI6aPowerSM` and `SMFirstTheoremGACPowEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingI6aPowerSMCDt`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingI6aPowerSMCDtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPSumForm C I f F → AxiomI6aSM C I → ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6dPowerSMCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6dPowerSMCDt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, it follows from `FindingI6dPowerSM` and `SMFirstTheoremGACPowEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingI6dPowerSMCDt`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingI6dPowerSMCDtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPSumForm C I f F → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`SMZ2CDt` with the steps read at the end of the event** (wave 9): the claim `SMZ2CDt` with
(C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`, `AxiomC5aSMEnd`) in place of
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By hand, it follows from `SMZ2`
and `SMFirstTheoremGACPowEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of `SMZ2CDt`,
with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and `AxiomC5aSM C`. -/
def SMZ2CDtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPSumForm C I f F → SMIPSumFormPar C I f F → AxiomI7ZSM I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`FindingP5aExpSMCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingP5aExpSMCDt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, it follows from `FindingP5aExpSM` and `SMFirstTheoremGACPowEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingP5aExpSMCDt`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingP5aExpSMCDtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPPaperForm C I → SMPPSumForm I P f F → AxiomP5aSM C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
      ∃ w, SMPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`SMP8ZCDt` with the steps read at the end of the event** (wave 9): the claim `SMP8ZCDt` with
(C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`, `AxiomC5aSMEnd`) in place of
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By hand, it follows from
`SMP8Z` and `SMFirstTheoremGACPowEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of `SMP8ZCDt`,
with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and `AxiomC5aSM C`. -/
def SMP8ZCDtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSM I → AxiomP8ZSM P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`FindingI6aPowerSMCFt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerSMCFt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, it follows from `FindingI6aPowerSM` and `SMFirstTheoremGACIdEnd` [by hand]: `SMGACIdForm` is
`SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingI6aPowerSMCFt`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingI6aPowerSMCFtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPSumForm C I f F → AxiomI6aSM C I → ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6dPowerSMCFt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6dPowerSMCFt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, it follows from `FindingI6dPowerSM` and `SMFirstTheoremGACIdEnd` [by hand]: `SMGACIdForm` is
`SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingI6dPowerSMCFt`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingI6dPowerSMCFtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPSumForm C I f F → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`SMZ2CFt` with the steps read at the end of the event** (wave 9): the claim `SMZ2CFt` with
(C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`, `AxiomC5aSMEnd`) in place of
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By hand, it follows from `SMZ2`
and `SMFirstTheoremGACIdEnd` [by hand]: `SMGACIdForm` is `SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, the hypotheses and the conclusion are those of `SMZ2CFt`,
with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and `AxiomC5aSM C`. -/
def SMZ2CFtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPSumForm C I f F → SMIPSumFormPar C I f F → AxiomI7ZSM I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`FindingP5aExpSMCFt` with the steps read at the end of the event** (wave 9): the claim
`FindingP5aExpSMCFt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By
hand, it follows from `FindingP5aExpSM` and `SMFirstTheoremGACIdEnd` [by hand]: `SMGACIdForm` is
`SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingP5aExpSMCFt`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingP5aExpSMCFtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPPaperForm C I → SMPPSumForm I P f F → AxiomP5aSM C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
      ∃ w, SMPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`SMP8ZCFt` with the steps read at the end of the event** (wave 9): the claim `SMP8ZCFt` with
(C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`, `AxiomC5aSMEnd`) in place of
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]. By hand, it follows from
`SMP8Z` and `SMFirstTheoremGACIdEnd` [by hand]: `SMGACIdForm` is `SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, the hypotheses and the conclusion are those of `SMP8ZCFt`,
with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and `AxiomC5aSM C`. -/
def SMP8ZCFtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSM I → AxiomP8ZSM P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`TickFirstTheoremGACPow` with the steps read at the end of the event** (wave 9): the claim
`TickFirstTheoremGACPow` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].
As `TickFirstTheoremGACPow`, it is expected to fail [a sketch]: the durations 0 and 1 give only `f(φ
u) = a f(u)`, which a log-periodic `f` meets (`notes/phase-a-level-c-selection.md`, Section 3).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGACPow`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def TickFirstTheoremGACPowEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCDtTick C → TickGACPowForm C

/-- **`TickFirstTheoremGACId` with the steps read at the end of the event** (wave 9): the claim
`TickFirstTheoremGACId` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].
By hand, the argument of `TickFirstTheoremGACId`, with `TickFirstTheoremGACEnd` for its step (i).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGACId`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def TickFirstTheoremGACIdEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCFtTick C → TickGACIdForm C

/-- **`FindingCRtTick` with the steps read at the end of the event** (wave 9): the claim
`FindingCRtTick` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].
By hand, the argument of `FindingCRtTick`, with `TickFirstTheoremGACEnd` for its step (i).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingCRtTick`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def FindingCRtTickEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCRtTick C

/-- **`FindingI6aPowerWCCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerWCCDt` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingI6aPowerWCCDt`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def FindingI6aPowerWCCDtEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPSumForm C I f F → AxiomI6aTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`TickZ2CDt` with the steps read at the end of the event** (wave 9): the claim `TickZ2CDt` with
(C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`, `AxiomC5aTickEnd`) in place of
`AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open]. As `TickZ2CDt`, it is expected
to fail [a sketch], with a log-periodic capability.

The claim has no parameters; inside it, the hypotheses and the conclusion are those of `TickZ2CDt`,
with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and `AxiomC5aTick C`. -/
def TickZ2CDtEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPSumForm C I f F → TickIPSumFormPar C I f F → AxiomI7Z I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`FindingP5aExpWCCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingP5aExpWCCDt` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingP5aExpWCCDt`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def FindingP5aExpWCCDtEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPPaperForm C I → TickPPSumForm I P f F → AxiomP5aTick C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
      ∃ w, TickPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`TickP8ZCDt` with the steps read at the end of the event** (wave 9): the claim `TickP8ZCDt`
with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`, `AxiomC5aTickEnd`) in place
of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of `TickP8ZCDt`,
with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and `AxiomC5aTick C`. -/
def TickP8ZCDtEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7Z I → AxiomP8Z P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`TickFirstTheoremGACPowRand` with the steps read at the end of the event** (wave 9): the claim
`TickFirstTheoremGACPowRand` with (C4-t) and (C5a) read on the steps `TickGACStepEnd`
(`AxiomC4tEnd`, `AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.
Status [open]. By hand, the argument of `TickFirstTheoremGACPowRand`
(`notes/phase-a-level-c-selection.md`, Section 7), with `TickFirstTheoremGACEnd` for its step (i).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGACPowRand`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C`
and `AxiomC5aTick C`. -/
def TickFirstTheoremGACPowRandEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCDtrTick C → TickGACPowForm C

/-- **`FindingI6aPowerWCCDtr` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerWCCDtr` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].
By hand, it follows from `FindingI6aPowerWC` and `TickFirstTheoremGACPowRandEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingI6aPowerWCCDtr`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def FindingI6aPowerWCCDtrEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtrTick C →
    TickIPSumForm C I f F → AxiomI6aTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`TickZ2CDtr` with the steps read at the end of the event** (wave 9): the claim `TickZ2CDtr`
with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`, `AxiomC5aTickEnd`) in place
of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open]. By hand, it follows from
`TickZ2` and `TickFirstTheoremGACPowRandEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of `TickZ2CDtr`,
with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and `AxiomC5aTick C`. -/
def TickZ2CDtrEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtrTick C →
    TickIPSumForm C I f F → TickIPSumFormPar C I f F → AxiomI7Z I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`FindingP5aExpWCCDtr` with the steps read at the end of the event** (wave 9): the claim
`FindingP5aExpWCCDtr` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open].
By hand, it follows from `FindingP5aExpWC` and `TickFirstTheoremGACPowRandEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingP5aExpWCCDtr`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def FindingP5aExpWCCDtrEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtrTick C →
    TickIPPaperForm C I → TickPPSumForm I P f F → AxiomP5aTick C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
      ∃ w, TickPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`TickP8ZCDtr` with the steps read at the end of the event** (wave 9): the claim `TickP8ZCDtr`
with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`, `AxiomC5aTickEnd`) in place
of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open]. By hand, it follows from
`TickP8Z` and `TickFirstTheoremGACPowRandEnd` [by hand].

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickP8ZCDtr`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def TickP8ZCDtrEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtrTick C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7Z I → AxiomP8Z P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(M3) with the steps read at the end of the event**: (C4a) read on the steps
`TickGACStepEnd` (`AxiomC4aTickEnd`) conflicts with (C3-t), as `FindingC4aC3t` states for
`AxiomC4aTick`.  Status [open].  By hand, the argument of `FindingC4aC3t`: a state with a sure
event of duration 0 and a state with a sure event of duration 1 to the same state of capability 1
have the same law of the next capability; both events end at a start state, where the two readings
agree (`TickSit.valueLaw_nextLawEnd`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The claim is that every capability object `C` over `K` that meets `AxiomC4aTickEnd` fails
(C3-t) (`AxiomC3t`). -/
def FindingC4aC3tEnd : Prop :=
  ∀ C : GACObject K, AxiomC4aTickEnd C → ¬ AxiomC3t C

/-- **(M3) on the timed part with the steps read at the end of the event**: (C4a) read on the
steps `SMGACStepEnd` (`AxiomC4aSMEnd`) conflicts with (C3-t), as `FindingC4aC3tSM` states for
`AxiomC4aSM`.  Status [open].  By hand, the argument of `FindingC4aC3t`, with the durations 0 and
1; both events end at a start state, where the two readings agree
(`TimedSit.valueLaw_nextLawEnd`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The claim is that every capability object `C` over `K` that meets `AxiomC4aSMEnd` fails (C3-t)
(`AxiomC3tSM`). -/
def FindingC4aC3tSMEnd : Prop :=
  ∀ C : GACObject K, AxiomC4aSMEnd C → ¬ AxiomC3tSM C

end SafeAgents
