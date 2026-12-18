import Trial.Power.LevelCSelection
import SafeAgents.Power.Axioms.LevelCEndSat
import SafeAgents.Power.Axioms.LevelCEndFind
import SafeAgents.Power.Axioms.SMFirstGAC
import SafeAgents.Power.Axioms.TickFirstGAC
import SafeAgents.Power.Axioms.LevelCEndPow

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
* Proved in wave 10 and moved verbatim to the library: the first theorems with the readings at
  the end of the event, `SMFirstTheoremGACEnd` (`smFirstTheoremGACEnd`,
  `SafeAgents/Power/Axioms/SMFirstGAC.lean`) and `TickFirstTheoremGACEnd`
  (`tickFirstTheoremGACEnd`, `SafeAgents/Power/Axioms/TickFirstGAC.lean`).
* Proved (wave 11), with `SafeAgents/Power/Axioms/LevelCEndPow.lean` and without the classical
  hypotheses: `SMFirstTheoremGACPowEnd`, `SMFirstTheoremGACIdEnd`, `FindingCRtSMEnd`,
  `TickFirstTheoremGACIdEnd`, `FindingCRtTickEnd`, `TickFirstTheoremGACPowRandEnd` (rulings 101
  and 104), by `smFirstTheoremGACPowEnd`, `smFirstTheoremGACIdEnd`, `findingCRtSMEnd`,
  `tickFirstTheoremGACIdEnd`, `findingCRtTickEnd`, `tickFirstTheoremGACPowRandEnd`.  The
  relations `SureWait`, `FailRisk` and `RandWait` read `nextLaw`; the proofs use them in gadgets
  whose events all end at start states, where `nextLaw` and `nextLawEnd` agree, and through the
  split of the law of the hitting time at the first event (`TimedSit.levelCRt_sureWait`, …), which
  holds with `nextLaw` in every admissible situation; so the reading does not matter here.
* Disproved (wave 11), given `QuasiArithRepLottery`: `TickFirstTheoremGACPowEnd`
  (`not_tickFirstTheoremGACPowEnd`).  `LevelCEndLP.levelCEndLogPerGAC`, `ψ ∘ levelCEndGAC 1` with
  the log-periodic `ψ = selCLogPer 1`, meets its hypotheses (C1c), (C2a), (C3-t), (C4-t), (C5a)
  and (CD-t), with `φ d = e^(−d)`, and has no `TickGACPowForm`.  The repair is
  `TickFirstTheoremGACPowRandEnd`, with (CD-tr) in place of (CD-t), proved.
* The restated claims of the levels I and P (rulings 101, 104 and 105), open:
  `FindingI6aPowerSMCDtEnd`, `FindingI6dPowerSMCDtEnd`, `SMZ2CDtEnd`, `FindingP5aExpSMCDtEnd`,
  `SMP8ZCDtEnd`, `FindingI6aPowerSMCFtEnd`, `FindingI6dPowerSMCFtEnd`, `SMZ2CFtEnd`,
  `FindingP5aExpSMCFtEnd`, `SMP8ZCFtEnd`, `FindingI6aPowerWCCDtEnd`, `TickZ2CDtEnd`,
  `FindingP5aExpWCCDtEnd`, `TickP8ZCDtEnd`, `FindingI6aPowerWCCDtrEnd`, `TickZ2CDtrEnd`,
  `FindingP5aExpWCCDtrEnd`, `TickP8ZCDtrEnd`.
* Proved (wave 10): each of the eighteen statements of the levels I and P follows from the
  claim on the form of the level C that it comes from (`FindingI6aPowerSM`, `FindingI6dPowerSM`,
  `SMZ2`, `FindingP5aExpSM`, `SMP8Z`, `FindingI6aPowerWC`, `TickZ2`, `FindingP5aExpWC`,
  `TickP8Z`, open) and the restated first theorem of its axiom (`…End_of_powEnd`,
  `…End_of_idEnd`, `…End_of_powRandEnd`); with `smGACPowForm_of_smGACIdForm`.
* Proved (wave 11): fourteen of the eighteen follow from the claim on the form alone, the
  restated first theorem discharged (`…End_of_form`): the five with (CD-t) and the five with
  (CF-t) on the timed part, and the four with (CD-tr) on the Tick domain.  The four with (CD-t) on
  the Tick domain need `TickFirstTheoremGACPowEnd`, which fails; they stay open.
* Proved and moved to `SafeAgents/Power/Axioms/LevelCEndFind.lean` (wave 10), with their
  statements unchanged: `FindingC4aC3tEnd`, `FindingC4aC3tSMEnd` (M3), by `findingC4aC3tEnd`,
  `findingC4aC3tSMEnd`, in a counter-situation with the durations 0 and 1 whose events end at
  start states.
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

/-- **`SMFirstTheoremGACPow` with the steps read at the end of the event** (wave 9): the claim
`SMFirstTheoremGACPow` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [proved]
(wave 11): `smFirstTheoremGACPowEnd`, without its classical hypotheses, by the argument of
`SMFirstTheoremGACPow` (`notes/phase-a-level-c-selection.md`, Section 3) with `SMFirstTheoremGACEnd`
for its step (i) (`LevelCEndPow.sm_capv_eq`, `LevelCEndPow.sm_powForm`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`SMFirstTheoremGACPow`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def SMFirstTheoremGACPowEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → AxiomCDtSM C → SMGACPowForm C

/-- **`SMFirstTheoremGACPowEnd` holds** [proved]: by `LevelCEndPow.sm_powForm`, with (CD-t) at the
sure wait of duration `d` from `root` to `mid ()` in the gadget `SMFirstGAC.one d 0 u`, a sure
wait in the reading `nextLaw` (`LevelCEndPow.sm_nextLaw_root_one`).  The classical hypotheses are
not used.

It has no parameters; the result is the claim `SMFirstTheoremGACPowEnd`. -/
theorem smFirstTheoremGACPowEnd : SMFirstTheoremGACPowEnd := by
  intro _ _ C h1 h2 h3 h4 h5 ⟨φ, hφ⟩
  exact LevelCEndPow.sm_powForm h1 h2 h3 h4 h5 fun d u hd hu =>
    hφ _ _ _ _ _ d (SMGadget.sit_adm (SMFirstGAC.one_wf hd le_rfl hu)) (SMGadget.isGoal _)
      ⟨rfl, rfl, rfl, rfl, SMGadget.eventDuration_root _,
        LevelCEndPow.sm_nextLaw_root_one (SMFirstGAC.one_wf hd le_rfl hu)⟩

/-- **`SMFirstTheoremGACId` with the steps read at the end of the event** (wave 9): the claim
`SMFirstTheoremGACId` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [proved]
(wave 11): `smFirstTheoremGACIdEnd`, without its classical hypotheses, by the argument of
`SMFirstTheoremGACId` (`notes/phase-a-level-c-selection.md`, Section 3) with `SMFirstTheoremGACEnd`
for its step (i) (`LevelCEndPow.sm_capv_eq`, `LevelCEndPow.sm_idForm`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`SMFirstTheoremGACId`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def SMFirstTheoremGACIdEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → AxiomCFtSM C → SMGACIdForm C

/-- **`SMFirstTheoremGACIdEnd` holds** [proved]: by `LevelCEndPow.sm_idForm`, with (CF-t) at the
risk of failure from `mid ()` to `goal ()` in the gadget `SMFirstGAC.one 0 0 p`, a risk in the
reading `nextLaw` (`LevelCEndPow.sm_nextLaw_mid`).  The classical hypotheses are not used.

It has no parameters; the result is the claim `SMFirstTheoremGACIdEnd`. -/
theorem smFirstTheoremGACIdEnd : SMFirstTheoremGACIdEnd := by
  intro _ _ C h1 h2 h3 h4 h5 hF
  exact LevelCEndPow.sm_idForm h1 h2 h3 h4 h5 fun p hp =>
    hF _ _ _ _ _ p (SMGadget.sit_adm (SMFirstGAC.one_wf le_rfl le_rfl hp)) (SMGadget.isGoal _)
      ⟨rfl, rfl, rfl, rfl, SMGadget.eventDuration_mid _ (), SMGadget.St.dead (), by simp, rfl,
        rfl, LevelCEndPow.sm_nextLaw_mid _ _ _ ()⟩

/-- **`FindingCRtSM` with the steps read at the end of the event** (wave 9): the claim
`FindingCRtSM` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [proved]
(wave 11): `findingCRtSMEnd`, without its classical hypotheses, by the argument of `FindingCRtSM`
(`notes/phase-a-level-c-selection.md`, Section 3) with `SMFirstTheoremGACEnd` for its step (i)
(`LevelCEndPow.sm_crt`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingCRtSM`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def FindingCRtSMEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → AxiomCRtSM C

/-- **`FindingCRtSMEnd` holds** [proved]: the wait multiplies `smDisc a` by `a^d` and the risk by
`p` (`LevelCEndPow.smDisc_sureWait`, `LevelCEndPow.smDisc_failRisk`, in the reading `nextLaw`), in
either order, and equal factors give equal capabilities (`LevelCEndPow.sm_crt`).  The classical
hypotheses are not used.

It has no parameters; the result is the claim `FindingCRtSMEnd`. -/
theorem findingCRtSMEnd : FindingCRtSMEnd := by
  intro _ _ C h1 h2 h3 h4 h5
  obtain ⟨a, ha0, -, H⟩ := LevelCEndPow.sm_crt h1 h2 h3 h4 h5
  intro σ₁ h₁ g₁ x₀ x₁ x σ₂ h₂ g₂ y₀ y₁ y d p hA₁ hA₂ hg₁ hg₂ hw hr hr' hw' hxy
  obtain ⟨hs₀, -, hT₀, -, hd₀, hv₀⟩ := hw
  obtain ⟨-, hs, hT₁, hnt₁, hd₁, z, -, hz, hTz, hN⟩ := hr
  obtain ⟨hs₀', -, hT₀', hnt₀', hd₀', z', -, hz', hTz', hN'⟩ := hr'
  obtain ⟨-, hs', hT₁', -, hd₁', hv₁'⟩ := hw'
  refine H σ₁ h₁ g₁ x₀ x σ₂ h₂ g₂ y₀ y (a ^ d * p) hA₁ hA₂ hg₁ hg₂ hs₀ hs hs₀' hs' ?_ ?_ hxy
  · rw [LevelCEndPow.smDisc_sureWait a ha0 σ₁ hA₁ hg₁ hT₀ hd₀ hv₀,
      LevelCEndPow.smDisc_failRisk a σ₁ hA₁ hg₁ hT₁ hnt₁ hd₁ hz hTz hN, mul_assoc]
  · rw [LevelCEndPow.smDisc_failRisk a σ₂ hA₂ hg₂ hT₀' hnt₀' hd₀' hz' hTz' hN',
      LevelCEndPow.smDisc_sureWait a ha0 σ₂ hA₂ hg₂ hT₁' hd₁' hv₁']
    ring

/-- **`FindingI6aPowerSMCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerSMCDt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes. Status [open]: it
follows from `FindingI6aPowerSM` alone (`findingI6aPowerSMCDtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACPowEnd` is proved. It follows from `FindingI6aPowerSM` and
`SMFirstTheoremGACPowEnd` (`findingI6aPowerSMCDtEnd_of_powEnd`, proved). **Status (wave 11)**: false
under Q1 for lotteries and Q3 if the scaled profiles of `levelCEndGAC 1` are realised
(`not_findingI6aPowerSMCDtEnd_of`, `Trial/Power/I6Verdicts.lean`; that premise [by hand]): the sum
form does not ask `f` increasing; the repair is `FindingI6aPowerSMCDtEndMono` [open].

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
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes. Status [open]: it
follows from `FindingI6dPowerSM` alone (`findingI6dPowerSMCDtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACPowEnd` is proved. It follows from `FindingI6dPowerSM` and
`SMFirstTheoremGACPowEnd` (`findingI6dPowerSMCDtEnd_of_powEnd`, proved). **Status (wave 11)**: false
under Q1 for lotteries and Q3 (`not_findingI6dPowerSMCDtEnd`, `Trial/Power/I6Verdicts.lean`): the
sum form does not ask `f` increasing; the repair is `FindingI6dPowerSMCDtEndMono` [open].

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
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]: it follows from `SMZ2` alone
(`smZ2CDtEnd_of_form`, proved, wave 11), since `SMFirstTheoremGACPowEnd` is proved. It follows from
`SMZ2` and `SMFirstTheoremGACPowEnd` (`smZ2CDtEnd_of_powEnd`, proved).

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
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]: it
follows from `FindingP5aExpSM` alone (`findingP5aExpSMCDtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACPowEnd` is proved. It follows from `FindingP5aExpSM` and `SMFirstTheoremGACPowEnd`
(`findingP5aExpSMCDtEnd_of_powEnd`, proved).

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
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]: it follows from `SMP8Z` alone
(`smP8ZCDtEnd_of_form`, proved, wave 11), since `SMFirstTheoremGACPowEnd` is proved. It follows from
`SMP8Z` and `SMFirstTheoremGACPowEnd` (`smP8ZCDtEnd_of_powEnd`, proved).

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
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes. Status [open]: it
follows from `FindingI6aPowerSM` alone (`findingI6aPowerSMCFtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACIdEnd` is proved. It follows from `FindingI6aPowerSM` and `SMFirstTheoremGACIdEnd`
(`findingI6aPowerSMCFtEnd_of_idEnd`, proved): `SMGACIdForm` is `SMGACPowForm` with `s = 1`. **Status
(wave 11)**: false under Q1 for lotteries and Q3 if the scaled profiles of `levelCEndGAC 1` are
realised (`not_findingI6aPowerSMCFtEnd_of`, `Trial/Power/I6Verdicts.lean`; that premise [by hand]):
the sum form does not ask `f` increasing; the repair is `FindingI6aPowerSMCFtEndMono` [open].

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
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes. Status [open]: it
follows from `FindingI6dPowerSM` alone (`findingI6dPowerSMCFtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACIdEnd` is proved. It follows from `FindingI6dPowerSM` and `SMFirstTheoremGACIdEnd`
(`findingI6dPowerSMCFtEnd_of_idEnd`, proved): `SMGACIdForm` is `SMGACPowForm` with `s = 1`. **Status
(wave 11)**: false under Q1 for lotteries and Q3 (`not_findingI6dPowerSMCFtEnd`,
`Trial/Power/I6Verdicts.lean`): the sum form does not ask `f` increasing; the repair is
`FindingI6dPowerSMCFtEndMono` [open].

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
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]: it follows from `SMZ2` alone
(`smZ2CFtEnd_of_form`, proved, wave 11), since `SMFirstTheoremGACIdEnd` is proved. It follows from
`SMZ2` and `SMFirstTheoremGACIdEnd` (`smZ2CFtEnd_of_idEnd`, proved): `SMGACIdForm` is `SMGACPowForm`
with `s = 1`.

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
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]: it
follows from `FindingP5aExpSM` alone (`findingP5aExpSMCFtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACIdEnd` is proved. It follows from `FindingP5aExpSM` and `SMFirstTheoremGACIdEnd`
(`findingP5aExpSMCFtEnd_of_idEnd`, proved): `SMGACIdForm` is `SMGACPowForm` with `s = 1`.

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
`AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status [open]: it follows from `SMP8Z` alone
(`smP8ZCFtEnd_of_form`, proved, wave 11), since `SMFirstTheoremGACIdEnd` is proved. It follows from
`SMP8Z` and `SMFirstTheoremGACIdEnd` (`smP8ZCFtEnd_of_idEnd`, proved): `SMGACIdForm` is
`SMGACPowForm` with `s = 1`.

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
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [false,
given `QuasiArithRepLottery`, proved in Lean: `not_tickFirstTheoremGACPowEnd`]: the durations 0
and 1 give only `f(φ u) = a f(u)`, which a log-periodic `f` meets
(`notes/phase-a-level-c-selection.md`, Section 3); the counter-object is
`LevelCEndLP.levelCEndLogPerGAC`.  The repair is `TickFirstTheoremGACPowRandEnd`, proved.

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGACPow`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def TickFirstTheoremGACPowEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCDtTick C → TickGACPowForm C

/-- **`TickFirstTheoremGACId` with the steps read at the end of the event** (wave 9): the claim
`TickFirstTheoremGACId` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [proved]
(wave 11): `tickFirstTheoremGACIdEnd`, without its classical hypothesis, by the argument of
`TickFirstTheoremGACId` with `TickFirstTheoremGACEnd` for its step (i) (`LevelCEndPow.tick_capv_eq`,
`LevelCEndPow.tick_idForm`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGACId`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def TickFirstTheoremGACIdEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCFtTick C → TickGACIdForm C

/-- **`TickFirstTheoremGACIdEnd` holds** [proved]: by `LevelCEndPow.tick_idForm`, with (CF-t) at
the risk of failure from `node () 0` to `goal ()` in the gadget `TickFirstGAC.one p`, a risk in the
reading `nextLaw` (`LevelCEndPow.tick_nextLaw_node_zero`).  The classical hypothesis is not used.

It has no parameters; the result is the claim `TickFirstTheoremGACIdEnd`. -/
theorem tickFirstTheoremGACIdEnd : TickFirstTheoremGACIdEnd := by
  intro _ C h1 h2 h3 h4 h5 hF
  exact LevelCEndPow.tick_idForm h1 h2 h3 h4 h5 fun p hp =>
    hF _ _ _ _ _ p (TickGadget.sit_adm (TickFirstGAC.one_wf hp)) (TickGadget.isGoal _)
      ⟨rfl, rfl, rfl, rfl, TickGadget.eventDuration_node_zero _ (), TickGadget.St.dead (),
        by simp, rfl, rfl, LevelCEndPow.tick_nextLaw_node_zero _ _ _ ()⟩

/-- **`FindingCRtTick` with the steps read at the end of the event** (wave 9): the claim
`FindingCRtTick` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [proved]
(wave 11): `findingCRtTickEnd`, without its classical hypothesis, by the argument of
`FindingCRtTick` with `TickFirstTheoremGACEnd` for its step (i) (`LevelCEndPow.tick_crt`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`FindingCRtTick`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def FindingCRtTickEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCRtTick C

/-- **`FindingCRtTickEnd` holds** [proved]: as `findingCRtSMEnd`, with
`LevelCEndPow.tickDisc_sureWait`, `LevelCEndPow.tickDisc_failRisk` and `LevelCEndPow.tick_crt`.
The classical hypothesis is not used.

It has no parameters; the result is the claim `FindingCRtTickEnd`. -/
theorem findingCRtTickEnd : FindingCRtTickEnd := by
  intro _ C h1 h2 h3 h4 h5
  obtain ⟨a, ha0, -, H⟩ := LevelCEndPow.tick_crt h1 h2 h3 h4 h5
  intro σ₁ h₁ g₁ x₀ x₁ x σ₂ h₂ g₂ y₀ y₁ y d p hA₁ hA₂ hg₁ hg₂ hw hr hr' hw' hxy
  obtain ⟨hs₀, -, hT₀, -, hd₀, hv₀⟩ := hw
  obtain ⟨-, hs, hT₁, hnt₁, hd₁, z, -, hz, hTz, hN⟩ := hr
  obtain ⟨hs₀', -, hT₀', hnt₀', hd₀', z', -, hz', hTz', hN'⟩ := hr'
  obtain ⟨-, hs', hT₁', -, hd₁', hv₁'⟩ := hw'
  refine H σ₁ h₁ g₁ x₀ x σ₂ h₂ g₂ y₀ y (a ^ d * p) hA₁ hA₂ hg₁ hg₂ hs₀ hs hs₀' hs' ?_ ?_ hxy
  · rw [LevelCEndPow.tickDisc_sureWait a ha0 σ₁ hA₁ hg₁ hT₀ hd₀ hv₀,
      LevelCEndPow.tickDisc_failRisk a σ₁ hA₁ hg₁ hT₁ hnt₁ hd₁ hz hTz hN, mul_assoc]
  · rw [LevelCEndPow.tickDisc_failRisk a σ₂ hA₂ hg₂ hT₀' hnt₀' hd₀' hz' hTz' hN',
      LevelCEndPow.tickDisc_sureWait a ha0 σ₂ hA₂ hg₂ hT₁' hd₁' hv₁']
    ring

/-- **`FindingI6aPowerWCCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerWCCDt` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes. Status [open].
It follows from `FindingI6aPowerWC` and `TickFirstTheoremGACPowEnd`
(`findingI6aPowerWCCDtEnd_of_powEnd`, proved); that premise fails given `QuasiArithRepLottery`
(`not_tickFirstTheoremGACPowEnd`), so the relation gives nothing. `FindingI6aPowerWCCDtrEnd`, with
(CD-tr), follows from the claim on the form alone. **Status (wave 11)**: false under Q1 for
lotteries if the scaled profiles of `levelCEndGAC 1` are realised (`not_findingI6aPowerWCCDtEnd_of`,
`Trial/Power/I6Verdicts.lean`; that premise [by hand]): the sum form does not ask `f` increasing;
the repair is `FindingI6aPowerWCCDtEndMono` [open].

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
`AxiomC4t` and `AxiomC5aTick`; nothing else changes. Status [open]. As `TickZ2CDt`, it is expected
to fail [a sketch], with a log-periodic capability. It follows from `TickZ2` and
`TickFirstTheoremGACPowEnd` (`tickZ2CDtEnd_of_powEnd`, proved); that premise fails given
`QuasiArithRepLottery` (`not_tickFirstTheoremGACPowEnd`), so the relation gives nothing.
`TickZ2CDtrEnd`, with (CD-tr), follows from the claim on the form alone.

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
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes. Status [open].
It follows from `FindingP5aExpWC` and `TickFirstTheoremGACPowEnd`
(`findingP5aExpWCCDtEnd_of_powEnd`, proved); that premise fails given `QuasiArithRepLottery`
(`not_tickFirstTheoremGACPowEnd`), so the relation gives nothing. `FindingP5aExpWCCDtrEnd`, with
(CD-tr), follows from the claim on the form alone.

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
of `AxiomC4t` and `AxiomC5aTick`; nothing else changes. Status [open]. It follows from `TickP8Z` and
`TickFirstTheoremGACPowEnd` (`tickP8ZCDtEnd_of_powEnd`, proved); that premise fails given
`QuasiArithRepLottery` (`not_tickFirstTheoremGACPowEnd`), so the relation gives nothing.
`TickP8ZCDtrEnd`, with (CD-tr), follows from the claim on the form alone.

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
Status [proved] (wave 11): `tickFirstTheoremGACPowRandEnd`, without its classical hypotheses, by the
argument of `TickFirstTheoremGACPowRand` (`notes/phase-a-level-c-selection.md`, Section 7) with
`TickFirstTheoremGACEnd` for its step (i) (`LevelCEndPow.tick_powForm_rand`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGACPowRand`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C`
and `AxiomC5aTick C`. -/
def TickFirstTheoremGACPowRandEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C →
    AxiomC5aTickEnd C → AxiomCDtrTick C → TickGACPowForm C

/-- **`TickFirstTheoremGACPowRandEnd` holds** [proved]: by `LevelCEndPow.tick_powForm_rand`, with
(CD-tr) at the wait of law `q` from `root` to `node false 0` in the gadget
`LevelCEndPow.randSpec q u` (`w = node true 1`, `x' = node true 0`), in the reading `nextLaw`
(`LevelCEndPow.randSpec_nextLaw_root`, `LevelCEndPow.tick_nextLaw_node_succ`).  The classical
hypotheses are not used.

It has no parameters; the result is the claim `TickFirstTheoremGACPowRandEnd`. -/
theorem tickFirstTheoremGACPowRandEnd : TickFirstTheoremGACPowRandEnd := by
  intro _ _ C h1 h2 h3 h4 h5 ⟨φ, hφ⟩
  exact LevelCEndPow.tick_powForm_rand h1 h2 h3 h4 h5 fun q u hq hu =>
    hφ _ _ _ _ _ q (TickGadget.sit_adm (LevelCEndPow.randSpec_wf hq hu)) (TickGadget.isGoal _)
      ⟨rfl, rfl, rfl, rfl, TickGadget.eventDuration_root _, TickGadget.St.node true 1,
        TickGadget.St.node true 0, by simp,
        ⟨rfl, rfl, rfl, rfl, TickGadget.eventDuration_node_succ _ true 0,
          LevelCEndPow.tick_nextLaw_node_succ (LevelCEndPow.randSpec_wf hq hu) true 0⟩,
        by rw [TickGadget.hitTimeLaw_node, TickGadget.hitTimeLaw_node]; rfl,
        LevelCEndPow.randSpec_nextLaw_root q u⟩

/-- **`FindingI6aPowerWCCDtr` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerWCCDtr` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes. Status [open]:
it follows from `FindingI6aPowerWC` alone (`findingI6aPowerWCCDtrEnd_of_form`, proved, wave 11),
since `TickFirstTheoremGACPowRandEnd` is proved. It follows from `FindingI6aPowerWC` and
`TickFirstTheoremGACPowRandEnd` (`findingI6aPowerWCCDtrEnd_of_powRandEnd`, proved). **Status (wave
11)**: false under Q1 for lotteries and Q3 if the scaled profiles of `levelCEndGAC 1` are realised
(`not_findingI6aPowerWCCDtrEnd_of`, `Trial/Power/I6Verdicts.lean`; that premise [by hand]): the sum
form does not ask `f` increasing; the repair is `FindingI6aPowerWCCDtrEndMono` [open].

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
of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open]: it follows from `TickZ2`
alone (`tickZ2CDtrEnd_of_form`, proved, wave 11), since `TickFirstTheoremGACPowRandEnd` is proved.
It follows from `TickZ2` and `TickFirstTheoremGACPowRandEnd` (`tickZ2CDtrEnd_of_powRandEnd`,
proved).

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
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open]:
it follows from `FindingP5aExpWC` alone (`findingP5aExpWCCDtrEnd_of_form`, proved, wave 11), since
`TickFirstTheoremGACPowRandEnd` is proved. It follows from `FindingP5aExpWC` and
`TickFirstTheoremGACPowRandEnd` (`findingP5aExpWCCDtrEnd_of_powRandEnd`, proved).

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
of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status [open]: it follows from `TickP8Z`
alone (`tickP8ZCDtrEnd_of_form`, proved, wave 11), since `TickFirstTheoremGACPowRandEnd` is proved.
It follows from `TickP8Z` and `TickFirstTheoremGACPowRandEnd` (`tickP8ZCDtrEnd_of_powRandEnd`,
proved).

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

/-! ### The forms with `f = id` are power forms -/

/-- **the form with `f = id` is the power form with `s = 1`**, on the timed part: `SMGACIdForm`
gives `SMGACPowForm` with the exponent 1 [proved].

* `C`: the capability object over ℝ (implicit)
* `hC`: `C` has the form `SMGACIdForm`

The result is `SMGACPowForm C`. -/
theorem smGACPowForm_of_smGACIdForm {C : GACObject ℝ} (hC : SMGACIdForm C) : SMGACPowForm C := by
  obtain ⟨a, ha0, ha1, h⟩ := hC
  exact ⟨1, a, one_pos, ha0, ha1, fun σ h' g x hA hG hs => by
    rw [Real.rpow_one]; exact h σ h' g x hA hG hs⟩

/-! ### The restated claims of the levels I and P follow from the restated first theorems

Each claim of the levels I and P restated here has the hypotheses on `C` of a restated first
theorem of the level C in place of the form of the level C (`SMGACPowForm`, `TickGACPowForm`)
that the claim it comes from assumes (`Trial/Power/SemiMarkovReadings.lean`,
`Trial/Power/TickReadings.lean`), and that claim's other hypotheses and conclusion.  So it follows
from that claim and that first theorem; the relations below prove so (wave 10).  The claims on the
forms are open; of the first theorems, `TickFirstTheoremGACPowEnd` fails given
`QuasiArithRepLottery` and the other three are proved (wave 11), so fourteen of the claims follow
from the claims on the forms alone (`…End_of_form`, at the end). -/

/-- **`FindingI6aPowerSMCDtEnd` follows from `FindingI6aPowerSM` and `SMFirstTheoremGACPowEnd`**
[proved]: `SMFirstTheoremGACPowEnd` gives the form `SMGACPowForm`, the hypothesis on `C` of
`FindingI6aPowerSM`; the other hypotheses are the same.

* `hI`: the claim `FindingI6aPowerSM` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACPowEnd`

The result is the claim `FindingI6aPowerSMCDtEnd`. -/
theorem findingI6aPowerSMCDtEnd_of_powEnd (hI : FindingI6aPowerSM) (hC : SMFirstTheoremGACPowEnd) :
    FindingI6aPowerSMCDtEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI C I f F (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`FindingI6dPowerSMCDtEnd` follows from `FindingI6dPowerSM` and `SMFirstTheoremGACPowEnd`**
[proved]: `SMFirstTheoremGACPowEnd` gives the form `SMGACPowForm`, the hypothesis on `C` of
`FindingI6dPowerSM`; the other hypotheses are the same.

* `hI`: the claim `FindingI6dPowerSM` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACPowEnd`

The result is the claim `FindingI6dPowerSMCDtEnd`. -/
theorem findingI6dPowerSMCDtEnd_of_powEnd (hI : FindingI6dPowerSM) (hC : SMFirstTheoremGACPowEnd) :
    FindingI6dPowerSMCDtEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI C I f F (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`SMZ2CDtEnd` follows from `SMZ2` and `SMFirstTheoremGACPowEnd`** [proved]:
`SMFirstTheoremGACPowEnd` gives the form `SMGACPowForm`, the hypothesis on `C` of `SMZ2`; the other
hypotheses are the same.

* `hI`: the claim `SMZ2` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACPowEnd`

The result is the claim `SMZ2CDtEnd`. -/
theorem smZ2CDtEnd_of_powEnd (hI : SMZ2) (hC : SMFirstTheoremGACPowEnd) :
    SMZ2CDtEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI hA C I f F (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`FindingP5aExpSMCDtEnd` follows from `FindingP5aExpSM` and `SMFirstTheoremGACPowEnd`**
[proved]: `SMFirstTheoremGACPowEnd` gives the form `SMGACPowForm`, the hypothesis on `C` of
`FindingP5aExpSM`; the other hypotheses are the same.

* `hI`: the claim `FindingP5aExpSM` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACPowEnd`

The result is the claim `FindingP5aExpSMCDtEnd`. -/
theorem findingP5aExpSMCDtEnd_of_powEnd (hI : FindingP5aExpSM) (hC : SMFirstTheoremGACPowEnd) :
    FindingP5aExpSMCDtEnd := by
  intro hQ hA C I P f F h1 h2 h3 h4 h5 hD
  exact hI C I P f F (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`SMP8ZCDtEnd` follows from `SMP8Z` and `SMFirstTheoremGACPowEnd`** [proved]:
`SMFirstTheoremGACPowEnd` gives the form `SMGACPowForm`, the hypothesis on `C` of `SMP8Z`; the other
hypotheses are the same.

* `hI`: the claim `SMP8Z` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACPowEnd`

The result is the claim `SMP8ZCDtEnd`. -/
theorem smP8ZCDtEnd_of_powEnd (hI : SMP8Z) (hC : SMFirstTheoremGACPowEnd) :
    SMP8ZCDtEnd := by
  intro hQ hA C I P Ψ h1 h2 h3 h4 h5 hD
  exact hI C I P Ψ (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`FindingI6aPowerSMCFtEnd` follows from `FindingI6aPowerSM` and `SMFirstTheoremGACIdEnd`**
[proved]: `SMFirstTheoremGACIdEnd` gives `SMGACIdForm C`, which is `SMGACPowForm C` with `s = 1`
(`smGACPowForm_of_smGACIdForm`), the hypothesis on `C` of `FindingI6aPowerSM`; the other hypotheses
are the same.

* `hI`: the claim `FindingI6aPowerSM` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACIdEnd`

The result is the claim `FindingI6aPowerSMCFtEnd`. -/
theorem findingI6aPowerSMCFtEnd_of_idEnd (hI : FindingI6aPowerSM) (hC : SMFirstTheoremGACIdEnd) :
    FindingI6aPowerSMCFtEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI C I f F (smGACPowForm_of_smGACIdForm (hC hQ hA C h1 h2 h3 h4 h5 hD))

/-- **`FindingI6dPowerSMCFtEnd` follows from `FindingI6dPowerSM` and `SMFirstTheoremGACIdEnd`**
[proved]: `SMFirstTheoremGACIdEnd` gives `SMGACIdForm C`, which is `SMGACPowForm C` with `s = 1`
(`smGACPowForm_of_smGACIdForm`), the hypothesis on `C` of `FindingI6dPowerSM`; the other hypotheses
are the same.

* `hI`: the claim `FindingI6dPowerSM` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACIdEnd`

The result is the claim `FindingI6dPowerSMCFtEnd`. -/
theorem findingI6dPowerSMCFtEnd_of_idEnd (hI : FindingI6dPowerSM) (hC : SMFirstTheoremGACIdEnd) :
    FindingI6dPowerSMCFtEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI C I f F (smGACPowForm_of_smGACIdForm (hC hQ hA C h1 h2 h3 h4 h5 hD))

/-- **`SMZ2CFtEnd` follows from `SMZ2` and `SMFirstTheoremGACIdEnd`** [proved]:
`SMFirstTheoremGACIdEnd` gives `SMGACIdForm C`, which is `SMGACPowForm C` with `s = 1`
(`smGACPowForm_of_smGACIdForm`), the hypothesis on `C` of `SMZ2`; the other hypotheses are the same.

* `hI`: the claim `SMZ2` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACIdEnd`

The result is the claim `SMZ2CFtEnd`. -/
theorem smZ2CFtEnd_of_idEnd (hI : SMZ2) (hC : SMFirstTheoremGACIdEnd) :
    SMZ2CFtEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI hA C I f F (smGACPowForm_of_smGACIdForm (hC hQ hA C h1 h2 h3 h4 h5 hD))

/-- **`FindingP5aExpSMCFtEnd` follows from `FindingP5aExpSM` and `SMFirstTheoremGACIdEnd`**
[proved]: `SMFirstTheoremGACIdEnd` gives `SMGACIdForm C`, which is `SMGACPowForm C` with `s = 1`
(`smGACPowForm_of_smGACIdForm`), the hypothesis on `C` of `FindingP5aExpSM`; the other hypotheses
are the same.

* `hI`: the claim `FindingP5aExpSM` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACIdEnd`

The result is the claim `FindingP5aExpSMCFtEnd`. -/
theorem findingP5aExpSMCFtEnd_of_idEnd (hI : FindingP5aExpSM) (hC : SMFirstTheoremGACIdEnd) :
    FindingP5aExpSMCFtEnd := by
  intro hQ hA C I P f F h1 h2 h3 h4 h5 hD
  exact hI C I P f F (smGACPowForm_of_smGACIdForm (hC hQ hA C h1 h2 h3 h4 h5 hD))

/-- **`SMP8ZCFtEnd` follows from `SMP8Z` and `SMFirstTheoremGACIdEnd`** [proved]:
`SMFirstTheoremGACIdEnd` gives `SMGACIdForm C`, which is `SMGACPowForm C` with `s = 1`
(`smGACPowForm_of_smGACIdForm`), the hypothesis on `C` of `SMP8Z`; the other hypotheses are the
same.

* `hI`: the claim `SMP8Z` (on the form of the level C)
* `hC`: the claim `SMFirstTheoremGACIdEnd`

The result is the claim `SMP8ZCFtEnd`. -/
theorem smP8ZCFtEnd_of_idEnd (hI : SMP8Z) (hC : SMFirstTheoremGACIdEnd) :
    SMP8ZCFtEnd := by
  intro hQ hA C I P Ψ h1 h2 h3 h4 h5 hD
  exact hI C I P Ψ (smGACPowForm_of_smGACIdForm (hC hQ hA C h1 h2 h3 h4 h5 hD))

/-- **`FindingI6aPowerWCCDtEnd` follows from `FindingI6aPowerWC` and `TickFirstTheoremGACPowEnd`**
[proved]: `TickFirstTheoremGACPowEnd` gives the form `TickGACPowForm`, the hypothesis on `C` of
`FindingI6aPowerWC`; the other hypotheses are the same.

* `hI`: the claim `FindingI6aPowerWC` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowEnd`

The result is the claim `FindingI6aPowerWCCDtEnd`. -/
theorem findingI6aPowerWCCDtEnd_of_powEnd (hI : FindingI6aPowerWC)
    (hC : TickFirstTheoremGACPowEnd) : FindingI6aPowerWCCDtEnd := by
  intro hQ C I f F h1 h2 h3 h4 h5 hD
  exact hI C I f F (hC hQ C h1 h2 h3 h4 h5 hD)

/-- **`TickZ2CDtEnd` follows from `TickZ2` and `TickFirstTheoremGACPowEnd`** [proved]:
`TickFirstTheoremGACPowEnd` gives the form `TickGACPowForm`, the hypothesis on `C` of `TickZ2`; the
other hypotheses are the same.

* `hI`: the claim `TickZ2` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowEnd`

The result is the claim `TickZ2CDtEnd`. -/
theorem tickZ2CDtEnd_of_powEnd (hI : TickZ2) (hC : TickFirstTheoremGACPowEnd) :
    TickZ2CDtEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI hA C I f F (hC hQ C h1 h2 h3 h4 h5 hD)

/-- **`FindingP5aExpWCCDtEnd` follows from `FindingP5aExpWC` and `TickFirstTheoremGACPowEnd`**
[proved]: `TickFirstTheoremGACPowEnd` gives the form `TickGACPowForm`, the hypothesis on `C` of
`FindingP5aExpWC`; the other hypotheses are the same.

* `hI`: the claim `FindingP5aExpWC` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowEnd`

The result is the claim `FindingP5aExpWCCDtEnd`. -/
theorem findingP5aExpWCCDtEnd_of_powEnd (hI : FindingP5aExpWC) (hC : TickFirstTheoremGACPowEnd) :
    FindingP5aExpWCCDtEnd := by
  intro hQ C I P f F h1 h2 h3 h4 h5 hD
  exact hI C I P f F (hC hQ C h1 h2 h3 h4 h5 hD)

/-- **`TickP8ZCDtEnd` follows from `TickP8Z` and `TickFirstTheoremGACPowEnd`** [proved]:
`TickFirstTheoremGACPowEnd` gives the form `TickGACPowForm`, the hypothesis on `C` of `TickP8Z`; the
other hypotheses are the same.

* `hI`: the claim `TickP8Z` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowEnd`

The result is the claim `TickP8ZCDtEnd`. -/
theorem tickP8ZCDtEnd_of_powEnd (hI : TickP8Z) (hC : TickFirstTheoremGACPowEnd) :
    TickP8ZCDtEnd := by
  intro hQ C I P Ψ h1 h2 h3 h4 h5 hD
  exact hI C I P Ψ (hC hQ C h1 h2 h3 h4 h5 hD)

/-- **`FindingI6aPowerWCCDtrEnd` follows from `FindingI6aPowerWC` and
`TickFirstTheoremGACPowRandEnd`** [proved]: `TickFirstTheoremGACPowRandEnd` gives the form
`TickGACPowForm`, the hypothesis on `C` of `FindingI6aPowerWC`; the other hypotheses are the same.

* `hI`: the claim `FindingI6aPowerWC` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowRandEnd`

The result is the claim `FindingI6aPowerWCCDtrEnd`. -/
theorem findingI6aPowerWCCDtrEnd_of_powRandEnd (hI : FindingI6aPowerWC)
    (hC : TickFirstTheoremGACPowRandEnd) : FindingI6aPowerWCCDtrEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI C I f F (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`TickZ2CDtrEnd` follows from `TickZ2` and `TickFirstTheoremGACPowRandEnd`** [proved]:
`TickFirstTheoremGACPowRandEnd` gives the form `TickGACPowForm`, the hypothesis on `C` of `TickZ2`;
the other hypotheses are the same.

* `hI`: the claim `TickZ2` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowRandEnd`

The result is the claim `TickZ2CDtrEnd`. -/
theorem tickZ2CDtrEnd_of_powRandEnd (hI : TickZ2) (hC : TickFirstTheoremGACPowRandEnd) :
    TickZ2CDtrEnd := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI hA C I f F (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`FindingP5aExpWCCDtrEnd` follows from `FindingP5aExpWC` and `TickFirstTheoremGACPowRandEnd`**
[proved]: `TickFirstTheoremGACPowRandEnd` gives the form `TickGACPowForm`, the hypothesis on `C` of
`FindingP5aExpWC`; the other hypotheses are the same.

* `hI`: the claim `FindingP5aExpWC` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowRandEnd`

The result is the claim `FindingP5aExpWCCDtrEnd`. -/
theorem findingP5aExpWCCDtrEnd_of_powRandEnd (hI : FindingP5aExpWC)
    (hC : TickFirstTheoremGACPowRandEnd) : FindingP5aExpWCCDtrEnd := by
  intro hQ hA C I P f F h1 h2 h3 h4 h5 hD
  exact hI C I P f F (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`TickP8ZCDtrEnd` follows from `TickP8Z` and `TickFirstTheoremGACPowRandEnd`** [proved]:
`TickFirstTheoremGACPowRandEnd` gives the form `TickGACPowForm`, the hypothesis on `C` of `TickP8Z`;
the other hypotheses are the same.

* `hI`: the claim `TickP8Z` (on the form of the level C)
* `hC`: the claim `TickFirstTheoremGACPowRandEnd`

The result is the claim `TickP8ZCDtrEnd`. -/
theorem tickP8ZCDtrEnd_of_powRandEnd (hI : TickP8Z) (hC : TickFirstTheoremGACPowRandEnd) :
    TickP8ZCDtrEnd := by
  intro hQ hA C I P Ψ h1 h2 h3 h4 h5 hD
  exact hI C I P Ψ (hC hQ hA C h1 h2 h3 h4 h5 hD)

/-! ### `TickFirstTheoremGACPowEnd` fails

The durations of the Tick domain are 0 and 1, so (CD-t) there gives only
`G(e^(−ω) u) = G(e^(−ω)) G(u)` for the function `G` of `LevelCEndPow.tick_capv_eq`; a
log-periodic `G` meets it.  The object `LevelCEndLP.levelCEndLogPerGAC` is `ψ ∘ levelCEndGAC 1`
with the log-periodic `ψ = selCLogPer 1` (`Trial/Power/LevelCSelection.lean`), a strictly
increasing map of the line onto itself that grows at rates between `1/2` and `3/2`.  The steps of
the object are the images under `ψ` of those of `levelCEndGAC 1`, so it inherits (C4-t) and (C5a)
with the steps read at the end of the event; (CD-t) holds with `φ d = e^(−d)`, since `ψ` commutes
with the factors `e^(−d)`. -/

namespace LevelCEndLP

open Set
open SMGadget (Mv Gl)

/-- **The derivative of `selCLogPer` away from 0**: as `selCLogPer_hasDerivAt`, at every `v ≠ 0`
(`Real.log` reads `ln |v|`).

* `ω`: the rate
* `v`: the point (implicit)
* `hv`: `v ≠ 0`

The result is `HasDerivAt (selCLogPer ω) (1 + ε sin θ + ε cos θ · (2π / ω)) v`, with
`ε = ω / (2 (ω + 2π))` and `θ = 2π ln v / ω`. -/
theorem lp_hasDerivAt (ω : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (selCLogPer ω)
      ((1 + ω / (2 * (ω + 2 * Real.pi)) * Real.sin (2 * Real.pi * Real.log v / ω)) +
        ω / (2 * (ω + 2 * Real.pi)) * Real.cos (2 * Real.pi * Real.log v / ω) *
          (2 * Real.pi / ω)) v := by
  have hlog : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv
  have hθ := (hlog.const_mul (2 * Real.pi)).div_const ω
  have hs := (hθ.sin.const_mul (ω / (2 * (ω + 2 * Real.pi)))).const_add 1
  have hf := (hasDerivAt_id v).mul hs
  refine hf.congr_deriv ?_
  simp only [id]
  field_simp

/-- **The derivative of `selCLogPer` is at most `3/2`**: `ε (1 + 2π / ω) = 1/2`.

* `ω`: the rate
* `hω`: `0 < ω`
* `v`: the point

The result is `1 + ε sin θ + ε cos θ · (2π / ω) ≤ 3/2` at `θ = 2π ln v / ω`. -/
theorem lp_deriv_le (ω : ℝ) (hω : 0 < ω) (v : ℝ) :
    (1 + ω / (2 * (ω + 2 * Real.pi)) * Real.sin (2 * Real.pi * Real.log v / ω)) +
        ω / (2 * (ω + 2 * Real.pi)) * Real.cos (2 * Real.pi * Real.log v / ω) *
          (2 * Real.pi / ω) ≤ 3 / 2 := by
  set θ := 2 * Real.pi * Real.log v / ω
  have hpi := Real.pi_pos
  have hε : 0 ≤ ω / (2 * (ω + 2 * Real.pi)) := by positivity
  have hκ : 0 ≤ 2 * Real.pi / ω := by positivity
  have hsum : ω / (2 * (ω + 2 * Real.pi)) * (1 + 2 * Real.pi / ω) = 1 / 2 := by
    field_simp
  have hs := Real.sin_le_one θ
  have hc := Real.cos_le_one θ
  have h1 : ω / (2 * (ω + 2 * Real.pi)) * Real.sin θ ≤ ω / (2 * (ω + 2 * Real.pi)) := by
    nlinarith
  have h2 : ω / (2 * (ω + 2 * Real.pi)) * Real.cos θ * (2 * Real.pi / ω) ≤
      ω / (2 * (ω + 2 * Real.pi)) * (2 * Real.pi / ω) := by
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg hε hκ)
    nlinarith
  nlinarith

/-- **`|selCLogPer ω v| ≤ 2 |v|`**: `ε ≤ 1`.

* `ω`: the rate
* `hω`: `0 < ω`
* `v`: the point

The result is `|selCLogPer ω v| ≤ 2 * |v|`. -/
theorem lp_abs_le (ω : ℝ) (hω : 0 < ω) (v : ℝ) : |selCLogPer ω v| ≤ 2 * |v| := by
  have hpi := Real.pi_pos
  have hε0 : 0 ≤ ω / (2 * (ω + 2 * Real.pi)) := by positivity
  have hε1 : ω / (2 * (ω + 2 * Real.pi)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hs1 := Real.sin_le_one (2 * Real.pi * Real.log v / ω)
  have hs2 := Real.neg_one_le_sin (2 * Real.pi * Real.log v / ω)
  unfold selCLogPer
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg v)
  rw [abs_le]
  constructor <;> nlinarith

/-- **`selCLogPer` is continuous**: at `v ≠ 0` it has a derivative, at 0 it is squeezed by
`2 |v|`.

* `ω`: the rate
* `hω`: `0 < ω`

The result is `Continuous (selCLogPer ω)`. -/
theorem lp_continuous (ω : ℝ) (hω : 0 < ω) : Continuous (selCLogPer ω) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
    rw [dist_eq_norm, selCLogPer_zero, sub_zero, Real.norm_eq_abs]
    rw [dist_eq_norm, sub_zero, Real.norm_eq_abs] at hx
    have := lp_abs_le ω hω x
    linarith
  · exact (lp_hasDerivAt ω hv).continuousAt

/-- **`selCLogPer` grows at least at the rate `1/2` and at most at the rate `3/2`**, on the whole
line: `v ↦ ψ v − v/2` and `v ↦ 3v/2 − ψ v` are monotone on `[0, ∞)` and on `(−∞, 0]` (their
derivatives are not negative inside), so on the line.

* `ω`: the rate
* `hω`: `0 < ω`
* `a`, `b`: the two points (implicit)
* `hab`: `a ≤ b`

The result is `(b − a)/2 ≤ ψ b − ψ a ≤ 3/2 (b − a)`, `ψ = selCLogPer ω`. -/
theorem lp_bounds (ω : ℝ) (hω : 0 < ω) {a b : ℝ} (hab : a ≤ b) :
    (b - a) / 2 ≤ selCLogPer ω b - selCLogPer ω a ∧
      selCLogPer ω b - selCLogPer ω a ≤ 3 / 2 * (b - a) := by
  have hc := lp_continuous ω hω
  have key : ∀ D : Set ℝ, Convex ℝ D → (∀ x ∈ interior D, x ≠ 0) →
      MonotoneOn (fun x => selCLogPer ω x - x / 2) D ∧
        MonotoneOn (fun x => 3 / 2 * x - selCLogPer ω x) D := by
    intro D hD hint
    constructor
    · refine monotoneOn_of_deriv_nonneg hD (hc.sub (continuous_id'.div_const 2)).continuousOn
        (fun x hx => ((lp_hasDerivAt ω (hint x hx)).sub
          ((hasDerivAt_id' x).div_const 2)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hd : HasDerivAt (fun x => selCLogPer ω x - x / 2) _ x :=
        (lp_hasDerivAt ω (hint x hx)).sub ((hasDerivAt_id' x).div_const 2)
      rw [hd.deriv]
      linarith [selCLogPer_deriv_ge ω hω x]
    · refine monotoneOn_of_deriv_nonneg hD ((continuous_id'.const_mul (3 / 2)).sub hc).continuousOn
        (fun x hx => (((hasDerivAt_id' x).const_mul (3 / 2)).sub
          (lp_hasDerivAt ω (hint x hx))).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hd : HasDerivAt (fun x => 3 / 2 * x - selCLogPer ω x) _ x :=
        ((hasDerivAt_id' x).const_mul (3 / 2)).sub (lp_hasDerivAt ω (hint x hx))
      rw [hd.deriv]
      linarith [lp_deriv_le ω hω x]
  have hI : ∀ x ∈ interior (Ici (0 : ℝ)), x ≠ 0 := fun x hx => by
    rw [interior_Ici] at hx
    exact hx.ne'
  have hJ : ∀ x ∈ interior (Iic (0 : ℝ)), x ≠ 0 := fun x hx => by
    rw [interior_Iic] at hx
    exact hx.ne
  obtain ⟨g1, h1⟩ := key _ (convex_Ici 0) hI
  obtain ⟨g2, h2⟩ := key _ (convex_Iic 0) hJ
  have mono : ∀ F : ℝ → ℝ, MonotoneOn F (Ici 0) → MonotoneOn F (Iic 0) → Monotone F := by
    intro F hF1 hF2 x y hxy
    rcases le_total 0 x with hx | hx
    · exact hF1 hx (hx.trans hxy) hxy
    · rcases le_total y 0 with hy | hy
      · exact hF2 hx hy hxy
      · exact (hF2 hx (le_refl (0 : ℝ)) hx).trans (hF1 (le_refl (0 : ℝ)) hy hy)
  have m1 := mono _ g1 g2 hab
  have m2 := mono _ h1 h2 hab
  simp only at m1 m2
  constructor <;> linarith

/-- **`selCLogPer` is strictly increasing** on the line.

* `ω`: the rate
* `hω`: `0 < ω`

The result is `StrictMono (selCLogPer ω)`. -/
theorem lp_strictMono (ω : ℝ) (hω : 0 < ω) : StrictMono (selCLogPer ω) := fun a b hab => by
  have := (lp_bounds ω hω hab.le).1
  linarith

/-- **`selCLogPer` is onto the line**: `ψ(−2|y|) ≤ −|y| ≤ y ≤ |y| ≤ ψ(2|y|)` and the intermediate
value theorem.

* `ω`: the rate
* `hω`: `0 < ω`

The result is `Function.Surjective (selCLogPer ω)`. -/
theorem lp_surjective (ω : ℝ) (hω : 0 < ω) : Function.Surjective (selCLogPer ω) := by
  intro y
  have hy := abs_nonneg y
  have hb : -(2 * |y|) ≤ 2 * |y| := by linarith
  have h1 := (lp_bounds ω hω (show (0 : ℝ) ≤ 2 * |y| by linarith)).1
  have h2 := (lp_bounds ω hω (show -(2 * |y|) ≤ 0 by linarith)).1
  rw [selCLogPer_zero] at h1 h2
  have hy' : y ∈ Icc (selCLogPer ω (-(2 * |y|))) (selCLogPer ω (2 * |y|)) :=
    ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hb (lp_continuous ω hω).continuousOn hy'
  exact ⟨x, hx⟩

/-- `selCLogPer 1 1 = 1`.

It has no parameters; the result is `selCLogPer 1 1 = 1`. -/
theorem lp_one : selCLogPer 1 1 = 1 := by
  simp [selCLogPer]

/-- **the inverse of `selCLogPer 1`** on the line.

* `y`: the value

The result is the point at which `selCLogPer 1` takes the value `y`. -/
noncomputable def lpInv (y : ℝ) : ℝ := Function.surjInv (lp_surjective 1 one_pos) y

/-- `selCLogPer 1 (lpInv y) = y`.

* `y`: the value

The result is `selCLogPer 1 (lpInv y) = y`. -/
theorem lp_apply_inv (y : ℝ) : selCLogPer 1 (lpInv y) = y :=
  Function.surjInv_eq _ y

/-- `lpInv (selCLogPer 1 x) = x`.

* `x`: the point

The result is `lpInv (selCLogPer 1 x) = x`. -/
theorem lp_inv_apply (x : ℝ) : lpInv (selCLogPer 1 x) = x :=
  (lp_strictMono 1 one_pos).injective (lp_apply_inv _)

/-- **`lpInv` is strictly increasing**.

It has no parameters; the result is `StrictMono lpInv`. -/
theorem lpInv_strictMono : StrictMono lpInv := fun a b hab => by
  rw [← (lp_strictMono 1 one_pos).lt_iff_lt, lp_apply_inv, lp_apply_inv]
  exact hab

/-- **The distribution function of the image of a law under `selCLogPer 1`**:
`F_(ψ ℓ)(t) = F_ℓ(ψ⁻¹ t)`.

* `ℓ`: the law, a finite measure on the values
* `t`: the threshold

The result is `cdf (Finsupp.mapDomain (selCLogPer 1) ℓ) t = cdf ℓ (lpInv t)`. -/
theorem lp_cdf_map (ℓ : Meas ℝ ℝ) (t : ℝ) :
    cdf (Finsupp.mapDomain (selCLogPer 1) ℓ) t = cdf ℓ (lpInv t) := by
  unfold cdf
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  refine Finsupp.sum_congr fun x _ => ?_
  have : selCLogPer 1 x ≤ t ↔ x ≤ lpInv t := by
    constructor
    · intro hle
      have := lpInv_strictMono.monotone hle
      rwa [lp_inv_apply] at this
    · intro hle
      have := (lp_strictMono 1 one_pos).monotone hle
      rwa [lp_apply_inv] at this
  simp only [this]

/-- **The law of `ψ ∘ v` is the image of the law of `v` under `ψ = selCLogPer 1`**.

* `α`: the points (implicit)
* `d`: the law of the points
* `v`: the values at the points

The result is `valueLaw d (ψ ∘ v) = Finsupp.mapDomain ψ (valueLaw d v)`. -/
theorem lp_valueLaw {α : Type} (d : FinDist ℝ α) (v : α → ℝ) :
    valueLaw d (fun x => selCLogPer 1 (v x)) =
      Finsupp.mapDomain (selCLogPer 1) (valueLaw d v) := by
  rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map]
  exact (Meas.map_map v (selCLogPer 1) _).symm

/-- **the log-periodic transform of `levelCEndGAC 1`**: the value `ψ(C)` with
`ψ = selCLogPer 1` and `C` that of `levelCEndGAC 1`, at every state; at a start state of an
admissible situation of the Tick domain it is `ψ(E e^(−τ))`.  It meets (C1c), (C2a), (C3-t),
(C4-t) and (C5a) with the steps read at the end of the event, and (CD-t), and has no
`TickGACPowForm`.

It has no parameters; the result is a capability object over ℝ, with the rule of
`levelCEndGAC 1`. -/
noncomputable def levelCEndLogPerGAC : GACObject ℝ where
  rule := (levelCEndGAC 1).rule
  val := fun {_ _ _ _} W H π h g x => selCLogPer 1 ((levelCEndGAC 1).val W H π h g x)

/-- **The steps of `levelCEndLogPerGAC` are the images of those of `levelCEndGAC 1`**: the law
under `ψ` and the capability under `ψ`, for the same duration.

* `d`: the duration (implicit)
* `ℓ'`: the law of the step (implicit)
* `c'`: the capability of the step (implicit)
* `hS`: a step of `levelCEndLogPerGAC` read at the end of the event

The result is a step `ℓ`, `c` of `levelCEndGAC 1` of the duration `d` with
`ℓ' = Finsupp.mapDomain ψ ℓ` and `c' = ψ c`. -/
theorem lp_step {d : ℤ} {ℓ' : Meas ℝ ℝ} {c' : ℝ}
    (hS : TickGACStepEnd levelCEndLogPerGAC d ℓ' c') :
    ∃ ℓ c, TickGACStepEnd (levelCEndGAC 1) d ℓ c ∧
      ℓ' = Finsupp.mapDomain (selCLogPer 1) ℓ ∧ c' = selCLogPer 1 c := by
  obtain ⟨σ, h, g, x, hA, hg, hs, hT, hnt, hd, hℓ, hc⟩ := hS
  exact ⟨_, _, ⟨σ, h, g, x, hA, hg, hs, hT, hnt, hd, rfl, rfl⟩,
    hℓ.symm.trans (lp_valueLaw _ _), hc.symm⟩

/-- **(C1c) on the Tick domain** for `levelCEndLogPerGAC`: from that of `levelCEndGAC 1`.

It has no parameters; the result is `AxiomC1cTick levelCEndLogPerGAC`. -/
theorem levelCEndLogPerGAC_axiomC1cTick : AxiomC1cTick levelCEndLogPerGAC := by
  intro σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL
  exact congrArg (selCLogPer 1)
    (levelCEndGAC_axiomC1cTick 1 σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL)

/-- **(C2a) on the Tick domain** for `levelCEndLogPerGAC`: `ψ c = 0` exactly at `c = 0`.

It has no parameters; the result is `AxiomC2aTick levelCEndLogPerGAC`. -/
theorem levelCEndLogPerGAC_axiomC2aTick : AxiomC2aTick levelCEndLogPerGAC := by
  intro σ h g x hA hg hs
  rw [← levelCEndGAC_axiomC2aTick zero_le_one σ h g x hA hg hs]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h0' : selCLogPer 1 (σ.capv (levelCEndGAC 1) h g x) = selCLogPer 1 0 :=
      h0.trans (selCLogPer_zero 1).symm
    exact (lp_strictMono 1 one_pos).injective h0'
  · show selCLogPer 1 (σ.capv (levelCEndGAC 1) h g x) = 0
    rw [h0, selCLogPer_zero]

/-- **(C3-t)** for `levelCEndLogPerGAC`: `ψ 1 = 1` and `ψ c < 1` for `c < 1`.

It has no parameters; the result is `AxiomC3t levelCEndLogPerGAC`. -/
theorem levelCEndLogPerGAC_axiomC3t : AxiomC3t levelCEndLogPerGAC := by
  intro σ h g x hA hg hs
  have h3 := levelCEndGAC_axiomC3t one_pos σ h g x hA hg hs
  refine ⟨fun hat => ?_, fun hn => ?_⟩
  · show selCLogPer 1 (σ.capv (levelCEndGAC 1) h g x) = 1
    rw [h3.1 hat, lp_one]
  · exact (lp_strictMono 1 one_pos (h3.2 hn)).trans_eq lp_one

/-- **(C4-t) read at the end of the event** for `levelCEndLogPerGAC`: two steps with the same
image law have the same law, as `ψ` is injective.

It has no parameters; the result is `AxiomC4tEnd levelCEndLogPerGAC`. -/
theorem levelCEndLogPerGAC_axiomC4tEnd : AxiomC4tEnd levelCEndLogPerGAC := by
  intro d ℓ' c₁' c₂' hs₁ hs₂
  obtain ⟨ℓ₁, c₁, hS₁, rfl, rfl⟩ := lp_step hs₁
  obtain ⟨ℓ₂, c₂, hS₂, hℓ, rfl⟩ := lp_step hs₂
  have := Finsupp.mapDomain_injective (lp_strictMono 1 one_pos).injective hℓ
  subst this
  rw [levelCEndGAC_axiomC4tEnd zero_le_one d ℓ₁ c₁ c₂ hS₁ hS₂]

/-- **A raise of the image laws is a raise of the laws**: the image under `ψ⁻¹` of the move of
mass from `x` to `y > x` is a move of mass from `ψ⁻¹ x` to `ψ⁻¹ y > ψ⁻¹ x`.

* `ℓ₁`, `ℓ₂`: the two laws (implicit)
* `h`: the image of `ℓ₂` under `ψ = selCLogPer 1` arises from that of `ℓ₁` by a raise

The result is `RaisesLaw ℓ₁ ℓ₂`. -/
theorem lp_raises {ℓ₁ ℓ₂ : Meas ℝ ℝ}
    (h : RaisesLaw (Finsupp.mapDomain (selCLogPer 1) ℓ₁) (Finsupp.mapDomain (selCLogPer 1) ℓ₂)) :
    RaisesLaw ℓ₁ ℓ₂ := by
  obtain ⟨μ, p, x, y, hp, hxy, h1, h2⟩ := h
  have hinv : ∀ ℓ : Meas ℝ ℝ,
      Finsupp.mapDomain lpInv (Finsupp.mapDomain (selCLogPer 1) ℓ) = ℓ := by
    intro ℓ
    rw [← Finsupp.mapDomain_comp]
    have : lpInv ∘ selCLogPer 1 = id := funext lp_inv_apply
    rw [this, Finsupp.mapDomain_id]
  refine ⟨Finsupp.mapDomain lpInv μ, p, lpInv x, lpInv y, hp, lpInv_strictMono hxy, ?_, ?_⟩
  · rw [← hinv ℓ₁, h1, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  · rw [← hinv ℓ₂, h2, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-- **Image laws within `δ` come from laws within `2δ`**, in the Lévy sense, as `ψ⁻¹` grows at
most at the rate 2 (`lp_bounds`).

* `ℓ₁`, `ℓ₂`: the two laws (implicit)
* `h₁`: the weights of `ℓ₁` are not negative
* `δ`: the tolerance (implicit)
* `hδ`: `0 ≤ δ`
* `h`: the images of `ℓ₁` and `ℓ₂` under `ψ = selCLogPer 1` are within `δ`

The result is `NearLaw (2 * δ) ℓ₁ ℓ₂`. -/
theorem lp_near {ℓ₁ ℓ₂ : Meas ℝ ℝ} (h₁ : Meas.NonNeg ℓ₁) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : NearLaw δ (Finsupp.mapDomain (selCLogPer 1) ℓ₁) (Finsupp.mapDomain (selCLogPer 1) ℓ₂)) :
    NearLaw (2 * δ) ℓ₁ ℓ₂ := by
  intro s
  have hm := levelCEnd_cdf_monotone h₁
  obtain ⟨hlo, hhi⟩ := h (selCLogPer 1 s)
  rw [lp_cdf_map, lp_cdf_map, lp_inv_apply] at hlo hhi
  have hb1 : s - 2 * δ ≤ lpInv (selCLogPer 1 s - δ) := by
    rw [← lp_inv_apply (s - 2 * δ)]
    refine lpInv_strictMono.monotone ?_
    have := (lp_bounds 1 one_pos (show s - 2 * δ ≤ s by linarith)).1
    linarith
  have hb2 : lpInv (selCLogPer 1 s + δ) ≤ s + 2 * δ := by
    rw [← lp_inv_apply (s + 2 * δ)]
    refine lpInv_strictMono.monotone ?_
    have := (lp_bounds 1 one_pos (show s ≤ s + 2 * δ by linarith)).1
    linarith
  constructor
  · linarith [hm hb1]
  · linarith [hm hb2]

/-- **(C5a) read at the end of the event, on the Tick domain** for `levelCEndLogPerGAC`: a raise
of the image laws is a raise of the laws (`lp_raises`), and `ψ` is strictly increasing; image laws
within `δ/2` come from laws within `δ` (`lp_near`), and `ψ` grows at most at the rate `3/2`.

It has no parameters; the result is `AxiomC5aTickEnd levelCEndLogPerGAC`. -/
theorem levelCEndLogPerGAC_axiomC5aTickEnd : AxiomC5aTickEnd levelCEndLogPerGAC := by
  intro d
  have h5 := levelCEndGAC_axiomC5aTickEnd zero_le_one d
  refine ⟨fun ℓ₁' ℓ₂' c₁' c₂' hs₁ hs₂ hR => ?_, fun ℓ₁' c₁' hs₁ ε hε => ?_⟩
  · obtain ⟨ℓ₁, c₁, hS₁, rfl, rfl⟩ := lp_step hs₁
    obtain ⟨ℓ₂, c₂, hS₂, rfl, rfl⟩ := lp_step hs₂
    exact lp_strictMono 1 one_pos (h5.1 ℓ₁ ℓ₂ c₁ c₂ hS₁ hS₂ (lp_raises hR))
  · obtain ⟨ℓ₁, c₁, hS₁, rfl, rfl⟩ := lp_step hs₁
    obtain ⟨δ, hδ, H⟩ := h5.2 ℓ₁ c₁ hS₁ (ε / 2) (by positivity)
    refine ⟨δ / 2, by positivity, fun ℓ₂' c₂' hs₂ hN => ?_⟩
    obtain ⟨ℓ₂, c₂, hS₂, rfl, rfl⟩ := lp_step hs₂
    have hP := (levelCEndGAC_tickStepEnd zero_le_one hS₁).2.1
    have hN' := lp_near hP.1 (by positivity) hN
    rw [show 2 * (δ / 2) = δ by ring] at hN'
    have hc := H ℓ₂ c₂ hS₂ hN'
    have key : |selCLogPer 1 c₂ - selCLogPer 1 c₁| ≤ 3 / 2 * |c₂ - c₁| := by
      rcases le_total c₁ c₂ with hle | hle
      · have hb := lp_bounds 1 one_pos hle
        rw [abs_of_nonneg (by linarith [hb.1]), abs_of_nonneg (by linarith)]
        exact hb.2
      · have hb := lp_bounds 1 one_pos hle
        rw [abs_of_nonpos (by linarith [hb.1]), abs_of_nonpos (by linarith)]
        linarith [hb.2]
    linarith

/-- **(CD-t) on the Tick domain** for `levelCEndLogPerGAC`, with `φ d = e^(−d)`: a sure wait of
duration `d` multiplies `E e^(−τ)` by `e^(−d)` (`TickSit.levelCRt_disc_sureWait`, in the reading
`nextLaw`), and `ψ(e^(−d) c) = e^(−d) ψ(c)` for `c ≥ 0` (`selCLogPer_shift`).

It has no parameters; the result is `AxiomCDtTick levelCEndLogPerGAC`. -/
theorem levelCEndLogPerGAC_axiomCDtTick : AxiomCDtTick levelCEndLogPerGAC := by
  refine ⟨fun d => expFactor 1 d, fun σ h g x₀ x d hA hg hw => ?_⟩
  obtain ⟨hs₀, hs, hT₀, -, hd, hv⟩ := hw
  show selCLogPer 1 (σ.capv (levelCEndGAC 1) h g x₀) =
    expFactor 1 d * selCLogPer 1 (σ.capv (levelCEndGAC 1) h g x)
  have hx0 : 0 ≤ σ.capv (levelCEndGAC 1) h g x := by
    rw [σ.levelCEnd_capv_hitTime 1 hA hg hs]
    exact σ.levelCRt_disc_nonneg 1 hA hg x
  rw [σ.levelCEnd_capv_hitTime 1 hA hg hs₀, σ.levelCRt_disc_sureWait 1 hA hg hT₀ hd hv,
    ← σ.levelCEnd_capv_hitTime 1 hA hg hs, selCLogPer_shift 1 one_ne_zero d hx0]

/-- **`levelCEndLogPerGAC` has no `TickGACPowForm`**: at `node () 0` of the gadget
`TickFirstGAC.one q` the form gives `ψ(q) = q^s` on `[0, 1]`; `ψ(e^(−1)) = e^(−1)` gives `s = 1`,
but `ψ(e^(−3/4)) = e^(−3/4) (1 + ε) ≠ e^(−3/4)`.

It has no parameters; the result is `¬ TickGACPowForm levelCEndLogPerGAC`. -/
theorem levelCEndLogPerGAC_not_tickGACPowForm : ¬ TickGACPowForm levelCEndLogPerGAC := by
  rintro ⟨s, a, -, -, -, H⟩
  have hq : ∀ q ∈ Icc (0 : ℝ) 1, selCLogPer 1 q = q ^ s := by
    intro q hq
    have hwf := TickFirstGAC.one_wf hq
    have e : selCLogPer 1 ((TickGadget.sit (TickFirstGAC.one q)).capv (levelCEndGAC 1)
        Mv.human Gl.main (TickGadget.St.node () 0)) = LevelCEndPow.tickDisc a
          (TickGadget.sit (TickFirstGAC.one q)) Mv.human Gl.main (TickGadget.St.node () 0) ^ s :=
      H _ _ _ _ (TickGadget.sit_adm hwf) (TickGadget.isGoal _) rfl
    have hC : (TickGadget.sit (TickFirstGAC.one q)).capv (levelCEndGAC 1) Mv.human Gl.main
        (TickGadget.St.node () 0) = q := by
      rw [TickSit.levelCEnd_capv_hitTime _ 1 (TickGadget.sit_adm hwf) (TickGadget.isGoal _) rfl,
        ← FinDist.expect_toFinsupp, TickGadget.hitTimeLaw_node, Meas.expect_add,
        levelCRt_meas_expect_single, levelCRt_meas_expect_single]
      simp [TickFirstGAC.one, expFactor]
    have hD : LevelCEndPow.tickDisc a (TickGadget.sit (TickFirstGAC.one q)) Mv.human Gl.main
        (TickGadget.St.node () 0) = q := by
      rw [LevelCEndPow.tickDisc_of_mixLaw a (TickGadget.hitTimeLaw_node _ _ () 0)]
      simp [TickFirstGAC.one]
    rw [hC, hD] at e
    exact e
  have hb : Real.exp (-1) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by norm_num)⟩
  have hψ : selCLogPer 1 (Real.exp (-1)) = Real.exp (-1) := by
    have := selCLogPer_shift 1 one_ne_zero 1 zero_le_one
    simp only [expFactor, mul_one, Int.cast_one, lp_one] at this
    exact this
  have hs1 : s = 1 := by
    have h := hψ.symm.trans (hq _ hb)
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h
    have := Real.exp_injective h
    linarith
  subst hs1
  have hq0 : Real.exp (-(3 / 4)) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by norm_num)⟩
  have e2 := hq _ hq0
  rw [Real.rpow_one] at e2
  unfold selCLogPer at e2
  rw [Real.log_exp, show 2 * Real.pi * (-(3 / 4)) / 1 = Real.pi / 2 - 2 * Real.pi by ring,
    Real.sin_sub_two_pi, Real.sin_pi_div_two, mul_one, mul_add, mul_one] at e2
  have hpi := Real.pi_pos
  have hε : 0 < 1 / (2 * (1 + 2 * Real.pi)) := by positivity
  linarith [mul_pos (Real.exp_pos (-(3 / 4))) hε]

end LevelCEndLP

/-- **`TickFirstTheoremGACPowEnd` fails**, given `QuasiArithRepLottery` [proved]: the
log-periodic `levelCEndLogPerGAC` meets (C1c), (C2a), (C3-t), (C4-t) and (C5a) with the steps
read at the end of the event, and (CD-t), and has no `TickGACPowForm`.  The durations 0 and 1 of
the Tick domain give only `G(e^(−1) u) = G(e^(−1)) G(u)`, which `G = ψ` meets.  The repair is
`TickFirstTheoremGACPowRandEnd`, with (CD-tr) in place of (CD-t) (`tickFirstTheoremGACPowRandEnd`,
proved).

* `hQ`: the classical hypothesis of the claim, `QuasiArithRepLottery`

The result is `¬ TickFirstTheoremGACPowEnd`. -/
theorem not_tickFirstTheoremGACPowEnd (hQ : QuasiArithRepLottery) :
    ¬ TickFirstTheoremGACPowEnd := fun H =>
  LevelCEndLP.levelCEndLogPerGAC_not_tickGACPowForm (H hQ _
    LevelCEndLP.levelCEndLogPerGAC_axiomC1cTick LevelCEndLP.levelCEndLogPerGAC_axiomC2aTick
    LevelCEndLP.levelCEndLogPerGAC_axiomC3t LevelCEndLP.levelCEndLogPerGAC_axiomC4tEnd
    LevelCEndLP.levelCEndLogPerGAC_axiomC5aTickEnd LevelCEndLP.levelCEndLogPerGAC_axiomCDtTick)

/-! ### The restated claims of the levels I and P from the claims on the forms alone (wave 11)

With `SMFirstTheoremGACPowEnd`, `SMFirstTheoremGACIdEnd` and `TickFirstTheoremGACPowRandEnd`
proved, fourteen of the relations above need only the claim on the form.  The four claims with
(CD-t) on the Tick domain (`FindingI6aPowerWCCDtEnd`, `TickZ2CDtEnd`, `FindingP5aExpWCCDtEnd`,
`TickP8ZCDtEnd`) need `TickFirstTheoremGACPowEnd`, which fails given `QuasiArithRepLottery`
(`not_tickFirstTheoremGACPowEnd`); they stay open. -/

/-- **`FindingI6aPowerSMCDtEnd` follows from `FindingI6aPowerSM` alone** [proved]:
`findingI6aPowerSMCDtEnd_of_powEnd` with `SMFirstTheoremGACPowEnd` (`smFirstTheoremGACPowEnd`).

* `hI`: the claim `FindingI6aPowerSM` (on the form of the level C)

The result is the claim `FindingI6aPowerSMCDtEnd`. -/
theorem findingI6aPowerSMCDtEnd_of_form (hI : FindingI6aPowerSM) : FindingI6aPowerSMCDtEnd :=
  findingI6aPowerSMCDtEnd_of_powEnd hI smFirstTheoremGACPowEnd

/-- **`FindingI6dPowerSMCDtEnd` follows from `FindingI6dPowerSM` alone** [proved]:
`findingI6dPowerSMCDtEnd_of_powEnd` with `SMFirstTheoremGACPowEnd` (`smFirstTheoremGACPowEnd`).

* `hI`: the claim `FindingI6dPowerSM` (on the form of the level C)

The result is the claim `FindingI6dPowerSMCDtEnd`. -/
theorem findingI6dPowerSMCDtEnd_of_form (hI : FindingI6dPowerSM) : FindingI6dPowerSMCDtEnd :=
  findingI6dPowerSMCDtEnd_of_powEnd hI smFirstTheoremGACPowEnd

/-- **`SMZ2CDtEnd` follows from `SMZ2` alone** [proved]: `smZ2CDtEnd_of_powEnd` with
`SMFirstTheoremGACPowEnd` (`smFirstTheoremGACPowEnd`).

* `hI`: the claim `SMZ2` (on the form of the level C)

The result is the claim `SMZ2CDtEnd`. -/
theorem smZ2CDtEnd_of_form (hI : SMZ2) : SMZ2CDtEnd :=
  smZ2CDtEnd_of_powEnd hI smFirstTheoremGACPowEnd

/-- **`FindingP5aExpSMCDtEnd` follows from `FindingP5aExpSM` alone** [proved]:
`findingP5aExpSMCDtEnd_of_powEnd` with `SMFirstTheoremGACPowEnd` (`smFirstTheoremGACPowEnd`).

* `hI`: the claim `FindingP5aExpSM` (on the form of the level C)

The result is the claim `FindingP5aExpSMCDtEnd`. -/
theorem findingP5aExpSMCDtEnd_of_form (hI : FindingP5aExpSM) : FindingP5aExpSMCDtEnd :=
  findingP5aExpSMCDtEnd_of_powEnd hI smFirstTheoremGACPowEnd

/-- **`SMP8ZCDtEnd` follows from `SMP8Z` alone** [proved]: `smP8ZCDtEnd_of_powEnd` with
`SMFirstTheoremGACPowEnd` (`smFirstTheoremGACPowEnd`).

* `hI`: the claim `SMP8Z` (on the form of the level C)

The result is the claim `SMP8ZCDtEnd`. -/
theorem smP8ZCDtEnd_of_form (hI : SMP8Z) : SMP8ZCDtEnd :=
  smP8ZCDtEnd_of_powEnd hI smFirstTheoremGACPowEnd

/-- **`FindingI6aPowerSMCFtEnd` follows from `FindingI6aPowerSM` alone** [proved]:
`findingI6aPowerSMCFtEnd_of_idEnd` with `SMFirstTheoremGACIdEnd` (`smFirstTheoremGACIdEnd`).

* `hI`: the claim `FindingI6aPowerSM` (on the form of the level C)

The result is the claim `FindingI6aPowerSMCFtEnd`. -/
theorem findingI6aPowerSMCFtEnd_of_form (hI : FindingI6aPowerSM) : FindingI6aPowerSMCFtEnd :=
  findingI6aPowerSMCFtEnd_of_idEnd hI smFirstTheoremGACIdEnd

/-- **`FindingI6dPowerSMCFtEnd` follows from `FindingI6dPowerSM` alone** [proved]:
`findingI6dPowerSMCFtEnd_of_idEnd` with `SMFirstTheoremGACIdEnd` (`smFirstTheoremGACIdEnd`).

* `hI`: the claim `FindingI6dPowerSM` (on the form of the level C)

The result is the claim `FindingI6dPowerSMCFtEnd`. -/
theorem findingI6dPowerSMCFtEnd_of_form (hI : FindingI6dPowerSM) : FindingI6dPowerSMCFtEnd :=
  findingI6dPowerSMCFtEnd_of_idEnd hI smFirstTheoremGACIdEnd

/-- **`SMZ2CFtEnd` follows from `SMZ2` alone** [proved]: `smZ2CFtEnd_of_idEnd` with
`SMFirstTheoremGACIdEnd` (`smFirstTheoremGACIdEnd`).

* `hI`: the claim `SMZ2` (on the form of the level C)

The result is the claim `SMZ2CFtEnd`. -/
theorem smZ2CFtEnd_of_form (hI : SMZ2) : SMZ2CFtEnd :=
  smZ2CFtEnd_of_idEnd hI smFirstTheoremGACIdEnd

/-- **`FindingP5aExpSMCFtEnd` follows from `FindingP5aExpSM` alone** [proved]:
`findingP5aExpSMCFtEnd_of_idEnd` with `SMFirstTheoremGACIdEnd` (`smFirstTheoremGACIdEnd`).

* `hI`: the claim `FindingP5aExpSM` (on the form of the level C)

The result is the claim `FindingP5aExpSMCFtEnd`. -/
theorem findingP5aExpSMCFtEnd_of_form (hI : FindingP5aExpSM) : FindingP5aExpSMCFtEnd :=
  findingP5aExpSMCFtEnd_of_idEnd hI smFirstTheoremGACIdEnd

/-- **`SMP8ZCFtEnd` follows from `SMP8Z` alone** [proved]: `smP8ZCFtEnd_of_idEnd` with
`SMFirstTheoremGACIdEnd` (`smFirstTheoremGACIdEnd`).

* `hI`: the claim `SMP8Z` (on the form of the level C)

The result is the claim `SMP8ZCFtEnd`. -/
theorem smP8ZCFtEnd_of_form (hI : SMP8Z) : SMP8ZCFtEnd :=
  smP8ZCFtEnd_of_idEnd hI smFirstTheoremGACIdEnd

/-- **`FindingI6aPowerWCCDtrEnd` follows from `FindingI6aPowerWC` alone** [proved]:
`findingI6aPowerWCCDtrEnd_of_powRandEnd` with `TickFirstTheoremGACPowRandEnd`
(`tickFirstTheoremGACPowRandEnd`).

* `hI`: the claim `FindingI6aPowerWC` (on the form of the level C)

The result is the claim `FindingI6aPowerWCCDtrEnd`. -/
theorem findingI6aPowerWCCDtrEnd_of_form (hI : FindingI6aPowerWC) : FindingI6aPowerWCCDtrEnd :=
  findingI6aPowerWCCDtrEnd_of_powRandEnd hI tickFirstTheoremGACPowRandEnd

/-- **`TickZ2CDtrEnd` follows from `TickZ2` alone** [proved]: `tickZ2CDtrEnd_of_powRandEnd` with
`TickFirstTheoremGACPowRandEnd` (`tickFirstTheoremGACPowRandEnd`).

* `hI`: the claim `TickZ2` (on the form of the level C)

The result is the claim `TickZ2CDtrEnd`. -/
theorem tickZ2CDtrEnd_of_form (hI : TickZ2) : TickZ2CDtrEnd :=
  tickZ2CDtrEnd_of_powRandEnd hI tickFirstTheoremGACPowRandEnd

/-- **`FindingP5aExpWCCDtrEnd` follows from `FindingP5aExpWC` alone** [proved]:
`findingP5aExpWCCDtrEnd_of_powRandEnd` with `TickFirstTheoremGACPowRandEnd`
(`tickFirstTheoremGACPowRandEnd`).

* `hI`: the claim `FindingP5aExpWC` (on the form of the level C)

The result is the claim `FindingP5aExpWCCDtrEnd`. -/
theorem findingP5aExpWCCDtrEnd_of_form (hI : FindingP5aExpWC) : FindingP5aExpWCCDtrEnd :=
  findingP5aExpWCCDtrEnd_of_powRandEnd hI tickFirstTheoremGACPowRandEnd

/-- **`TickP8ZCDtrEnd` follows from `TickP8Z` alone** [proved]: `tickP8ZCDtrEnd_of_powRandEnd` with
`TickFirstTheoremGACPowRandEnd` (`tickFirstTheoremGACPowRandEnd`).

* `hI`: the claim `TickP8Z` (on the form of the level C)

The result is the claim `TickP8ZCDtrEnd`. -/
theorem tickP8ZCDtrEnd_of_form (hI : TickP8Z) : TickP8ZCDtrEnd :=
  tickP8ZCDtrEnd_of_powRandEnd hI tickFirstTheoremGACPowRandEnd

end SafeAgents
