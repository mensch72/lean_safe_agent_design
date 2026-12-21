import SafeAgents.Power.Axioms.LevelCSelectionForms

/-!
# Claims with the next start state read at the end of the event

The proved level-C claims, the settled I6 claims, and their supporting form conversion are moved
verbatim from `Trial/Power/LevelCEnd.lean`, with status comments made current. The other, still
open claims remain in that trial file.
-/

namespace SafeAgents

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

/-- **`FindingI6aPowerSMCDt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerSMCDt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes. Status [open]: it
follows from `FindingI6aPowerSM` alone (`findingI6aPowerSMCDtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACPowEnd` is proved. It follows from `FindingI6aPowerSM` and
`SMFirstTheoremGACPowEnd` (`findingI6aPowerSMCDtEnd_of_powEnd`, proved). **Status (wave 11)**: false
under Q1 for lotteries and Q3 if the scaled profiles of `levelCEndGAC 1` are realised
(`not_findingI6aPowerSMCDtEnd_of`, `Trial/Power/I6Verdicts.lean`; that premise [by hand]): the sum
form does not ask `f` increasing; the repair is `FindingI6aPowerSMCDtEndMono` [proved].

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
sum form does not ask `f` increasing; the repair is `FindingI6dPowerSMCDtEndMono` [proved].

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

/-- **`FindingI6aPowerSMCFt` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerSMCFt` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes. Status [open]: it
follows from `FindingI6aPowerSM` alone (`findingI6aPowerSMCFtEnd_of_form`, proved, wave 11), since
`SMFirstTheoremGACIdEnd` is proved. It follows from `FindingI6aPowerSM` and `SMFirstTheoremGACIdEnd`
(`findingI6aPowerSMCFtEnd_of_idEnd`, proved): `SMGACIdForm` is `SMGACPowForm` with `s = 1`. **Status
(wave 11)**: false under Q1 for lotteries and Q3 if the scaled profiles of `levelCEndGAC 1` are
realised (`not_findingI6aPowerSMCFtEnd_of`, `Trial/Power/I6Verdicts.lean`; that premise [by hand]):
the sum form does not ask `f` increasing; the repair is `FindingI6aPowerSMCFtEndMono` [proved].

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
`FindingI6dPowerSMCFtEndMono` [proved].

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

/-- **`FindingI6aPowerWCCDtr` with the steps read at the end of the event** (wave 9): the claim
`FindingI6aPowerWCCDtr` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes. Status [open]:
it follows from `FindingI6aPowerWC` alone (`findingI6aPowerWCCDtrEnd_of_form`, proved, wave 11),
since `TickFirstTheoremGACPowRandEnd` is proved. It follows from `FindingI6aPowerWC` and
`TickFirstTheoremGACPowRandEnd` (`findingI6aPowerWCCDtrEnd_of_powRandEnd`, proved). **Status (wave
11)**: false under Q1 for lotteries and Q3 if the scaled profiles of `levelCEndGAC 1` are realised
(`not_findingI6aPowerWCCDtrEnd_of`, `Trial/Power/I6Verdicts.lean`; that premise [by hand]): the sum
form does not ask `f` increasing; the repair is `FindingI6aPowerWCCDtrEndMono` [proved].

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

/-- **the form with `f = id` is the power form with `s = 1`**, on the timed part: `SMGACIdForm`
gives `SMGACPowForm` with the exponent 1 [proved].

* `C`: the capability object over ℝ (implicit)
* `hC`: `C` has the form `SMGACIdForm`

The result is `SMGACPowForm C`. -/
theorem smGACPowForm_of_smGACIdForm {C : GACObject ℝ} (hC : SMGACIdForm C) : SMGACPowForm C := by
  obtain ⟨a, ha0, ha1, h⟩ := hC
  exact ⟨1, a, one_pos, ha0, ha1, fun σ h' g x hA hG hs => by
    rw [Real.rpow_one]; exact h σ h' g x hA hG hs⟩

end SafeAgents
