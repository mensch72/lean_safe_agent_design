import SafeAgents.Power.Axioms.SMInstForms

/-!
# Trial: the open claims of the level T under the instant reading (wave 11)

`notes/phase-a-g-semimarkov.md`, Section 3.6 (step Y11). The claims here are open; the proved
and the disproved ones of the same step are in the library, in
`SafeAgents/Power/Axioms/SMInstPath.lean` (`SMInstPathStepClaim`, false;
`SMInstPathStepExposed`, proved) and `SafeAgents/Power/Axioms/SMInstForms.lean`
(`SMFirstTheoremTStepEnd`, `SMFirstTheoremTStepZero`, proved).

* `SMInstPathStepEndClaim`, the instant path of a play with the state constant between events
  and P at its end state, is equivalent to `SMSplitExposure`, the exposure of every age of every
  play by some split (`smInstPathStepEndClaim_iff`, proved); both open, since the library
  constructs no splits of waits.
* `SMFirstTheoremTStep`, the first theorem of the level T on step plays with the end weight
  `1/(1 − γ)`, open; it holds when every step play has the duration 0
  (`SMFirstTheoremTStepZero`).
* `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd`, the first theorems under the instant
  reading with the end weights `1/(1 − γ)` and 1, open: the library realises instant paths only
  on plays of the duration 0 (`TimedSit.instPath_of_dur_zero`).
-/

namespace SafeAgents

open Set

/-- **the claim with P at the end state** (the first repair of `SMInstPathStepClaim`): as it,
with `P` at the end state of the play equal to `y`. **Status**: [open], equivalent to
`SMSplitExposure` (`smInstPathStepEndClaim_iff`).

The claim has no parameters; the result is that proposition. -/
def SMInstPathStepEndClaim : Prop :=
  ∀ (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (qs : List (ℝ × ℝ)) (y : ℝ), σ.Adm → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    σ.StepConstant P x hist → σ.ppv P (EventGameForm.endState x hist) = y →
    InstPath P σ x hist (stepPath qs y)

/-- **every age of every play of an admissible situation is exposed by some split**.
**Status**: [open]: it needs a construction of the splits of the waits of every admissible
timed situation, which the library does not have.

The claim has no parameters; the result is that proposition. -/
def SMSplitExposure : Prop :=
  ∀ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm → σ.IsPlay x hist →
    σ.StepExposed x hist

/-- **`SMInstPathStepEndClaim` is the exposure of every age**: with the aggregate 0 the
constancy and the end state hold on every play, so the claim gives the instant path and with it
the exposure (`TimedSit.instPath_stepPath_iff`); conversely the exposure, the constancy and the
end state give the instant path.

It has no parameters; the result is `SMInstPathStepEndClaim ↔ SMSplitExposure`. -/
theorem smInstPathStepEndClaim_iff : SMInstPathStepEndClaim ↔ SMSplitExposure := by
  constructor
  · intro h σ x hist hA hp
    have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst :=
      rfl
    obtain ⟨a₀, w₀, ha₀, -⟩ := σ.time_endState hA.2 x hist hp.2.1
    obtain ⟨qs, hq⟩ := eventPairs_append_singleton (σ.ppv zeroPP) σ.t a₀ w₀
    rw [← ha₀] at hq
    have hC : σ.StepConstant zeroPP x hist := by
      intro u p₀ hu _ hv
      obtain ⟨σ', ι, new, hist', a, b, y, -, -, -, -, -, -, -, -, rfl⟩ := hv
      obtain ⟨a', b', w, hd, hw, hb⟩ := exists_last_decomp (fun z => σ.t z - σ.t x ≤ u)
        (σ.W.startSeq x hist) ⟨x, by rw [hl]; exact List.mem_cons_self, by simpa using hu⟩
      exact ⟨a', b', w, hd, hw, fun z hz => not_le.1 (hb z hz), rfl⟩
    exact ((σ.instPath_stepPath_iff zeroPP hA x hist hp qs 0 hq).1
      (h zeroPP σ x hist qs 0 hA hp hq hC rfl)).1
  · intro h P σ x hist qs y hA hp he hC hP
    exact (σ.instPath_stepPath_iff P hA x hist hp qs y he).2 ⟨h σ x hist hA hp, hC, hP⟩

/-- **The first theorem of the level T on step plays, end weight `1/(1 − γ)`** (ruling 112).
**Status**: [open]. It holds if every step play has the duration 0
(`SMFirstTheoremTStepZero`), and with the parameters of the form with the end weight 1 only then
(`smTPStepSum_iff`); a step play of a positive duration needs splits that expose every age
before its end (`SMSplitExposure`), which the library does not construct.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses are those of
`SMFirstTheoremTEv`.

The result is that proposition: under them, `T` has `SMTPSecondFormStep` or
`SMTPThirdFormStep`, and `SMTPThirdFormStep` if (T4a) per event holds as well. -/
def SMFirstTheoremTStep : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T →
    (SMTPSecondFormStep P T ∨ SMTPThirdFormStep P T) ∧ (AxiomT4aEv P T → SMTPThirdFormStep P T)

/-- **The first theorem of the level T under the instant reading, end weight `1/(1 − γ)`**
(`notes/phase-a-g-semimarkov.md`, Section 3.6; ruling 112). **Status**: [open]. The library
realises instant paths only on plays of the duration 0 (`TimedSit.instPath_of_dur_zero`); a play
of a positive duration has one only through splits that expose every age before its end
(`SMSplitExposure`), so the instant readings of (T1) to (T7) are not known to constrain T on
other paths, and the proof of `SMFirstTheoremTEv` does not transfer.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses on `C`, `I` and `P` are
those of `SMFirstTheoremTEv`, and on `T` the instant readings `AxiomT1Inst`, `AxiomT2Inst`,
`AxiomT3Inst`, `AxiomT5Inst`, `AxiomT6Inst`, `AxiomT7Inst` and the composition (T8-S).

The result is that proposition: under them, `T` has `SMTPSecondFormInst` or
`SMTPThirdFormInst`, and `SMTPThirdFormInst` if `AxiomT4aInst` holds as well. -/
def SMFirstTheoremTInst : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1Inst P T → AxiomT2Inst P T → AxiomT3Inst P T → AxiomT5Inst P T → AxiomT6Inst P T →
    AxiomT7Inst P T → AxiomT8SEv T →
    (SMTPSecondFormInst P T ∨ SMTPThirdFormInst P T) ∧
      (AxiomT4aInst P T → SMTPThirdFormInst P T)

/-- **The first theorem of the level T under the instant reading, end weight 1** (the variant
of `SMFirstTheoremTInst` with `instEndSum`). **Status**: [open], for the reason of
`SMFirstTheoremTInst`.

The claim has no parameters. Inside it, the hypotheses are those of `SMFirstTheoremTInst`.

The result is that proposition: under them, `T` has `SMTPSecondFormInstEnd` or
`SMTPThirdFormInstEnd`, and `SMTPThirdFormInstEnd` if `AxiomT4aInst` holds as well. -/
def SMFirstTheoremTInstEnd : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1Inst P T → AxiomT2Inst P T → AxiomT3Inst P T → AxiomT5Inst P T → AxiomT6Inst P T →
    AxiomT7Inst P T → AxiomT8SEv T →
    (SMTPSecondFormInstEnd P T ∨ SMTPThirdFormInstEnd P T) ∧
      (AxiomT4aInst P T → SMTPThirdFormInstEnd P T)

end SafeAgents
