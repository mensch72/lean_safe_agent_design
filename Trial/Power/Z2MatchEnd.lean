import Trial.Power.LevelCEnd
import Trial.Power.Z2MatchProof

/-!
# Trial: Individual and present power from axioms, composed only where capabilities multiply

The eight claims of `Trial/Power/LevelCEnd.lean` that use (I7-Z) or (P8-Z) hold only emptily: no
individual power meets their hypotheses (`Trial/Power/Z2EmptyEnd.lean`).  This file states them with
the variants (I7-Zm) (`AxiomI7ZMatch`, `AxiomI7ZSMMatch`) and (P8-Zm) (`AxiomP8ZMatch`,
`AxiomP8ZSMMatch`) of `Trial/Power/Z2Match.lean`, which ask the equations only at the pairs of
components that meet the conditions `ParMatchAt` (wave 12, second round of task S3TI).

What changes against the claims with the suffix `End`:

* (I7-Zm) and (P8-Zm) in place of (I7-Z) and (P8-Z), in all eight;
* in the four claims on formula (2), named `…Z2…`, the inner function is not negative on `[0, 1]`;
  without this condition the claims on the form of the level C fail (`not_tickZ2Match`,
  `not_smZ2Match`);
* in the two claims on formula (2) on the SemiMarkov domain, the conclusion is on the timed part
  (`SMLeak.SMIPAtTimed`), as in `SMZ2MatchNonneg`.

The verdicts:

* **Proved** here, from the claims on the form of the level C and the first theorems of the level C:
  `smZ2CDtEndMatch`, `smP8ZCDtEndMatch`, `smZ2CFtEndMatch`, `smP8ZCFtEndMatch`,
  `tickZ2CDtrEndMatch`, `tickP8ZCDtrEndMatch`.  Their hypotheses hold together
  (`Trial/Power/Z2MatchEndModel.lean`).
* `TickP8ZCDtEndMatch`, with (CD-t) on the Tick domain: **proved** in
  `Trial/Power/Z2MatchEndMean.lean` (`tickP8ZCDtEndMatch`), without the power form.
* `TickZ2CDtEndMatch`, with (CD-t) on the Tick domain: **false**, in
  `Trial/Power/Z2MatchEndNot.lean` (`not_tickZ2CDtEndMatch`).  What holds in its place, formula (2)
  for a changed capability, is in `Trial/Power/Z2MatchEndRescale.lean`
  (`exists_rescaled_paperForm`).
-/

namespace SafeAgents

/-! ### The claims on the SemiMarkov domain -/

/-- **`SMZ2CDtEnd` with (I7-Zm) and a sign condition**, as a claim: (I7-Zm) in place of (I7-Z), an
inner function `f ≥ 0` on `[0, 1]`, and the conclusion on the timed part.  Status: [proved]
(`smZ2CDtEndMatch`), and not empty (`endMatch_smZ2_hypotheses`).

The claim has no parameters; its hypotheses are the named hypotheses Q1 (`QuasiArithRepLottery`)
and Q3 (`AdditiveOuter`) and, for every `C`, `I`, `f`, `F` over ℝ, the axioms (C1c), (C2a), (C3-t),
(C4-t), (C5a) (the last two on the steps read at the end of the event) and (CD-t) for `C`, the sum
form of `I` with `f` and `F`, the sign condition, the sum form at the pairs, (I7-Zm) and (I5a).  Its
conclusion is formula (2) with `λ > 0` and `ζ > 1` for every pair `(m, v)` of capabilities and power
realised on the timed part. -/
def SMZ2CDtEndMatch : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPSumForm C I f F → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → SMIPSumFormPar C I f F →
    AxiomI7ZSMMatch I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMLeak.SMIPAtTimed C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`SMP8ZCDtEnd` with (I7-Zm) and (P8-Zm)**, as a claim: the variants in place of (I7-Z) and
(P8-Z), and nothing else changed.  Status: [proved] (`smP8ZCDtEndMatch`), and not empty
(`endMatch_smP8Z_hypotheses`).

The claim has no parameters; its hypotheses are the named hypotheses Q1 and Q3 and, for every `C`,
`I`, `P` and `Ψ : ℝ → ℝ`: the axioms (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-t) for `C`, formula
(2) for `I`, `P(x) = Ψ(I_h(x))` at every start state `x` of every admissible situation with unit
weights and the single counted human `h` and at the pairs of the race products, (I7-Zm), (P8-Zm) and
`Ψ` continuous.  Its conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def SMP8ZCDtEndMatch : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSMMatch I → AxiomP8ZSMMatch P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`SMZ2CFtEnd` with (I7-Zm) and a sign condition**, as a claim: as `SMZ2CDtEndMatch`, with
(CF-t) in place of (CD-t).  Status: [proved] (`smZ2CFtEndMatch`), and not empty
(`endMatch_smZ2_hypotheses`).

The claim has no parameters; its hypotheses are those of `SMZ2CDtEndMatch` with (CF-t) in place of
(CD-t).  Its conclusion is formula (2) with `λ > 0` and `ζ > 1` for every pair `(m, v)` of
capabilities and power realised on the timed part. -/
def SMZ2CFtEndMatch : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPSumForm C I f F → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → SMIPSumFormPar C I f F →
    AxiomI7ZSMMatch I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMLeak.SMIPAtTimed C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`SMP8ZCFtEnd` with (I7-Zm) and (P8-Zm)**, as a claim: as `SMP8ZCDtEndMatch`, with (CF-t) in
place of (CD-t).  Status: [proved] (`smP8ZCFtEndMatch`), and not empty
(`endMatch_smP8Z_hypotheses`).

The claim has no parameters; its hypotheses are those of `SMP8ZCDtEndMatch` with (CF-t) in place of
(CD-t).  Its conclusion: there is `μ` with `P(x) = μ I_h(x)` at every start state of every
admissible situation with unit weights and the single counted human `h`. -/
def SMP8ZCFtEndMatch : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSMMatch I → AxiomP8ZSMMatch P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-! ### The claims on the Tick domain -/

/-- **`TickZ2CDtrEnd` with (I7-Zm) and a sign condition**, as a claim: (I7-Zm) in place of (I7-Z)
and an inner function `f ≥ 0` on `[0, 1]`.  Status: [proved] (`tickZ2CDtrEndMatch`), and not empty
(`endMatch_tickZ2_hypotheses`).

The claim has no parameters; its hypotheses are the named hypotheses Q1 and Q3 and, for every `C`,
`I`, `f`, `F` over ℝ, the axioms (C1c), (C2a), (C3-t), (C4-t), (C5a) (the last two on the steps read
at the end of the event) and (CD-tr) for `C`, the sum form of `I` with `f` and `F`, the sign
condition, the sum form at the pairs, (I7-Zm) and (I5a).  Its conclusion is formula (2) with `λ > 0`
and `ζ > 1` for every realised pair `(m, v)` of capabilities and power. -/
def TickZ2CDtrEndMatch : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtrTick C →
    TickIPSumForm C I f F → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → TickIPSumFormPar C I f F →
    AxiomI7ZMatch I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`TickP8ZCDtrEnd` with (I7-Zm) and (P8-Zm)**, as a claim: the variants in place of (I7-Z) and
(P8-Z), and nothing else changed.  Status: [proved] (`tickP8ZCDtrEndMatch`), and not empty
(`endMatch_tickP8Z_hypotheses`).

The claim has no parameters; its hypotheses are the named hypotheses Q1 and Q3 and, for every `C`,
`I`, `P` and `Ψ : ℝ → ℝ`: the axioms (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-tr) for `C`,
formula (2) for `I`, `P(x) = Ψ(I_h(x))` at every start state `x` of every admissible situation with
the single counted human `h` and at the pairs of the race products, (I7-Zm), (P8-Zm) and `Ψ`
continuous.  Its conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def TickP8ZCDtrEndMatch : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtrTick C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7ZMatch I → AxiomP8ZMatch P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`TickZ2CDtEnd` with (I7-Zm) and a sign condition**, as a claim: as `TickZ2CDtrEndMatch`, with
(CD-t) in place of (CD-tr).  Status: [false] (`not_tickZ2CDtEndMatch`): (CD-t) does not give the
power form of `C` on the Tick domain, and the conclusion holds only if `C` has it.  What does hold
under these hypotheses is formula (2) for a changed capability (`exists_rescaled_paperForm`,
`Trial/Power/Z2MatchEndRescale.lean`).

The claim has no parameters; its hypotheses are those of `TickZ2CDtrEndMatch` with (CD-t) in place
of (CD-tr).  Its conclusion is formula (2) with `λ > 0` and `ζ > 1` for every realised pair `(m, v)`
of capabilities and power. -/
def TickZ2CDtEndMatch : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPSumForm C I f F → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → TickIPSumFormPar C I f F →
    AxiomI7ZMatch I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`TickP8ZCDtEnd` with (I7-Zm) and (P8-Zm)**, as a claim: as `TickP8ZCDtrEndMatch`, with (CD-t)
in place of (CD-tr) and without Q3.  Status: [proved] (`tickP8ZCDtEndMatch`), and not empty
(`endMatch_tickP8Z_hypotheses`).

The claim has no parameters; its hypotheses are those of `TickP8ZCDtrEndMatch` with (CD-t) in place
of (CD-tr), and of the named hypotheses only Q1.  Its conclusion: there is `μ` with
`P(x) = μ I_h(x)` at every start state of every admissible situation with the single counted human
`h`. -/
def TickP8ZCDtEndMatch : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7ZMatch I → AxiomP8ZMatch P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-! ### The proofs of the six claims with the power form -/

/-- **`SMZ2CDtEndMatch` holds** [proved]: the first theorem with (CD-t) (`smFirstTheoremGACPowEnd`)
gives the power form of `C`, then `smZ2MatchNonneg`.

It has no parameters; the result is the claim `SMZ2CDtEndMatch`. -/
theorem smZ2CDtEndMatch : SMZ2CDtEndMatch := fun hQ hA C I f F h1 h2 h3 h4 h5 hD =>
  smZ2MatchNonneg hA C I f F (smFirstTheoremGACPowEnd hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`SMP8ZCDtEndMatch` holds** [proved]: the first theorem with (CD-t)
(`smFirstTheoremGACPowEnd`) gives the power form of `C`, then `smP8ZMatch`.

It has no parameters; the result is the claim `SMP8ZCDtEndMatch`. -/
theorem smP8ZCDtEndMatch : SMP8ZCDtEndMatch := fun hQ hA C I P Ψ h1 h2 h3 h4 h5 hD =>
  smP8ZMatch C I P Ψ (smFirstTheoremGACPowEnd hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`SMZ2CFtEndMatch` holds** [proved]: the first theorem with (CF-t) (`smFirstTheoremGACIdEnd`)
gives the form with `f = id`, which is the power form with the exponent 1
(`smGACPowForm_of_smGACIdForm`), then `smZ2MatchNonneg`.

It has no parameters; the result is the claim `SMZ2CFtEndMatch`. -/
theorem smZ2CFtEndMatch : SMZ2CFtEndMatch := fun hQ hA C I f F h1 h2 h3 h4 h5 hF =>
  smZ2MatchNonneg hA C I f F
    (smGACPowForm_of_smGACIdForm (smFirstTheoremGACIdEnd hQ hA C h1 h2 h3 h4 h5 hF))

/-- **`SMP8ZCFtEndMatch` holds** [proved]: the first theorem with (CF-t) (`smFirstTheoremGACIdEnd`)
gives the form with `f = id`, which is the power form with the exponent 1
(`smGACPowForm_of_smGACIdForm`), then `smP8ZMatch`.

It has no parameters; the result is the claim `SMP8ZCFtEndMatch`. -/
theorem smP8ZCFtEndMatch : SMP8ZCFtEndMatch := fun hQ hA C I P Ψ h1 h2 h3 h4 h5 hF =>
  smP8ZMatch C I P Ψ
    (smGACPowForm_of_smGACIdForm (smFirstTheoremGACIdEnd hQ hA C h1 h2 h3 h4 h5 hF))

/-- **`TickZ2CDtrEndMatch` holds** [proved]: the first theorem with (CD-tr)
(`tickFirstTheoremGACPowRandEnd`) gives the power form of `C`, then `tickZ2MatchNonneg`.

It has no parameters; the result is the claim `TickZ2CDtrEndMatch`. -/
theorem tickZ2CDtrEndMatch : TickZ2CDtrEndMatch := fun hQ hA C I f F h1 h2 h3 h4 h5 hD =>
  tickZ2MatchNonneg hA C I f F (tickFirstTheoremGACPowRandEnd hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`TickP8ZCDtrEndMatch` holds** [proved]: the first theorem with (CD-tr)
(`tickFirstTheoremGACPowRandEnd`) gives the power form of `C`, then `tickP8ZMatch`.

It has no parameters; the result is the claim `TickP8ZCDtrEndMatch`. -/
theorem tickP8ZCDtrEndMatch : TickP8ZCDtrEndMatch := fun hQ hA C I P Ψ h1 h2 h3 h4 h5 hD =>
  tickP8ZMatch C I P Ψ (tickFirstTheoremGACPowRandEnd hQ hA C h1 h2 h3 h4 h5 hD)

end SafeAgents
