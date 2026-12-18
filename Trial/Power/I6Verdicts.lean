import Trial.Power.LevelCEnd
import SafeAgents.Power.Axioms.SMFirstIPTick
import SafeAgents.Power.Axioms.SMScaledReal
import SafeAgents.Power.Axioms.TickScaledReal
import SafeAgents.Power.Axioms.SMPowMono
import SafeAgents.Power.Axioms.TickPowMono

/-!
# Trial: the restated claims (I6a) and (I6d) with the power form, and the zero power (wave 11)

The sum form (A-I) on the SemiMarkov domain (`SMIPSumForm`) and on the Tick domain
(`TickIPSumForm`) asks `F` strictly increasing on the positive reals only (ruling 100) and does
not ask `f` increasing: the zero individual power `SMLeak.zeroI` has both with
`f x = −(x − x²)²` and `F z = max z 0`, and meets (I6a) and (I6d) emptily, but `f` is no power
(`SMLeak.not_power_negSq`; `Trial/Power/SMFirstIPPow.lean` for `FindingI6aPowerSM` and
`FindingI6dPowerSM`).  With `levelCEndGAC 1`, which meets the level-C hypotheses of the restated
claims, the counter-model refutes them; where a claim assumes that the scaled profiles are
realised, the disproof `…_of` takes that closure for `levelCEndGAC 1` as a hypothesis, and the
outright disproof beside it has the closure from `SMScaled.scaledRealisedSM_levelCEndGAC` and
`TickScaled.scaledRealised_levelCEndGAC` (18 December 2026).

## What is here

* `levelCEndGAC_capv_eq_selCPaperSM`, `levelCEndGAC_capv_eq_selCPaperTick` [proved]: at the start
  states, `levelCEndGAC ω` is `selCPaper ω`; so `levelCEndGAC 1` meets (CD-t), (CF-t) on the timed
  part and (CD-t), (CD-tr) on the Tick domain (`levelCEndGAC_axiomCDtSM`,
  `levelCEndGAC_axiomCFtSM`, `levelCEndGAC_axiomCDtTick`, `levelCEndGAC_axiomCDtrTick`).
* `tickGACPowForm_levelCEndGAC` [proved]: `levelCEndGAC 1` has `TickGACPowForm`, `s = 1`.
* `not_findingI6dPowerSMCDtEnd`, `not_findingI6dPowerSMCFtEnd` [proved]: false under Q1 for
  lotteries and Q3, which they assume.
* `not_findingI6aPowerSMCDtEnd_of`, `not_findingI6aPowerSMCFtEnd_of`, `not_findingI6aPowerWC_of`,
  `not_findingI6aPowerWCCDtEnd_of`, `not_findingI6aPowerWCCDtrEnd_of` [proved]: false if the scaled
  profiles of `levelCEndGAC 1` are realised.
* `not_findingI6aPowerSMCDtEnd`, `not_findingI6aPowerSMCFtEnd` [proved]: false under Q1 for
  lotteries and Q3; `not_findingI6aPowerWC` [proved]: false; `not_findingI6aPowerWCCDtEnd`
  [proved]: false under Q1 for lotteries; `not_findingI6aPowerWCCDtrEnd` [proved]: false under Q1
  for lotteries and Q3.
* The repairs with `f` strictly increasing on `[0, 1]` (ruling 112):
  `FindingI6aPowerSMCDtEndMono`, `FindingI6dPowerSMCDtEndMono`, `FindingI6aPowerSMCFtEndMono`,
  `FindingI6dPowerSMCFtEndMono` [proved] (`findingI6aPowerSMCDtEndMono` and the three beside it,
  by `SMPowMono.power_of_i6a` and `SMPowMono.power_of_i6d`, 18 December 2026);
  `FindingI6aPowerWCMono`, `FindingI6aPowerWCCDtrEndMono` [proved] (`findingI6aPowerWCMono`, by
  `TickPowMono.power_of_i6a`, and `findingI6aPowerWCCDtrEndMono` by
  `findingI6aPowerWCCDtrEndMono_of_mono`); `FindingI6aPowerWCCDtEndMono` [open].

The claims of `Trial/Power/LevelCSelection.lean` with (C4-t) and (C5a) read at the start of the
event (`FindingI6aPowerSMCDt`, `FindingI6dPowerSMCDt`, `FindingI6aPowerSMCFt`,
`FindingI6dPowerSMCFt`, `FindingI6aPowerWCCDt`, `FindingI6aPowerWCCDtr`) hold emptily there, so
the counter-model does not touch them.  `SMZ2`, `TickZ2` and their restatements assume (I5a), which
the zero power fails for `levelCEndGAC 1` (`SMScaled.not_axiomI5aSM_zeroI`,
`TickScaled.not_axiomI5aTick_zeroI`): the counter-model does not refute them.
-/

namespace SafeAgents

open SMGadget (Mv)

/-! ### `levelCEndGAC` at the start states is `selCPaper` -/

/-- **`levelCEndGAC ω` is `selCPaper ω` at the start states of the timed part**, for the goals of
the counted humans: both are `E e^{−ω τ}` there.

* `σ`: the timed situation
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (levelCEndGAC ω) h g x = σ.capv (selCPaper ω) h g x`. -/
theorem levelCEndGAC_capv_eq_selCPaperSM (σ : TimedSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (levelCEndGAC ω) h g x = σ.capv (selCPaper ω) h g x := by
  rw [σ.levelCEnd_capv_hitTime ω hA hg hx, σ.selCPaper_capv ω hA hg hx]

/-- **`levelCEndGAC ω` is `selCPaper ω` at the start states of the Tick domain**, for the goals
of the counted humans.

* `σ`: the situation of the Tick domain
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (levelCEndGAC ω) h g x = σ.capv (selCPaper ω) h g x`. -/
theorem levelCEndGAC_capv_eq_selCPaperTick (σ : TickSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (levelCEndGAC ω) h g x = σ.capv (selCPaper ω) h g x := by
  rw [σ.levelCEnd_capv_hitTime ω hA hg hx, σ.selCPaper_capv ω hA hg hx]

/-- **`levelCEndGAC 1` meets (CD-t) on the timed part** [proved], with the factors of
`selCPaper 1`: a sure wait joins two start states.

It has no parameters; the result is `AxiomCDtSM (levelCEndGAC 1)`. -/
theorem levelCEndGAC_axiomCDtSM : AxiomCDtSM (levelCEndGAC 1) := by
  obtain ⟨φ, hφ⟩ := selCPaper_axiomCDtSM 1
  refine ⟨φ, fun σ h g x₀ x d hA hg hw => ?_⟩
  rw [levelCEndGAC_capv_eq_selCPaperSM σ 1 hA hg hw.1,
    levelCEndGAC_capv_eq_selCPaperSM σ 1 hA hg hw.2.1]
  exact hφ σ h g x₀ x d hA hg hw

/-- **`levelCEndGAC 1` meets (CF-t) on the timed part** [proved], as `selCPaper 1`.

It has no parameters; the result is `AxiomCFtSM (levelCEndGAC 1)`. -/
theorem levelCEndGAC_axiomCFtSM : AxiomCFtSM (levelCEndGAC 1) := by
  intro σ h g x₀ x p hA hg hr
  rw [levelCEndGAC_capv_eq_selCPaperSM σ 1 hA hg hr.1,
    levelCEndGAC_capv_eq_selCPaperSM σ 1 hA hg hr.2.1]
  exact selCPaper_axiomCFtSM 1 σ h g x₀ x p hA hg hr

/-- **`levelCEndGAC 1` meets (CD-t) on the Tick domain** [proved], with the factors of
`selCPaper 1`.

It has no parameters; the result is `AxiomCDtTick (levelCEndGAC 1)`. -/
theorem levelCEndGAC_axiomCDtTick : AxiomCDtTick (levelCEndGAC 1) := by
  obtain ⟨φ, hφ⟩ := selCPaper_axiomCDtTick 1
  refine ⟨φ, fun σ h g x₀ x d hA hg hw => ?_⟩
  rw [levelCEndGAC_capv_eq_selCPaperTick σ 1 hA hg hw.1,
    levelCEndGAC_capv_eq_selCPaperTick σ 1 hA hg hw.2.1]
  exact hφ σ h g x₀ x d hA hg hw

/-- **`levelCEndGAC 1` meets (CD-tr) on the Tick domain** [proved], with the factors
`1 − q (1 − e^{−1})` of `selCPaper 1` (`axiomCDtrTick_of_selCPaper`).

It has no parameters; the result is `AxiomCDtrTick (levelCEndGAC 1)`. -/
theorem levelCEndGAC_axiomCDtrTick : AxiomCDtrTick (levelCEndGAC 1) := by
  obtain ⟨φ, hφ⟩ := axiomCDtrTick_of_selCPaper 1 one_pos (selCPaper 1) id
    (fun q => 1 - q * (1 - expFactor 1 1)) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl
  refine ⟨φ, fun σ h g x₀ x q hA hg hw => ?_⟩
  rw [levelCEndGAC_capv_eq_selCPaperTick σ 1 hA hg hw.1,
    levelCEndGAC_capv_eq_selCPaperTick σ 1 hA hg hw.2.1]
  exact hφ σ h g x₀ x q hA hg hw

/-- **`levelCEndGAC 1` has the form `TickGACPowForm`** [proved], with `s = 1` and `a = e^{−1}`
(as `levelCEndGAC_tickGACForm`).

It has no parameters; the result is `TickGACPowForm (levelCEndGAC 1)`. -/
theorem tickGACPowForm_levelCEndGAC : TickGACPowForm (levelCEndGAC 1) := by
  refine ⟨1, Real.exp (-1), one_pos, Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num),
    fun σ h g x hA hg hx => ?_⟩
  obtain ⟨hm, ha, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  rw [Real.rpow_one, σ.levelCEnd_capv_hitTime 1 hA hg hx]
  refine FinDist.expect_congr _ _ _ fun o ho ho0 => ?_
  obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 (⟨o.2, ho, ho0⟩ :
    (σ.hitTimeLaw h g x).Charges o.1)
  rcases ho1 : o.1 with _ | k
  · rfl
  · have hk : 0 ≤ (k : ℝ) := levelCEnd_hitTime_nonneg σ.W (T := fun x => (σ.t x : ℝ))
      (fun m hm hwp => (hA.1.time m hm).2 hwp) hA.1.events hσ (σ.target h g) x hc k
      (by rw [σ.levelCEnd_hitTime_cast h g x hist, hhist, ho1]; rfl)
    have hk' : (0 : ℤ) ≤ k := by exact_mod_cast hk
    simp only [Option.map_some, Option.getD_some, expFactor, one_mul, ← Real.exp_nat_mul]
    congr 1
    rw [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk']
    ring

/-- **Every profile `{y}` with `y ∈ (0, 1]` is realised on the Tick domain** for
`levelCEndGAC 1`, if the scaled profiles are: `{1}` is realised (`SMLeak.tick_realise_one`).

* `hR`: the scaled profiles of `levelCEndGAC 1` are realised on the Tick domain
* `y`: the entry

The result is that every `{y}`, `y ∈ (0, 1]`, is realised. -/
theorem tick_singletons_of (hR : ScaledRealised (levelCEndGAC 1) SMLeak.zeroI) :
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt (levelCEndGAC 1) SMLeak.zeroI {y} v := by
  intro y hy0 hy1
  obtain ⟨v, hv⟩ := SMLeak.tick_realise_one SMLeak.zeroI
  rcases hy1.lt_or_eq with hy1 | rfl
  · obtain ⟨w, hw⟩ := hR {1} v y hv hy0 hy1
    exact ⟨w, by simpa using hw⟩
  · exact ⟨v, hv⟩

/-! ### The verdicts -/

/-- **`FindingI6dPowerSMCDtEnd` is false** [proved], under Q1 for lotteries and Q3: the
counter-model of `not_findingI6dPowerSM`, `levelCEndGAC 1` with the zero power, meets its
hypotheses with (CD-t) (`levelCEndGAC_axiomCDtSM`).

* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `¬ FindingI6dPowerSMCDtEnd`. -/
theorem not_findingI6dPowerSMCDtEnd (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) :
    ¬ FindingI6dPowerSMCDtEnd := fun hc =>
  SMLeak.not_power_negSq (hc hQL hAO (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    (levelCEndGAC_axiomC1cSM 1) (levelCEndGAC_axiomC2aSM zero_le_one)
    (levelCEndGAC_axiomC3tSM one_pos) (levelCEndGAC_axiomC4tSMEnd zero_le_one)
    (levelCEndGAC_axiomC5aSMEnd zero_le_one) levelCEndGAC_axiomCDtSM
    (SMLeak.smIPSumForm_zeroI _) SMLeak.axiomI6dSM_zeroI
    fun _ hy0 hy1 => SMLeak.realise_single _ hy0 hy1)

/-- **`FindingI6dPowerSMCFtEnd` is false** [proved], under Q1 for lotteries and Q3: as
`not_findingI6dPowerSMCDtEnd`, with (CF-t) (`levelCEndGAC_axiomCFtSM`).

* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `¬ FindingI6dPowerSMCFtEnd`. -/
theorem not_findingI6dPowerSMCFtEnd (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) :
    ¬ FindingI6dPowerSMCFtEnd := fun hc =>
  SMLeak.not_power_negSq (hc hQL hAO (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    (levelCEndGAC_axiomC1cSM 1) (levelCEndGAC_axiomC2aSM zero_le_one)
    (levelCEndGAC_axiomC3tSM one_pos) (levelCEndGAC_axiomC4tSMEnd zero_le_one)
    (levelCEndGAC_axiomC5aSMEnd zero_le_one) levelCEndGAC_axiomCFtSM
    (SMLeak.smIPSumForm_zeroI _) SMLeak.axiomI6dSM_zeroI
    fun _ hy0 hy1 => SMLeak.realise_single _ hy0 hy1)

/-- **`FindingI6aPowerSMCDtEnd` is false if the scaled profiles of `levelCEndGAC 1` are
realised** [proved], under Q1 for lotteries and Q3.

* `hQL`: Q1 for lotteries
* `hAO`: Q3
* `hR`: the scaled profiles of `levelCEndGAC 1` are realised

The result is `¬ FindingI6aPowerSMCDtEnd`. -/
theorem not_findingI6aPowerSMCDtEnd_of (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter)
    (hR : ScaledRealisedSM (levelCEndGAC 1) SMLeak.zeroI) : ¬ FindingI6aPowerSMCDtEnd := fun hc =>
  SMLeak.not_power_negSq (hc hQL hAO (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    (levelCEndGAC_axiomC1cSM 1) (levelCEndGAC_axiomC2aSM zero_le_one)
    (levelCEndGAC_axiomC3tSM one_pos) (levelCEndGAC_axiomC4tSMEnd zero_le_one)
    (levelCEndGAC_axiomC5aSMEnd zero_le_one) levelCEndGAC_axiomCDtSM
    (SMLeak.smIPSumForm_zeroI _) (SMLeak.axiomI6aSM_zeroI _) hR
    fun _ hy0 hy1 => SMLeak.realise_single _ hy0 hy1)

/-- **`FindingI6aPowerSMCFtEnd` is false if the scaled profiles of `levelCEndGAC 1` are
realised** [proved], under Q1 for lotteries and Q3.

* `hQL`: Q1 for lotteries
* `hAO`: Q3
* `hR`: the scaled profiles of `levelCEndGAC 1` are realised

The result is `¬ FindingI6aPowerSMCFtEnd`. -/
theorem not_findingI6aPowerSMCFtEnd_of (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter)
    (hR : ScaledRealisedSM (levelCEndGAC 1) SMLeak.zeroI) : ¬ FindingI6aPowerSMCFtEnd := fun hc =>
  SMLeak.not_power_negSq (hc hQL hAO (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    (levelCEndGAC_axiomC1cSM 1) (levelCEndGAC_axiomC2aSM zero_le_one)
    (levelCEndGAC_axiomC3tSM one_pos) (levelCEndGAC_axiomC4tSMEnd zero_le_one)
    (levelCEndGAC_axiomC5aSMEnd zero_le_one) levelCEndGAC_axiomCFtSM
    (SMLeak.smIPSumForm_zeroI _) (SMLeak.axiomI6aSM_zeroI _) hR
    fun _ hy0 hy1 => SMLeak.realise_single _ hy0 hy1)

/-- **`FindingI6aPowerWC` is false if the scaled profiles of `levelCEndGAC 1` are realised on
the Tick domain** [proved]: `levelCEndGAC 1` has `TickGACPowForm`, the zero power the sum form
and (I6a), and the profiles `{y}` are the scalings of `{1}`.

* `hR`: the scaled profiles of `levelCEndGAC 1` are realised on the Tick domain

The result is `¬ FindingI6aPowerWC`. -/
theorem not_findingI6aPowerWC_of (hR : ScaledRealised (levelCEndGAC 1) SMLeak.zeroI) :
    ¬ FindingI6aPowerWC := fun hc =>
  SMLeak.not_power_negSq (hc (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    tickGACPowForm_levelCEndGAC (SMLeak.tickIPSumForm_zeroI _) (SMLeak.axiomI6aTick_zeroI _) hR
    (tick_singletons_of hR))

/-- **`FindingI6aPowerWCCDtEnd` is false if the scaled profiles of `levelCEndGAC 1` are realised
on the Tick domain** [proved], under Q1 for lotteries.

* `hQL`: Q1 for lotteries
* `hR`: the scaled profiles of `levelCEndGAC 1` are realised on the Tick domain

The result is `¬ FindingI6aPowerWCCDtEnd`. -/
theorem not_findingI6aPowerWCCDtEnd_of (hQL : QuasiArithRepLottery)
    (hR : ScaledRealised (levelCEndGAC 1) SMLeak.zeroI) : ¬ FindingI6aPowerWCCDtEnd := fun hc =>
  SMLeak.not_power_negSq (hc hQL (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    (levelCEndGAC_axiomC1cTick 1) (levelCEndGAC_axiomC2aTick zero_le_one)
    (levelCEndGAC_axiomC3t one_pos) (levelCEndGAC_axiomC4tEnd zero_le_one)
    (levelCEndGAC_axiomC5aTickEnd zero_le_one) levelCEndGAC_axiomCDtTick
    (SMLeak.tickIPSumForm_zeroI _) (SMLeak.axiomI6aTick_zeroI _) hR (tick_singletons_of hR))

/-- **`FindingI6aPowerWCCDtrEnd` is false if the scaled profiles of `levelCEndGAC 1` are realised
on the Tick domain** [proved], under Q1 for lotteries and Q3.

* `hQL`: Q1 for lotteries
* `hAO`: Q3
* `hR`: the scaled profiles of `levelCEndGAC 1` are realised on the Tick domain

The result is `¬ FindingI6aPowerWCCDtrEnd`. -/
theorem not_findingI6aPowerWCCDtrEnd_of (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter)
    (hR : ScaledRealised (levelCEndGAC 1) SMLeak.zeroI) : ¬ FindingI6aPowerWCCDtrEnd := fun hc =>
  SMLeak.not_power_negSq (hc hQL hAO (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    (levelCEndGAC_axiomC1cTick 1) (levelCEndGAC_axiomC2aTick zero_le_one)
    (levelCEndGAC_axiomC3t one_pos) (levelCEndGAC_axiomC4tEnd zero_le_one)
    (levelCEndGAC_axiomC5aTickEnd zero_le_one) levelCEndGAC_axiomCDtrTick
    (SMLeak.tickIPSumForm_zeroI _) (SMLeak.axiomI6aTick_zeroI _) hR (tick_singletons_of hR))

/-! ### The outright verdicts: the scaled profiles are realised -/

/-- **`FindingI6aPowerSMCDtEnd` is false** [proved], under Q1 for lotteries and Q3:
`not_findingI6aPowerSMCDtEnd_of` with `SMScaled.scaledRealisedSM_levelCEndGAC`.

* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `¬ FindingI6aPowerSMCDtEnd`. -/
theorem not_findingI6aPowerSMCDtEnd (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) :
    ¬ FindingI6aPowerSMCDtEnd :=
  not_findingI6aPowerSMCDtEnd_of hQL hAO (SMScaled.scaledRealisedSM_levelCEndGAC _)

/-- **`FindingI6aPowerSMCFtEnd` is false** [proved], under Q1 for lotteries and Q3:
`not_findingI6aPowerSMCFtEnd_of` with `SMScaled.scaledRealisedSM_levelCEndGAC`.

* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `¬ FindingI6aPowerSMCFtEnd`. -/
theorem not_findingI6aPowerSMCFtEnd (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) :
    ¬ FindingI6aPowerSMCFtEnd :=
  not_findingI6aPowerSMCFtEnd_of hQL hAO (SMScaled.scaledRealisedSM_levelCEndGAC _)

/-- **`FindingI6aPowerWC` is false** [proved]: `not_findingI6aPowerWC_of` with
`TickScaled.scaledRealised_levelCEndGAC`.

It has no parameters; the result is `¬ FindingI6aPowerWC`. -/
theorem not_findingI6aPowerWC : ¬ FindingI6aPowerWC :=
  not_findingI6aPowerWC_of (TickScaled.scaledRealised_levelCEndGAC _)

/-- **`FindingI6aPowerWCCDtEnd` is false** [proved], under Q1 for lotteries:
`not_findingI6aPowerWCCDtEnd_of` with `TickScaled.scaledRealised_levelCEndGAC`.

* `hQL`: Q1 for lotteries

The result is `¬ FindingI6aPowerWCCDtEnd`. -/
theorem not_findingI6aPowerWCCDtEnd (hQL : QuasiArithRepLottery) : ¬ FindingI6aPowerWCCDtEnd :=
  not_findingI6aPowerWCCDtEnd_of hQL (TickScaled.scaledRealised_levelCEndGAC _)

/-- **`FindingI6aPowerWCCDtrEnd` is false** [proved], under Q1 for lotteries and Q3:
`not_findingI6aPowerWCCDtrEnd_of` with `TickScaled.scaledRealised_levelCEndGAC`.

* `hQL`: Q1 for lotteries
* `hAO`: Q3

The result is `¬ FindingI6aPowerWCCDtrEnd`. -/
theorem not_findingI6aPowerWCCDtrEnd (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) :
    ¬ FindingI6aPowerWCCDtrEnd :=
  not_findingI6aPowerWCCDtrEnd_of hQL hAO (TickScaled.scaledRealised_levelCEndGAC _)

/-! ### The repairs (ruling 112) -/

/-- **`FindingI6aPowerWC` with an increasing inner function** (the repair of
`FindingI6aPowerWC`). **Status**: [proved] (`findingI6aPowerWCMono`, 18 December 2026, by
`TickPowMono.power_of_i6a`).  With `f` strictly increasing on `[0, 1]` and `f 0 = 0`, the sum of a
profile with a positive entry is positive, where `F` is strictly increasing, so the zero power is
excluded.  At `node false 0` of a gadget whose `root` waits `n` ticks with the
probability `p`, the profile `k · {x} + m · {1}` is realised, and at `root` it is scaled by
`c = (1 − p (1 − a^n))^s`, any `c ∈ (0, 1)`; (I6a) on these profiles gives
`f (c x) = f c / f 1 · f x` through the rationals, and F3 the power.

The claim has no parameters; inside it, for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are
those of `FindingI6aPowerWC` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α`
and `ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerWCMono : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6aTick C I →
    ScaledRealised C I → (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerSMCDtEnd` with an increasing inner function** (the repair of
`FindingI6aPowerSMCDtEnd`). **Status**: [proved] (`findingI6aPowerSMCDtEndMono`, 18 December
2026): `smFirstTheoremGACPowEnd` gives `SMGACPowForm C`, and `SMPowMono.power_of_i6a` concludes.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries and Q3 are
arguments (rule 8a); for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are those of
`FindingI6aPowerSMCDtEnd` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α` and
`ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerSMCDtEndMono : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6aSM C I →
    ScaledRealisedSM C I → (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6dPowerSMCDtEnd` with an increasing inner function** (the repair of
`FindingI6dPowerSMCDtEnd`). **Status**: [proved] (`findingI6dPowerSMCDtEndMono`, 18 December
2026): `smFirstTheoremGACPowEnd` gives `SMGACPowForm C`, and `SMPowMono.power_of_i6d` concludes.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries and Q3 are
arguments (rule 8a); for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are those of
`FindingI6dPowerSMCDtEnd` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α` and
`ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6dPowerSMCDtEndMono : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCDtSM C →
    SMIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerSMCFtEnd` with an increasing inner function** (the repair of
`FindingI6aPowerSMCFtEnd`). **Status**: [proved] (`findingI6aPowerSMCFtEndMono`, 18 December
2026): `smFirstTheoremGACIdEnd` gives `SMGACIdForm C`, so `SMGACPowForm C`
(`smGACPowForm_of_smGACIdForm`), and `SMPowMono.power_of_i6a` concludes.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries and Q3 are
arguments (rule 8a); for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are those of
`FindingI6aPowerSMCFtEnd` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α` and
`ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerSMCFtEndMono : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6aSM C I →
    ScaledRealisedSM C I → (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6dPowerSMCFtEnd` with an increasing inner function** (the repair of
`FindingI6dPowerSMCFtEnd`). **Status**: [proved] (`findingI6dPowerSMCFtEndMono`, 18 December
2026): `smFirstTheoremGACIdEnd` gives `SMGACIdForm C`, so `SMGACPowForm C`
(`smGACPowForm_of_smGACIdForm`), and `SMPowMono.power_of_i6d` concludes.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries and Q3 are
arguments (rule 8a); for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are those of
`FindingI6dPowerSMCFtEnd` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α` and
`ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6dPowerSMCFtEndMono : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C → AxiomCFtSM C →
    SMIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerWCCDtEnd` with an increasing inner function** (the repair of
`FindingI6aPowerWCCDtEnd`). **Status**: [open].  It does not follow from
`FindingI6aPowerWCMono` as the others do, since `TickFirstTheoremGACPowEnd` fails given Q1 for
lotteries (`not_tickFirstTheoremGACPowEnd`): for its log-periodic `C`, a random wait need not
scale every capability alike, so the argument of `TickPowMono.power_of_i6a` does not apply;
whether a counter-model exists is open.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries is an argument
(rule 8a); for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are those of
`FindingI6aPowerWCCDtEnd` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α` and
`ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerWCCDtEndMono : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtTick C →
    TickIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6aTick C I →
    ScaledRealised C I → (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerWCCDtrEnd` with an increasing inner function** (the repair of
`FindingI6aPowerWCCDtrEnd`). **Status**: [proved] (`findingI6aPowerWCCDtrEndMono`): it follows
from `FindingI6aPowerWCMono` (`findingI6aPowerWCCDtrEndMono_of_mono`), as the claim from
`FindingI6aPowerWC`.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries and Q3 are
arguments (rule 8a); for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are those of
`FindingI6aPowerWCCDtrEnd` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α` and
`ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerWCCDtrEndMono : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → AxiomCDtrTick C →
    TickIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6aTick C I →
    ScaledRealised C I → (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-! ### The repairs proved, and a relation -/

/-- **`FindingI6aPowerSMCDtEndMono` holds** [proved]: `smFirstTheoremGACPowEnd` gives the form
`SMGACPowForm C`, and `SMPowMono.power_of_i6a` gives the power.

It has no parameters; the result is the claim `FindingI6aPowerSMCDtEndMono`. -/
theorem findingI6aPowerSMCDtEndMono : FindingI6aPowerSMCDtEndMono := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD hsum hfm hI6 _ _
  obtain ⟨_, _, hs, ha0, ha1, hform⟩ := smFirstTheoremGACPowEnd hQ hA C h1 h2 h3 h4 h5 hD
  exact SMPowMono.power_of_i6a hs ha0 ha1 hform hsum hfm hI6

/-- **`FindingI6dPowerSMCDtEndMono` holds** [proved]: `smFirstTheoremGACPowEnd` gives the form
`SMGACPowForm C`, and `SMPowMono.power_of_i6d` gives the power.

It has no parameters; the result is the claim `FindingI6dPowerSMCDtEndMono`. -/
theorem findingI6dPowerSMCDtEndMono : FindingI6dPowerSMCDtEndMono := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD hsum hfm hI6 _
  obtain ⟨_, _, hs, ha0, ha1, hform⟩ := smFirstTheoremGACPowEnd hQ hA C h1 h2 h3 h4 h5 hD
  exact SMPowMono.power_of_i6d hs ha0 ha1 hform hsum hfm hI6

/-- **`FindingI6aPowerSMCFtEndMono` holds** [proved]: `smFirstTheoremGACIdEnd` gives
`SMGACIdForm C`, so `SMGACPowForm C` (`smGACPowForm_of_smGACIdForm`), and
`SMPowMono.power_of_i6a` gives the power.

It has no parameters; the result is the claim `FindingI6aPowerSMCFtEndMono`. -/
theorem findingI6aPowerSMCFtEndMono : FindingI6aPowerSMCFtEndMono := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD hsum hfm hI6 _ _
  obtain ⟨_, _, hs, ha0, ha1, hform⟩ :=
    smGACPowForm_of_smGACIdForm (smFirstTheoremGACIdEnd hQ hA C h1 h2 h3 h4 h5 hD)
  exact SMPowMono.power_of_i6a hs ha0 ha1 hform hsum hfm hI6

/-- **`FindingI6dPowerSMCFtEndMono` holds** [proved]: `smFirstTheoremGACIdEnd` gives
`SMGACIdForm C`, so `SMGACPowForm C` (`smGACPowForm_of_smGACIdForm`), and
`SMPowMono.power_of_i6d` gives the power.

It has no parameters; the result is the claim `FindingI6dPowerSMCFtEndMono`. -/
theorem findingI6dPowerSMCFtEndMono : FindingI6dPowerSMCFtEndMono := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD hsum hfm hI6 _
  obtain ⟨_, _, hs, ha0, ha1, hform⟩ :=
    smGACPowForm_of_smGACIdForm (smFirstTheoremGACIdEnd hQ hA C h1 h2 h3 h4 h5 hD)
  exact SMPowMono.power_of_i6d hs ha0 ha1 hform hsum hfm hI6

/-- **`FindingI6aPowerWCCDtrEndMono` follows from `FindingI6aPowerWCMono`** [proved]:
`tickFirstTheoremGACPowRandEnd` gives the form `TickGACPowForm C`, the hypothesis on `C` of
`FindingI6aPowerWCMono`; the other hypotheses are the same.

* `hI`: the claim `FindingI6aPowerWCMono`

The result is the claim `FindingI6aPowerWCCDtrEndMono`. -/
theorem findingI6aPowerWCCDtrEndMono_of_mono (hI : FindingI6aPowerWCMono) :
    FindingI6aPowerWCCDtrEndMono := by
  intro hQ hA C I f F h1 h2 h3 h4 h5 hD
  exact hI C I f F (tickFirstTheoremGACPowRandEnd hQ hA C h1 h2 h3 h4 h5 hD)

/-- **`FindingI6aPowerWCMono` holds** [proved]: by `TickPowMono.power_of_i6a`, with the exponent
`s` and the base `a` of `TickGACPowForm C`.

It has no parameters; the result is the claim `FindingI6aPowerWCMono`. -/
theorem findingI6aPowerWCMono : FindingI6aPowerWCMono :=
  fun _ _ _ _ ⟨_, _, hs, ha0, ha1, hform⟩ hsum hfm hI6 _ _ =>
    TickPowMono.power_of_i6a hs ha0 ha1 hform hsum hfm hI6

/-- **`FindingI6aPowerWCCDtrEndMono` holds** [proved]: `findingI6aPowerWCCDtrEndMono_of_mono`
with `findingI6aPowerWCMono`.

It has no parameters; the result is the claim `FindingI6aPowerWCCDtrEndMono`. -/
theorem findingI6aPowerWCCDtrEndMono : FindingI6aPowerWCCDtrEndMono :=
  findingI6aPowerWCCDtrEndMono_of_mono findingI6aPowerWCMono

end SafeAgents
