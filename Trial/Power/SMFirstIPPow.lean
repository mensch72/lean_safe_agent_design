import Trial.Power.SemiMarkovReadings
import SafeAgents.Power.Axioms.SMFirstIPPow

/-!
# Trial: the power form of the inner function on the SemiMarkov domain (wave 11)

Verdicts on `FindingI6aPowerSM` and `FindingI6dPowerSM` of `Trial/Power/SemiMarkovReadings.lean`
(step Y6 of `notes/phase-a-g-semimarkov.md`, Section 6), and their repairs (ruling 112).  The sum
form (A-I) (`SMIPSumForm`) asks `F` strictly increasing on the positive reals only (ruling 100)
and does not ask `f` increasing: the zero individual power has the sum form with
`f x = −(x − x²)²` and `F z = max z 0` (`SMLeak.smIPSumForm_zeroI`), and (I6a) and (I6d) hold
for it emptily, but `f` is no power (`SMLeak.not_power_negSq`).

## What is here

* `smGACPowForm_levelCEndGAC` [proved]: `levelCEndGAC 1` has the form `SMGACPowForm`, with
  `s = 1` and `a = e^{−1}`.
* `not_findingI6dPowerSM` [proved]: `FindingI6dPowerSM` is false.
* `not_findingI6aPowerSM_of` [proved]: `FindingI6aPowerSM` is false if the realised profiles of
  `levelCEndGAC 1` are closed under scaling (`ScaledRealisedSM`; expected to hold [by hand]: a
  fixed wait of the duration `−ln γ` before the start state scales every capability by `γ`).
* `FindingI6aPowerSMMono`, `FindingI6dPowerSMMono` [open]: the repairs, with `f` strictly
  increasing on `[0, 1]`, which excludes the counter-model.
-/

namespace SafeAgents

/-- **`levelCEndGAC 1` has the form `SMGACPowForm`** [proved], with `s = 1` and `a = e^{−1}`: on
the timed part it is `E e^{−τ}` for the hitting time `τ` (as in `levelCEndGAC_smGACForm`).

It has no parameters; the result is `SMGACPowForm (levelCEndGAC 1)`. -/
theorem smGACPowForm_levelCEndGAC : SMGACPowForm (levelCEndGAC 1) := by
  refine ⟨1, Real.exp (-1), one_pos, Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num),
    fun σ h g x hA hg hx => ?_⟩
  rw [Real.rpow_one, σ.levelCEnd_capv_hitTime 1 hA hg hx]
  refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
  rcases o.1 with _ | k
  · rfl
  · simp only [Option.map_some, Option.getD_some, expFactor, one_mul]
    rw [show (Real.exp (-1)).rpow k = Real.exp (-1) ^ k from rfl, ← Real.exp_mul]
    ring_nf

/-- **`FindingI6dPowerSM` is false** [proved]: `levelCEndGAC 1` with the zero individual power,
`f = negSq` and `F = posPart` meets its hypotheses (the profiles `{y}` by
`SMLeak.realise_single`), and `negSq` is no power.

It has no parameters; the result is `¬ FindingI6dPowerSM`. -/
theorem not_findingI6dPowerSM : ¬ FindingI6dPowerSM := fun hc =>
  SMLeak.not_power_negSq (hc (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    smGACPowForm_levelCEndGAC (SMLeak.smIPSumForm_zeroI _) SMLeak.axiomI6dSM_zeroI
    fun _ hy0 hy1 => SMLeak.realise_single _ hy0 hy1)

/-- **`FindingI6aPowerSM` is false if the realised profiles of `levelCEndGAC 1` are closed
under scaling** [proved]: the counter-model of `not_findingI6dPowerSM`, with (I6a) in place of
(I6d) (`SMLeak.axiomI6aSM_zeroI`).  The hypothesis does not depend on the individual power.

* `hR`: the realised profiles of `levelCEndGAC 1` are closed under scaling

The result is `¬ FindingI6aPowerSM`. -/
theorem not_findingI6aPowerSM_of (hR : ScaledRealisedSM (levelCEndGAC 1) SMLeak.zeroI) :
    ¬ FindingI6aPowerSM := fun hc =>
  SMLeak.not_power_negSq (hc (levelCEndGAC 1) SMLeak.zeroI SMLeak.negSq SMLeak.posPart
    smGACPowForm_levelCEndGAC (SMLeak.smIPSumForm_zeroI _) (SMLeak.axiomI6aSM_zeroI _) hR
    fun _ hy0 hy1 => SMLeak.realise_single _ hy0 hy1)

/-- **`FindingI6aPowerSM` with an increasing inner function** (ruling 112, the repair of
`FindingI6aPowerSM`). **Status**: [open]; expected to hold [a sketch], by the steps 2 to 4 of
`notes/phase-a-gac-ip.md`, Section 6, with F2 and F3 (`SafeAgents/Axiomatics/Steps.lean`), on
the profiles with two entries of the timed part.  With `f` strictly increasing on `[0, 1]` and
`f 0 = 0`, the sum of a profile with a positive entry is positive, where `F` is strictly
increasing, so the counter-model of `not_findingI6aPowerSM_of` is excluded.

The claim has no parameters; inside it, for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are
those of `FindingI6aPowerSM` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α`
and `ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerSMMono : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6aSM C I →
    ScaledRealisedSM C I → (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6dPowerSM` with an increasing inner function** (ruling 112, the repair of
`FindingI6dPowerSM`). **Status**: [open]; expected to hold [a sketch], as
`FindingI6aPowerSMMono`, with a sure wait of the duration `d` in place of the scaling by `a^(s d)`.
The counter-model of `not_findingI6dPowerSM` is excluded.

The claim has no parameters; inside it, for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are
those of `FindingI6dPowerSM` and `StrictMonoOn f (Set.Icc 0 1)`.  Its conclusion: there are `α`
and `ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6dPowerSMMono : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → StrictMonoOn f (Set.Icc 0 1) → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

end SafeAgents
