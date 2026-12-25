import SafeAgents.Power.Axioms.I6aMono
import SafeAgents.Power.Axioms.LevelCSelectionForms
import SafeAgents.Axiomatics.Classical

/-!
# The claim `FindingI6aPowerWCCDtEndMono`, proved

The last of the repairs with `f` strictly increasing on `[0, 1]` (ruling 112) of the restated
claims (I6a) of `SafeAgents/Power/Axioms/I6VerdictsClaim.lean`: the one with (CD-t) on the Tick
domain.  It was open in `Trial/Power/I6Verdicts.lean`, since under (CD-t) alone the capability
need not be a power of formula (1) in time, and a wait then does not scale every capability alike.
It holds all the same (`findingI6aPowerWCCDtEndMono`): (I6a) does not ask that its two states are
related by a wait, and the gadgets with a side branch realise the scaled profile afresh
(`I6aMono.power_of_levelC`, `SafeAgents/Power/Axioms/I6aMono.lean`).

The proof uses of the hypotheses of the claim only the level C ((C1c), (C2a), (C3-t), (C4-t) and
(C5a) at the end of the event), the sum form, the monotonicity of `f` and (I6a).  Q1 for
lotteries, (CD-t), `ScaledRealised` and the realisation of the singletons are not used.

The definition is moved verbatim from the trial; only the status in its docstring changed.
-/

namespace SafeAgents

/-- **`FindingI6aPowerWCCDtEnd` with an increasing inner function** (the repair of
`FindingI6aPowerWCCDtEnd`). **Status**: [proved] (`findingI6aPowerWCCDtEndMono`, 24 December
2026, by `I6aMono.power_of_levelC`).  It does not follow from `FindingI6aPowerWCMono` as the
others do, since `TickFirstTheoremGACPowEnd` fails given Q1 for lotteries
(`not_tickFirstTheoremGACPowEnd`): for its log-periodic `C`, a random wait need not scale every
capability alike, so the argument of `TickPowMono.power_of_i6a` does not apply.  But (I6a)
compares any two states whose capabilities differ by a common factor, and a gadget with a side
branch has such states for every profile `k · {x} + m · {1}` and every factor, whatever the
form of `C`.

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

/-- **`FindingI6aPowerWCCDtEndMono` holds** [proved]: `I6aMono.power_of_levelC`, which uses the
level C, the sum form, the monotonicity of `f` and (I6a) only; Q1 for lotteries, (CD-t),
`ScaledRealised` and the realisation of the singletons are not used.

It has no parameters; the result is `FindingI6aPowerWCCDtEndMono`. -/
theorem findingI6aPowerWCCDtEndMono : FindingI6aPowerWCCDtEndMono :=
  fun _ _ _ _ _ h1 h2 h3 h4 h5 _ hsum hfm hI6 _ _ =>
    I6aMono.power_of_levelC h1 h2 h3 h4 h5 hsum hfm hI6

end SafeAgents
