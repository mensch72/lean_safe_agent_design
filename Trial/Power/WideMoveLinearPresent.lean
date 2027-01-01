import Trial.Power.WideMoveLinearity
import Trial.Power.WideMoveLowReduction

/-!
# Present-lack continuity in the one-aim linear regime

At `ζ = 1` with `Unique J`, joint integrability for every real law vector makes
the one-step count a continuous linear map, even when its continuation comes
from an arbitrary non-measurable behaviour.  This module lifts that scalar
statement through the existing positive-count aggregation reduction.  No
measurability hypothesis on the behaviour is used.
-/

namespace SafeAgents.WideOpen.MoveLinearPresent

open MeasureTheory Constrained Set
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

/-- In the linear one-aim regime, joint integrability at every real law vector
gives continuity of the present lack for an arbitrary behaviour.  The
continuation is the fixed, possibly non-measurable `O.numbers ... p`. -/
theorem continuousOn_presentLack_of_linear_integrable [Unique J] [Nonempty H]
    [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Fits) (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S}
    (hint : ∀ h : H, ∀ q : Ar → ℝ, Integrable
      (fun z => O.densAt m q h x z *
        O.numbers m Vbar VLbar p (some h, O.next x z)) (O.vol x)) :
    ContinuousOn
      (fun q => O.lowFor m (fun h =>
        O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p)))
      (lawsOn (Finset.univ.toList : List Ar)) := by
  apply MoveLowReduction.continuousOn_presentLack_of_countAt hO
    (by simpa [hζ] using (zero_lt_one : (0 : ℝ) < 1)) hp₀ h1 hp
  intro h
  exact (MoveLinearity.continuous_countAt_of_linear_integrable (O := O) hζ Vbar
    (O.numbers m Vbar VLbar p) h x (hint h)).continuousOn

/-- The same linear one-aim integrability hypothesis gives continuity of the
updated model's present lack itself, without measurability of `p`. -/
theorem continuousOn_wideLow_update_of_linear_integrable [Unique J] [Nonempty H]
    [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Fits) (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S}
    (hint : ∀ h : H, ∀ q : Ar → ℝ, Integrable
      (fun z => O.densAt m q h x z *
        O.numbers m Vbar VLbar p (some h, O.next x z)) (O.vol x)) :
    ContinuousOn
      (fun q => (O.under (Function.update p x q)).wideLow m Vbar x)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  apply MoveLowReduction.continuousOn_wideLow_update_of_countAt hO
    (by simpa [hζ] using (zero_lt_one : (0 : ℝ) < 1)) hp₀ h1 hp
  intro h
  exact (MoveLinearity.continuous_countAt_of_linear_integrable (O := O) hζ Vbar
    (O.numbers m Vbar VLbar p) h x (hint h)).continuousOn

end SafeAgents.WideOpen.MoveLinearPresent
