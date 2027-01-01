import Trial.Power.WideMoveLinearPresent
import Trial.Power.WideMoveLandingIndependentExists

/-!
# Existence from linear-integrable derived numbers

This module gives a sufficient condition for the continuum present-stay rule which
does not require measurability of the behaviour.  In the one-aim linear regime,
integrability of all player-count integrands makes the present lack continuous.
A separate integrability hypothesis on the old long-term continuation splits the
action integral into a fixed later coefficient and the varying present lack.
No `Sound` assumption on the derived numbers is used.
-/

namespace SafeAgents.WideOpen.MoveLinearIntegrable

open MeasureTheory Constrained WideGrid Set Filter
open WideRule
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- The stay part of an action integrand is integrable on a compact landing space. -/
theorem integrable_move_stayExp {m : MetricPar} (hO : O.Ok) (x : S) (b : Ar) :
    Integrable (fun z => O.move b x z * stayExp m.ωr (O.dur b x z)) (O.vol x) := by
  have := hO.lands.steady.finite x
  have hx : Continuous fun z : Y => (x, z) := by fun_prop
  have h1 := (hO.move_cont b).comp hx
  have h2 := (hO.dur_cont b).comp hx
  exact (h1.mul ((continuous_stayExp m.ωr).comp h2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- An integrable old later continuation is enough to split a one-state action
update.  Unlike the constant-landing theorem, no measurability or boundedness of
the behaviour or its derived numbers is assumed. -/
theorem moveArg_update_eq_stayCoeff_add_laterCoeff_of_integrable [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} {q : Ar → ℝ} (hq : q ∈ lawsOn (Finset.univ.toList : List Ar))
    (hx : x ∉ O.terminal) (b : Ar)
    (hlater : Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
      O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x)) :
    MoveBoundary.moveArg O m Vbar VLbar (Function.update p x q) x b =
      (O.under (Function.update p x q)).wideLow m Vbar x *
        LandingIndependent.stayCoeff O m x b +
      LandingIndependent.laterCoeff O m Vbar VLbar p x b := by
  classical
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  unfold MoveBoundary.moveArg WideModel.withStay
  calc
    (∫ z, O.move b x z * (stayExp m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideLow m Vbar x +
        expFactor m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideVL m Vbar VLbar (O.next x z)) ∂O.vol x) =
        ∫ z, O.move b x z * (stayExp m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideLow m Vbar x +
        expFactor m.ωr (O.dur b x z) *
          (O.under p).wideVL m Vbar VLbar (O.next x z)) ∂O.vol x := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : O.rank (O.next x z) < O.rank x
      · rw [wideVL_update_eq_of_rank_lt hO.fits hζ hp hq hz]
      · have hmove : O.move b x z = 0 :=
          (hO.fits (Function.update p x q) hp').move_rank b x hx z (Nat.le_of_not_gt hz)
        simp [hmove]
    _ = (O.under (Function.update p x q)).wideLow m Vbar x *
        LandingIndependent.stayCoeff O m x b +
      LandingIndependent.laterCoeff O m Vbar VLbar p x b := by
      have hstay : Integrable
          (fun z => O.move b x z * stayExp m.ωr (O.dur b x z)) (O.vol x) :=
        integrable_move_stayExp hO x b
      have hlater' : Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
          (O.under p).wideVL m Vbar VLbar (O.next x z)) (O.vol x) := hlater
      rw [show (fun z => O.move b x z * (stayExp m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideLow m Vbar x +
        expFactor m.ωr (O.dur b x z) *
          (O.under p).wideVL m Vbar VLbar (O.next x z))) =
        (fun z => (O.under (Function.update p x q)).wideLow m Vbar x *
          (O.move b x z * stayExp m.ωr (O.dur b x z)) +
          (O.move b x z * expFactor m.ωr (O.dur b x z) *
            (O.under p).wideVL m Vbar VLbar (O.next x z))) by
        funext z
        ring]
      rw [integral_add (hstay.const_mul _) hlater', integral_const_mul]
      rfl

/-- Continuity of every scalar player count, together with integrability of the
old long-term action integrand, gives continuity of the scalar action argument.
This reduction uses no linearity or measurability assumption on the behaviour. -/
theorem continuousOn_moveArg_update_of_continuous_counts [Nonempty H] [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal) (b : Ar)
    (hcount : ∀ h : H, ContinuousOn
      (fun q => O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p))
      (lawsOn (Finset.univ.toList : List Ar)))
    (hlater : Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
      O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x)) :
    ContinuousOn (fun q => MoveBoundary.moveArg O m Vbar VLbar
      (Function.update p x q) x b) (lawsOn (Finset.univ.toList : List Ar)) := by
  have hlow : ContinuousOn
      (fun q => (O.under (Function.update p x q)).wideLow m Vbar x)
      (lawsOn (Finset.univ.toList : List Ar)) :=
    MoveLowReduction.continuousOn_wideLow_update_of_countAt hO.fits hζ hp₀ h1 hp hcount
  have hcoeff : ContinuousOn (fun q =>
      (O.under (Function.update p x q)).wideLow m Vbar x *
        LandingIndependent.stayCoeff O m x b +
      LandingIndependent.laterCoeff O m Vbar VLbar p x b)
      (lawsOn (Finset.univ.toList : List Ar)) :=
    (hlow.mul continuousOn_const).add continuousOn_const
  refine hcoeff.congr ?_
  intro q hq
  exact moveArg_update_eq_stayCoeff_add_laterCoeff_of_integrable
    hO hζ hp hq hx b hlater

/-- Linear integrability of the player numbers and integrability of the old
long-term number make the scalar action argument continuous for an arbitrary
behaviour. -/
theorem continuousOn_moveArg_update_of_linear_integrable [Unique J] [Nonempty H]
    [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal) (b : Ar)
    (hcount : ∀ h : H, ∀ q : Ar → ℝ, Integrable
      (fun z => O.densAt m q h x z *
        O.numbers m Vbar VLbar p (some h, O.next x z)) (O.vol x))
    (hlater : Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
      O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x)) :
    ContinuousOn (fun q => MoveBoundary.moveArg O m Vbar VLbar
      (Function.update p x q) x b) (lawsOn (Finset.univ.toList : List Ar)) := by
  have hζpos : 0 < m.ζ := by rw [hζ]; exact zero_lt_one
  refine continuousOn_moveArg_update_of_continuous_counts
    hO hζpos hp₀ h1 hp hx b ?_ hlater
  intro h
  exact (MoveLinearity.continuous_countAt_of_linear_integrable hζ Vbar
    (O.numbers m Vbar VLbar p) h x (hcount h)).continuousOn

/-- Continuous scalar counts and an integrable old later continuation give
continuity of `wideQMove` itself.  The zero stay-coefficient case is constant;
the nonzero case has a strictly positive scalar argument. -/
theorem continuousOn_wideQMove_update_of_continuous_counts [Nonempty H] [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal) (hVL : ∀ x, 0 ≤ VLbar x) (b : Ar)
    (hcount : ∀ h : H, ContinuousOn
      (fun q => O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p))
      (lawsOn (Finset.univ.toList : List Ar)))
    (hlater : Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
      O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x)) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  have harg := continuousOn_moveArg_update_of_continuous_counts
    hO hζ hp₀ h1 hp hx b hcount hlater
  by_cases hs : LandingIndependent.stayCoeff O m x b = 0
  · apply MoveBoundary.continuousOn_wideQMove_update_of_const
      (c := LandingIndependent.laterCoeff O m Vbar VLbar p x b)
    intro q hq
    rw [moveArg_update_eq_stayCoeff_add_laterCoeff_of_integrable
      hO hζ hp hq hx b hlater, hs, mul_zero, zero_add]
  · have hspos : 0 < LandingIndependent.stayCoeff O m x b :=
      lt_of_le_of_ne (LandingIndependent.stayCoeff_nonneg hO hωr x b) (Ne.symm hs)
    apply MoveBoundary.continuousOn_wideQMove_update_of_pos harg
    intro q hq
    rw [moveArg_update_eq_stayCoeff_add_laterCoeff_of_integrable
      hO hζ hp hq hx b hlater]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (SafeAgents.WideMoveM7.Outer.wideLow_pos
        (W := O.under (Function.update p x q)) m Vbar x) hspos)
      (LandingIndependent.laterCoeff_nonneg hO.fits hωr hp hVL x b)

/-- The present-stay action value is continuous under the same derived-number
integrability hypotheses.  If the stay coefficient is zero the scalar argument
is constant; otherwise it is strictly positive, so the logarithmic boundary of
`levelL` causes no problem. -/
theorem continuousOn_wideQMove_update_of_linear_integrable [Unique J] [Nonempty H]
    [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal) (hVL : ∀ x, 0 ≤ VLbar x) (b : Ar)
    (hcount : ∀ h : H, ∀ q : Ar → ℝ, Integrable
      (fun z => O.densAt m q h x z *
        O.numbers m Vbar VLbar p (some h, O.next x z)) (O.vol x))
    (hlater : Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
      O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x)) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  have hζpos : 0 < m.ζ := by rw [hζ]; exact zero_lt_one
  refine continuousOn_wideQMove_update_of_continuous_counts
    hO hζpos hp₀ hωr h1 hp hx hVL b ?_ hlater
  intro h
  exact (MoveLinearity.continuous_countAt_of_linear_integrable hζ Vbar
    (O.numbers m Vbar VLbar p) h x (hcount h)).continuousOn

/-- A general arbitrary-behaviour existence criterion: continuous derived player
counts and integrable derived long-term action integrands suffice.  In
particular, measurability of the behaviour is not part of the hypothesis. -/
theorem exists_followsMove_of_continuous_counts_of_integrable_later [DecidableEq S]
    [Nonempty H] [Nonempty Ar] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : ∀ x, 0 ≤ VLbar x)
    (hcount : ∀ (p : S → Ar → ℝ), IsBehaviour p → ∀ (x : S) (h : H), ContinuousOn
      (fun q => O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p))
      (lawsOn (Finset.univ.toList : List Ar)))
    (hlater : ∀ (p : S → Ar → ℝ), IsBehaviour p → ∀ (x : S) (b : Ar),
      Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
        O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x)) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  apply O.exists_followsMove_of_continuous hO.fits hζ
  intro p hp x hx b
  exact continuousOn_wideQMove_update_of_continuous_counts
    hO hζ hp₀ hωr h1 hp hx hVL b (hcount p hp x) (hlater p hp x b)

/-- `FollowsMove` exists for arbitrary, possibly nonmeasurable behaviours when
all derived player-count integrands are integrable in the one-aim linear regime
and every old long-term action integrand is integrable.  These are hypotheses on
`O.numbers`, not on measurability of the behaviour itself. -/
theorem exists_followsMove_of_linear_integrable [Unique J] [DecidableEq S]
    [Nonempty H] [Nonempty Ar] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : ∀ x, 0 ≤ VLbar x)
    (hcount : ∀ (p : S → Ar → ℝ), IsBehaviour p → ∀ (x : S) (h : H) (q : Ar → ℝ),
      Integrable (fun z => O.densAt m q h x z *
        O.numbers m Vbar VLbar p (some h, O.next x z)) (O.vol x))
    (hlater : ∀ (p : S → Ar → ℝ), IsBehaviour p → ∀ (x : S) (b : Ar),
      Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
        O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x)) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  have hζpos : 0 < m.ζ := by rw [hζ]; exact zero_lt_one
  refine exists_followsMove_of_continuous_counts_of_integrable_later
    hO hζpos hp₀ hωr h1 hVL ?_ hlater
  intro p hp x h
  exact (MoveLinearity.continuous_countAt_of_linear_integrable hζ Vbar
    (O.numbers m Vbar VLbar p) h x (hcount p hp x h)).continuousOn

end SafeAgents.WideOpen.MoveLinearIntegrable
