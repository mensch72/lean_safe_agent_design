import Trial.Power.WideMoveScoreContinuity

/-!
# Continuity of the present-stay value on sound numbers

A one-state update changes the present lack through the one-step player counts, while all
later values in the action integral can be read from the old numbers.  The action value is
therefore the level of the usual stay/later split, whose continuity is already available on
sound numbers.
-/

namespace SafeAgents.WideOpen.MoveSound

open MeasureTheory Constrained WideGrid Set Filter
open WideRule

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

/-- The present lack after a one-state update is computed from the one-step player counts. -/
theorem wideLow_update_eq_lowFor [DecidableEq S] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Fits) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) :
    (O.under (Function.update p x q)).wideLow m Vbar x =
      O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x
        (O.numbers m Vbar VLbar p)) := by
  classical
  have hV : (fun h => levelI m.ζ ((O.under (Function.update p x q)).wideV m Vbar h x)) =
      (fun h => levelI m.ζ (O.countAt (O.densAt m) id Vbar q h x
        (O.numbers m Vbar VLbar p))) := by
    funext h
    rw [WideOpen.wideV_update_eq_countAt hO hζ hp hq h]
  simp only [WideModel.wideLow, WideModel.wideP, WideModel.wideI, WideOpen.lowFor]
  rw [hV]
  rfl

section Topology

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- After a one-state update, the present-stay action value is the level of the old sound
numbers' stay/later split, with the new present lack in the stay part. -/
theorem wideQMove_update_eq_levelL_staySplit [DecidableEq S] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) (hx : x ∉ O.terminal)
    (hu : Sound ((continuityRule O).numbers m Vbar VLbar p)) (b : Ar) :
    (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b =
      levelL m.η
        (O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x
          (ofMetric ((continuityRule O).numbers m Vbar VLbar p))) *
            (continuityRule O).stayPart m x b +
          (continuityRule O).laterPart m ((continuityRule O).numbers m Vbar VLbar p) x b) := by
  classical
  let R := continuityRule O
  let u := R.numbers m Vbar VLbar p
  let low := O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x (ofMetric u))
  have hR : R.Ok := continuityRule_ok hO
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  have hlow : (O.under (Function.update p x q)).wideLow m Vbar x = low :=
    wideLow_update_eq_lowFor hO.fits hζ hp hq
  change (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b =
    levelL m.η (low * R.stayPart m x b + R.laterPart m u x b)
  unfold WideModel.wideQMove WideModel.withStay
  rw [hlow]
  rw [← WideRule.stay_split hR hu x b low]
  apply congrArg (levelL m.η)
  apply integral_congr_ae
  filter_upwards [] with z
  change O.move b x z * (stayExp m.ωr (O.dur b x z) * low +
      expFactor m.ωr (O.dur b x z) *
        (O.under (Function.update p x q)).wideVL m Vbar VLbar (O.next x z)) =
    O.move b x z * (stayExp m.ωr (O.dur b x z) * low +
      expFactor m.ωr (O.dur b x z) * (O.under p).wideVL m Vbar VLbar (O.next x z))
  by_cases hz : O.rank (O.next x z) < O.rank x
  · rw [WideOpen.wideVL_update_eq_of_rank_lt hO.fits hζ hp hq hz]
  · have hmove : O.move b x z = 0 :=
      (hO.fits _ hp').move_rank b x hx z (Nat.le_of_not_gt hz)
    simp [hmove]

/-- The present-stay action value is continuous in a one-state update when the old numbers
are sound. -/
theorem wideQMove_contOn_of_sound [DecidableEq S] [Nonempty H] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hu : Sound ((continuityRule O).numbers m Vbar VLbar p))
    (x : S) (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  classical
  rw [lawsOn_univ_eq_probs, continuousOn_iff_continuous_domRestrict]
  have hc := WideMoveM7.continuous_levelL_staySplit_of_sound
    (R := continuityRule O) (u := (continuityRule O).numbers m Vbar VLbar p)
    (continuityRule_ok hO) hζ hp₀ hωr hV h1 hu x hx b
  apply hc.congr
  intro q
  symm
  apply wideQMove_update_eq_levelL_staySplit hO hζ hp _ hx hu b
  rw [lawsOn_univ_eq_probs]
  exact q.2

/-- For a measurable behaviour, the present-stay action value is continuous in every
one-state update (when there is at least one player). -/
theorem wideQMove_contOn_of_measurable [DecidableEq S] [Nonempty H] [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) (hpM : ∀ b, Measurable fun x => p x b)
    (x : S) (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  exact wideQMove_contOn_of_sound hO hζ hp₀ hωr hV h1 hp
    (sound_numbers_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hp hpM) x hx b

end Topology

end SafeAgents.WideOpen.MoveSound
