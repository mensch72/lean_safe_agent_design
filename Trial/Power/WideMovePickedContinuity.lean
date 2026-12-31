import Trial.Power.WideMovePicked
import Trial.Power.WideMoveMeasurable

/-!
# Continuity of the picked Move criterion

The present power is continuous in a one-state update whenever the old later numbers are
sound.  In particular, this applies to every measurable behaviour under the standard positive
and continuity hypotheses on the terminal data.
-/

namespace SafeAgents

open MeasureTheory Constrained WideGrid Set Filter
open WideOpen (probs)

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype H] [Fintype A]

/-- After a one-state update, present power is the aggregate of the one-step player counts,
with the old numbers used at later states. -/
theorem movePower_update_eq_levelP_countAt [DecidableEq S] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Fits) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) :
    O.movePower m Vbar (Function.update p x q) x =
      levelP m.ξ O.humans fun h => levelI m.ζ
        (O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p)) := by
  classical
  change levelP m.ξ O.humans (fun h => levelI m.ζ
    ((O.under (Function.update p x q)).wideV m Vbar h x)) = _
  congr 1
  funext h
  rw [wideV_update_eq_countAt hO hζ hp hq h]

section Topology

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- Present power is continuous in the present law when the old later numbers are sound. -/
theorem continuous_movePower_update_of_sound {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (h1 : ∀ h x, 1 ≤ Vbar h x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hu : WideRule.Sound ((continuityRule O).numbers m Vbar VLbar p)) (x : S) :
    Continuous fun q : probs Ar => O.movePower m Vbar (Function.update p x q.1) x := by
  classical
  let R := continuityRule O
  have hR : R.Ok := continuityRule_ok hO
  change WideRule.Sound (R.numbers m Vbar VLbar p) at hu
  have hmetric : WideRule.ofMetric (R.numbers m Vbar VLbar p) =
      O.numbers m Vbar VLbar p := by
    funext y
    rcases y with ⟨(_ | h), x⟩ <;> rfl
  rcases isEmpty_or_nonempty H with hE | hNE
  · letI := hE
    have hconst : (fun q : probs Ar => O.movePower m Vbar (Function.update p x q.1) x) =
        fun _ => 0 := by
      funext q
      simp [movePower, WideModel.wideP, levelP]
    rw [hconst]
    exact continuous_const
  · letI := hNE
    have hcounts : Continuous fun q : probs Ar => fun h : H =>
        O.countAt (O.densAt m) id Vbar q.1 h x (O.numbers m Vbar VLbar p) := by
      refine continuous_pi fun h => ?_
      have hc := WideRule.continuous_countAt (R := R) (Vbar := Vbar)
        (u := R.numbers m Vbar VLbar p) hR hζ hu h x
      change Continuous fun q : probs Ar => O.countAt (O.densAt m) id Vbar q.1 h x
        (WideRule.ofMetric (R.numbers m Vbar VLbar p)) at hc
      rwa [hmetric] at hc
    have hle : ∀ (q : probs Ar) (h : H), 1 ≤
        O.countAt (O.densAt m) id Vbar q.1 h x (O.numbers m Vbar VLbar p) := by
      intro q h
      have hc := WideRule.one_le_count (R := R) (Vbar := Vbar)
        (u := R.numbers m Vbar VLbar p) hR hp₀ h1 hu q h x
      change 1 ≤ O.countAt (O.densAt m) id Vbar q.1 h x
        (WideRule.ofMetric (R.numbers m Vbar VLbar p)) at hc
      rwa [hmetric] at hc
    have hc : Continuous fun q : probs Ar => levelP m.ξ O.humans fun h => levelI m.ζ
        (O.countAt (O.densAt m) id Vbar q.1 h x (O.numbers m Vbar VLbar p)) :=
      (WideModel.continuousOn_levelP m.ζ m.ξ one_pos hO.humans_pos).comp_continuous
        hcounts hle
    apply hc.congr
    intro q
    symm
    apply movePower_update_eq_levelP_countAt hO.fits hζ hp
    rw [lawsOn_univ_eq_probs]
    exact q.2

/-- The `ContinuousOn` form of present-power continuity on the full finite menu. -/
theorem movePower_contOn_of_sound {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (h1 : ∀ h x, 1 ≤ Vbar h x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hu : WideRule.Sound ((continuityRule O).numbers m Vbar VLbar p)) (x : S) :
    ContinuousOn (fun q => O.movePower m Vbar (Function.update p x q) x)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  rw [lawsOn_univ_eq_probs, continuousOn_iff_continuous_domRestrict]
  exact continuous_movePower_update_of_sound hO hζ hp₀ h1 hp hu x

/-- A measurable behaviour has continuous present power under a one-state update. -/
theorem movePower_contOn_of_measurable [Nonempty Ar] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) (hpM : ∀ b, Measurable fun x => p x b) (x : S) :
    ContinuousOn (fun q => O.movePower m Vbar (Function.update p x q) x)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  classical
  rcases isEmpty_or_nonempty H with hE | hNE
  · letI := hE
    have hconst : (fun q => O.movePower m Vbar (Function.update p x q) x) = fun _ => 0 := by
      funext q
      simp [movePower, WideModel.wideP, levelP]
    rw [hconst]
    exact continuousOn_const
  · letI := hNE
    exact movePower_contOn_of_sound (VLbar := VLbar) hO hζ hp₀ h1 hp
      (sound_numbers_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hp hpM) x

end Topology

end WideOpen

end SafeAgents
