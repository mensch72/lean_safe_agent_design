import Trial.Power.WideMoveLocalSound

/-!
# Local sufficiency audit for the continuum present-stay rule

This file records the hypotheses actually needed by the local gluing steps.  In particular,
rank locality of `pickStep` needs only `Fits` and `Lowers`, not global score continuity, and the
metric numbers of the bridge rule agree with those of `continuityRule` because both have `E = Empty`.
-/

namespace SafeAgents.WideMoveSufficiencyAudit

open MeasureTheory Constrained WideGrid Set Filter
open WideOpen (probs)
open SafeAgents WideRule WideOpen WideMoveBridge WideMovePick

/-- A one-state update of a measurable behaviour is measurable in the state. -/
theorem measurable_update_of_measurable {S Ar : Type} [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] {p : S → Ar → ℝ}
    (hp : ∀ b, Measurable fun x => p x b) (x : S) (q : Ar → ℝ) (b : Ar) :
    Measurable fun y => Function.update p x q y b := by
  have heq : (fun y => Function.update p x q y b) =
      fun y => if y = x then q b else p y b := by
    funext y
    by_cases hy : y = x
    · subst y
      simp
    · rw [Function.update_of_ne hy, if_neg hy]
  rw [heq]
  exact Measurable.ite measurableSet_eq measurable_const (hp b)

section Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype A] [Fintype H] [Fintype Ar] [Nonempty H] [Nonempty Ar]

/-- The bridge and the trivial continuity rule have exactly the same numbers when `E = Empty`. -/
theorem bridge_numbers_eq_continuityRule (O : WideOpen H A Ar J S Y) (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (p : S → Ar → ℝ) :
    (rule O m).numbers m Vbar VLbar p = (continuityRule O).numbers m Vbar VLbar p := by
  funext y
  rcases y with ⟨k, x⟩
  cases k with
  | inl k => rfl
  | inr e => exact e.elim

/-- Soundness of the metric numbers of a measurable behaviour, expressed for the bridge rule. -/
theorem sound_bridge_numbers_of_measurable (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hpB : IsBehaviour p) (hpM : ∀ b, Measurable fun x => p x b) :
    Sound ((rule O m).numbers m Vbar VLbar p) := by
  rw [bridge_numbers_eq_continuityRule O m Vbar VLbar p]
  exact sound_numbers_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hpB hpM

/-- At every state, a measurable behaviour supplies sound lower-rank numbers and hence a local
picked probability for the actual present-stay bridge rule. -/
theorem exists_pickedAt_bridge_numbers_of_measurable (hO : O.Ok) (hζ : 0 < m.ζ)
    (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr) (hη : m.η ≠ 0)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hpB : IsBehaviour p) (hpM : ∀ b, Measurable fun x => p x b) (x : S) :
    ∃ q : probs Ar, (rule O m).PickedAt (own O m) m Vbar VLbar
      ((rule O m).numbers m Vbar VLbar p) x q := by
  exact WideMoveM10.exists_pickedAt_of_sound O m hO hζ hp₀ hωr hη hV h1 hVL h0
    (sound_bridge_numbers_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hpB hpM) x

end Topology

/-- Rank locality of the generic picked step needs only structural model/rule hypotheses.
Global `R.Ok` (and in particular global continuity of its score) is unnecessary. -/
theorem pickStep_local_of_fits_lowers
    {H A Ar J S Y E D I : Type} [MeasurableSpace Y]
    {R : WideRule H A Ar J S Y E D I} {o : WideOwn H S E D} {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace J]
    [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
    [Fintype Ar] [Fintype A] [Fintype H] [Nonempty Ar]
    (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ) :
    RankLocal (fun y : (Option H ⊕ E) × S => R.model.rank y.2)
      (R.pickStep o m Vbar VLbar) := by
  rintro ⟨k, x⟩ v v' h
  have h' : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → v y = v' y := h
  show R.present m Vbar VLbar _ v (k, x) = R.present m Vbar VLbar _ v' (k, x)
  by_cases hx : x ∈ R.model.terminal
  · exact present_end hR hx k
  · have e : R.PickedAt o m Vbar VLbar v x = R.PickedAt o m Vbar VLbar v' x :=
      funext fun q => propext ⟨pickedAt_congr hO hR hζ hx h',
        pickedAt_congr hO hR hζ hx fun y hy => (h' y hy).symm⟩
    show R.present m Vbar VLbar (pickOf (R.PickedAt o m Vbar VLbar v x)) v (k, x) =
      R.present m Vbar VLbar (pickOf (R.PickedAt o m Vbar VLbar v' x)) v' (k, x)
    rw [e]
    exact present_congr hO hR hζ (pickOf _).2.1 (pickOf _).2.2 h' k

section BridgeLocality

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace J]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype Ar] [Fintype A] [Fintype H] [Nonempty Ar]

/-- The actual present-stay bridge step is rank-local, although its score is not globally
continuous and hence the bridge rule does not satisfy `WideRule.Ok`. -/
theorem bridge_pickStep_local (hO : O.Ok) (hζ : 0 < m.ζ) :
    RankLocal (fun y : (Option H ⊕ Empty) × S => O.rank y.2)
      ((rule O m).pickStep (own O m) m Vbar VLbar) := by
  have hlow : (rule O m).Lowers id := by
    constructor
    · intro e
      exact Empty.elim e
    · intro i x hx z hz
      exact hO.move_rank i.2 x hx z hz
  exact pickStep_local_of_fits_lowers (R := rule O m) (o := own O m)
    hO.fits hlow hζ

end BridgeLocality

end SafeAgents.WideMoveSufficiencyAudit
