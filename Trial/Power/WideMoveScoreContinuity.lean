import Trial.Power.WideMovePickedContinuity

namespace SafeAgents.WideMoveM7

open MeasureTheory WideGrid Constrained Set Filter
open WideOpen (probs)
open WideRule

variable {H A Ar J S Y E D I : Type} [MeasurableSpace Y]
  {R : WideRule H A Ar J S Y E D I} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ} {u : (Option H ⊕ E) × S → ℝ}
  [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype Ar] [Fintype H] [Fintype A] [Nonempty H]

/-- The level of the stay/later split is continuous in the present law on sound numbers. -/
theorem continuous_levelL_staySplit_of_sound
    (hR : R.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hu : Sound u) (x : S) (hx : x ∉ R.model.terminal) (b : Ar) :
    Continuous fun q : probs Ar => levelL m.η
      (R.model.lowFor m (fun h => R.model.countAt (R.model.densAt m) id Vbar q.1 h x
        (ofMetric u)) * R.stayPart m x b + R.laterPart m u x b) := by
  classical
  have hlow : Continuous fun q : probs Ar => R.model.lowFor m fun h =>
      R.model.countAt (R.model.densAt m) id Vbar q.1 h x (ofMetric u) :=
    (WideOpen.continuousOn_low m hR.model.humans_pos one_pos).comp_continuous
      (continuous_pi fun h => continuous_countAt hR hζ hu h x)
      fun q h => one_le_count hR hp₀ h1 hu q h x
  have harg : Continuous fun q : probs Ar =>
      R.model.lowFor m (fun h => R.model.countAt (R.model.densAt m) id Vbar q.1 h x
        (ofMetric u)) * R.stayPart m x b + R.laterPart m u x b :=
    (hlow.mul continuous_const).add continuous_const
  choose M hM using fun h => (tame_countAt hR hζ hV hu h).bdd
  obtain ⟨c₁, hc₁, hlowBound⟩ := exists_lowFor_ge (m := m) hR.model.humans_pos M
  obtain ⟨c₂, hc₂, haway⟩ := hu.away
  obtain ⟨B, hB⟩ := (hu.tame (.inl none)).bdd
  let c := min (c₁ / m.ωr) c₂
  have hc : 0 < c := lt_min (div_pos hc₁ hωr) hc₂
  have hpos : ∀ q : probs Ar, c ≤
      R.model.lowFor m (fun h => R.model.countAt (R.model.densAt m) id Vbar q.1 h x
        (ofMetric u)) * R.stayPart m x b + R.laterPart m u x b := by
    intro q
    rw [← stay_split hR hu x b _]
    have h5 : m.ωr * c ≤ R.model.lowFor m fun h =>
        R.model.countAt (R.model.densAt m) id Vbar q.1 h x (ofMetric u) :=
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hωr.le).trans
        (mul_div_cancel₀ _ hωr.ne').le).trans
        (hlowBound _ (fun h => one_le_count hR hp₀ h1 hu q h x)
          fun h => (le_abs_self _).trans (hM h (q, x)))
    have hw : Measurable fun z : Y => u (.inl none, R.model.next x z) :=
      (hu.tame (.inl none)).meas.comp (hR.model.lands.next_meas x)
    exact WideModel.le_mean_stay (hR.model.under_one b) hωr b hx h5
      (p := id) measurable_id hw (fun z => hB _) fun z _ =>
        (min_le_right _ _).trans (haway _)
  exact (WideModel.continuousOn_levelL m.η hc ()).comp_continuous
    (f := fun (q : probs Ar) (_ : Unit) =>
      R.model.lowFor m (fun h => R.model.countAt (R.model.densAt m) id Vbar q.1 h x
        (ofMetric u)) * R.stayPart m x b + R.laterPart m u x b)
    (continuous_pi fun _ => harg) fun q _ => hpos q

end SafeAgents.WideMoveM7
