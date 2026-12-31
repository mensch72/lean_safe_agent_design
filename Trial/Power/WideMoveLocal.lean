import Trial.Power.WideMovePick
import Trial.Rules.WideOwnPick

/-!
# Local score continuity for the stay-inclusive Move rule

The bridge rule's score is continuous on the sound domain, although it is not globally
continuous at zero.  All metric-number arguments use its score-zero copy; only the fixed-point
law uses the actual Move score.
-/

namespace SafeAgents.WideMoveLocal

open MeasureTheory WideGrid Constrained Set Filter
open WideOpen (probs)
open SafeAgents WideRule WideOpen WideMoveBridge

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {u : (Option H ⊕ Empty) × S → ℝ}
  [Fintype Ar] [Fintype H] [Fintype A] [TopologicalSpace S] [MeasurableSpace S]

/-- On sound numbers the continuation mean of the Move bridge is its later part. -/
theorem mean_true_eq_laterPart (hη : m.η ≠ 0) (hu : Sound u) (x : S) (b : Ar) :
    (WideMoveBridge.rule O m).mean m id u x (true, b) =
      (WideMoveBridge.rule O m).laterPart m u x b := by
  obtain ⟨c, hc, hcu⟩ := hu.away
  unfold WideRule.mean WideRule.laterPart
  apply integral_congr_ae
  filter_upwards [] with z
  have hpos : 0 < u (.inl none, O.next x z) := hc.trans_le (hcu _)
  change O.move b x z * (expFactor m.ωr (O.dur b x z) *
    (2 : ℝ) ^ (-(m.η * levels m u (O.next x z) (.inl none)))) =
      O.move b x z * expFactor m.ωr (O.dur b x z) * u (.inl none, O.next x z)
  rw [show (2 : ℝ) ^ (-(m.η * levels m u (O.next x z) (.inl none))) =
    u (.inl none, O.next x z) by exact two_rpow_neg_levelL hη hpos]
  ring

section Topology

variable [TopologicalSpace J] [CompactSpace J] [CompactSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- The scalar in the Move bridge score is the stay-inclusive integral, on sound numbers. -/
theorem scoreMean_eq_integral (hO : O.Ok) (hη : m.η ≠ 0) (hu : Sound u)
    (q : Ar → ℝ) (x : S) (b : Ar) :
    (WideMoveBridge.own O m).own x
        (levels m ((WideMoveBridge.rule O m).present m Vbar VLbar q u) x) () *
        (WideMoveBridge.rule O m).mean m id u x (false, b) +
      (WideMoveBridge.rule O m).mean m id u x (true, b) =
    ∫ z, O.move b x z * (stayExp m.ωr (O.dur b x z) *
      O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x (ofMetric u)) +
      expFactor m.ωr (O.dur b x z) * u (.inl none, O.next x z)) ∂O.vol x := by
  have hown := WideMoveBridge.own_eq_lowFor O m x
    (fun h => O.countAt (O.densAt m) id Vbar q h x (ofMetric u))
    (levels m ((WideMoveBridge.rule O m).present m Vbar VLbar q u) x) (fun _ => rfl)
  rw [hown, WideMoveBridge.mean_false_eq_stayPart, mean_true_eq_laterPart hη hu]
  symm
  simpa [WideRule.stayPart, WideRule.laterPart, WideMovePick.baseRule,
    WideMoveBridge.rule] using
    (WideRule.stay_split (R := WideMovePick.baseRule O m)
      (WideMovePick.baseRule_ok hO m) hu x b
      (O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x (ofMetric u))))

end Topology

end SafeAgents.WideMoveLocal
