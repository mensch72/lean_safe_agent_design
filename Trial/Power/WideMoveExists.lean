import Trial.Power.WideMoveMeasurableExists
import Trial.Power.WideMoveTransport

/-!
# Existence of a measurable behaviour for the continuum present-stay rule

Combining the picked own-rule fixed point of `Trial/Power/WideMoveMeasurableExists.lean` with the
transport of `Trial/Power/WideMoveTransport.lean`: for `m.η ≠ 0`, under the usual continuity and
positivity hypotheses, some measurable behaviour follows the stay-inclusive soft rule on the
continuum.
-/

namespace SafeAgents.WideOpen

open MeasureTheory WideGrid Constrained Set Filter
open SafeAgents WideRule WideOpen WideMoveBridge WideMovePick

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype A] [Fintype H] [Fintype Ar] [Nonempty H] [Nonempty Ar]

/-- **Existence for the stay-inclusive rule on a continuum**: some measurable behaviour follows
the soft rule whose action values count the present stay, for `η ≠ 0`. -/
theorem exists_followsMove_measurable (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hη : m.η ≠ 0) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ φ : S → Ar → ℝ, O.FollowsMove m Vbar VLbar φ ∧ (∀ b, Measurable fun x => φ x b) := by
  obtain ⟨φ, hP, hmeas, hS⟩ :=
    SafeAgents.WideMoveMeasurableExists.exists_picksOwn_bridge (O := O) (m := m)
      hO hζ hp hωr hV h1 hVL h0
  have hlow : (WideMoveBridge.rule O m).Lowers id :=
    SafeAgents.WideMoveMeasurableExists.bridge_lowers (O := O) hO
  have hF : (WideMoveBridge.rule O m).FollowsOwn (WideMoveBridge.own O m) m Vbar VLbar φ :=
    hP.follows hO.fits hlow hζ
  exact ⟨φ,
    SafeAgents.WideMoveTransport.followsMove_of_followsOwn O m hO hζ hη hP.1 hS hF, hmeas⟩

end SafeAgents.WideOpen
