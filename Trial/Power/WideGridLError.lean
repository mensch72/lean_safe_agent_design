import Trial.Power.WideGridActionIndependent
import Trial.Power.WideMoveOneActionError

/-!
# Long-term grid errors without rule-change feedback

The fixed-behaviour long-term estimate has per-move factor one.  This file proves that the
same estimate applies to own-rule behaviours when their action laws agree off terminal states
(in particular, when both are the same constant law), and when there is only one robot action.
The general own-rule estimate uses `Rough.pace`; here the factor is explicitly `1`.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace Rough

/-- Positive softness makes the general rough per-move factor strictly larger than one. -/
theorem one_lt_pace_of_pos {m : MetricPar} (hβ : 0 < m.β) : 1 < pace m := by
  have hμ : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hpos : 0 < 2 * m.β * max 1 (1 / m.η) :=
    mul_pos (mul_pos (by norm_num) hβ) hμ
  unfold pace
  linarith

end Rough

namespace WideOpen

namespace LongTermGrid

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype A] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t e : ℝ} {x' x : S}

section Congruence

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Fintype H] [Nonempty H] [Nonempty Ar]
  {φ ψ : S → Ar → ℝ}

/-- Continuum long-term power does not depend on action choices at terminal states. -/
theorem wideL_congr_of_nonterminal (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) :
    (O.under φ).wideL m Vbar VLbar z = (O.under ψ).wideL m Vbar VLbar z := by
  simp only [WideModel.wideL]
  rw [wideVL_congr_later hO hζ hφ hψ z
    (fun y hy _ => hagree y hy) (fun hz => hagree z hz)]

/-- Grid long-term power does not depend on action choices at terminal states. -/
theorem gridL_congr_of_nonterminal (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : O.Keeps r) (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) :
    ((O.under φ).gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt z) =
    ((O.under ψ).gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt z) := by
  change levelL m.η ((O.under φ).gridVL m r Vbar VLbar z) =
    levelL m.η ((O.under ψ).gridVL m r Vbar VLbar z)
  rw [ActionIndependentGrid.gridVL_congr_of_nonterminal hO hζ hp hr hφ hψ hagree z]

end Congruence

section FixedBounds

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Fintype H] [Nonempty H] [Nonempty Ar]
  {φ φ' : S → Ar → ℝ} {q : Ar → ℝ}

/-- If both own-rule behaviours are the same constant law off terminal states, long-term power
has the fixed-grid bound, independently of `β`.  The right-hand side is `feed 1`, so its
per-move factor is one rather than `Rough.pace m`. -/
theorem follows_L_error_of_constant_on_nonterminal (hO : O.Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    (hq : IsBehaviour (fun _ : S => q)) (hφ : O.Follows m Vbar VLbar φ)
    (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hφq : ∀ y, y ∉ O.terminal → φ y = q) (hφ'q : ∀ y, y ∉ O.terminal → φ' y = q)
    (hn : near x' x) :
    |((O.under φ').gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt x') - (O.under φ).wideL m Vbar VLbar x| ≤
        Rough.feed 1 (a + s + v / m.ζ + (b + v + 2 * t) / m.η) e (O.rank x) := by
  have hW : (O.under fun _ => q).Ok := ActionIndependentGrid.ok_under_constant hO hq x
  have hvW : (O.under fun _ => q).Varies r near m.ωr a s v b t :=
    ActionIndependentGrid.varies_under_constant hq hv
  have hgrid : ((O.under φ').gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt x') =
      ((O.under fun _ => q).gridHier r).metricL m (WideModel.gridBar Vbar)
        (WideModel.gridBarL VLbar) (WideModel.gridAt x') :=
    gridL_congr_of_nonterminal hO.fits hζ hp hv.keeps hφ'.1 hq
      (fun y hy => hφ'q y hy) x'
  have hwide : (O.under φ).wideL m Vbar VLbar x =
      (O.under fun _ => q).wideL m Vbar VLbar x :=
    wideL_congr_of_nonterminal hO.fits hζ hφ.1 hq (fun y hy => hφq y hy) x
  rw [hgrid, hwide, Rough.feed_one]
  convert WideModel.gridL_error hW hvW hζ hξ hη hp hωr hV h1 he hVb hVL h0 hVLb hn using 1 <;>
    simp [WideOpen.under, add_comm]

/-- The linear form of the constant-law long-term bound. -/
theorem follows_L_error_of_constant_on_nonterminal_linear (hO : O.Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    (hq : IsBehaviour (fun _ : S => q)) (hφ : O.Follows m Vbar VLbar φ)
    (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hφq : ∀ y, y ∉ O.terminal → φ y = q) (hφ'q : ∀ y, y ∉ O.terminal → φ' y = q)
    (hn : near x' x) :
    |((O.under φ').gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt x') - (O.under φ).wideL m Vbar VLbar x| ≤
        e + O.rank x * (a + s + v / m.ζ + (b + v + 2 * t) / m.η) := by
  simpa [Rough.feed_one, add_comm] using
    (follows_L_error_of_constant_on_nonterminal hO hv hζ hξ hη hp hωr hV h1 he hVb
      hVL h0 hVLb hq hφ hφ' hφq hφ'q hn)

end FixedBounds

section OneAction

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Fintype H] [Nonempty H] [Nonempty Ar] [Subsingleton Ar]
  {φ φ' : S → Ar → ℝ}

/-- With one robot action, own-rule long-term power has the fixed-grid bound for every `β`. -/
theorem follows_L_error_of_subsingleton (hO : O.Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hn : near x' x) :
    |((O.under φ').gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt x') - (O.under φ).wideL m Vbar VLbar x| ≤
        e + O.rank x * (a + s + v / m.ζ + (b + v + 2 * t) / m.η) := by
  rw [OneAction.isBehaviour_eq_one hφ.1, OneAction.isBehaviour_eq_one hφ'.1]
  have hW : (O.under fun _ _ => (1 : ℝ)).Ok :=
    hO.under_const (fun _ => zero_le_one) (by
      simpa using Fintype.sum_subsingleton (fun _ : Ar => (1 : ℝ)) (Classical.arbitrary Ar))
  exact WideModel.gridL_error hW (OneAction.varies_under_one hv) hζ hξ hη hp hωr
    hV h1 he hVb hVL h0 hVLb hn

end OneAction

end LongTermGrid

end WideOpen

end SafeAgents
